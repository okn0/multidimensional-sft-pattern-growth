import Std

/-! Repeating a strip of simultaneous digits and nine-block states.
The transition statement works for any finite relation on the states.
The last theorem bounds all genuine sparse owners whose used position
has low rank; high observed positions become singular in the repetition. -/

namespace RepeatingFrame
variable {α : Type}

theorem collision [DecidableEq α] (f : Nat → α) (xs : List α)
    (all : ∀ i, i ≤ xs.length → f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  induction len : xs.length generalizing xs with
  | zero =>
    have h := List.length_pos_of_mem (all 0 (by omega))
    omega
  | succ n ih =>
    by_cases yes : ∃ i, i < n+1 ∧ f i = f (n+1)
    · obtain ⟨i,l,h⟩ := yes
      exact ⟨i,n+1,l,by omega,h⟩
    have mem := all (n+1) (by omega)
    have sz := List.length_erase_of_mem mem
    have e : (xs.erase (f (n+1))).length = n := by omega
    have rem : ∀ i, i ≤ (xs.erase (f (n+1))).length →
        f i ∈ xs.erase (f (n+1)) := by
      intro i hi
      have ne : f i ≠ f (n+1) := fun eq => yes ⟨i,by omega,eq⟩
      rw [List.mem_erase_of_ne ne]
      exact all i (by omega)
    obtain ⟨i,j,hij,jb,eq⟩ := ih _ rem e
    exact ⟨i,j,hij,by omega,eq⟩

theorem choose [DecidableEq α] (state : Nat → α) (xs : List α)
    (all : ∀ i, state i ∈ xs) (l : Nat) :
    ∃ p q, l+4 ≤ p ∧ p+4 ≤ q ∧ q ≤ l+4*(xs.length+1) ∧
      state p = state q := by
  obtain ⟨i,j,ij,jb,h⟩ := collision (fun i => state (l+4*(i+1))) xs
    (fun _ _ => all _)
  exact ⟨l+4*(i+1),l+4*(j+1),by omega,by omega,by omega,h⟩

def idx (p q i : Nat) := if i<p then i else p+(i-p)%(q-p)

variable {p q i : Nat}

theorem lowIdx (hi : i < q) : idx p q i = i := by
  unfold idx
  split
  · rfl
  rw [Nat.mod_eq_of_lt (show i-p < q-p by omega)]
  omega

theorem folded (pq : p < q) (hi : p ≤ i) :
    p ≤ idx p q i ∧ idx p q i < q := by
  have b := Nat.mod_lt (i-p) (by omega : 0<q-p)
  rw [idx,if_neg (by omega : ¬i<p)]
  omega

theorem step (pq : p < q) (i : Nat) :
    idx p q (i+1) = idx p q i + 1 ∨
      (idx p q i + 1 = q ∧ idx p q (i+1) = p) := by
  by_cases lo : i<p
  · left
    rw [lowIdx (by omega : i+1<q),lowIdx (by omega : i<q)]
  have b := Nat.mod_lt (i-p) (by omega : 0<q-p)
  rw [idx,if_neg (by omega : ¬i+1<p),idx,if_neg lo,
      show i+1-p=i-p+1 by omega,Nat.add_mod,Nat.add_mod_mod]
  by_cases h : (i-p)%(q-p)+1 < q-p
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : (i-p)%(q-p)+1 = q-p := by omega
    rw [e,Nat.mod_self]
    omega

theorem fixed (state : Nat → α) (eq : state p = state q) (pq : p < q)
    (hi : i ≤ q) : state (idx p q i) = state i := by
  by_cases lt : i<q
  · rw [lowIdx lt]
  have e : i=q := by omega
  rw [e,idx,if_neg (by omega : ¬q<p),Nat.mod_self,Nat.add_zero,eq]

theorem consistency (R : α → α → Prop) (state : Nat → α)
    (eq : state p = state q) (pq : p < q)
    (ok : ∀ j, R (state j) (state (j+1))) (i : Nat) :
    R (state (idx p q i)) (state (idx p q (i+1))) := by
  rcases step pq i with h | ⟨h,u⟩
  · rw [h]; exact ok _
  · have next := ok (idx p q i)
    rw [h] at next
    rw [u,eq]; exact next

theorem singular {β : Type} (state : Nat → α) (digit : α → β) (b : β)
    (pq : p < q) (block : ∀ j, p ≤ j → j < q → digit (state j) = b)
    {i : Nat} (hi : p ≤ i) : digit (state (idx p q i)) = b := by
  have h := folded pq hi
  exact block _ h.1 h.2

/-- k is the height minus one. The final-position digit four has i=k. -/
def Site (w : Nat → Nat) (i k : Nat) : Prop :=
  (i=k ∧ w k=4) ∨ (i<k ∧ w i=1 ∧ w k=3 ∧ ∀ j, i<j → j<k → w j=0)

theorem ownerBound (w : Nat → Nat) (pq : p < q)
    (repeatFrom : ∀ j, p ≤ j → w j = w (idx p q j))
    {k : Nat} (small : i<p) (hit : Site w i k) : k+1 ≤ q := by
  rcases hit with ⟨e,_⟩ | ⟨_,_,h,zeros⟩
  · omega
  by_cases high : q≤k
  · have b := folded pq (by omega : p ≤ k)
    have low := zeros (idx p q k) (by omega) (by omega)
    have deep := repeatFrom k (by omega)
    omega
  · omega

#print axioms choose
#print axioms consistency
#print axioms fixed
#print axioms singular
#print axioms ownerBound
end RepeatingFrame

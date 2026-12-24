import TreeProfile

/-! One threshold, one finite tree. The tree is computed from the free
    positions, the height and the query. It never reads the cap. -/

namespace ThresholdTree
open TreeProfile

def available (f : Nat → Bool) (k : Nat) := k - freeCount f k

theorem available_free (f : Nat → Bool) (i : Nat) (e : f i = true) :
    available f (i+1) = available f i := by
  simp [available,freeCount,e]

theorem free_le (f : Nat → Bool) (i : Nat) : freeCount f i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [freeCount]; cases f j <;> simp <;> omega

theorem available_paid (f : Nat → Bool) (i : Nat) (e : f i = false) :
    available f (i+1) = available f i + 1 := by
  have := free_le f i
  simp [available,freeCount,e]
  omega

theorem capacity (p : Plan) (k : Nat) : p.uses k ≤ available p.free k := by
  induction k with
  | zero => exact Nat.le_of_eq p.start
  | succ j ih =>
    cases e : p.free j with
    | false =>
      rw [available_paid _ _ e]
      have := p.move j
      omega
    | true => rw [available_free _ _ e,p.fixed _ e]; exact ih

def test (f : Nat → Bool) : (k t : Nat) → Tree k
  | 0, _ => .leaf
  | k+1, t =>
    if f k = true ∨ t = 0 then .branch 4 (fun _ => test f k t)
    else .branch 7 (fun _ => test f k (t-1))

theorem exact_cost (f : Nat → Bool) (k t Q b : Nat) (hq : 7 ≤ Q)
    (ok : t ≤ available f k) :
    billed Q b f (test f k t) ↔ t ≤ b := by
  induction k generalizing t b with
  | zero =>
    have : t = 0 := by simp [available] at ok; exact ok
    simp [test,billed,this]
  | succ i ih =>
    rw [test]
    by_cases c : f i = true ∨ t = 0
    · have u : t ≤ available f i := by
        rcases c with e|e
        · rw [available_free _ _ e] at ok; exact ok
        · omega
      rw [if_pos c,billed,if_pos (Or.inl (by decide))]
      constructor
      · intro v
        exact (ih t b u).mp (v.2.2 ⟨0,by decide⟩)
      · intro v
        exact ⟨by decide,by omega,fun _ => (ih t b u).mpr v⟩
    · have e : f i = false := by
        cases q : f i with
        | false => rfl
        | true => exact False.elim (c (Or.inl q))
      rw [available_paid _ _ e] at ok
      have nz : 0 < t := Nat.pos_of_ne_zero (fun z => c (Or.inr z))
      rw [if_neg c,billed,if_neg (by simp [e])]
      have u := ih (t-1) (b-1) (by omega)
      constructor
      · intro v
        have := u.mp (v.2.2.2 ⟨0,by decide⟩)
        have := v.2.2.1
        omega
      · intro v
        exact ⟨by decide,hq,by omega,fun _ => u.mpr (by omega)⟩

theorem no_early_excess (p : Plan) (k t Q : Nat) (hq : 7 ≤ Q)
    (v : t ≤ p.uses k) : all_subtrees Q p (test p.free k t) := by
  induction k generalizing t with
  | zero => trivial
  | succ i ih =>
    have u := Nat.le_trans v (capacity p (i+1))
    have root := (exact_cost p.free (i+1) t Q _ hq u).mpr v
    rw [test] at root ⊢
    by_cases c : p.free i = true ∨ t = 0
    · rw [if_pos c] at root ⊢
      rw [all_subtrees]
      refine ⟨root,fun _ => ih t ?_⟩
      rcases c with e|e
      · rw [p.fixed i e] at v; exact v
      · omega
    · rw [if_neg c] at root ⊢
      rw [all_subtrees]
      have := p.move i
      exact ⟨root,fun _ => ih (t-1) (by omega)⟩

theorem one_tree (p : Plan) (k t Q : Nat) (hq : 7 ≤ Q) :
    (t ≤ available p.free k ∧ all_subtrees Q p (test p.free k t)) ↔
        t ≤ p.uses k := by
  constructor
  · rintro ⟨ok,h⟩
    apply (exact_cost p.free k t Q (p.uses k) hq ok).mp
    generalize test p.free k t = s at *
    cases s with
    | leaf => trivial
    | branch _ _ => rw [all_subtrees] at h; exact h.1
  · intro v
    exact ⟨Nat.le_trans v (capacity p k),no_early_excess p k t Q hq v⟩

#print axioms capacity
#print axioms exact_cost
#print axioms no_early_excess
#print axioms one_tree
end ThresholdTree

import Std

/-! Coordinate projections of limits of translated sparse boards.
Eventual stabilization, and the phase congruences of the board bases,
are the hypotheses. Neither the shape of the limit nor its singular
anchor is assumed. -/

namespace LimitSites

def Eventually (P : Nat → Prop) : Prop := ∃ n, ∀ t, n ≤ t → P t
def Often (P : Nat → Prop) : Prop := ∀ n, ∃ t, n ≤ t ∧ P t

theorem either (P : Nat → Prop) : Often P ∨ Eventually (fun t => ¬P t) := by
  classical
  by_cases b : Often P
  · exact Or.inl b
  · right
    unfold Often at b
    obtain ⟨n,h⟩ := Classical.not_forall.mp b
    exact ⟨n,fun t nt p => h ⟨t,nt,p⟩⟩

theorem uniform (P : Nat → Nat → Prop) (h : ∀ k, Eventually (P k)) (m : Nat) :
    Eventually (fun t => ∀ k, k < m → P k t) := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ bad => by omega⟩
  | succ m ih =>
    obtain ⟨a,f⟩ := ih
    obtain ⟨b,g⟩ := h m
    refine ⟨max a b,?_⟩
    intro t ht k hk
    by_cases eq : k=m
    · rw [eq]; exact g t (by omega)
    exact f t (by omega) k (by omega)

variable {r : Int} {base : Nat → Int} {height : Nat → Nat}
  {A : Int → Prop} {res : Nat → Int}

def Shape (r : Int) (base : Nat → Int) (height : Nat → Nat)
    (t : Nat) (x : Int) : Prop :=
  ∃ i, i < height t ∧ x = base t + r^i

structure Limit (r : Int) (base : Nat → Int) (height : Nat → Nat)
    (A : Int → Prop) (res : Nat → Int) : Prop where
  large : ∀ i : Nat, Eventually (fun t => i < height t)
  agrees : ∀ x, Eventually (fun t => (A x ↔ Shape r base height t x))
  align : ∀ h : Nat, Eventually (fun t => r^h ∣ base t - res h)

def Singular (r : Int) (res : Nat → Int) (b : Int) := ∀ h : Nat, r^h ∣ b - res h

variable (L : Limit r base height A res)
include L

theorem fixedBase {b : Int} (rep : Often (fun t => base t=b)) :
    Singular r res b ∧ ∀ y, A y ↔ ∃ i : Nat, y=b+r^i := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := L.align h
    obtain ⟨t,ht,e⟩ := rep n
    rw [←e]
    exact g t ht
  intro y
  obtain ⟨n,f⟩ := L.agrees y
  constructor
  · intro a
    obtain ⟨t,ht,e⟩ := rep n
    obtain ⟨i,_,v⟩ := (f t ht).mp a
    exact ⟨i,by rw [←e]; exact v⟩
  · rintro ⟨i,v⟩
    obtain ⟨s,h⟩ := L.large i
    obtain ⟨t,ht,e⟩ := rep (max n s)
    exact (f t (by omega)).mpr ⟨i,h t (by omega),by rw [e]; exact v⟩

def High (r : Int) (base : Nat → Int) (x : Int) :=
  ∀ m : Nat, Eventually (fun t => ∀ i : Nat, x = base t + r^i → m ≤ i)

theorem highAnchor {x : Int} (a : A x) (hi : High r base x) :
    Singular r res x := by
  intro h
  obtain ⟨n,f⟩ := L.agrees x
  obtain ⟨s,g⟩ := hi h
  obtain ⟨v,u⟩ := L.align h
  let t := max (max n s) v
  obtain ⟨i,_,e⟩ := (f t (by unfold t; omega)).mp a
  have li := g t (by unfold t; omega) i e
  have d : r^h ∣ r^i :=
    ⟨r^(i-h),by rw [←Int.pow_add,show h+(i-h)=i by omega]⟩
  rw [e,show base t+r^i-res h = base t-res h + r^i by omega]
  exact Int.dvd_add (u t (by unfold t; omega)) d

omit L in
private theorem pow_growth (hr : 2 ≤ r) (j : Nat) : (j:Int)+1 ≤ r^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ r^j by omega)
    rw [Int.pow_succ]
    omega

omit L in
theorem isolate (hr : 3 ≤ r) {i j m : Nat} (hi : m ≤ i) (ne : i ≠ j) :
    (m:Int) < r^i - r^j ∨ (m:Int) < r^j - r^i := by
  by_cases gt : i<j
  · right
    have lo := pow_growth (by omega : 2 ≤ r) i
    have mul := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ r^i by omega)
    have up : r^(i+1) ≤ r^j := by
      by_cases eq : i+1=j
      · rw [eq]; exact Int.le_refl _
      exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by omega) (by omega))
    rw [Int.pow_succ] at up
    omega
  · left
    have lo := pow_growth (by omega : 2 ≤ r) (i-1)
    have mul := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ r^(i-1) by omega)
    have up : r^j ≤ r^(i-1) := by
      by_cases eq : j=i-1
      · rw [eq]; exact Int.le_refl _
      exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by omega) (by omega))
    have e : r^i = r^(i-1)*r := by
      rw [←Int.pow_succ,show (i-1).succ=i by omega]
    omega

theorem unique (hr : 3 ≤ r) {x : Int} (a : A x) (hi : High r base x) :
    ∀ y, A y ↔ y=x := by
  intro y
  constructor
  · intro hy
    let m := (x-y).natAbs
    obtain ⟨n,f⟩ := L.agrees x
    obtain ⟨s,g⟩ := L.agrees y
    obtain ⟨b,u⟩ := hi m
    let t := max (max n s) b
    obtain ⟨i,_,e⟩ := (f t (by unfold t; omega)).mp a
    obtain ⟨j,_,d⟩ := (g t (by unfold t; omega)).mp hy
    have li := u t (by unfold t; omega) i e
    by_cases ij : i=j
    · rw [ij] at e
      omega
    have gap := isolate hr li ij
    unfold m at gap
    omega
  · intro e
    rw [e]
    exact a

theorem classify (hr : 3 ≤ r) :
    (∀ x, ¬ A x) ∨
    (∃ b, Singular r res b ∧ (∀ y, A y ↔ ∃ i : Nat, y=b+r^i)) ∨
    (∃ x, Singular r res x ∧ High r base x ∧ ∀ y, A y ↔ y=x) := by
  classical
  by_cases somePoint : ∃ x, A x
  · right
    obtain ⟨x,a⟩ := somePoint
    by_cases hit : ∃ b, Often (fun t => base t=b)
    · obtain ⟨b,h⟩ := hit
      exact Or.inl ⟨b,fixedBase L h⟩
    have high : High r base x := by
      intro m
      have rare : ∀ i : Nat, Eventually (fun t => base t ≠ x-r^i) := by
        intro i
        exact (either (fun t => base t = x-r^i)).resolve_left
          (fun h => hit ⟨x-r^i,h⟩)
      obtain ⟨n,u⟩ := uniform (fun i t => base t ≠ x-r^i) rare m
      refine ⟨n,?_⟩
      intro t nt i eq
      by_cases il : i<m
      · exact False.elim (u t nt i il (by omega))
      omega
    exact Or.inr ⟨x,highAnchor L a high,high,unique L hr a high⟩
  · exact Or.inl (fun x a => somePoint ⟨x,a⟩)

#print axioms fixedBase
#print axioms highAnchor
#print axioms isolate
#print axioms unique
#print axioms classify
end LimitSites

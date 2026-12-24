import Std

/-! The sparse-language construction. A board is represented by a rectangle
of vertices, with each undivided edge already contracted to one value.
A horizontal value includes both directed messages. A nonterminal side may
have a half-infinite edge, in which case its only incident value is free.
Tests may depend on the position (initial and terminal rows included). -/

namespace OpenBoard

variable {α : Type}

structure Cell (α : Type) where
  u : Bool
  v : Bool
  core : α
  west : α
  east : α
  south : α
  north : α

abbrev Table (α : Type) := Nat → Nat → Cell α
abbrev Tests (α : Type) := Nat → Nat → Cell α → Prop

def Right (a b : Cell α) : Prop :=
  (a.u = true → b.u = true) ∧ a.v = b.v ∧ a.east = b.west

def Above (a b : Cell α) : Prop :=
  (a.v = true → b.v = true) ∧ a.u = b.u ∧ a.north = b.south

def Good (z : α) (T : Tests α) (i j : Nat) (a : Cell α) : Prop :=
  (a.u = false → a.v = false → T i j a) ∧
  (a.u = true ∨ a.v = true → a.core = z ∧ a.east = z ∧ a.north = z)

structure Legal (z : α) (T : Tests α) (X Y : Nat → Prop)
    (lastX lastY : Nat → Prop) (a : Table α) : Prop where
  check : ∀ i j, X i → Y j → Good z T i j (a i j)
  horiz : ∀ i j, X i → Y j → X (i+1) → Right (a i j) (a (i+1) j)
  vert : ∀ i j, X i → Y j → Y (j+1) → Above (a i j) (a i (j+1))
  endX : ∀ i j, X i → Y j → lastX i → (a i j).u = false
  endY : ∀ i j, X i → Y j → lastY j → (a i j).v = false

def first (m : Nat) (i : Nat) : Prop := i < m
def last (m : Nat) (i : Nat) : Prop := i+1 = m

private theorem toEnd {x : Nat → Bool} (m i : Nat) (hi : i < m)
    (step : ∀ j, j+1 < m → x j = true → x (j+1) = true)
    (finish : ∀ j, j+1 = m → x j = false) : x i = false := by
  by_cases bad : x i = false
  · exact bad
  have h : x i = true := by simpa using bad
  have rise : ∀ t, i+t < m → x (i+t) = true := by
    intro t
    induction t with
    | zero => exact fun _ => h
    | succ t ih => exact fun ht => step (i+t) ht (ih (by omega))
  have h' := rise (m-1-i) (by omega)
  rw [finish _ (by omega)] at h'
  contradiction

variable {z : α} {T : Tests α} {a : Table α} {m n : Nat}

theorem finite_verified
    (h : Legal z T (first m) (first n) (last m) (last n) a)
    {i j : Nat} (ix : i < m) (jy : j < n) :
    (a i j).u = false ∧ (a i j).v = false ∧ T i j (a i j) := by
  have u := toEnd (x:=fun k => (a k j).u) m i ix
    (fun k hk => (h.horiz k j (Nat.lt_of_succ_lt hk) jy hk).1)
    (fun k hk => h.endX k j (by unfold first; omega) jy hk)
  have v := toEnd (x:=fun k => (a i k).v) n j jy
    (fun k hk => (h.vert i k ix (Nat.lt_of_succ_lt hk) hk).1)
    (fun k hk => h.endY i k ix (by unfold first; omega) hk)
  exact ⟨u,v,(h.check i j ix jy).1 u v⟩

def extU (a : Table α) (m i : Nat) : Bool :=
  if i < m then (a i 0).u else true

def extV (a : Table α) (n j : Nat) : Bool :=
  if j < n then (a 0 j).v else true

def extend (z : α) (m n : Nat) (a : Table α) (i j : Nat) : Cell α :=
  if i < m ∧ j < n then a i j else
    { u := extU a m i, v := extV a n j, core := z, east := z, north := z
      west := if i=m ∧ j<n then (a (m-1) j).east else z
      south := if j=n ∧ i<m then (a i (n-1)).north else z }

theorem retains {i j : Nat} (hi : i < m) (hj : j < n) :
    extend z m n a i j = a i j := by simp [extend,hi,hj]

variable {endX endY : Nat → Prop}

theorem selectors
    (h : Legal z T (first m) (first n) endX endY a) (i j : Nat) :
    (extend z m n a i j).u = extU a m i ∧
    (extend z m n a i j).v = extV a n j := by
  by_cases both : i < m ∧ j < n
  · obtain ⟨hi,hj⟩ := both
    rw [retains hi hj]
    simp only [extU,extV,if_pos hi,if_pos hj]
    constructor
    · induction j with
      | zero => rfl
      | succ j ih =>
        exact (h.vert i j hi (Nat.lt_of_succ_lt hj) hj).2.1.symm.trans
          (ih (Nat.lt_of_succ_lt hj))
    · induction i with
      | zero => rfl
      | succ i ih =>
        exact (h.horiz i j (Nat.lt_of_succ_lt hi) hj hi).2.1.symm.trans
          (ih (Nat.lt_of_succ_lt hi))
  · simp [extend,both]

theorem extend_right (hm : 0<m) (i j : Nat) :
    (extend z m n a i j).east = (extend z m n a (i+1) j).west
    ∨ (i+1 < m ∧ j < n) := by
  by_cases jy : j<n
  · by_cases hi : i+1 < m
    · exact Or.inr ⟨hi,jy⟩
    left
    by_cases eq : i+1=m
    · subst m
      simp [extend,jy]
    · simp [extend,hi,eq,show ¬ i<m by omega]
  · left
    simp [extend,jy]

theorem extend_up (hn : 0<n) (i j : Nat) :
    (extend z m n a i j).north = (extend z m n a i (j+1)).south
    ∨ (i < m ∧ j+1 < n) := by
  by_cases ix : i<m
  · by_cases hj : j+1 < n
    · exact Or.inr ⟨ix,hj⟩
    left
    by_cases eq : j+1=n
    · subst n
      simp [extend,ix]
    · simp [extend,hj,eq,show ¬ j<n by omega]
  · left
    simp [extend,ix]

/-- Keep all original vertex and port values. Extend on either or both
axes without adding a new terminal. This includes a singleton direction
whose other incident edges are infinite rays. -/
theorem open_extension (hm : 0<m) (hn : 0<n)
    (h : Legal z T (first m) (first n) endX endY a)
    (hx : ∀ i, endX i → i<m) (hy : ∀ j, endY j → j<n)
    (X Y : Nat → Prop) :
    Legal z T X Y endX endY (extend z m n a) := by
  constructor
  · intro i j _ _
    by_cases both : i<m ∧ j<n
    · rw [retains both.1 both.2]
      exact h.check i j both.1 both.2
    simp only [Good,extend,if_neg both,extU,extV]
    constructor
    · intro u v
      split at u <;> split at v <;> simp_all only [and_self,not_true_eq_false,
        Bool.true_eq_false,not_false_eq_true] <;> omega
    · simp
  · intro i j _ _ _
    unfold Right
    rw [(selectors h i j).1,(selectors h (i+1) j).1,
        (selectors h i j).2,(selectors h (i+1) j).2]
    refine ⟨?_,rfl,?_⟩
    · by_cases hi : i+1 < m
      · simp only [extU,if_pos hi,if_pos (Nat.lt_of_succ_lt hi)]
        exact (h.horiz i 0 (Nat.lt_of_succ_lt hi) hn hi).1
      · simp [extU,hi]
    · rcases extend_right (a:=a) (z:=z) (n:=n) hm i j with eq | ⟨ix,jy⟩
      · exact eq
      · rw [retains (Nat.lt_of_succ_lt ix) jy,retains ix jy]
        exact (h.horiz i j (Nat.lt_of_succ_lt ix) jy ix).2.2
  · intro i j _ _ _
    unfold Above
    rw [(selectors h i j).1,(selectors h i (j+1)).1,
        (selectors h i j).2,(selectors h i (j+1)).2]
    refine ⟨?_,rfl,?_⟩
    · by_cases hj : j+1 < n
      · simp only [extV,if_pos hj,if_pos (Nat.lt_of_succ_lt hj)]
        exact (h.vert 0 j hm (Nat.lt_of_succ_lt hj) hj).1
      · simp [extV,hj]
    · rcases extend_up (a:=a) (z:=z) (m:=m) hn i j with eq | ⟨ix,jy⟩
      · exact eq
      · rw [retains ix (Nat.lt_of_succ_lt jy),retains ix jy]
        exact (h.vert i j ix (Nat.lt_of_succ_lt jy) jy).2.2
  · intro i j _ _ hi
    rw [(selectors h i j).1,extU,if_pos (hx i hi)]
    exact h.endX i 0 (hx i hi) hn hi
  · intro i j _ _ hj
    rw [(selectors h i j).2,extV,if_pos (hy j hj)]
    exact h.endY 0 j hm (hy j hj) hj

#print axioms finite_verified
#print axioms retains
#print axioms selectors
#print axioms open_extension
end OpenBoard

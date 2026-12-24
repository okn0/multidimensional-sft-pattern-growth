import ExactPlacement

/-!
Read the coordinates in order 1,d,d-1,...,2.  With k+1 coordinates the
first k target entries below are successive differences, and the remaining
entry is p 0 + (s k).val (p k).  No relation between the different axes
is assumed.  The k=0 case is harmless.
-/
namespace CyclicDeformation
open ExactPlacement

abbrev Axes := Nat → Axis
abbrev Point := Nat → Int

def between (s : Axes) (p : Point) (i : Nat) :=
  p (i+1) - (s i).val (p i)

def last (s : Axes) (p : Point) (k : Nat) :=
  p 0 + (s k).val (p k)

def close (s : Axes) (p q : Point) (k : Nat) (D : Int) :=
  (∀ i, i < k → near D (between s p i) (between s q i)) ∧
  near D (last s p k) (last s q k)

theorem symm {s : Axes} {p q : Point} {k : Nat} {D : Int}
    (a : close s p q k D) : close s q p k D := by
  refine ⟨fun i h => ?_,?_⟩
  · have z := a.1 i h
    unfold near at *
    omega
  · have z := a.2
    unfold near at *
    omega

theorem chain {s : Axes} {p q : Point} {k : Nat} {D : Int}
    (h : close s p q k D) (pos : 0 ≤ D)
    (A : Int) (ap : 0 ≤ A) (start : Nat) (v : p start - q start ≤ A)
    (n : Nat) (endpt : start+n ≤ k) :
    p (start+n)-q (start+n) ≤ A + (n:Int)*D := by
  induction n with
  | zero => simpa using v
  | succ n ih =>
    have prior := ih (by omega)
    have ge : 0 ≤ (n:Int)*D := Int.mul_nonneg (by omega) pos
    have step := h.1 (start+n) (by omega)
    have mt := (s (start+n)).diff (p (start+n)) (q (start+n))
    unfold near between at step
    rw [←Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem one_way {s : Axes} {p q : Point} {k : Nat} {D : Int}
    (h : close s p q k D) (pos : 0 ≤ D) (j : Nat) (hj : j ≤ k) :
    p j - q j ≤ ((k:Int)+1)*D := by
  have total := Int.mul_nonneg (show (0:Int) ≤ k+1 by omega) pos
  by_cases e : p j - q j ≤ 0
  · omega
  have suffix := chain (symm h) pos 0 (by omega) j (by omega) (k-j) (by omega)
  rw [show j+(k-j)=k by omega,Int.zero_add] at suffix
  have gd : 0 ≤ ((k-j:Nat):Int)*D := Int.mul_nonneg (by omega) pos
  have l := h.2
  have t := (s k).diff (q k) (p k)
  unfold near last at l
  have first : p 0-q 0 ≤ ((k-j:Nat):Int)*D + D := by omega
  have pre := chain h pos _ (by omega) 0 first j (by omega)
  rw [Nat.zero_add,Int.natCast_sub hj,Int.sub_mul] at pre
  rw [Int.add_mul,Int.one_mul]
  omega

theorem inverse {s : Axes} {p q : Point} {k : Nat} {D : Int}
    (h : close s p q k D) (pos : 0 ≤ D) (j : Nat) (hj : j ≤ k) :
    near (((k:Int)+1)*D) (p j) (q j) := by
  have a := one_way h pos j hj
  have b := one_way (symm h) pos j hj
  unfold near
  omega

def path (s : Axes) (z : Point) (x : Int) : Nat → Int
  | 0 => x
  | j+1 => z j + (s j).val (path s z x j)

theorem same_row (s : Axes) (z : Point) (x : Int) (i : Nat) :
    between s (path s z x) i = z i := by
  simp [between,path]

theorem row_path (s : Axes) (z p : Point) (k : Nat)
    (h : ∀ i, i < k → between s p i = z i) :
    ∀ i, i ≤ k → p i = path s z (p 0) i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have t := h i hi
    unfold between at t
    rw [path,←ih (by omega)]
    omega

def rising (s : Axes) (z : Point) (x : Int) (j : Nat) : Prop :=
  (s j).val (path s z x j+1) = (s j).val (path s z x j)+1

theorem path_step (s : Axes) (z : Point) (x : Int) (k : Nat) :
    (path s z (x+1) k = path s z x k ∨ path s z (x+1) k = path s z x k+1) ∧
    (path s z (x+1) k = path s z x k+1 ↔ ∀ j, j < k → rising s z x j) := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    have ranges : (∀ j, j < k+1 → rising s z x j) ↔
        (∀ j, j < k → rising s z x j) ∧ rising s z x k := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega),h _ (by omega)⟩
      · rintro ⟨h,o⟩ j hj
        by_cases e : j=k
        · rw [e]; exact o
        · exact h _ (by omega)
    rw [ranges,←ih.2,path,path]
    change (_ ∨ _) ∧ (_ ↔ _ ∧
      (s k).val (path s z x k+1) = (s k).val (path s z x k)+1)
    have l := (s k).step (path s z x k)
    rcases ih.1 with e|e <;> rw [e] <;> omega

def along (s : Axes) (z : Point) (k : Nat) : Axis where
  val x := path s z x (k+1)
  step x := (path_step s z x (k+1)).1

def ident : Axis where
  val x := x
  step _ := Or.inr rfl

def loc (s : Axes) (z : Point) (k : Nat) (x : Int) :=
  last s (path s z x) k

theorem loc_eq (s : Axes) (z : Point) (k : Nat) (x : Int) :
    loc s z k x = row (along s z k) ident 0 x - z k := by
  unfold loc last row along ident
  simp only [path,Int.zero_add]
  omega

theorem exact_gap (s : Axes) (z : Point) (k : Nat) (x : Int) :
    loc s z k (x+1) = loc s z k x + 2 ↔ ∀ j, j ≤ k → rising s z x j := by
  have h := (path_step s z x (k+1)).2
  rw [loc_eq,loc_eq]
  change (x+1 + (0 + path s z (x+1) (k+1)) - z k =
    x + (0 + path s z x (k+1)) - z k + 2 ↔ _)
  simp only [Nat.lt_succ_iff] at h
  rw [←h]
  omega

theorem coverage (s : Axes) (z : Point) (k : Nat) (t : Int) :
    ∃ x, loc s z k x ≤ t ∧ t < loc s z k (x+1) ∧
      (t = loc s z k x ∨
        (t = loc s z k x + 1 ∧ ∀ j, j ≤ k → rising s z x j)) := by
  obtain ⟨x,l,h,_⟩ := covered (along s z k) ident 0 (t+z k)
  have v := (row_step (along s z k) ident 0 x).1
  refine ⟨x,?_⟩
  rw [←exact_gap,loc_eq,loc_eq]
  omega

theorem unique (s : Axes) (z : Point) (k : Nat) (p q : Point) (t : Int)
    (hp : ∀ i, i < k → between s p i = z i)
    (hq : ∀ i, i < k → between s q i = z i)
    (a : loc s z k (p 0) ≤ t ∧ t < loc s z k (p 0+1))
    (b : loc s z k (q 0) ≤ t ∧ t < loc s z k (q 0+1)) :
    ∀ j, j ≤ k → p j = q j := by
  rw [loc_eq,loc_eq] at a b
  have eq := ExactPlacement.unique (along s z k) ident 0 (t+z k) (p 0) (q 0)
    (by omega) (by omega)
  intro j hj
  rw [row_path s z p k hp j hj,row_path s z q k hq j hj,eq]

#print axioms inverse
#print axioms same_row
#print axioms exact_gap
#print axioms coverage
#print axioms unique
end CyclicDeformation

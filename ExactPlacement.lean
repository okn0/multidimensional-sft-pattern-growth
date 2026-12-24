import Std

/-! Pure integer calculations for the deformation. Coordinates are signed.
The two axis sums are not assumed to be continuous functions. -/
namespace ExactPlacement

def Fits (R a w : Int) : Prop :=
  (12*R ≤ w ∧ w ≤ a - 12*R) ∨ (a + 12*R ≤ w ∧ w ≤ -12*R)

def Large (R u v : Int) : Prop :=
  1000*R ≤ u ∨ u ≤ -(1000*R) ∨ 1000*R ≤ v ∨ v ≤ -(1000*R)

def Far (R x : Int) : Prop := 1000*R ≤ x ∨ x ≤ -(1000*R)

def Small (R d x a : Int) : Prop := 0 ≤ x - d*a ∧ x - d*a < d*R

def Align (R x a : Int) : Prop := ∃ z : Int, a = x + R*z

theorem round (R d x off : Int) (hr : 0 < R) (hd : 0 < d) :
    ∃ a, Align R off a ∧ Small R d x a := by
  let q := x/d
  let z := (q-off)/R
  let e := (q-off)%R
  have c : R*z + e = q-off := Int.mul_ediv_add_emod (q-off) R
  have l : 0 ≤ e := Int.emod_nonneg _ (by omega : R ≠ 0)
  have h : e < R := Int.emod_lt_of_pos _ hr
  have l' : 0 ≤ d*e := Int.mul_nonneg (by omega) l
  have h' : d*(e+1) ≤ d*R :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add,Int.mul_one] at h'
  have xq : d*q + x%d = x := Int.mul_ediv_add_emod x d
  have xl := Int.emod_nonneg x (by omega : d ≠ 0)
  have xh := Int.emod_lt_of_pos x hd
  refine ⟨q-e,⟨z,by omega⟩,?_⟩
  unfold Small
  rw [Int.mul_sub]
  omega

theorem slopes {R u v : Int} (h : Large R u v) :
    (Far R (9*u-3*v) ∨ Far R (9*u-6*v)) ∧
    (Far R (9*v+3*u) ∨ Far R (9*v+6*u)) := by
  unfold Large at h
  unfold Far
  constructor <;> omega

theorem fits {R a w : Int}
    (far : 60*R ≤ a ∨ a ≤ -(60*R))
    (error : (-(6*R) ≤ 3*w-a ∧ 3*w-a ≤ 6*R) ∨
             (-(6*R) ≤ 3*w-2*a ∧ 3*w-2*a ≤ 6*R)) :
    Fits R a w := by
  unfold Fits
  omega

theorem distance {R x a d : Int}
    (hd : d = 10 ∨ d = 11 ∨ d = 13)
    (hf : Far R x) (hs : Small R d x a) :
    60*R ≤ a ∨ a ≤ -(60*R) := by
  unfold Far at hf
  unfold Small at hs
  rcases hd with rfl | rfl | rfl <;> omega

theorem placement (R u v i j : Int) (hr : 0 < R) (h : Large R u v) :
    ∃ a b, Align R i a ∧ Align R j b ∧ Fits R a (b-v) ∧ Fits R b (u-a) := by
  have main : ∀ p q : Int, (p=3 ∨ p=6) → (q=3 ∨ q=6) →
      Far R (9*u-p*v) → Far R (9*v+q*u) →
      ∃ a b, Align R i a ∧ Align R j b ∧ Fits R a (b-v) ∧ Fits R b (u-a) := by
    intro p q hp hq hx hy
    let d := 9+(p/3)*(q/3)
    have hd : d = 10 ∨ d = 11 ∨ d = 13 := by
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> decide
    obtain ⟨a,ha,sa⟩ := round R d (9*u-p*v) i hr (by omega)
    obtain ⟨b,hb,sb⟩ := round R d (9*v+q*u) j hr (by omega)
    have da := distance hd hx sa
    have db := distance hd hy sb
    refine ⟨a,b,ha,hb,fits da ?_,fits db ?_⟩
    all_goals
      unfold Small d at sa sb
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
        simp only [show (3:Int)/3 = 1 by decide,show (6:Int)/3 = 2 by decide,
          Int.one_mul,Int.mul_one,show (2:Int)*2 = 4 by decide,
          show (9:Int)+4 = 13 by decide,show (9:Int)+2 = 11 by decide,
          show (9:Int)+1 = 10 by decide] at sa sb <;> omega
  rcases slopes h with ⟨hx,hy⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact main 3 3 (by decide) (by decide) hx hy
  · exact main 3 6 (by decide) (by decide) hx hy
  · exact main 6 3 (by decide) (by decide) hx hy
  · exact main 6 6 (by decide) (by decide) hx hy

structure Axis where
  val : Int → Int
  step : ∀ i, val (i+1) = val i ∨ val (i+1) = val i + 1

theorem Axis.inc (s : Axis) {i j : Int} (p : i ≤ j) :
    s.val i ≤ s.val j ∧ s.val j - s.val i ≤ j-i := by
  obtain ⟨k,rfl⟩ := Int.le.dest p
  clear p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ,←Int.add_assoc]
    have := s.step (i + k)
    omega

theorem Axis.diff (s : Axis) (i j : Int) :
    (i ≤ j ∧ s.val i ≤ s.val j ∧ s.val j - s.val i ≤ j-i) ∨
    (j ≤ i ∧ s.val j ≤ s.val i ∧ s.val i - s.val j ≤ i-j) := by
  cases Int.le_total i j with
  | inl e => exact Or.inl ⟨e,s.inc e⟩
  | inr e => exact Or.inr ⟨e,s.inc e⟩

def near (D x y : Int) : Prop := -D ≤ x-y ∧ x-y ≤ D

theorem inverse (s t : Axis) (a b c d D : Int)
    (x : near D (a+t.val b) (c+t.val d))
    (y : near D (b-s.val a) (d-s.val c)) :
    near (2*D) a c ∧ near (2*D) b d := by
  have h := s.diff a c
  have g := t.diff b d
  unfold near at *
  omega

def row (s t : Axis) (j a : Int) := a + t.val (j+s.val a)

theorem row_step (s t : Axis) (j a : Int) :
    (row s t j (a+1) = row s t j a + 1 ∨
     row s t j (a+1) = row s t j a + 2) ∧
    (row s t j (a+1) = row s t j a + 2 ↔
      s.val (a+1) = s.val a + 1 ∧
      t.val (j+s.val a+1) = t.val (j+s.val a)+1) := by
  have h := t.step (j+s.val a)
  unfold row
  rcases s.step a with e|e
  · rw [e]
    omega
  · rw [e,←Int.add_assoc j]
    omega

theorem row_rise (s t : Axis) (j a b : Int) (le : a ≤ b) :
    row s t j a + (b-a) ≤ row s t j b := by
  have u := s.inc le
  have v := t.inc (show j+s.val a ≤ j+s.val b by omega)
  unfold row
  omega

theorem covered (s t : Axis) (j x : Int) :
    ∃ a, row s t j a ≤ x ∧ x < row s t j (a+1) ∧
          (x = row s t j a ∨
           (x = row s t j a + 1 ∧ s.val (a+1) = s.val a + 1 ∧
            t.val (j+s.val a+1) = t.val (j+s.val a)+1)) := by
  have below : ∃ a, row s t j a ≤ x := by
    by_cases e : row s t j 0 ≤ x
    · exact ⟨0,e⟩
    · let a := x - row s t j 0
      have z := row_rise s t j a 0 (by unfold a; omega)
      refine ⟨a,?_⟩
      unfold a at *
      omega
  obtain ⟨a,e⟩ := below
  have hit : ∀ k : Nat, ∀ i, row s t j i ≤ x → x ≤ row s t j i + k →
      ∃ b, row s t j b ≤ x ∧ x < row s t j (b+1) := by
    intro k
    induction k with
    | zero =>
      intro i l h
      have := (row_step s t j i).1
      exact ⟨i,l,by omega⟩
    | succ k ih =>
      intro i l h
      by_cases o : x < row s t j (i+1)
      · exact ⟨i,l,o⟩
      · have := (row_step s t j i).1
        exact ih (i+1) (by omega) (by omega)
  obtain ⟨b,l,h⟩ := hit (x-row s t j a).toNat a e (by omega)
  have q := row_step s t j b
  refine ⟨b,l,h,?_⟩
  by_cases eq : x = row s t j b
  · exact Or.inl eq
  · exact Or.inr ⟨by omega,q.2.mp (by omega)⟩

theorem unique (s t : Axis) (j x a b : Int)
    (ha : row s t j a ≤ x ∧ x < row s t j (a+1))
    (hb : row s t j b ≤ x ∧ x < row s t j (b+1)) : a = b := by
  by_cases lt : a < b
  · have := row_rise s t j (a+1) b (by omega)
    omega
  by_cases gt : b < a
  · have := row_rise s t j (b+1) a (by omega)
    omega
  omega

#print axioms round
#print axioms placement
#print axioms inverse
#print axioms row_step
#print axioms covered
#print axioms unique
end ExactPlacement

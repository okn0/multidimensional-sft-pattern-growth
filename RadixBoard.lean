import CircuitExtension
import PersistentVotes

namespace CircuitExtension

namespace View
variable (v : View)

theorem gate_at (d : Lane) : v.band d (v.gate d) := v.band_gate d

theorem across {d : Lane} {x z : Int} (c : v.core d x)
    (t : (v.gate d ≤ z ∧ z ≤ x) ∨ (x ≤ z ∧ z ≤ v.gate d)) :
    v.band d z := by
  have a := v.band_gate d
  have h := v.band_core c
  unfold band at *
  omega

theorem away {d : Lane} {x z : Int} (c : v.core d x)
    (t : if d.val < 5 then x ≤ z else z ≤ x) :
    v.gate d + v.W < z ∨ z + v.W < v.gate d := by
  have h := v.separate d x c
  split at t <;> split at h <;> omega

end View

namespace Board
variable {R C F O P : Type} (b : Board R C F O P)

theorem horizontal_copy (d : Lane) (i : C) (f : F) (z : Int)
    (x : b.v.inX z) (y : b.v.inY (b.tap d f))
    (t : (b.v.gate d ≤ z ∧ z ≤ b.x d i) ∨ (b.x d i ≤ z ∧ z ≤ b.v.gate d)) :
    b.feedSeen d f := .inr ⟨⟨_,x,b.v.across (b.col_group d i) t⟩,y⟩

theorem vertical_copy (d : Lane) (i : C) (j : R) (f : F) (z : Int)
    (x : b.v.inX (b.x d i)) (y : b.v.inY z)
    (t : (b.tap d f ≤ z ∧ z ≤ b.y d j) ∨ (b.y d j ≤ z ∧ z ≤ b.tap d f)) :
    b.feedSeen d f := by
  have h := b.above d j
  have s := b.tap_above d f
  exact .inl ⟨⟨_,x,b.col_group d i⟩,z,y,by omega⟩

theorem outgoing (d : Lane) (i : C) (o : O) (z : Int)
    (x : b.v.inX z) (y : b.v.inY (b.y d (b.outRow o)))
    (t : if d.val < 5 then b.x d i ≤ z else z ≤ b.x d i) : b.outSeen d o :=
  ⟨y,z,x,b.v.away (b.col_group d i) t⟩

end Board

/-- The owner's height is n+2. The observation occupies at most two
adjacent subintervals, each of length at most the grandchild side r^n. -/
structure Scale where
  r : Int
  n : Nat
  W : Int
  left : Int
  bottom : Int
  big : 512 ≤ r
  width : 0 ≤ W ∧ W ≤ 2 * r^n

namespace Scale
variable (a : Scale)

def unit := a.r ^ a.n
def size := a.unit * a.r
def u := (a.size-1)/(a.r-1)

theorem pos : 0 < a.unit := Int.pow_pos (by have := a.big; omega)

theorem room : 512*a.unit ≤ a.size := by
  have := Int.mul_le_mul_of_nonneg_left a.big (Int.le_of_lt a.pos)
  rw [Int.mul_comm a.unit 512] at this
  exact this

theorem offset : a.unit ≤ a.u ∧ a.u < 2*a.unit := by
  have h := a.big
  have p := a.pos
  have w := a.room
  have t : 0 < a.r-1 := by omega
  unfold u
  constructor
  · rw [Int.le_ediv_iff_mul_le t,Int.mul_sub,Int.mul_one]
    change a.size - a.unit ≤ a.size - 1
    omega
  · rw [Int.ediv_lt_iff_lt_mul t,Int.mul_sub,Int.mul_one,Int.mul_assoc]
    change a.size - 1 < 2*a.size - 2*a.unit
    omega

def view : View where
  W := a.W
  size := a.size
  width := a.width.1
  large := by
    have w : a.W ≤ 2*a.unit := a.width.2
    have := a.pos
    have := a.room
    omega
  left := a.left
  bottom := a.bottom
  bus := 2*a.u
  offset := 48*a.u
  gateOffset := by
    have := a.room
    have := a.offset
    have := a.pos
    omega

def jump : Nat → Int
  | 0 => 0
  | i+1 => a.r^i

theorem jump_bound (i : Nat) (hi : i < a.n+2) : 0 ≤ a.jump i ∧ a.jump i ≤ a.unit := by
  cases i with
  | zero =>
    have := a.pos
    rw [jump]
    omega
  | succ j =>
    rw [jump]
    have z : 0 < a.r := by have := a.big; omega
    have mono (m : Nat) : a.r^m ≤ a.r^(m+1) := by
      rw [Int.pow_succ]
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a.r by omega)
        (Int.le_of_lt (Int.pow_pos (n := a.r) (m := m) z))
      rwa [Int.mul_one] at this
    refine ⟨Int.le_of_lt (Int.pow_pos z),?_⟩
    have p (m : Nat) (hm : j ≤ m) : a.r^j ≤ a.r^m := by
      induction m with
      | zero => rw [show j=0 by omega]; exact Int.le_refl _
      | succ k ih =>
        by_cases t : j=k+1
        · rw [t]; exact Int.le_refl _
        exact Int.le_trans (ih (by omega)) (mono k)
    exact p a.n (by omega)

abbrev Slot := Fin (a.n+2)
abbrev Clock := a.Slot × a.Slot

def axisX (d : Lane) (i : a.Slot) :=
  a.view.base d + 2*a.u + a.jump i.val

def axisY (d : Lane) (j : a.Clock) :=
  a.view.start d + 6*a.u + a.jump j.1.val + 2*a.jump j.2.val

theorem start_pos (d : Lane) :
    110*a.size ≤ a.view.start d ∧ a.view.start d ≤ 182*a.size := by
  have p := a.room
  have v := a.pos
  have z := Int.mul_le_mul_of_nonneg_right
     (show (d.val : Int) ≤ 9 by omega) (show 0 ≤ a.size by omega)
  have t := Int.mul_nonneg (show 0 ≤ (d.val : Int) by omega)
     (show 0 ≤ a.size by omega)
  unfold View.start
  simp only [view]
  omega

theorem x_in (d : Lane) (i : a.Slot) : a.view.core d (a.axisX d i) := by
  have s := a.jump_bound i.val i.isLt
  have := a.offset
  have := a.pos
  have := a.room
  unfold View.core axisX
  change _ ∧ _ < a.view.base d + a.size
  omega

theorem y_in (d : Lane) (j : a.Clock) : a.view.row d (a.axisY d j) := by
  have s := a.jump_bound j.1.val j.1.isLt
  have t := a.jump_bound j.2.val j.2.isLt
  have := a.offset
  have := a.pos
  have := a.room
  unfold View.row axisY
  change _ ∧ _ < a.view.start d + a.size
  omega

theorem y_above (d : Lane) (j : a.Clock) :
    a.view.bus + a.view.W < a.axisY d j := by
  have s := (a.y_in d j).1
  have p := a.start_pos d
  have := a.room
  have := a.pos
  have r := a.offset
  have w : a.W ≤ 2*a.unit := a.width.2
  change 2*a.u + a.W < _
  omega

def roof : Int := (a.r-1)*a.size + (a.r-2)*a.u

theorem taps {b y : Int} (hb : 0 ≤ b ∧ b < a.r)
    (hy : 110*a.unit ≤ y ∧ y < 183*a.unit) :
    a.view.bus + a.view.W < b*a.size + y ∧ b*a.size + y < a.roof := by
  have := a.pos
  have r := a.offset
  have s := a.room
  have z := a.big
  have w : a.W ≤ 2*a.unit := a.width.2
  have l := Int.mul_nonneg hb.1 (show 0 ≤ a.size by omega)
  have t := Int.mul_le_mul_of_nonneg_right
    (show b ≤ a.r-1 by omega) (show 0 ≤ a.size by omega)
  have q := Int.mul_le_mul_of_nonneg_right
    (show 510 ≤ a.r-2 by omega) (show 0 ≤ a.u by omega)
  unfold roof
  change 2*a.u + a.W < _ ∧ _
  omega

def gDigit (d : Lane) : Int :=
  if d.val < 5 then 10+8*(d.val : Int) else 14+8*(d.val : Int)

theorem gate_eq (d : Lane) : a.view.gate d = gDigit d * a.size + 48*a.u := by
  unfold View.gate View.base gDigit
  simp only [view]
  split <;> rw [Int.add_mul,Int.mul_assoc] <;> omega

theorem right_reaches (d : Lane) {c x : Int} (h : c ≤ gDigit d)
    (e : x < 45*a.unit) : c*a.size + x < a.view.gate d := by
  rw [a.gate_eq]
  have := a.room
  have := a.pos
  have := a.offset
  have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a.size by omega)
  omega

theorem left_reaches (d : Lane) {c x : Int} (h : gDigit d < c)
    (e : 0 ≤ x) : a.view.gate d < c*a.size + x := by
  rw [a.gate_eq]
  have := a.room
  have := a.pos
  have := a.offset
  have s := Int.mul_le_mul_of_nonneg_right
    (show gDigit d + 1 ≤ c by omega) (show 0 ≤ a.size by omega)
  rw [Int.add_mul,Int.one_mul] at s
  omega

end Scale

namespace Scale
variable (a : Scale)

def lowerU := (a.unit-1)/(a.r-1)

theorem child_offset (i : Nat) (hi : i < a.n+1) :
    0 ≤ a.lowerU ∧ 6*a.lowerU + a.jump i < a.unit ∧ 0 ≤ a.jump i := by
  have p := a.pos
  have b := a.big
  have dp : 0 < a.r-1 := by omega
  have u : 0 ≤ a.lowerU := by
    unfold lowerU
    rw [Int.le_ediv_iff_mul_le dp,Int.zero_mul]
    omega
  have w : 511*a.lowerU ≤ a.unit-1 := by
    have e : a.lowerU * (a.r-1) ≤ a.unit-1 :=
      (Int.le_ediv_iff_mul_le dp).mp (show a.lowerU ≤ a.lowerU from Int.le_refl _)
    have t := Int.mul_le_mul_of_nonneg_left (show 511 ≤ a.r-1 by omega) u
    rw [Int.mul_comm a.lowerU 511] at t
    omega
  have t := (a.jump_bound i (by omega)).1
  have m : 512 * a.jump i ≤ a.unit := by
    cases i with
    | zero => rw [jump]; omega
    | succ j =>
      have z := a.jump_bound (j+2) (by omega)
      have e := Int.mul_le_mul_of_nonneg_left a.big t
      rw [jump,Int.pow_succ] at z
      rw [jump,Int.mul_comm _ 512] at e
      rw [jump]
      omega
  omega

def childRow (d : Lane) (i : Fin (a.n+1)) :=
  110*a.unit + 8*((d.val : Int)*a.unit) + 6*a.lowerU + a.jump i.val

def childCol (d : Lane) (i : Fin (a.n+1)) :=
  12*a.unit + 8*((d.val : Int)*a.unit) + 2*a.lowerU + a.jump i.val

theorem child_bounds (d : Lane) (i : Fin (a.n+1)) :
    (110*a.unit ≤ a.childRow d i ∧ a.childRow d i < 183*a.unit) ∧
    0 ≤ a.childCol d i ∧ (d.val < 5 → a.childCol d i < 45*a.unit) := by
  have h := a.child_offset i.val i.isLt
  have v := Int.le_of_lt a.pos
  have x := Int.mul_nonneg (show 0 ≤ (d.val : Int) by omega) v
  have y := Int.mul_le_mul_of_nonneg_right (show (d.val:Int) ≤ 9 by omega) v
  unfold childRow childCol
  refine ⟨by omega,by omega,?_⟩
  intro e
  have := Int.mul_le_mul_of_nonneg_right (show (d.val:Int) ≤ 4 by omega) v
  omega

theorem all_reports (d c : Lane) (i : Fin (a.n+1)) (x y : Int)
    (hy : 0 ≤ y ∧ y < a.r) (arm : c.val < 5 ↔ x ≤ gDigit d) :
    (a.view.bus + a.view.W < y*a.size + a.childRow c i ∧
       y*a.size + a.childRow c i < a.roof) ∧
    (if c.val < 5 then x*a.size + a.childCol c i < a.view.gate d
       else a.view.gate d < x*a.size + a.childCol c i) := by
  have w := a.child_bounds c i
  refine ⟨a.taps hy w.1,?_⟩
  split
  next h => exact a.right_reaches d (arm.mp h) (w.2.2 h)
  next h => exact a.left_reaches d (by omega) w.2.1

end Scale

open PersistentVotes

def arm (right : Bool) (i : Fin 5) : Lane :=
  if right then ⟨i.val,by omega⟩ else ⟨i.val+5,by omega⟩

theorem inj_arm {right : Bool} {i j : Fin 5} (h : arm right i = arm right j) :
    i = j := by
  have e := congrArg Fin.val h
  cases right <;> simp [arm] at e <;> exact Fin.ext e

theorem three (s : Lane → Bool) (hs : Small s) (right : Bool)
    (i j k : Fin 5) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    (s (arm right i)).toNat + (s (arm right j)).toNat +
    (s (arm right k)).toNat ≤ 2 := by
  have p := Bool.toNat_le (s (arm right i))
  have q := Bool.toNat_le (s (arm right j))
  have r := Bool.toNat_le (s (arm right k))
  by_cases x : s (arm right i) = true
  · by_cases y : s (arm right j) = true
    · by_cases z : s (arm right k) = true
      · rcases hs _ _ _ x y z with ij|ik|jk
        · exact False.elim (a (inj_arm ij))
        · exact False.elim (b (inj_arm ik))
        · exact False.elim (c (inj_arm jk))
      · rw [Bool.eq_false_iff.mpr z,Bool.toNat_false]
        omega
    · rw [Bool.eq_false_iff.mpr y,Bool.toNat_false]
      omega
  · rw [Bool.eq_false_iff.mpr x,Bool.toNat_false]
    omega

theorem atMostTwo (s : Lane → Bool) (hs : Small s) (right : Bool) :
    weight (fun i => s (arm right i)) ≤ 2 := by
  have a := three s hs right 0 1 2 (by decide) (by decide) (by decide)
  have b := three s hs right 0 1 3 (by decide) (by decide) (by decide)
  have c := three s hs right 0 1 4 (by decide) (by decide) (by decide)
  have d := three s hs right 0 2 3 (by decide) (by decide) (by decide)
  have e := three s hs right 0 2 4 (by decide) (by decide) (by decide)
  have f := three s hs right 0 3 4 (by decide) (by decide) (by decide)
  have g := three s hs right 1 2 3 (by decide) (by decide) (by decide)
  have h := three s hs right 1 2 4 (by decide) (by decide) (by decide)
  have j := three s hs right 1 3 4 (by decide) (by decide) (by decide)
  have k := three s hs right 2 3 4 (by decide) (by decide) (by decide)
  dsimp [weight]
  have f0 := Bool.toNat_le (s (arm right 0))
  have f1 := Bool.toNat_le (s (arm right 1))
  have f2 := Bool.toNat_le (s (arm right 2))
  have f3 := Bool.toNat_le (s (arm right 3))
  have f4 := Bool.toNat_le (s (arm right 4))
  omega

theorem reports_correct {R C F O P : Type} (b : Board R C F O P)
    (u : Assignment R C P) (p : b.Partial u) (o : O) (right : Bool)
    (want : Prop) (faithful : ∀ d, b.out (b.reference d) o = true ↔ want) :
    majority (fun i => b.out ((b.fill u).data (arm right i)) o) ↔ want := by
  have v := b.complete u p
  apply majority_correct _ _ _ (atMostTwo _ v.budget right)
  intro i h
  rw [v.trusted _ h]
  exact faithful _

#print axioms Board.horizontal_copy
#print axioms Board.vertical_copy
#print axioms Board.outgoing
#print axioms Scale.x_in
#print axioms Scale.y_in
#print axioms Scale.y_above
#print axioms Scale.all_reports
#print axioms atMostTwo
#print axioms reports_correct

end CircuitExtension

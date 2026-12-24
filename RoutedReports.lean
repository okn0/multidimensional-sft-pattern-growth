import Std

/-! A monotone leg in each new direction. Coordinate 0 is the original
straight wire. Other coordinates are used successively, with arbitrary
signs and allowing zero length. A report has at most ten branches. -/
namespace RoutedReports

abbrev Point := Nat → Int

structure Box where
  lo : Point
  hi : Point

def Inside (b : Box) (p : Point) :=
  ∀ j, b.lo j ≤ p j ∧ p j ≤ b.hi j

def Between (a x c : Int) := (a ≤ x ∧ x ≤ c) ∨ (c ≤ x ∧ x ≤ a)

def Leg (s t : Point) (i : Nat) (p : Point) :=
  (∀ j, j<i → p j=t j) ∧ Between (s i) (p i) (t i) ∧
  ∀ j, i<j → p j=s j

def joint (s t : Point) (i : Nat) : Point := fun j =>
  if j<i then t j else s j

theorem elbow (s t : Point) (i : Nat) :
    Leg s t i (joint s t (i+1)) ∧ Leg s t (i+1) (joint s t (i+1)) := by
  unfold Leg joint Between
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro j h; rw [if_pos (by omega)]
  · rw [if_pos (by omega)]; omega
  · intro j h; rw [if_neg (by omega)]
  · intro j h; rw [if_pos h]
  · rw [if_neg (by omega)]; omega
  · intro j h; rw [if_neg (by omega)]

variable {s t p q : Point} {i j : Nat} {b : Box}
theorem midpoint (ip : Inside b p) (iq : Inside b q)
    (pa : Leg s t i p) (qa : Leg s t j q) (u : i < j) :
    Inside b (joint s t (i+1)) := by
  intro k
  have hp := ip k
  have hq := iq k
  unfold joint
  split
  · rw [qa.1 k (by omega)] at hq
    exact hq
  · rw [pa.2.2 k (by omega)] at hp
    exact hp

variable {α : Type}

/-- Consequence of consistency along each straight wire in a box. -/
def Consistent (b : Box) (s t : Point) (f : Point → α) :=
  ∀ i p q, 0<i → Inside b p → Inside b q → Leg s t i p → Leg s t i q → f p=f q

theorem visible_ordered {f : Point → α}
    (ok : Consistent b s t f) (ip : Inside b p) (iq : Inside b q)
    (pa : Leg s t i p) (qa : Leg s t j q) (pos : 0 < i)
    (n : Nat) (len : i+n=j) : f p=f q := by
  induction n generalizing i p with
  | zero => simp only [Nat.add_zero] at len; subst j; exact ok i p q pos ip iq pa qa
  | succ n ih =>
    have h := midpoint ip iq pa qa (by omega)
    have e := elbow s t i
    exact (ok _ _ _ pos ip h pa e.1).trans
      (ih h e.2 (by omega) (by omega))

theorem visible {f : Point → α}
    (ok : Consistent b s t f) (ip : Inside b p) (iq : Inside b q)
    (pa : Leg s t i p) (qa : Leg s t j q) (pi : 0<i) (pj : 0<j) : f p=f q := by
  by_cases u : i≤j
  · exact visible_ordered ok ip iq pa qa pi (j-i) (by omega)
  · exact (visible_ordered ok iq ip qa pa pj (i-j) (by omega)).symm

def gate (R tail : Int) (p : Nat) :=
  12*R + 8*((p:Int)*R) + (if p < 5 then -(2*R) else 2*R) + tail

theorem spaced (R tail : Int) (hr : 0<R) {p q : Nat} (u : p < q) :
    gate R tail p + 8*R ≤ gate R tail q := by
  have := Int.mul_le_mul_of_nonneg_right
    (show (p:Int)+1 ≤ q by omega) (Int.le_of_lt hr)
  rw [Int.add_mul,Int.one_mul] at this
  unfold gate
  split <;> split <;> omega

def OnStem (s : Point) (a c : Int) (p : Point) :=
  Between a (p 0) c ∧ ∀ j, 0<j → p j=s j

structure Wire (α : Type) where
  source : Point
  start : Int
  stop : Int
  R : Int
  tail : Int
  pos : 0 < R
  useGate : Nat → Prop
  target : Nat → Point
  gateX : ∀ g, (target g) 0 = gate R tail g
  tap : ∀ g, useGate g → Between start (gate R tail g) stop
  value : Point → α

namespace Wire
variable (w : Wire α)

def Branch (p : Point) :=
  ∃ g i, w.useGate g ∧ 0<i ∧ Leg w.source (w.target g) i p

def Part (p : Point) := OnStem w.source w.start w.stop p ∨ w.Branch p

structure Matched (b : Box) : Prop where
  trunk : ∀ p q, Inside b p → Inside b q →
    OnStem w.source w.start w.stop p → OnStem w.source w.start w.stop q →
    w.value p=w.value q
  legs : ∀ g, w.useGate g → Consistent b w.source (w.target g) w.value

theorem connect {b : Box} (m : w.Matched b) (ip : Inside b p) (iq : Inside b q)
    (pa : OnStem w.source w.start w.stop p) (qa : w.Branch q) :
    w.value p=w.value q := by
  obtain ⟨g,j,use,pos,leg⟩ := qa
  let a := joint w.source (w.target g) 1
  have inside : Inside b a := by
    intro k
    cases k with
    | zero =>
      have h := iq 0
      rw [leg.1 _ pos] at h
      exact h
    | succ k =>
      have h := ip (k+1)
      rw [pa.2 _ (by omega)] at h
      simpa [a,joint] using h
  have stem : OnStem w.source w.start w.stop a := by
    constructor
    · change Between w.start (w.target g 0) w.stop
      rw [w.gateX]; exact w.tap g use
    · intro k hp
      simp [a,joint,show ¬k<1 by omega]
  have eq := m.trunk p a ip inside pa stem
  exact eq.trans (visible (m.legs g use) inside iq
    (elbow _ _ 0).2 leg (by decide) pos)

theorem unique_value {b : Box} (m : w.Matched b) (width : b.hi 0 - b.lo 0 < 8*w.R)
    (ip : Inside b p) (iq : Inside b q) (pa : w.Part p) (qa : w.Part q) :
    w.value p=w.value q := by
  rcases pa with ps|pb <;> rcases qa with qs|qb
  · exact m.trunk p q ip iq ps qs
  · exact w.connect m ip iq ps qb
  · exact (w.connect m iq ip qs pb).symm
  · obtain ⟨g,i,ug,pi,li⟩ := pb
    obtain ⟨h,j,uh,pj,lj⟩ := qb
    have hp := ip 0
    have hq := iq 0
    rw [li.1 _ pi,w.gateX] at hp
    rw [lj.1 _ pj,w.gateX] at hq
    have same : g=h := by
      by_cases u : g<h
      · have := spaced w.R w.tail w.pos u
        omega
      by_cases v : h<g
      · have := spaced w.R w.tail w.pos v
        omega
      omega
    subst h
    exact visible (m.legs g ug) ip iq li lj pi pj

end Wire
#print axioms midpoint
#print axioms visible
#print axioms spaced
#print axioms Wire.connect
#print axioms Wire.unique_value
end RoutedReports

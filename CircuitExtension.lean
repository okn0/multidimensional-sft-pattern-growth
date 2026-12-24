import Std

/-!
A partial square of arbitrarily many rows, columns, taps and arbitrary
local computations. The gate is on the opposite side from the report.
All width and coordinate parameters are integral.
-/
namespace CircuitExtension

abbrev Lane := Fin 10

def Small (s : Lane → Bool) : Prop :=
  ∀ a b c, s a = true → s b = true → s c = true → a = b ∨ a = c ∨ b = c

structure View where
  W : Int
  size : Int
  width : 0 ≤ W
  large : W < size
  left : Int
  bottom : Int
  bus : Int
  offset : Int
  gateOffset : 0 ≤ offset ∧ offset < size

namespace View
variable (v : View)

def inX (x : Int) := v.left ≤ x ∧ x ≤ v.left + v.W
def inY (y : Int) := v.bottom ≤ y ∧ y ≤ v.bottom + v.W

def base (d : Lane) : Int := 12*v.size + 8*((d.val : Int)*v.size)
def start (d : Lane) : Int := 110*v.size + 8*((d.val : Int)*v.size)

def core (d : Lane) (x : Int) := v.base d ≤ x ∧ x < v.base d + v.size
def row (d : Lane) (y : Int) := v.start d ≤ y ∧ y < v.start d + v.size
def band (d : Lane) (x : Int) :=
  v.base d - 2*v.size ≤ x ∧ x < v.base d + 3*v.size

def gate (d : Lane) :=
  (if d.val < 5 then v.base d - 2*v.size else v.base d + 2*v.size) + v.offset

def seesBand (d : Lane) := ∃ x, v.inX x ∧ v.band d x
def seesRows (d : Lane) := ∃ y, v.inY y ∧ v.row d y
def pinned (d : Lane) := v.inY v.bus ∨ v.inX (v.gate d)

theorem band_gate (d : Lane) : v.band d (v.gate d) := by
  have a := v.gateOffset
  unfold band gate
  split <;> omega

theorem band_core {d : Lane} {x : Int} (h : v.core d x) : v.band d x := by
  have a := v.width
  have b := v.large
  unfold core at h
  unfold band
  omega

theorem separate (d : Lane) (x : Int) (p : v.core d x) :
    if d.val < 5 then v.gate d + v.W < x else x + v.W < v.gate d := by
  have a := v.gateOffset
  have b := v.large
  unfold core at p
  unfold gate
  split <;> omega

theorem no_gate (d : Lane) (x : Int) (h : v.inX x) (c : v.core d x) :
    ¬ v.inX (v.gate d) := by
  have z := v.separate d x c
  unfold inX at h ⊢
  split at z <;> omega

theorem no_bus (y : Int) (h : v.inY y) (p : v.bus + v.W < y) :
    ¬ v.inY v.bus := by
  unfold inY at h ⊢
  omega

theorem ordered {d e : Lane} (p : d.val < e.val) :
    (d.val : Int)*v.size + v.size ≤ (e.val : Int)*v.size := by
  have a := v.large
  have b := v.width
  have t := Int.mul_le_mul_of_nonneg_right
    (show (d.val : Int)+1 ≤ e.val by omega) (show 0 ≤ v.size by omega)
  rw [Int.add_mul,Int.one_mul] at t
  exact t

theorem band_far {d e : Lane} (p : d.val < e.val)
    (a : v.seesBand d) (b : v.seesBand e) : False := by
  obtain ⟨x,u,f⟩ := a
  obtain ⟨y,w,g⟩ := b
  have z := v.ordered p
  have t := v.large
  have o := v.width
  unfold inX at u w
  unfold band base at f g
  omega

theorem row_far {d e : Lane} (p : d.val < e.val)
    (a : v.seesRows d) (b : v.seesRows e) : False := by
  obtain ⟨x,u,f⟩ := a
  obtain ⟨y,w,g⟩ := b
  have z := v.ordered p
  have t := v.large
  have o := v.width
  unfold inY at u w
  unfold row start at f g
  omega

theorem one_band {d e : Lane} (a : v.seesBand d) (b : v.seesBand e) :
    d=e := by
  have u : ¬d.val < e.val := fun p => v.band_far p a b
  have w : ¬e.val < d.val := fun p => v.band_far p b a
  exact Fin.ext (by omega)

theorem one_row {d e : Lane} (a : v.seesRows d) (b : v.seesRows e) :
    d=e := by
  have u : ¬d.val < e.val := fun p => v.row_far p a b
  have w : ¬e.val < d.val := fun p => v.row_far p b a
  exact Fin.ext (by omega)

noncomputable section
open Classical

def choose (old : Lane → Bool) (d : Lane) : Bool :=
  if v.pinned d then old d else decide (v.seesBand d ∨ v.seesRows d)

theorem fix_pin (old : Lane → Bool) (d : Lane) (h : v.pinned d) :
    v.choose old d = old d := by simp [choose,h]

theorem release (old : Lane → Bool) (d : Lane) (h : ¬ v.pinned d)
    (seen : v.seesBand d ∨ v.seesRows d) : v.choose old d = true := by
  simp [choose,h,seen]

theorem local_choice (old : Lane → Bool) (d : Lane) (no : ¬ v.inY v.bus)
    (a : v.choose old d = true) : v.seesBand d ∨ v.seesRows d := by
  by_cases p : v.pinned d
  · exact Or.inl ⟨v.gate d,p.resolve_left no,v.band_gate d⟩
  simpa [choose,p] using a

theorem budget (old : Lane → Bool) (allowed : v.inY v.bus → Small old) :
    Small (v.choose old) := by
  by_cases t : v.inY v.bus
  · have r : v.choose old = old :=
      funext (fun d => v.fix_pin old d (Or.inl t))
    rw [r]
    exact allowed t
  intro a b c ra rb rc
  have da := v.local_choice old a t ra
  have db := v.local_choice old b t rb
  have dc := v.local_choice old c t rc
  rcases da with u | u <;> rcases db with w | w <;> rcases dc with z | z
  · exact .inl (v.one_band u w)
  · exact .inl (v.one_band u w)
  · exact .inr (.inl (v.one_band u z))
  · exact .inr (.inr (v.one_row w z))
  · exact .inr (.inr (v.one_band w z))
  · exact .inr (.inl (v.one_row u z))
  · exact .inl (v.one_row u w)
  · exact .inl (v.one_row u w)

end
end View

/-- R and C index clock rows and tape columns. F indexes all independent
copied signals. O indexes all messages sent into the parent's collector.
A package P assigns data to *whole* wires, including the two parts of each
turned copy. It does not include the gate or the row and column selectors.
The predicate rule may encode any vertex condition. -/
structure Board (R C F O P : Type) where
  v : View
  x : Lane → C → Int
  y : Lane → R → Int
  tap : Lane → F → Int
  col_group : ∀ d i, v.core d (x d i)
  row_group : ∀ d j, v.row d (y d j)
  above : ∀ d j, v.bus + v.W < y d j
  tap_above : ∀ d f, v.bus + v.W < tap d f
  rule : Lane → R → C → P → Prop
  feed : P → F → Bool
  out : P → O → Bool
  reference : Lane → P
  faithful : ∀ d j i, rule d j i (reference d)
  outRow : O → R

structure Assignment (R C P : Type) where
  grant : Lane → Bool
  rowOff : Lane → R → Bool
  colOff : Lane → C → Bool
  data : Lane → P

namespace Board
variable {R C F O P : Type} (b : Board R C F O P)

/-- Conservative records of what could be seen, allowing larger sets
than the actual geometric supports. -/
def bodySeen (d : Lane) := (∃ x, b.v.inX x ∧ b.v.core d x) ∧
    ∃ y, b.v.inY y ∧ b.v.bus + b.v.W < y

def feedSeen (d : Lane) (f : F) := b.bodySeen d ∨
    b.v.seesBand d ∧ b.v.inY (b.tap d f)

def outSeen (d : Lane) (o : O) :=
  b.v.inY (b.y d (b.outRow o)) ∧
    ∃ z, b.v.inX z ∧ (b.v.gate d + b.v.W < z ∨ z + b.v.W < b.v.gate d)

/-- Only comparisons at locations actually in the patch. If the bus
or a gate does not occur, unused old values may be set to zero. -/
structure Partial (u : Assignment R C P) : Prop where
  budget : b.v.inY b.v.bus → Small u.grant
  row : ∀ d j, b.v.inY (b.y d j) → b.v.inX (b.v.gate d) →
    u.rowOff d j = true → u.grant d = true
  col : ∀ d i, b.v.inX (b.x d i) → b.v.inY b.v.bus →
    u.colOff d i = true → u.grant d = true
  copies : ∀ d f, b.v.inX (b.v.gate d) → b.v.inY (b.tap d f) →
    u.grant d = false → b.feed (u.data d) f = b.feed (b.reference d) f
  vertex : ∀ d j i, b.v.inY (b.y d j) → b.v.inX (b.x d i) →
    u.rowOff d j = false → u.colOff d i = false → b.rule d j i (u.data d)

structure Completed (u : Assignment R C P) : Prop where
  budget : Small u.grant
  row : ∀ d j, u.rowOff d j = true → u.grant d = true
  col : ∀ d i, u.colOff d i = true → u.grant d = true
  trusted : ∀ d, u.grant d = false → u.data d = b.reference d
  vertex : ∀ d j i, u.rowOff d j = false → u.colOff d i = false →
    b.rule d j i (u.data d)

structure Preserves (old now : Assignment R C P) : Prop where
  pin : ∀ d, b.v.pinned d → now.grant d = old.grant d
  row : ∀ d j, b.v.inY (b.y d j) → now.rowOff d j = old.rowOff d j
  col : ∀ d i, b.v.inX (b.x d i) → now.colOff d i = old.colOff d i
  body : ∀ d, b.bodySeen d → now.data d = old.data d
  copies : ∀ d f, b.feedSeen d f →
    b.feed (now.data d) f = b.feed (old.data d) f
  reports : ∀ d o, b.outSeen d o →
    b.out (now.data d) o = b.out (old.data d) o

noncomputable section
open Classical

variable (u : Assignment R C P)

def fill : Assignment R C P where
  grant := b.v.choose u.grant
  rowOff d j :=
    if b.v.inY (b.y d j) then u.rowOff d j else b.v.choose u.grant d
  colOff d i :=
    if b.v.inX (b.x d i) then u.colOff d i else b.v.choose u.grant d
  data d := if b.v.choose u.grant d then u.data d else b.reference d

theorem row_release (d : Lane) (j : R) (p : b.Partial u)
    (e : (b.fill u).rowOff d j = true) : (b.fill u).grant d = true := by
  change b.v.choose u.grant d = true
  by_cases a : b.v.inY (b.y d j)
  · have z := b.v.no_bus _ a (b.above d j)
    by_cases g : b.v.inX (b.v.gate d)
    · rw [b.v.fix_pin _ _ (Or.inr g)]
      exact p.row d j a g (by simpa [fill,a] using e)
    · exact b.v.release _ _ (by simp [View.pinned,z,g])
        (.inr ⟨_,a,b.row_group d j⟩)
  · simpa [fill,a] using e

theorem col_release (d : Lane) (i : C) (p : b.Partial u)
    (e : (b.fill u).colOff d i = true) : (b.fill u).grant d = true := by
  change b.v.choose u.grant d = true
  by_cases a : b.v.inX (b.x d i)
  · have z := b.v.no_gate _ _ a (b.col_group d i)
    by_cases g : b.v.inY b.v.bus
    · rw [b.v.fix_pin _ _ (Or.inl g)]
      exact p.col d i a g (by simpa [fill,a] using e)
    · exact b.v.release _ _ (by simp [View.pinned,z,g])
        (.inl ⟨_,a,b.v.band_core (b.col_group d i)⟩)
  · simpa [fill,a] using e

theorem complete (p : b.Partial u) : b.Completed (b.fill u) := by
  refine ⟨b.v.budget _ p.budget,fun d j => b.row_release u d j p,
    fun d i => b.col_release u d i p,?_,?_⟩
  · intro d h
    change b.v.choose u.grant d = false at h
    simp [fill,h]
  · intro d j i r c
    cases e : b.v.choose u.grant d with
    | false => simpa [fill,e] using b.faithful d j i
    | true =>
      have x : b.v.inX (b.x d i) := by
        apply Classical.byContradiction
        intro a
        simp [fill,e,a] at c
      have y : b.v.inY (b.y d j) := by
        apply Classical.byContradiction
        intro a
        simp [fill,e,a] at r
      have result := p.vertex d j i y x
        (by simpa [fill,y] using r) (by simpa [fill,x] using c)
      simpa [fill,e] using result

theorem keep_body (d : Lane) (seen : b.bodySeen d) :
    (b.fill u).data d = u.data d := by
  obtain ⟨⟨x,h,a⟩,⟨y,t,c⟩⟩ := seen
  have q := b.v.no_gate _ _ h a
  have r := b.v.no_bus _ t c
  have z := b.v.release u.grant d (by simp [View.pinned,q,r])
      (.inl ⟨_,h,b.v.band_core a⟩)
  simp [fill,z]

theorem keep_output (d : Lane) (o : O) (seen : b.outSeen d o) :
    (b.fill u).data d = u.data d := by
  obtain ⟨y,z,h,f⟩ := seen
  have q : ¬ b.v.inX (b.v.gate d) := by
    unfold View.inX at h ⊢
    omega
  have r := b.v.no_bus _ y (b.above d (b.outRow o))
  have e := b.v.release u.grant d (by simp [View.pinned,q,r])
      (.inr ⟨_,y,b.row_group d (b.outRow o)⟩)
  simp [fill,e]

theorem keep_copy (d : Lane) (f : F) (p : b.Partial u) (seen : b.feedSeen d f) :
    b.feed ((b.fill u).data d) f = b.feed (u.data d) f := by
  rcases seen with a | ⟨z,y⟩
  · rw [b.keep_body u d a]
  cases h : b.v.choose u.grant d with
  | true => simp [fill,h]
  | false =>
    have s := b.v.no_bus _ y (b.tap_above d f)
    have g : b.v.inX (b.v.gate d) := by
      apply Classical.byContradiction
      intro ng
      have t := b.v.release u.grant d (by simp [View.pinned,s,ng]) (.inl z)
      rw [h] at t
      contradiction
    have hp := b.v.fix_pin u.grant d (Or.inr g)
    have q := p.copies d f g y (hp.symm.trans h)
    simpa [fill,h] using q.symm

theorem preserves (p : b.Partial u) : b.Preserves u (b.fill u) := by
  refine ⟨b.v.fix_pin _,?_,?_,b.keep_body u,fun d f => b.keep_copy u d f p,?_⟩
  · intro d j h
    simp [fill,h]
  · intro d i h
    simp [fill,h]
  · intro d o h
    rw [b.keep_output u d o h]

theorem extend (p : b.Partial u) :
    ∃ w, b.Completed w ∧ b.Preserves u w :=
  ⟨b.fill u,b.complete u p,b.preserves u p⟩

end
end Board

#print axioms View.budget
#print axioms Board.complete
#print axioms Board.preserves
#print axioms Board.extend

end CircuitExtension

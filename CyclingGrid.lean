import Std

/-!
Two crossing counters. Coordinates and register values are integers.
A horizontal event happens on C and H sites. It is zero exactly on H.
A vertical event happens on C and V sites. It is zero exactly on V.
Indices of a Track run in the reading direction first.
-/
namespace CyclingGrid

def succR (r u : Int) : Int := if u + 1 = r then 0 else u + 1

structure Track (r : Int) where
  tag : Int → Int
  fire : Int → Int → Prop
  reg : Int → Int → Int
  tags : ∀ i, 1 ≤ tag i ∧ tag i < r
  range : ∀ i j, 0 ≤ reg i j ∧ reg i j < r
  step : ∀ i j, fire i j → reg i j = succR r (reg (i - 1) j)
  hold : ∀ i j, ¬fire i j → reg i j = reg (i - 1) j
  readTag : ∀ i j, fire i j → reg i j ≠ 0 → reg i j = tag i

structure Grid (r : Int) where
  size : 5 ≤ r
  h : Track r
  v : Track r
  hzero : ∀ i j, ¬v.fire j i ↔ h.fire i j ∧ h.reg i j = 0
  vzero : ∀ i j, ¬h.fire i j ↔ v.fire j i ∧ v.reg j i = 0

variable {r : Int}

def Grid.swap (g : Grid r) : Grid r where
  size := g.size
  h := g.v
  v := g.h
  hzero i j := g.vzero j i
  vzero i j := g.hzero j i

def Track.phase (u : Track r) (i : Int) : Int :=
  if u.tag (i-1) = r-1 ∧ u.tag (i+1) = 1 then 0 else u.tag i

theorem Track.bounds (u : Track r) (i : Int) :
    0 ≤ u.phase i ∧ u.phase i < r := by
  have := u.tags i
  unfold phase
  split <;> omega

theorem Track.tagOf (u : Track r) (i : Int) (h : u.phase i ≠ 0) :
    u.tag i = u.phase i := by
  unfold phase at *
  split at h
  · contradiction
  · simp_all

def Track.pulse (u : Track r) (i j : Int) : Prop :=
  u.fire i j ∧ u.reg i j = 0

theorem Track.spaced (u : Track r) (x y j : Int)
    (p : u.pulse x j) (q : u.pulse y j) (xy : x < y) : x + r ≤ y := by
  have slow : ∀ n : Nat, (n:Int) < r →
      u.reg (x+n) j ≤ (n:Int) := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [p.2]
    | succ n ih =>
        intro h
        have h1 := ih (by omega)
        change u.reg (x+(n.succ:Int)) j ≤ (n.succ:Int)
        by_cases h2 : u.fire (x+(n.succ:Int)) j
        · have e := u.step _ _ h2
          rw [show x+(n.succ:Int)-1=x+n by omega] at e
          unfold succR at e
          split at e <;> omega
        · have e := u.hold _ _ h2
          rw [show x+(n.succ:Int)-1=x+n by omega] at e
          omega
  have before := u.step _ _ q.1
  rw [q.2] at before
  have range := u.range (y-1) j
  by_cases h : x + r ≤ y
  · exact h
  · have bound := slow (y-1-x).toNat (by omega)
    rw [show x+((y-1-x).toNat:Int)=y-1 by omega] at bound
    unfold succR at before
    split at before <;> omega

theorem Track.markFive (u : Track r) (hr : 5 ≤ r) (j : Int) :
    ∃ z : Int, ∀ x : Int, 0 ≤ x → x ≤ 4 → u.pulse x j → x=z := by
  by_cases h : ∃ x : Int, 0 ≤ x ∧ x ≤ 4 ∧ u.pulse x j
  · obtain ⟨z,a,b,p⟩ := h
    refine ⟨z, fun x hx hx' q => ?_⟩
    by_cases lt : x < z
    · have := u.spaced _ _ _ q p lt
      omega
    by_cases gt : z < x
    · have := u.spaced _ _ _ p q gt
      omega
    omega
  · exact ⟨0,fun x a b p => False.elim (h ⟨x,a,b,p⟩)⟩

theorem skipFour (a b c d : Int) :
    ∃ j : Int, 0 ≤ j ∧ j ≤ 4 ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c ∧ 0 ≠ d
  · exact ⟨0,by decide,by decide,h0⟩
  by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c ∧ 1 ≠ d
  · exact ⟨1,by decide,by decide,h1⟩
  by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c ∧ 2 ≠ d
  · exact ⟨2,by decide,by decide,h2⟩
  by_cases h3 : 3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c ∧ 3 ≠ d
  · exact ⟨3,by decide,by decide,h3⟩
  exact ⟨4,by decide,by decide, by omega⟩

theorem Grid.clear (g : Grid r) (i : Int) :
    ∃ j : Int, g.h.fire (i-1) j ∧ g.h.fire i j ∧
      g.h.fire (i+1) j ∧ g.h.fire (i+2) j := by
  obtain ⟨a, ha⟩ := g.v.markFive g.size (i-1)
  obtain ⟨b, hb⟩ := g.v.markFive g.size i
  obtain ⟨c, hc⟩ := g.v.markFive g.size (i+1)
  obtain ⟨d, hd⟩ := g.v.markFive g.size (i+2)
  obtain ⟨j,lo,hi,ja,jb,jc,jd⟩ := skipFour a b c d
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun h => ja (ha j lo hi ((g.vzero _ _).mp h))
  · exact Classical.byContradiction fun h => jb (hb j lo hi ((g.vzero _ _).mp h))
  · exact Classical.byContradiction fun h => jc (hc j lo hi ((g.vzero _ _).mp h))
  · exact Classical.byContradiction fun h => jd (hd j lo hi ((g.vzero _ _).mp h))

theorem Track.jump (u : Track r) (i j : Int) (h : u.fire (i+1) j) :
    (u.reg i j = r-1 ∧ u.reg (i+1) j = 0) ∨
      u.reg (i+1) j = u.reg i j + 1 := by
  have e := u.step _ _ h
  rw [show i+1-1=i by omega] at e
  unfold succR at e
  split at e <;> omega

theorem Track.matched (u : Track r) (i j : Int) (h : u.fire i j) :
    u.reg i j = 0 ∨ u.reg i j = u.tag i := by
  by_cases d : u.reg i j = 0
  · exact .inl d
  · exact .inr (u.readTag _ _ h d)

theorem Track.middle (u : Track r) (hr : 5 ≤ r) (i j : Int)
    (a : u.fire (i-1) j) (b : u.fire i j) (c : u.fire (i+1) j) :
    u.phase i = u.reg i j := by
  have h1 := u.jump (i-1) j (by simpa using b)
  rw [show i-1+1=i by omega] at h1
  have h2 := u.jump i j c
  have h3 := u.matched _ _ a
  have h4 := u.matched _ _ b
  have h5 := u.matched _ _ c
  have h6 := u.range (i-1) j
  unfold phase
  split <;> omega

theorem Grid.cycle (g : Grid r) (i : Int) :
    g.h.phase (i+1) = succR r (g.h.phase i) := by
  obtain ⟨j,a,b,c,d⟩ := g.clear i
  have e := g.h.middle g.size (i+1) j (by simpa using b) c
    (by rw [show i+1+1=i+2 by omega]; exact d)
  rw [e, g.h.middle g.size _ _ a b c]
  simpa using g.h.step _ _ c

theorem Grid.next (g : Grid r) (i : Int) :
    (g.h.phase i = r-1 ∧ g.h.phase (i+1) = 0) ∨
      g.h.phase (i+1) = g.h.phase i + 1 := by
  rw [g.cycle]
  unfold succR
  split <;> omega

theorem Grid.prev (g : Grid r) (i : Int) :
    (g.h.phase (i-1) = r-1 ∧ g.h.phase i = 0) ∨
      g.h.phase i = g.h.phase (i-1) + 1 := by
  simpa using g.next (i-1)

def Track.core (u : Track r) (i : Int) : Prop :=
  2 ≤ u.phase i ∧ u.phase i ≤ r-2

def Track.good (u : Track r) (i j : Int) : Prop :=
  u.fire i j ∧ u.reg i j = u.phase i

theorem Grid.sides (g : Grid r) (i j : Int)
    (hi : g.h.core i) (p : g.h.pulse i j) :
    g.v.pulse j (i-1) ∧ g.v.pulse j (i+1) := by
  unfold Track.core at hi
  have sz := g.size
  have l := g.prev i
  have a := g.next i
  have h := p.2
  constructor
  · apply (g.vzero _ _).mp
    intro u
    have tag := g.h.tagOf (i-1) (by omega)
    have step := g.h.step _ _ p.1
    have label := g.h.matched _ _ u
    have rng := g.h.range (i-1) j
    unfold succR at step
    split at step <;> omega
  · apply (g.vzero _ _).mp
    intro u
    have tag := g.h.tagOf (i+1) (by omega)
    have step := g.h.jump _ _ u
    have label := g.h.matched _ _ u
    omega

theorem Grid.coreFire (g : Grid r) (i j : Int)
    (hi : g.h.core i) (hj : g.v.core j) : g.h.fire i j := by
  apply Classical.byContradiction
  intro h
  obtain ⟨a,b⟩ := g.swap.sides j i hj ((g.vzero _ _).mp h)
  have p := (g.sides i (j-1) hi a).1
  have q := (g.sides i (j+1) hi b).1
  have sep := g.v.spaced _ _ _ p q (by omega)
  have := g.size
  omega

theorem Track.options (u : Track r) (i j : Int) :
    (u.fire (i+1) j ∧ ((u.reg i j = r-1 ∧ u.reg (i+1) j = 0) ∨
      u.reg (i+1) j = u.reg i j + 1)) ∨
    (¬u.fire (i+1) j ∧ u.reg (i+1) j = u.reg i j) := by
  by_cases h : u.fire (i+1) j
  · exact .inl ⟨h, u.jump i j h⟩
  · exact .inr ⟨h,by simpa using u.hold _ _ h⟩

theorem Track.bridge (u : Track r) (hr : 5 ≤ r) (i j : Int)
    (lo : u.reg i j = r-2) (hi : u.reg (i+4) j = 2) :
    u.fire (i+1) j ∧ u.reg (i+1) j = r-1 ∧
    u.fire (i+2) j ∧ u.reg (i+2) j = 0 ∧
    u.fire (i+3) j ∧ u.reg (i+3) j = 1 := by
  have a := u.options i j
  have b := u.options (i+1) j
  have c := u.options (i+2) j
  have d := u.options (i+3) j
  rw [show i+1+1=i+2 by omega] at b
  rw [show i+2+1=i+3 by omega] at c
  rw [show i+3+1=i+4 by omega] at d
  have e : u.reg (i+1) j = r-1 ∧ u.reg (i+2) j = 0 ∧ u.reg (i+3) j = 1 := by omega
  refine ⟨?_,e.1,?_,e.2.1,?_,e.2.2⟩
  · exact (a.resolve_right (fun t => by have := t.2; omega)).1
  · exact (b.resolve_right (fun t => by have := t.2; omega)).1
  · exact (c.resolve_right (fun t => by have := t.2; omega)).1

theorem Grid.fillGap (g : Grid r) (j : Int)
    (good : ∀ i, g.h.core i → g.h.good i j)
    (i : Int) (h : g.h.phase i = r-2) :
    g.h.good (i+1) j ∧ g.h.good (i+2) j ∧ g.h.good (i+3) j := by
  have hr := g.size
  have a := g.next i
  have b := g.next (i+1)
  have c := g.next (i+2)
  have d := g.next (i+3)
  rw [show i+1+1=i+2 by omega] at b
  rw [show i+2+1=i+3 by omega] at c
  rw [show i+3+1=i+4 by omega] at d
  have ub := g.h.bounds (i+2)
  have lo := (good i (by unfold Track.core; omega)).2
  have hi := (good (i+4) (by unfold Track.core; omega)).2
  obtain ⟨f1,e1,f2,e2,f3,e3⟩ := g.h.bridge hr i j (by omega) (by omega)
  exact ⟨⟨f1,by omega⟩,⟨f2,by omega⟩,⟨f3,by omega⟩⟩

theorem Grid.fillRow (g : Grid r) (j : Int)
    (good : ∀ i, g.h.core i → g.h.good i j)
    (i : Int) : g.h.good i j := by
  have hr := g.size
  have a := g.h.bounds i
  have b := g.prev i
  have c := g.prev (i-1)
  have d := g.prev (i-2)
  have e := g.h.bounds (i-2)
  rw [show i-1-1=i-2 by omega] at c
  rw [show i-2-1=i-3 by omega] at d
  by_cases hc : g.h.core i
  · exact good i hc
  unfold Track.core at hc
  by_cases h1 : g.h.phase i = r-1
  · simpa using (g.fillGap j good (i-1) (by omega)).1
  by_cases h2 : g.h.phase i = 0
  · simpa using (g.fillGap j good (i-2) (by omega)).2.1
  simpa using (g.fillGap j good (i-3) (by omega)).2.2

theorem Grid.atCrossing (g : Grid r) (i j : Int)
    (hi : g.h.phase i ≠ 0) (h : g.h.fire i j) (v : g.v.fire j i) :
    g.h.good i j := by
  have nz : g.h.reg i j ≠ 0 := fun e => (g.hzero i j).mpr ⟨h,e⟩ v
  exact ⟨h,(g.h.readTag i j h nz).trans (g.h.tagOf i hi)⟩

theorem Grid.atCore (g : Grid r) (i j : Int)
    (hi : g.h.core i) (hj : g.v.core j) : g.h.good i j := by
  apply g.atCrossing _ _ _ (g.coreFire i j hi hj) (g.swap.coreFire j i hj hi)
  unfold Track.core at hi
  omega

theorem Grid.coreRow (g : Grid r) (j : Int) (hj : g.v.core j)
    (i : Int) : g.h.good i j :=
  g.fillRow j (fun k hk => g.atCore k j hk hj) i

/-- All horizontal steps and registers on a nonzero row are forced. -/
theorem Grid.nonzeroRow (g : Grid r) (i j : Int) (hj : g.v.phase j ≠ 0) :
    g.h.good i j := by
  apply g.fillRow j _ i
  intro k hk
  have t : g.v.good j k := g.swap.coreRow k hk j
  apply g.atCrossing k j _ _ t.1
  · unfold Track.core at hk
    omega
  · exact Classical.byContradiction fun f => hj (t.2.symm.trans ((g.vzero k j).mp f).2)

/-- All vertical steps and registers on a nonzero column are forced. -/
theorem Grid.nonzeroColumn (g : Grid r) (i j : Int) (hi : g.h.phase i ≠ 0) :
    g.v.good j i :=
  g.swap.nonzeroRow j i hi

theorem Grid.modStep (g : Grid r) (i : Int) :
    g.h.phase (i+1) = (g.h.phase i + 1) % r := by
  rw [g.cycle]
  have h := g.h.bounds i
  unfold succR
  split
  · rename_i e
    rw [e, Int.emod_self]
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem Grid.residue (g : Grid r) (i : Int) :
    g.h.phase i = (g.h.phase 0 + i) % r := by
  let P := fun x : Int => g.h.phase x = (g.h.phase 0 + x) % r
  have e : P 0 := by
    have h := g.h.bounds 0
    simp [P,Int.emod_eq_of_lt h.1 h.2]
  have trans : ∀ x, P (x+1) ↔ P x := by
    intro x
    unfold P
    have h := g.h.bounds x
    rw [g.modStep, ← Int.add_assoc, Int.emod_add_cancel_right 1,
      Int.emod_eq_of_lt h.1 h.2]
  have both : ∀ n : Nat, P (n:Int) ∧ P (-(n:Int)) := by
    intro n
    induction n with
    | zero => exact ⟨e,e⟩
    | succ n ih =>
      constructor
      · exact (trans (n:Int)).mpr ih.1
      · apply (trans _).mp
        rw [show -(n.succ:Int)+1= -(n:Int) by omega]
        exact ih.2
  change P i
  by_cases h : i ≥ 0
  · simpa [show (i.toNat:Int)=i by omega] using (both i.toNat).1
  · have t := (both (-i).toNat).2
    rw [show -((-i).toNat:Int)=i by omega] at t
    exact t

/-- Canonical enumeration of the retained coordinates. -/
def Track.coord (u : Track r) (i : Int) : Int := r * i - u.phase 0

theorem Grid.digit (g : Grid r) (i d : Int) (lo : 0 ≤ d) (hi : d < r) :
    g.h.phase (g.h.coord i + d) = d := by
  rw [g.residue, Track.coord, show g.h.phase 0 + (r*i-g.h.phase 0+d) = r*i+d by omega,
    Int.mul_add_emod_self_left, Int.emod_eq_of_lt lo hi]

theorem Grid.zero (g : Grid r) (i : Int) :
    g.h.phase (g.h.coord i) = 0 := by
  have := g.size
  simpa using g.digit i 0 (by omega) (by omega)

theorem Grid.allZeros (g : Grid r) (x : Int) :
    g.h.phase x = 0 ↔ ∃ i, g.h.coord i = x := by
  constructor
  · intro h
    rw [g.residue] at h
    refine ⟨(g.h.phase 0 + x) / r, ?_⟩
    have k := Int.emod_add_mul_ediv (g.h.phase 0+x) r
    unfold Track.coord
    omega
  · rintro ⟨i,rfl⟩
    exact g.zero i

theorem Grid.skipped (g : Grid r) (i j : Int)
    (hi : g.h.phase i ≠ 0) (hj : g.v.phase j = 0) : ¬g.h.fire i j :=
  (g.vzero _ _).mpr ⟨(g.nonzeroColumn i j hi).1,(g.nonzeroColumn i j hi).2.trans hj⟩

theorem Grid.through (g : Grid r) (i j : Int) (n : Nat) (hn : (n:Int) < r) :
    g.h.reg (g.h.coord i + (n:Int)) (g.v.coord j) =
      g.h.reg (g.h.coord i) (g.v.coord j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change g.h.reg (g.h.coord i + (n.succ:Int)) _ = _
    have nz := g.digit i (n.succ:Int) (by omega) hn
    have t := g.skipped (g.h.coord i + (n.succ:Int)) (g.v.coord j)
      (by omega) (g.swap.zero j)
    rw [g.h.hold _ _ t,show g.h.coord i + (n.succ:Int) - 1 =
      g.h.coord i + (n:Int) by omega]
    exact ih (by omega)

theorem Grid.before (g : Grid r) (i j : Int) :
    g.h.reg (g.h.coord i - 1) (g.v.coord j) =
      g.h.reg (g.h.coord (i-1)) (g.v.coord j) := by
  have sz := g.size
  have h := g.through (i-1) j (r-1).toNat (by omega)
  rw [show g.h.coord (i-1) + ((r-1).toNat:Int) = g.h.coord i - 1 by
    unfold Track.coord
    rw [Int.mul_sub, Int.mul_one]
    omega] at h
  exact h

def Grid.compressedTrack (g : Grid r) : Track r where
  tag i := g.h.tag (g.h.coord i)
  fire i j := g.h.fire (g.h.coord i) (g.v.coord j)
  reg i j := g.h.reg (g.h.coord i) (g.v.coord j)
  tags i := g.h.tags _
  range i j := g.h.range _ _
  step i j h := by rw [g.h.step _ _ h, g.before]
  hold i j h := by rw [g.h.hold _ _ h, g.before]
  readTag i j h hz := g.h.readTag _ _ h hz

/-- Deflation preserves the entire two-counter presentation. -/
def Grid.compress (g : Grid r) : Grid r where
  size := g.size
  h := g.compressedTrack
  v := g.swap.compressedTrack
  hzero i j := g.hzero (g.h.coord i) (g.v.coord j)
  vzero i j := g.vzero (g.h.coord i) (g.v.coord j)

def Grid.iter (g : Grid r) : Nat → Grid r
  | 0 => g
  | n+1 => (g.iter n).compress

def Track.period (u : Track r) (p : Int) : Prop :=
  ∀ i, u.tag (i+p) = u.tag i

theorem Track.phasePeriod (u : Track r) (p : Int) (hp : u.period p) (i : Int) :
    u.phase (i+p) = u.phase i := by
  unfold Track.phase
  rw [show i+p-1=i-1+p by omega, show i+p+1=i+1+p by omega,
    hp (i-1),hp (i+1),hp i]

theorem Grid.descend (g : Grid r) (p : Int) (hp : g.h.period p) :
    ∃ t : Int, p = r*t ∧ g.compress.h.period t := by
  have hz := g.h.phasePeriod p hp (g.h.coord 0)
  rw [g.zero] at hz
  obtain ⟨t,ht⟩ := (g.allZeros _).mp hz
  unfold Track.coord at ht
  rw [Int.mul_zero] at ht
  have eq : p = r*t := by omega
  refine ⟨t, eq, ?_⟩
  intro i
  change g.h.tag (g.h.coord (i+t)) = g.h.tag (g.h.coord i)
  rw [show g.h.coord (i+t) = g.h.coord i + p by
    unfold Track.coord
    rw [Int.mul_add]
    omega]
  exact hp _

theorem noPositive (n : Nat) (g : Grid r) (p : Int) (hp : g.h.period p)
    (lo : 0 < p) (hi : p ≤ (n:Int)) : False := by
  induction n generalizing g p with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,eq,ht⟩ := g.descend p hp
    have sz := g.size
    have pos : 0 < t := by
      by_cases h : 0 < t
      · exact h
      · have k := Int.mul_le_mul_of_nonneg_left (show t ≤ 0 by omega) (show 0 ≤ r by omega)
        rw [Int.mul_zero] at k
        omega
    have k := Int.mul_le_mul_of_nonneg_right (show 2 ≤ r by omega) (show 0 ≤ t by omega)
    rw [Int.two_mul] at k
    exact ih g.compress t ht pos (by omega)

/-- Even the sequence of horizontal tags alone is aperiodic. -/
theorem Grid.noPeriod (g : Grid r) (p : Int) (hp : g.h.period p) : p = 0 := by
  by_cases h : 0 < p
  · exact False.elim (noPositive p.toNat g p hp h (by omega))
  by_cases k : p < 0
  · have hn : g.h.period (-p) := by
      intro i
      have t := hp (i + -p)
      rw [show i + -p + p = i by omega] at t
      exact t.symm
    exact False.elim (noPositive (-p).toNat g (-p) hn (by omega) (by omega))
  omega

theorem Grid.aperiodic (g : Grid r) (p q : Int)
    (h : g.h.period p) (v : g.v.period q) : p = 0 ∧ q = 0 :=
  ⟨g.noPeriod _ h,g.swap.noPeriod _ v⟩

#print axioms Grid.nonzeroRow
#print axioms Grid.allZeros
#print axioms Grid.compress
#print axioms Grid.aperiodic

end CyclingGrid

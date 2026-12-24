import CyclingGrid

/-!
A local H,V,P labelling on three cycling grids implies a valid
parent--child relation for *every* finite height. No regularity hypothesis
on the phases is used. The horizontal coordinate is developed first and
the vertical one is obtained by swapping the axes.
-/

namespace CyclingGrid.Grid
variable {r : Int}

def down (g : Grid r) (x : Int) : Int := (g.h.phase 0 + x) / r

theorem coords (g : Grid r) (x : Int) :
    g.h.coord (g.down x) + g.h.phase x = x := by
  rw [g.residue, Track.coord, down]
  have := Int.emod_add_mul_ediv (g.h.phase 0 + x) r
  omega

theorem down_digit (g : Grid r) (i a : Int) (ha : 0 ≤ a) (hb : a < r) :
    g.down (g.h.coord i + a) = i := by
  unfold down Track.coord
  have pos : 0 < r := by omega
  rw [show g.h.phase 0 + (r*i-g.h.phase 0+a) = a + i*r by
    rw [Int.mul_comm i r]; omega,Int.add_mul_ediv_right _ _ (by omega)]
  rw [Int.ediv_eq_zero_of_lt ha hb]
  omega

theorem down_coord (g : Grid r) (i : Int) :
    g.down (g.h.coord i) = i := by
  have := g.size
  simpa using g.down_digit i 0 (by omega) (by omega)

theorem mono_down (g : Grid r) {x y : Int} (h : x ≤ y) :
    g.down x ≤ g.down y := by
  have sz := g.size
  unfold down
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem next_down (g : Grid r) (x : Int) :
    g.down (x+1) = g.down x ∨ g.down (x+1) = g.down x + 1 := by
  have sz := g.size
  have h := g.mono_down (show x ≤ x+1 by omega)
  have hh := g.mono_down (show x+1 ≤ x+r by omega)
  have e : g.down (x+r) = g.down x + 1 := by
    unfold down
    rw [← Int.add_assoc, Int.add_ediv_of_dvd_right (Int.dvd_refl r)]
    simp [show r ≠ 0 by omega]
  omega

theorem nextPhase (g : Grid r) (x : Int) :
    g.h.phase x = r-1 → g.h.phase (x+1) = 0 →
    g.down (x+1) = g.down x + 1 := by
  intro a b
  have h := g.coords x
  have h' := g.coords (x+1)
  have sz := g.size
  rcases g.next_down x with e|e
  · rw [e] at h'
    omega
  · exact e

/-- The index of the block of height k containing x. -/
def index (g : Grid r) : Nat → Int → Int
  | 0, x => x
  | k+1, x => (g.iter k).down (g.index k x)

/-- The original position of a retained index at height k. -/
def embed (g : Grid r) : Nat → Int → Int
  | 0, x => x
  | k+1, x => g.embed k ((g.iter k).h.coord x)

def atDigit (g : Grid r) (k : Nat) (x : Int) : Int :=
  (g.iter k).h.phase (g.index k x)

def mark (g : Grid r) (k : Nat) (x : Int) : Int :=
  g.embed k ((g.iter k).h.coord x + 1)

theorem index_embed (g : Grid r) (k : Nat) (i : Int) :
    g.index k (g.embed k i) = i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [embed,index,ih,down_coord]

theorem index_mark (g : Grid r) (k : Nat) (i : Int) :
    g.index (k+1) (g.mark k i) = i := by
  have sz := g.size
  rw [mark,index,index_embed,down_digit _ _ _ (by omega) (by omega)]

theorem markDigit (g : Grid r) (k : Nat) (i : Int) :
    g.atDigit k (g.mark k i) = 1 := by
  have sz := g.size
  rw [mark,atDigit,index_embed,digit _ _ _ (by omega) (by omega)]

theorem index_mono (g : Grid r) (k : Nat) {x y : Int} (h : x ≤ y) :
    g.index k x ≤ g.index k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact (g.iter k).mono_down ih

theorem index_adj (g : Grid r) (k : Nat) (x : Int) :
    g.index k (x+1) = g.index k x ∨ g.index k (x+1) = g.index k x + 1 := by
  induction k with
  | zero => exact .inr rfl
  | succ k ih =>
    rw [index, index]
    rcases ih with e|e
    · exact .inl (congrArg _ e)
    · rw [e]; exact (g.iter k).next_down _

theorem no_wrap (g : Grid r) (k : Nat) (x : Int)
    (e : g.index (k+1) (x+1) = g.index (k+1) x) :
    ¬(g.atDigit k x = r-1 ∧ g.atDigit k (x+1) = 0) := by
  rintro ⟨a,b⟩
  unfold atDigit at a b
  have sz := g.size
  rcases g.index_adj k x with h|h
  · rw [h] at b; omega
  · rw [index,index,h] at e
    rw [h] at b
    have t := (g.iter k).nextPhase _ a b
    omega

theorem iter_swap (g : Grid r) (k : Nat) :
    g.swap.iter k = (g.iter k).swap := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, iter, ih]; rfl

theorem through_index (g : Grid r) (x j : Int) :
    g.h.reg x (g.v.coord j) = g.compress.h.reg (g.down x) j := by
  have a := g.h.bounds x
  have e := g.through (g.down x) j (g.h.phase x).toNat (by omega)
  rw [show ((g.h.phase x).toNat:Int) = g.h.phase x by omega,g.coords] at e
  exact e

theorem read_level (g : Grid r) (k : Nat) (x j : Int) :
    g.h.reg x (g.swap.embed k j) = (g.iter k).h.reg (g.index k x) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [embed,ih,iter_swap,index,iter]
    exact (g.iter k).through_index _ _

theorem read_row (g : Grid r) (k : Nat) (x j : Int) :
    g.h.reg x (g.swap.mark k j) = g.atDigit k x := by
  have e := g.swap.markDigit k j
  rw [atDigit,mark,index_embed,iter_swap] at e
  rw [mark,read_level,iter_swap]
  exact ((g.iter k).nonzeroRow _ _ (fun h => Int.zero_ne_one (h.symm.trans e))).2

theorem tag_level (g : Grid r) (k : Nat) (i : Int) :
    g.h.tag (g.embed k i) = (g.iter k).h.tag i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [embed,ih]; rfl

theorem tag_mark (g : Grid r) (k : Nat) (i : Int) :
    g.h.tag (g.mark k i) = 1 := by
  have sz := g.size
  rw [mark,tag_level]
  have b := (g.iter k).digit i 1 (by omega) (by omega)
  exact ((g.iter k).h.tagOf _ (by omega)).trans b

theorem fire_level (g : Grid r) (k : Nat) (i j : Int) :
    g.h.fire (g.embed k i) (g.swap.embed k j) ↔ (g.iter k).h.fire i j := by
  induction k generalizing i j with
  | zero => exact .rfl
  | succ k ih =>
    rw [embed,embed,ih,iter_swap]
    exact .rfl

theorem mark_crosses (g : Grid r) (k : Nat) (i j : Int) :
    g.h.fire (g.mark k i) (g.swap.mark k j) := by
  have sz := g.size
  rw [mark,mark,fire_level,iter_swap]
  have a := (g.iter k).swap.digit j 1 (by omega) (by omega)
  exact ((g.iter k).nonzeroRow _ _ (fun h => Int.zero_ne_one (h.symm.trans a))).1

theorem only_vertical (g : Grid r) (k : Nat) (i j : Int) :
    ¬g.h.fire (g.mark k i) (g.swap.mark (k+1) j) := by
  have sz := g.size
  rw [mark,mark,embed,fire_level,iter_swap g k]
  have e := (g.iter k).digit i 1 (by omega) (by omega)
  exact (g.iter k).skipped _ _ (by omega) ((g.iter k).swap.zero _)

/-- The indexing depends on the visible tag sequence alone. -/
theorem by_tags {g t : Grid r} (h : g.h.tag = t.h.tag) :
    g.h.phase = t.h.phase ∧ g.h.coord = t.h.coord ∧ g.down = t.down := by
  have ph : g.h.phase = t.h.phase := by
    funext x
    unfold Track.phase
    rw [h]
  exact ⟨ph,by funext i; unfold Track.coord; rw [ph],
    by funext i; unfold down; rw [ph]⟩

theorem tag_iter {g t : Grid r} (h : g.h.tag = t.h.tag) (k : Nat) :
    (g.iter k).h.tag = (t.iter k).h.tag := by
  induction k with
  | zero => exact h
  | succ k ih =>
    funext i
    change (g.iter k).h.tag ((g.iter k).h.coord i) =
      (t.iter k).h.tag ((t.iter k).h.coord i)
    rw [ih,(by_tags ih).2.1]

theorem embed_eq {g t : Grid r} (h : g.h.tag = t.h.tag) (k : Nat) :
    g.embed k = t.embed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [embed,embed,ih,(by_tags (tag_iter h k)).2.1]

theorem mark_eq {g t : Grid r} (h : g.h.tag = t.h.tag) (k : Nat) :
    g.mark k = t.mark k := by
  funext i
  rw [mark,mark,embed_eq h k,(by_tags (tag_iter h k)).2.1]

theorem index_eq {g t : Grid r} (h : g.h.tag = t.h.tag) (k : Nat) :
    g.index k = t.index k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [index,index,ih,(by_tags (tag_iter h k)).2.2]

theorem digit_eq {g t : Grid r} (h : g.h.tag = t.h.tag) (k : Nat) :
    g.atDigit k = t.atDigit k := by
  funext i
  rw [atDigit,atDigit,index_eq h k,(by_tags (tag_iter h k)).1]

theorem iter_front (g : Grid r) (k : Nat) :
    g.iter (k+1) = g.compress.iter k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg compress ih

theorem index_front (g : Grid r) (k : Nat) (x : Int) :
    g.index (k+1) x = g.compress.index k (g.down x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [index,ih,index,iter_front]

theorem embed_front (g : Grid r) (k : Nat) (i : Int) :
    g.embed (k+1) i = g.h.coord (g.compress.embed k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [embed,ih,embed,iter_front]

theorem mark_front (g : Grid r) (k : Nat) (i : Int) :
    g.mark (k+1) i = g.h.coord (g.compress.mark k i) := by
  rw [mark,mark,embed_front,iter_front]

theorem digit_front (g : Grid r) (k : Nat) (x : Int) :
    g.atDigit (k+1) x = g.compress.atDigit k (g.down x) := by
  rw [atDigit,atDigit,index_front,iter_front]

structure Thinned (g : Grid r) where
  subgrid : Grid r
  htag : subgrid.h.tag = g.compress.h.tag
  vtag : subgrid.swap.h.tag = g.swap.h.tag

def Thinned.latch {g : Grid r} (t : Thinned g) (x y : Int) : Int :=
  t.subgrid.h.reg (g.down x) y

theorem Thinned.next_digit {g : Grid r} (t : Thinned g) (k : Nat) (x j : Int) :
    t.latch x (g.swap.mark k j) = g.atDigit (k+1) x := by
  rw [latch, ← mark_eq t.vtag k,read_row,digit_eq t.htag k,digit_front]

def both (g : Grid r) (x y : Int) : Prop :=
  g.h.fire x y ∧ g.v.fire y x

theorem both_mark (g : Grid r) (k : Nat) (i j : Int) :
    g.both (g.mark k i) (g.swap.mark k j) :=
  ⟨g.mark_crosses k i j,g.swap.mark_crosses k j i⟩

theorem Thinned.relay {g : Grid r} (t : Thinned g) (k : Nat) (i j : Int) :
    g.h.phase (g.mark (k+1) i) = 0 ∧
      t.subgrid.both (g.down (g.mark (k+1) i)) (g.swap.mark k j) := by
  rw [mark_front,zero,down_coord, ← mark_eq t.htag, ← mark_eq t.vtag]
  exact ⟨rfl,t.subgrid.both_mark k i j⟩

/-- A local no-wrap condition gives constancy throughout one block. -/
private theorem along {α : Type} (g : Grid r) (k : Nat) (R : Int → α)
    (h : ∀ x, ¬(g.atDigit k x = r-1 ∧ g.atDigit k (x+1) = 0) →
      R (x+1) = R x)
    {x z : Int} (a : x ≤ z) (b : g.index (k+1) x = g.index (k+1) z) :
    R z = R x := by
  have t : ∀ n : Nat, x+(n:Int) ≤ z → R (x+(n:Int)) = R x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := g.index_mono (k+1) (show x ≤ x+n by omega)
      have h2 := g.index_mono (k+1) (show x+n ≤ x+n+1 by omega)
      have h3 := g.index_mono (k+1) (show x+n+1 ≤ z by omega)
      rw [show x+(n.succ:Int)=x+(n:Int)+1 by omega]
      exact (h _ (g.no_wrap _ _ (by omega))).trans (ih (by omega))
  have e := t (z-x).toNat (by omega)
  rw [show x+((z-x).toNat:Int)=z by omega] at e
  exact e

theorem along_block {α : Type} (g : Grid r) (k : Nat) (R : Int → α)
    (h : ∀ x, ¬(g.atDigit k x = r-1 ∧ g.atDigit k (x+1) = 0) →
      R (x+1) = R x)
    {x z : Int} (b : g.index (k+1) x = g.index (k+1) z) : R x = R z := by
  by_cases a : x ≤ z
  · exact (along g k R h a b).symm
  · exact along g k R h (by omega) b.symm

/-- Local hypotheses. H is the field on tag-one rows, V and P are on
tag-one columns. The first thinning retains columns, the second rows. -/
structure Wires (g : Grid r) (α : Type) (ok : α → α → Int → Int → Prop) where
  horizontal : Thinned g
  vertical : Thinned g.swap
  H : Int → Int → α
  V : Int → Int → α
  P : Int → Int → α
  holdH : ∀ x y, g.v.tag y = 1 →
    ¬(g.h.reg x y = r-1 ∧ g.h.reg (x+1) y = 0) → H (x+1) y = H x y
  holdV : ∀ x y, g.h.tag x = 1 →
    ¬(g.v.reg y x = r-1 ∧ g.v.reg (y+1) x = 0) → V x (y+1) = V x y
  holdP : ∀ x y, g.h.tag x = 1 →
    ¬(vertical.latch y x = r-1 ∧ vertical.latch (y+1) x = 0) →
    P x (y+1) = P x y
  cross : ∀ x y, g.h.tag x = 1 → g.v.tag y = 1 → g.both x y → H x y = V x y
  copyP : ∀ x y, g.h.tag x = 1 → g.v.tag y = 1 → ¬g.h.fire x y →
    g.v.phase y = 0 → vertical.subgrid.both (g.swap.down y) x → P x y = H x y
  test : ∀ x y, g.h.tag x = 1 → g.v.tag y = 1 → g.both x y →
    ok (P x y) (H x y) (horizontal.latch x y) (vertical.latch y x)

namespace Wires
variable {g : Grid r} {α : Type} {ok : α → α → Int → Int → Prop}

def node (w : Wires g α ok) (k : Nat) (i j : Int) : α :=
  w.H (g.mark k i) (g.swap.mark k j)

theorem horizontal_node (w : Wires g α ok) (k : Nat) (x j : Int) :
    w.H x (g.swap.mark k j) = w.node k (g.index (k+1) x) j := by
  refine g.along_block k (fun a => w.H a (g.swap.mark k j)) ?_ ?_
  · intro a h
    apply w.holdH _ _ (g.swap.tag_mark k j)
    rw [g.read_row,g.read_row]
    exact h
  · rw [index_mark]

theorem vertical_node (w : Wires g α ok) (k : Nat) (i y : Int) :
    w.V (g.mark k i) y = w.node k i (g.swap.index (k+1) y) := by
  let j := g.swap.index (k+1) y
  unfold node
  rw [w.cross _ _ (g.tag_mark k i) (g.swap.tag_mark k j) (g.both_mark k i j)]
  refine g.swap.along_block k (fun a => w.V (g.mark k i) a) ?_ ?_
  · intro a h
    apply w.holdV _ _ (g.tag_mark k i)
    have t (b : Int) : g.v.reg b (g.mark k i) = g.swap.atDigit k b :=
      g.swap.read_row k b i
    rw [t,t]
    exact h
  · rw [index_mark]

theorem parent_node (w : Wires g α ok) (k : Nat) (i y : Int) :
    w.P (g.mark k i) y =
      w.node (k+1) ((g.iter (k+1)).down i) (g.swap.index (k+2) y) := by
  let j := g.swap.index (k+2) y
  let x := g.mark k i
  let z := g.swap.mark (k+1) j
  have e : w.P x y = w.P x z := by
    refine g.swap.along_block (k+1) (w.P x) ?_ ?_
    · intro a h
      apply w.holdP _ _ (g.tag_mark k i)
      have t (b : Int) : w.vertical.latch b x = g.swap.atDigit (k+1) b :=
        w.vertical.next_digit k b i
      rw [t,t]
      exact h
    · exact (g.swap.index_mark (k+1) j).symm
  have c := w.vertical.relay k j i
  have eq : w.P x z = w.H x z := w.copyP x z (g.tag_mark k i)
    (g.swap.tag_mark (k+1) j) (g.only_vertical k i j) c.1 c.2
  have ix : g.index (k+2) x = (g.iter (k+1)).down i := by
    unfold x
    rw [index,index_mark]
  exact e.trans (eq.trans ((w.horizontal_node (k+1) x j).trans
    (congrArg (fun t => w.node (k+1) t j) ix)))

/-- The local test is enforced for every finite height and every integer
block address. The first input is the parent, the second the child. -/
theorem all_edges (w : Wires g α ok) (k : Nat) (i j : Int) :
    ok (w.node (k+1) ((g.iter (k+1)).down i) ((g.swap.iter (k+1)).down j))
       (w.node k i j)
       ((g.iter (k+1)).h.phase i) ((g.swap.iter (k+1)).h.phase j) := by
  have e := w.test _ _ (g.tag_mark k i) (g.swap.tag_mark k j) (g.both_mark k i j)
  have t : w.vertical.latch (g.swap.mark k j) (g.mark k i) =
      g.swap.atDigit (k+1) (g.swap.mark k j) :=
    w.vertical.next_digit k _ i
  rw [w.parent_node,w.horizontal.next_digit,t,index,index_mark,
    atDigit,atDigit,index_mark,index_mark] at e
  exact e

theorem specified_child (w : Wires g α ok) (k : Nat) (i j a b : Int)
    (ah : 0 ≤ a ∧ a < r) (bh : 0 ≤ b ∧ b < r) :
    ok (w.node (k+1) i j)
       (w.node k ((g.iter (k+1)).h.coord i + a)
          ((g.swap.iter (k+1)).h.coord j + b)) a b := by
  have h := w.all_edges k ((g.iter (k+1)).h.coord i + a)
          ((g.swap.iter (k+1)).h.coord j + b)
  rw [down_digit _ _ _ ah.1 ah.2,down_digit _ _ _ bh.1 bh.2,
      digit _ _ _ ah.1 ah.2,digit _ _ _ bh.1 bh.2] at h
  exact h

end Wires

theorem spacing (g : Grid r) (k : Nat) (i d : Int) :
    g.embed k (i+d) = g.embed k i + r^k*d := by
  induction k generalizing i d with
  | zero => simp [embed]
  | succ k ih =>
    have e : (g.iter k).h.coord (i+d) = (g.iter k).h.coord i + r*d := by
      unfold Track.coord
      rw [Int.mul_add]
      omega
    rw [embed,embed,e,ih,Int.pow_succ,Int.mul_assoc]

theorem mark_address (g : Grid r) (k : Nat) (i : Int) :
    g.mark k i = g.embed (k+1) i + r^k := by
  rw [mark,spacing,embed,Int.mul_one]

theorem nested (g : Grid r) (a b : Nat) (j : Int) (h : a ≤ b) :
    ∃ i : Int, g.embed b j = g.embed a i := by
  induction b generalizing j with
  | zero =>
    rw [show a=0 by omega]
    exact ⟨j,rfl⟩
  | succ b ih =>
    by_cases t : a = b+1
    · rw [t]
      exact ⟨j,rfl⟩
    exact ih _ (by omega)

/-- A vertical bit and a horizontal bit, compared only at C sites. -/
structure Levels (g : Grid r) where
  col : Int → Bool
  row : Int → Bool
  agree : ∀ i j, g.both i j → col i = row j

namespace Levels
variable {g : Grid r}

def letter (z : Levels g) (k : Nat) : Bool :=
  z.row (g.swap.mark k 0)

theorem every_mark (z : Levels g) (k : Nat) (i : Int) :
    z.col (g.mark k i) = z.letter k :=
  z.agree _ _ (g.both_mark k i 0)

theorem row_mark (z : Levels g) (k : Nat) (j : Int) :
    z.row (g.swap.mark k j) = z.letter k :=
  (z.agree _ _ (g.both_mark k 0 j)).symm.trans (z.every_mark k 0)

/-- An actual rightward displacement r^i from *any* taller block origin
reads the global level-i input, even if the origin is on a singular line. -/
theorem board_input (z : Levels g) (h i : Nat) (b : Int) (hi : i < h) :
    z.col (g.embed h b + r^i) = z.letter i := by
  obtain ⟨c,hc⟩ := g.nested (i+1) h b hi
  rw [hc,← mark_address,z.every_mark]

end Levels

#print axioms Wires.horizontal_node
#print axioms Wires.vertical_node
#print axioms Wires.parent_node
#print axioms Wires.all_edges
#print axioms Wires.specified_child
#print axioms Levels.board_input

end CyclingGrid.Grid

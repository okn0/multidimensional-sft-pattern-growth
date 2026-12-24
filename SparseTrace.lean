import SparseBoard

/-! A directed local-rule model for the sparse boards. Rows are processed
from bottom to top. East and west messages cannot depend on each other
at the same site. Their incoming values can both affect the next state.
All coefficients may depend on the known structural and input layers. -/

namespace SparseTrace

structure Rule (α : Type) where
  sendR : Nat → Nat → α → α → α
  sendL : Nat → Nat → α → α → α
  sendU : Nat → Nat → α → α → α → α

structure Data (α : Type) where
  up : Nat → Nat → α
  right : Nat → Nat → α
  left : Nat → Nat → α

variable {α : Type}

/-- Arguments to each component are column then row. For example, left n y
is the input from the right edge, and up x 0 is the initial bottom input. -/
structure Legal (r : Rule α) (n : Nat) (a : Data α) : Prop where
  east : ∀ x y, x < n → y < n →
    a.right (x+1) y = r.sendR x y (a.up x y) (a.right x y)
  west : ∀ x y, x < n → y < n →
    a.left x y = r.sendL x y (a.up x y) (a.left (x+1) y)
  north : ∀ x y, x < n → y < n →
    a.up x (y+1) = r.sendU x y (a.up x y) (a.right x y) (a.left (x+1) y)

def SameAt (n y : Nat) (a b : Data α) :=
  ∀ x, x < n → a.up x y = b.up x y

def Together (n : Nat) (a b : Data α) :=
  (∀ y, y ≤ n → SameAt n y a b) ∧
  ∀ x y, x ≤ n → y < n →
    a.right x y = b.right x y ∧ a.left x y = b.left x y

variable {r : Rule α} {n y : Nat} {a b : Data α}

theorem horizontal (u : Legal r n a) (v : Legal r n b)
    (ly : y < n) (states : SameAt n y a b)
    (l : a.right 0 y = b.right 0 y) (h : a.left n y = b.left n y) :
    ∀ x, x ≤ n → a.right x y = b.right x y ∧ a.left x y = b.left x y := by
  have east : ∀ i, i ≤ n → a.right i y = b.right i y := by
    intro i il
    induction i with
    | zero => exact l
    | succ i ih =>
      rw [u.east i y il ly,v.east i y il ly,states i il,ih (by omega)]
  have west : ∀ k i, i+k=n → a.left i y = b.left i y := by
    intro k
    induction k with
    | zero => intro i e; rw [show i=n by omega,h]
    | succ k ih =>
      intro i e
      have il : i < n := by omega
      rw [u.west i y il ly,v.west i y il ly,states i il,ih (i+1) (by omega)]
  exact fun x xl => ⟨east x xl,west (n-x) x (by omega)⟩

theorem reconstruction (u : Legal r n a) (v : Legal r n b)
    (floor : SameAt n 0 a b)
    (l : ∀ j, j<n → a.right 0 j = b.right 0 j)
    (h : ∀ j, j<n → a.left n j = b.left n j) : Together n a b := by
  have all : ∀ j, j ≤ n → SameAt n j a b := by
    intro j lj
    induction j with
    | zero => exact floor
    | succ j ih =>
      have state := ih (by omega)
      have e := horizontal u v lj state (l _ lj) (h _ lj)
      intro x lx
      rw [u.north x j lx lj,v.north x j lx lj,state x lx,
          (e x (by omega)).1,(e (x+1) lx).2]
  exact ⟨all,fun x j lx lj =>
    horizontal u v lj (all j (by omega)) (l _ lj) (h _ lj) x lx⟩

open CyclingGrid.Grid
variable {rad : Int}

/-- A port from a strictly larger board meeting this interval of height h. -/
def Port (g : CyclingGrid.Grid rad) (h : Nat) (b : Int) (x : Nat) :=
  ∃ (k i : Nat) (c : Int), h ≤ k ∧ i ≤ k ∧
    g.embed (k+1) c + site rad k i = g.embed h b + x

def slot (rad : Int) (h : Nat) (j : Fin (h+1)) :=
  (possible rad h j).toNat

def Samples (rad : Int) (h : Nat) (f : Nat → α) : Fin (h+1) → α :=
  fun j => f (slot rad h j)

theorem edge (g : CyclingGrid.Grid rad) (h : Nat) (b : Int) (blank : α)
    (f t : Nat → α) (known : Samples rad h f = Samples rad h t)
    (sf : ∀ x : Nat, (x:Int)<rad^h → f x ≠ blank → Port g h b x)
    (st : ∀ x : Nat, (x:Int)<rad^h → t x ≠ blank → Port g h b x) :
    ∀ x : Nat, (x:Int)<rad^h → f x = t x := by
  intro x hx
  by_cases p : Port g h b x
  · obtain ⟨k,i,c,hh,_,eq⟩ := p
    obtain ⟨j,e⟩ := crossing g k h i c b x hh eq ⟨by omega,hx⟩
    have w : slot rad h j = x := by unfold slot; rw [←e]; simp
    simpa only [Samples,w] using congrFun known j
  · have e : f x = blank := Classical.byContradiction (fun ne => p (sf x hx ne))
    have w : t x = blank := Classical.byContradiction (fun ne => p (st x hx ne))
    exact e.trans w.symm

structure Outside (g : CyclingGrid.Grid rad) (h : Nat) (c d : Int)
    (n : Nat) (blank : α) (a : Data α) : Prop where
  bot : ∀ x : Nat, (x:Int)<rad^h → a.up x 0 ≠ blank → Port g h c x
  lft : ∀ y : Nat, (y:Int)<rad^h → a.right 0 y ≠ blank → Port g.swap h d y
  rgt : ∀ y : Nat, (y:Int)<rad^h → a.left n y ≠ blank → Port g.swap h d y

/-- The three incoming edge arrays require just 3*(h+1) entries in all. -/
def code (rad : Int) (h n : Nat) (a : Data α) :
    Fin (h+1) → α × α × α :=
  fun j => (a.up (slot rad h j) 0, a.right 0 (slot rad h j), a.left n (slot rad h j))

theorem linear_code (g : CyclingGrid.Grid rad) (h : Nat) (c d : Int) (blank : α)
    (scale : (n:Int) = rad^h) (u : Legal r n a) (v : Legal r n b)
    (pa : Outside g h c d n blank a) (pb : Outside g h c d n blank b)
    (e : code rad h n a = code rad h n b) : Together n a b := by
  have bot := edge g h c blank (fun x => a.up x 0) (fun x => b.up x 0)
    (funext (fun j => congrArg Prod.fst (congrFun e j))) pa.bot pb.bot
  have lft := edge g.swap h d blank (a.right 0) (b.right 0)
    (funext (fun j => congrArg (fun z => z.2.1) (congrFun e j))) pa.lft pb.lft
  have rgt := edge g.swap h d blank (a.left n) (b.left n)
    (funext (fun j => congrArg (fun z => z.2.2) (congrFun e j))) pa.rgt pb.rgt
  exact reconstruction u v (fun x _ => bot x (by omega))
    (fun y _ => lft y (by omega)) (fun y _ => rgt y (by omega))

#print axioms horizontal
#print axioms reconstruction
#print axioms edge
#print axioms linear_code
end SparseTrace

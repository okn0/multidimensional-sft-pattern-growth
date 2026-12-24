import HierarchicalReadout

/-! Coordinates of the sparse verifier in the unrestricted construction.
The owner has height k+1. The final column has leading digit four,
whereas the others have leading digit three. -/

namespace CyclingGrid.Grid
variable {r : Int}

theorem level_cross (g : Grid r) (k : Nat) (x y : Int)
    (hx : (g.iter k).h.phase x ≠ 0) (hy : (g.iter k).v.phase y ≠ 0) :
    g.both (g.embed k x) (g.swap.embed k y) := by
  constructor
  · rw [fire_level]
    exact ((g.iter k).nonzeroRow _ _ hy).1
  · change g.swap.h.fire (g.swap.embed k y) (g.swap.swap.embed k x)
    rw [fire_level,iter_swap]
    exact ((g.iter k).nonzeroColumn _ _ hx).1

theorem Levels.four {g : Grid r} (z : Levels g) (k : Nat) (b : Int) :
    z.col (g.embed (k+1) b + r^k*4) = z.letter k := by
  have sz := g.size
  rw [embed,←spacing]
  unfold letter
  rw [mark,iter_swap]
  apply z.agree
  apply g.level_cross
  · rw [digit _ _ _ (by decide) (by omega)]
    decide
  · have d := (g.iter k).swap.digit 0 1 (by decide) (by omega)
    exact fun e => Int.zero_ne_one (e.symm.trans d)

def site (r : Int) (k i : Nat) := 3*r^k+r^i

theorem Levels.sparse_input {g : Grid r} (z : Levels g) (k i : Nat) (b : Int)
    (hi : i ≤ k) :
    z.col (g.embed (k+1) b + site r k i) = z.letter i := by
  by_cases last : i=k
  · rw [last,site,show 3*r^k+r^k=r^k*4 by omega,z.four]
  · rw [site,←Int.add_assoc,Int.mul_comm 3,embed,←spacing]
    exact z.board_input k i _ (by omega)

theorem site_order (hr : 5 ≤ r) {i j k : Nat} (h : i < j) :
    site r k i < site r k j := by
  have p := Int.pow_lt_pow_of_lt (show 1 < r by omega) h
  unfold site
  omega

theorem site_inside (hr : 5 ≤ r) (k i : Nat) (hi : i ≤ k) :
    0 < site r k i ∧ site r k i < r^(k+1) := by
  have pos := Int.pow_pos (m:=k) (show 0 < r by omega)
  have pi := Int.pow_pos (m:=i) (show 0 < r by omega)
  have p := Int.mul_le_mul_of_nonneg_right hr (Int.le_of_lt pos)
  have b : r^i ≤ r^k := by
    by_cases last : i=k
    · rw [last]; omega
    exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by omega) (by omega))
  unfold site
  rw [Int.pow_succ,Int.mul_comm (r^k)]
  omega

theorem power_divides (r : Int) {i k : Nat} (h : i ≤ k) : r^i ∣ r^k := by
  refine ⟨r^(k-i),?_⟩
  rw [←Int.pow_add,show i+(k-i)=k by omega]

def possible (r : Int) (h : Nat) (idx : Fin (h+1)) : Int :=
  if idx.val = h then 0 else r^idx.val

theorem low_position (hr : 5 ≤ r) (k i h : Nat) (hh : h ≤ k) :
    ∃ j : Fin (h+1), site r k i % r^h = possible r h j := by
  have a := Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_right
    (b:=3) (power_divides r hh))
  rw [site,Int.add_emod,a,Int.zero_add,Int.emod_emod]
  by_cases small : i < h
  · refine ⟨⟨i,by omega⟩,?_⟩
    have pos := Int.pow_pos (m:=i) (show 0 < r by omega)
    rw [Int.emod_eq_of_lt (Int.le_of_lt pos) (Int.pow_lt_pow_of_lt (by omega) small)]
    simp [possible,show i ≠ h by omega]
  · refine ⟨⟨h,by omega⟩,?_⟩
    rw [Int.emod_eq_zero_of_dvd (power_divides r (by omega : h ≤ i))]
    simp [possible]

theorem range_possible (hr : 5 ≤ r) (k : Nat) (j : Fin (k+1+1)) :
    possible r (k+1) j ≤ r^k := by
  have h := Int.pow_pos (m:=k) (show 0 < r by omega)
  unfold possible
  split
  · omega
  · by_cases eq : j.val=k
    · rw [eq]; omega
    exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by omega) (by omega))

theorem offset (g : Grid r) {k h : Nat} (b c x : Int) (hk : h ≤ k) :
    (g.embed k b + x - g.embed h c) % r^h = x % r^h := by
  obtain ⟨i,e⟩ := g.nested h k b hk
  have t : g.embed h i = g.embed h c + r^h*(i-c) := by
    simpa only [show c+(i-c)=i by omega] using g.spacing h c (i-c)
  rw [e,t,show g.embed h c+r^h*(i-c)+x-g.embed h c = x+r^h*(i-c) by omega,
      Int.add_mul_emod_self_left]

theorem no_collision (g : Grid r) (k l i j : Nat) (a b : Int)
    (hk : i ≤ k) (lt : k < l) :
    g.embed (k+1) a + site r k i ≠ g.embed (l+1) b + site r l j := by
  intro same
  have hr := g.size
  have low := g.offset (k:=l+1) (h:=k+1) b a (site r l j) (by omega)
  have u := site_inside hr k i hk
  rw [←same,show ∀ u v : Int, u+v-u=v by intros; omega,
      Int.emod_eq_of_lt (Int.le_of_lt u.1) u.2] at low
  obtain ⟨p,hp⟩ := low_position hr l j (k+1) lt
  have cap := range_possible hr k p
  have pos := Int.pow_pos (m:=k) (show 0 < r by omega)
  have pi := Int.pow_pos (m:=i) (show 0 < r by omega)
  rw [hp] at low
  unfold site at low
  omega

theorem crossing (g : Grid r) (k h i : Nat) (a b c : Int) (hh : h ≤ k)
    (eq : g.embed (k+1) a + site r k i = g.embed h b + c)
    (inside : 0 ≤ c ∧ c < r^h) :
    ∃ j : Fin (h+1), c = possible r h j := by
  have e := g.offset (k:=k+1) (h:=h) a b (site r k i) (by omega)
  rw [eq,show ∀ u v : Int, u+v-u=v by intros; omega,
    Int.emod_eq_of_lt inside.1 inside.2] at e
  rw [e]
  exact low_position g.size _ _ _ hh

#print axioms Levels.sparse_input
#print axioms site_order
#print axioms site_inside
#print axioms no_collision
#print axioms crossing
end CyclingGrid.Grid

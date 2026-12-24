import ExactPlacement
import CommonSlope
/-! Clear denominators in the inverse cyclic deformation, rotate a
signed coefficient vector, choose a common slope for all rows, and round
each inverse coordinate to any prescribed residue class. -/
namespace ScaledPlacement
open CommonSlope ExactPlacement

def scale (Q : Int) : List Int → List Int
  | [] => []
  | a::v => (Q^v.length*a) :: scale Q v

theorem length_scale (Q : Int) (v : List Int) :
    (scale Q v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [scale,ih]

theorem big_scale (Q : Int) (hq : 0<Q) (v : List Int) (a : Int) (h : a ∈ v) :
    ∃ b ∈ scale Q v, a.natAbs ≤ b.natAbs := by
  induction v with
  | nil => simp at h
  | cons c v ih =>
    rcases List.mem_cons.mp h with rfl|e
    · refine ⟨_,List.mem_cons.mpr (Or.inl rfl),?_⟩
      rw [Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    · obtain ⟨b,hb,l⟩ := ih e
      exact ⟨b,List.mem_cons.mpr (Or.inr hb),l⟩

theorem append_val (Q x a : Int) (v : List Int) :
    val (scale Q (v++[a])) x = Q*val (scale Q v) x + x^v.length*a := by
  induction v with
  | nil => simp [scale,val]
  | cons c v ih =>
    simp only [List.cons_append,scale,List.length_append,List.length_cons,
      List.length_nil,val,Int.pow_succ]
    rw [ih]
    grind

theorem signed_val (Q x s : Int) (v : List Int) :
    val (scale Q (v.map (s*·))) x = s*val (scale Q v) x := by
  induction v with
  | nil => simp [scale,val]
  | cons c v ih =>
    simp only [List.map_cons,scale,List.length_map,val,ih]
    grind

def nextRow (s a : Int) (v : List Int) := (v++[-a]).map (s*·)

theorem equation (Q x s a : Int) (v : List Int) (sg : s = 1 ∨ s = -1) :
    Q*val (scale Q (a::v)) x =
      (Q^(v.length+1)+x^(v.length+1))*a +
        s*(x*val (scale Q (nextRow s a v)) x) := by
  unfold nextRow
  rw [signed_val,append_val,scale,val,Int.pow_succ,Int.pow_succ]
  rcases sg with rfl|rfl <;> grind

theorem gap (R D Q X w y P : Int) (hr : 0<R) (hd : 0<D) (lx : 1≤X) (ux : X<Q)
    (sz : 20*(D*R) < P ∨ P < -(20*(D*R)))
    (cw : -(D*R) ≤ D*w-X*P ∧ D*w-X*P ≤ D*R)
    (cy : 0 ≤ Q*P-D*y ∧ Q*P-D*y < D*R) : Fits R y w := by
  have pos := Int.mul_pos hd hr
  have a : D*(12*R) = 12*(D*R) := Int.mul_left_comm _ _ _
  have b : D*(y-12*R) = D*y-12*(D*R) := by rw [Int.mul_sub,a]
  have c : D*(y+12*R) = D*y+12*(D*R) := by rw [Int.mul_add,a]
  have d : D*(-12*R) = -(12*(D*R)) := by rw [Int.neg_mul,Int.mul_neg,a]
  rcases sz with p|p
  · have t := Int.mul_le_mul_of_nonneg_right lx (show 0 ≤ P by omega)
    have u := Int.mul_le_mul_of_nonneg_right (show X+1 ≤ Q by omega)
      (show 0 ≤ P by omega)
    rw [Int.one_mul] at t
    rw [Int.add_mul,Int.one_mul] at u
    exact Or.inl ⟨Int.le_of_mul_le_mul_left (by omega) hd,
                   Int.le_of_mul_le_mul_left (by omega) hd⟩
  · have t := Int.mul_le_mul_of_nonpos_right lx (show P ≤ 0 by omega)
    have u := Int.mul_le_mul_of_nonpos_right (show X+1 ≤ Q by omega)
      (show P ≤ 0 by omega)
    rw [Int.one_mul] at t
    rw [Int.add_mul,Int.one_mul] at u
    exact Or.inr ⟨Int.le_of_mul_le_mul_left (by omega) hd,
                   Int.le_of_mul_le_mul_left (by omega) hd⟩

def base (d : Nat) := 3*M d
def cost (d R : Nat) := factor (2*M d) d * (40*(base d)^d*R)

theorem enough (d R X : Nat) (P : Int) (hx : X ≤ base d)
    (large : 40*(base d)^d*R < P.natAbs) :
    let D := ((base d:Int)^d+(X:Int)^d)
    20*(D*(R:Int)) < P ∨ P < -(20*(D*(R:Int))) := by
  intro D
  have p := Nat.mul_le_mul_right R (Nat.pow_le_pow_left hx d)
  rw [Nat.mul_assoc] at large
  unfold D
  rw [Int.add_mul,←Int.natCast_pow,←Int.natCast_pow,←Int.natCast_mul,
      ←Int.natCast_mul]
  omega

theorem placement (d R : Nat) (hr : 0 < R)
    (ps : List (List Int)) (n : ps.length=d)
    (large : ∀ v ∈ ps, v.length=d ∧ ∃ a ∈ v, cost d R < a.natAbs) :
    ∃ (X : Nat) (f : List Int → Int → Int),
      M d ≤ X ∧ X < 2*M d ∧
      (∀ v o, Align R o (f v o)) ∧
      ∀ (v : List Int) (a s i j : Int),
        a::v ∈ ps → nextRow s a v ∈ ps → (s = 1 ∨ s = -1) →
        Fits R (f (nextRow s a v) j) (s*(f (a::v) i-a)) := by
  let Q := base d
  have qm : 0 < M d := by unfold M; omega
  have qp : 0 < Q := by unfold Q base; omega
  have data : ∀ v ∈ ps.map (scale Q), v.length=d ∧
      ∃ a ∈ v, cost d R < a.natAbs := by
    intro v ev
    obtain ⟨w,ew,rfl⟩ := List.mem_map.mp ev
    obtain ⟨l,a,ea,la⟩ := large _ ew
    obtain ⟨b,eb,lb⟩ := big_scale Q (by omega) _ _ ea
    exact ⟨(length_scale _ _).trans l,b,eb,by omega⟩
  obtain ⟨X,lx,ux,chosen⟩ := common d (40*(base d)^d*R)
    (ps.map (scale Q)) (by rw [List.length_map,n]) data
  let D := (Q:Int)^d + (X:Int)^d
  have hd : 0 < D := by
    have a := Int.pow_pos (m:=d) (show 0 < (Q:Int) by omega)
    have b := Int.pow_pos (m:=d) (show 0 < (X:Int) by omega)
    unfold D; omega
  let z := fun (v : List Int) => (Q:Int)*val (scale Q v) X
  let spec := fun v (o : Int) => round R D (z v) o (by omega) hd
  let f := fun v o => Classical.choose (spec v o)
  have sr : ∀ v o, Align R o (f v o) ∧ Small R D (z v) (f v o) :=
    fun v o => Classical.choose_spec (spec v o)
  refine ⟨X,f,lx,ux,fun v o => (sr v o).1,?_⟩
  intro v a s i j hp hw sg
  let P := val (scale Q (nextRow s a v)) X
  have eq : z (a::v) = D*a+s*((X:Int)*P) := by
    have len : v.length+1=d := (large _ hp).1
    have t := equation Q X s a v sg
    rw [len] at t
    exact t
  have ub : X < Q := by unfold Q base; omega
  have size := enough d R X P (Nat.le_of_lt ub)
    (chosen _ (List.mem_map.mpr ⟨_,hw,rfl⟩))
  apply gap R D Q X _ _ P (by omega) hd (by omega) (by omega) size _
      (sr _ j).2
  have c := (sr (a::v) i).2
  unfold Small at c
  rw [eq] at c
  have dg := Int.mul_pos hd (show 0 < (R:Int) by omega)
  rcases sg with rfl|rfl
  · rw [Int.one_mul] at c
    rw [Int.one_mul,Int.mul_sub]
    omega
  · rw [Int.neg_mul,Int.one_mul] at c
    rw [Int.neg_mul,Int.one_mul,Int.mul_neg,Int.mul_sub]
    omega

#print axioms equation
#print axioms gap
#print axioms placement
end ScaledPlacement

import Std
/-! Quantitative avoidance of small polynomial values on a finite grid.
The integer coefficients are in ascending order. Multiplying a polynomial
in t by Q^(d-1) at t=x/Q gives the integer version used here. -/
namespace CommonSlope

def val : List Int → Int → Int
  | [], _ => 0
  | a::v, x => a + x * val v x

def synthetic (y : Int) : List Int → List Int
  | [] => []
  | a::v => val (a::v) y :: synthetic y v

theorem length (y : Int) (v : List Int) :
    (synthetic y v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [synthetic,ih]

theorem diff (x y a : Int) (v : List Int) :
    val (a::v) x - val (a::v) y = (x-y)*val (synthetic y v) x := by
  induction v generalizing a with
  | nil => simp [val,synthetic]
  | cons b v ih =>
    have u := ih b
    rw [synthetic]
    change (a+x*val (b::v) x) - (a+y*val (b::v) y) =
      (x-y)*(val (b::v) y+x*val (synthetic y v) x)
    rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm (x-y) x,Int.mul_assoc x,
        ←u,Int.mul_sub x,Int.sub_mul]
    omega

def Bounded (h : Nat) (v : List Int) := ∀ a ∈ v, a.natAbs ≤ h

theorem head (h : Nat) (y : Int) (v : List Int) (t : Bounded h (synthetic y v)) :
    (val v y).natAbs ≤ h := by
  cases v with
  | nil => simp [val]
  | cons a v => exact t _ (by rw [synthetic]; exact List.mem_cons.mpr (Or.inl rfl))

theorem recover {U h : Nat} (y : Int) (v : List Int) (size : y.natAbs ≤ U)
    (t : Bounded h (synthetic y v)) : Bounded ((1+U)*h) v := by
  induction v with
  | nil => simp [Bounded]
  | cons a v ih =>
    have ab := head h y _ t
    have tail : Bounded h (synthetic y v) := by
      intro b hb
      exact t b (by rw [synthetic]; exact List.mem_cons.mpr (Or.inr hb))
    have vb := head h y _ tail
    have yz := Nat.mul_le_mul size vb
    have add := Int.natAbs_sub_le (val (a::v) y) (y*val v y)
    rw [val,Int.add_sub_cancel,Int.natAbs_mul] at add
    intro c hc
    rcases List.mem_cons.mp hc with rfl|in_v
    · rw [Nat.add_mul,Nat.one_mul]
      rw [val] at ab
      omega
    · exact ih tail _ in_v

def factor (U : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (1+U)*(1+2*factor U n)

theorem bound (U h : Nat) (v : List Int) (ns : List Nat)
    (dist : ns.Nodup) (enough : v.length ≤ ns.length)
    (size : ∀ x ∈ ns, x ≤ U) (lo : ∀ x ∈ ns, (val v x).natAbs ≤ h) :
    Bounded (factor U v.length*h) v := by
  generalize eq : v.length = n at *
  induction n generalizing v ns h with
  | zero =>
    cases v with
    | nil => simp [Bounded]
    | cons _ _ => simp at eq
  | succ n ih =>
    cases ns with
    | nil => simp at enough
    | cons y ns =>
      cases v with
      | nil => simp at eq
      | cons a v =>
        simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ.injEq] at eq enough
        have sep := List.nodup_cons.mp dist
        have small := lo y (by simp)
        have next : Bounded (factor U n*(2*h)) (synthetic y v) := by
          apply ih _ _ ns sep.2 (fun x hx => size x (by simp [hx])) _
              ((length _ v).trans eq) enough
          intro x hx
          have ne : (x:Int) ≠ y := by
            have a : x ≠ y := by intro t; rw [t] at hx; exact sep.1 hx
            omega
          have w := Int.natAbs_sub_le (val (a::v) x) (val (a::v) y)
          rw [diff,Int.natAbs_mul] at w
          have p := lo x (by simp [hx])
          have e := Nat.le_mul_of_pos_left (val (synthetic (y:Int) v) x).natAbs
            (Int.natAbs_pos.mpr (show (x:Int)-y ≠ 0 by omega))
          omega
        have up := size y (by simp)
        have u : (y:Int).natAbs ≤ U := by omega
        rw [factor,Nat.mul_assoc]
        apply recover y _ u
        rw [synthetic,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · omega
        · have t := next z hz
          rw [Nat.mul_left_comm] at t
          omega

def bad (ns : List Nat) (h : Nat) (v : List Int) :=
  ns.filter fun x : Nat => decide ((val v x).natAbs ≤ h)

theorem bad_spec (ns : List Nat) (h : Nat) (v : List Int) (x : Nat) :
    x ∈ bad ns h v ↔ x ∈ ns ∧ (val v x).natAbs ≤ h := by
  simp [bad]

theorem bad_count (U h d : Nat) (v : List Int) (ns : List Nat)
    (dist : ns.Nodup) (size : ∀ x ∈ ns, x ≤ U)
    (len : v.length=d)
    (large : ∃ a ∈ v, factor U d*h < a.natAbs) :
    (bad ns h v).length ≤ d-1 := by
  by_cases full : d ≤ (bad ns h v).length
  · obtain ⟨a,e,g⟩ := large
    have b : (bad ns h v).Nodup := List.Nodup.sublist (List.filter_sublist) dist
    have u := bound U h v (bad ns h v) b (by omega)
      (fun _ h' => size _ ((bad_spec _ _ _ _).mp h').1)
      (fun _ h' => ((bad_spec _ _ _ _).mp h').2)
    have z := u _ e
    rw [len] at z
    omega
  · omega

theorem sum_bound (xs : List (List Int)) (f : List Int → List Nat)
    (D : Nat) (h : ∀ v ∈ xs, (f v).length ≤ D) :
    (xs.flatMap f).length ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have z := ih (fun a ha => h a (by simp [ha]))
    have t := h v (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem count_cover (xs ys : List Nat) (dist : xs.Nodup)
    (cover : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have d := List.nodup_cons.mp dist
    have hx := cover x (by simp)
    have len := List.length_erase_of_mem hx
    have p := List.length_pos_of_mem hx
    have u : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have ne : z ≠ x := by intro e; rw [e] at hz; exact d.1 hz
      exact (List.mem_erase_of_ne ne).mpr (cover z (by simp [hz]))
    have z := ih _ d.2 u
    rw [List.length_cons]
    omega

def M (d : Nat) := d*(d-1)+1

theorem common (d h : Nat) (ps : List (List Int)) (n : ps.length=d)
    (large : ∀ v ∈ ps, v.length=d ∧ ∃ a ∈ v, factor (2*M d) d*h < a.natAbs) :
    ∃ x : Nat, M d ≤ x ∧ x < 2*M d ∧ ∀ v ∈ ps, h < (val v x).natAbs := by
  let ns := List.range' (M d) (M d)
  have dist : ns.Nodup := List.nodup_range'
  have len : ns.length = M d := List.length_range'
  have range : ∀ x ∈ ns, M d ≤ x ∧ x < 2*M d := by
    intro x ex
    obtain ⟨i,hi,hx⟩ := List.mem_range'.mp ex
    omega
  have total := sum_bound ps (bad ns h) (d-1) (by
    intro v hv
    exact bad_count (2*M d) h d v ns dist (fun x hx => Nat.le_of_lt (range x hx).2)
      (large v hv).1 (large v hv).2)
  have exists_free : ∃ x ∈ ns, x ∉ ps.flatMap (bad ns h) := by
    apply Classical.byContradiction
    intro hno
    have full : ∀ x ∈ ns, x ∈ ps.flatMap (bad ns h) :=
      fun x hx => Classical.byContradiction (fun u => hno ⟨x,hx,u⟩)
    have z := count_cover _ _ dist full
    rw [n] at total
    unfold M at len
    omega
  obtain ⟨x,hx,e⟩ := exists_free
  refine ⟨x,(range x hx).1,(range x hx).2,?_⟩
  intro v hv
  by_cases small : (val v x).natAbs ≤ h
  · exact False.elim (e (List.mem_flatMap.mpr
      ⟨v,hv,(bad_spec _ _ _ _).mpr ⟨hx,small⟩⟩))
  · omega

#print axioms diff
#print axioms bound
#print axioms bad_count
#print axioms common
end CommonSlope

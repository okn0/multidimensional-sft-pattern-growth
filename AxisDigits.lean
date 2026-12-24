import Std

/-! Simultaneous phase choices with signed carries, for a prescribed list
of forbidden digits. No primality hypothesis on the radix. -/
namespace AxisDigits

def forbidden (r : Int) : List Int :=
  [12,20,28,36,44,52,60,68,76,84,10,18,26,34,42,54,62,70,78,86,
   0,r-1,110,118,126,134,142,150,158,166,174,182,2,3,6,7,8,9,48,r-2]

theorem gap (xs : List Int) (n : Nat) (h : xs.length < n) :
    ∃ d : Int, 0 ≤ d ∧ d < n ∧ d ∉ xs := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    by_cases e : (n:Int) ∈ xs
    · have k := List.length_erase_of_mem e
      have positive := List.length_pos_of_mem e
      obtain ⟨d,l,u,g⟩ := ih (xs.erase (n:Int)) (by omega)
      have ne : d ≠ n := by omega
      rw [List.mem_erase_of_ne ne] at g
      exact ⟨d,l,by omega,g⟩
    · exact ⟨n,by omega,by omega,e⟩

def excluded (r : Int) (b s : List Int) : List Int :=
  s.flatMap (fun a => b.map (fun x => (x-a)%r))

theorem count (r : Int) (b s : List Int) :
    (excluded r b s).length = s.length * b.length := by
  induction s with
  | nil => simp [excluded]
  | cons a s ih =>
    unfold excluded at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem digit (r : Int) (b s : List Int)
    (h : (s.length:Int) * b.length < r) :
    ∃ d : Int, 0 ≤ d ∧ d < r ∧ ∀ a ∈ s, (d+a)%r ∉ b := by
  have len : ((excluded r b s).length:Int) < r := by
    rw [count,Int.natCast_mul]
    exact h
  obtain ⟨d,l,u,g⟩ := gap (excluded r b s) r.toNat (by omega)
  have top : d < r := by omega
  refine ⟨d,l,top,?_⟩
  intro a ha hb
  apply g
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_map.mpr ⟨_,hb,?_⟩⟩
  rw [Int.emod_sub_emod,Int.add_sub_cancel,Int.emod_eq_of_lt l top]

def carry (r d : Int) (s : List Int) := s.map (fun a => (d+a)/r)

def allowed (r : Int) (b : List Int) : Nat → Int → Prop
  | 0, _ => True
  | n+1, x => (x%r ∉ b) ∧ allowed r b n (x/r)

theorem finite (r : Int) (b s : List Int)
    (h : (s.length:Int) * b.length < r) (m : Nat) :
    ∃ x : Int, 0 ≤ x ∧ x < r^m ∧ ∀ a ∈ s, allowed r b m (x+a) := by
  have hr : 0 < r := by
    have p : 0 ≤ (s.length:Int) * b.length := Int.mul_nonneg (by omega) (by omega)
    omega
  induction m generalizing s with
  | zero => exact ⟨0,by decide,by simp,fun _ _ => True.intro⟩
  | succ m ih =>
    obtain ⟨d,l,u,ok⟩ := digit r b s h
    have h' : ((carry r d s).length:Int)*b.length < r := by
      simpa [carry] using h
    obtain ⟨y,yl,yu,yg⟩ := ih (carry r d s) h'
    have a0 := Int.mul_nonneg (Int.le_of_lt hr) yl
    have a1 := Int.mul_le_mul_of_nonneg_left
      (show y+1 ≤ r^m by omega) (Int.le_of_lt hr)
    rw [Int.mul_add,Int.mul_one] at a1
    refine ⟨d+r*y,by omega,?_,?_⟩
    · rw [Int.pow_succ,Int.mul_comm (r^m)]
      omega
    intro a ha
    rw [allowed,show d+r*y+a=d+a+r*y by omega,Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ (by omega : r ≠ 0),Int.add_comm ((d+a)/r)]
    exact ⟨ok a ha,yg _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem shift (r : Int) (b : List Int) (hr : 0 < r) (m : Nat) (x z : Int) :
    allowed r b m (x + r^m*z) ↔ allowed r b m x := by
  induction m generalizing x with
  | zero => simp [allowed]
  | succ m ih =>
    rw [allowed,allowed,Int.pow_succ,Int.mul_comm (r^m),Int.mul_assoc,
      Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ (by omega : r ≠ 0),ih]

theorem normalize (r : Int) (b : List Int) (hr : 0 < r) (m : Nat) (x : Int) :
    allowed r b m (x%(r^m)) ↔ allowed r b m x := by
  have a := shift r b hr m (x%(r^m)) (x/(r^m))
  rw [Int.emod_add_mul_ediv] at a
  exact a.symm

theorem two_offsets (r : Int) (hr : 512 ≤ r) (m : Nat) (q : Int) :
    ∃ x y : Int, 0 ≤ x ∧ x < r^m ∧ 0 ≤ y ∧ y < r^m ∧
      allowed r (forbidden r) m x ∧ allowed r (forbidden r) m y ∧
      (y-x)%(r^m) = q%(r^m) := by
  obtain ⟨x,l,u,ok⟩ := finite r (forbidden r) [0,q] (by
    change (2:Int)*40 < r
    omega) m
  have hp : 0 < r^m := Int.pow_pos (by omega)
  have xok := ok 0 (by simp)
  rw [Int.add_zero] at xok
  refine ⟨x,(x+q)%(r^m),l,u,Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ hp,xok,?_,?_⟩
  · exact (normalize _ _ (by omega) _ _).mpr (ok q (by simp))
  · rw [Int.emod_sub_emod,show x+q-x=q by omega]

abbrev State := {s : List Int // s.length ≤ 5}

theorem possible (r : Int) (hr : 512 ≤ r) (s : State) :
    ∃ d : Int, 0 ≤ d ∧ d < r ∧ ∀ a ∈ s.val, (d+a)%r ∉ forbidden r := by
  apply digit
  change (s.val.length:Int)*40 < r
  have := s.property
  omega

noncomputable def pick (r : Int) (hr : 512 ≤ r) (s : State) :=
  Classical.choose (possible r hr s)

noncomputable def advance (r : Int) (hr : 512 ≤ r) (s : State) : State :=
  ⟨carry r (pick r hr s) s.val,by simpa [carry] using s.property⟩

noncomputable def states (r : Int) (hr : 512 ≤ r) (s : State) : Nat → State
  | 0 => s
  | n+1 => advance r hr (states r hr s n)

def relative (r : Int) (d : Nat → Int) (a : Int) : Nat → Int
  | 0 => a
  | n+1 => (d n + relative r d a n)/r

theorem infinite (r : Int) (hr : 512 ≤ r) (s : State) :
    ∃ d : Nat → Int, ∀ n, 0 ≤ d n ∧ d n < r ∧
      ∀ a ∈ s.val, (d n + relative r d a n)%r ∉ forbidden r := by
  let d := fun n => pick r hr (states r hr s n)
  have members : ∀ n, ∀ a ∈ s.val, relative r d a n ∈ (states r hr s n).val := by
    intro n a ha
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [states,relative]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
  refine ⟨d,fun n => ?_⟩
  have ok := Classical.choose_spec (possible r hr (states r hr s n))
  exact ⟨ok.1,ok.2.1,fun a ha => ok.2.2 _ (members n a ha)⟩

theorem shrink (r x y : Int) (hr : 2 ≤ r) (h : x ≤ y) (avoid : x%r ≠ r-1) :
    x/r ≤ y/r ∧ y/r-x/r ≤ max (y-x-1) 0 := by
  have ord := Int.ediv_le_ediv (by omega : 0 < r) h
  refine ⟨ord,?_⟩
  by_cases e : y/r = x/r
  · omega
  have lo := Int.emod_nonneg y (by omega : r ≠ 0)
  have hi := Int.emod_lt_of_pos x (by omega : 0 < r)
  have t := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ (y/r-x/r)-1 by omega)
  rw [Int.mul_sub r,Int.mul_sub r,Int.mul_one] at t
  have a := Int.mul_ediv_add_emod x r
  have b := Int.mul_ediv_add_emod y r
  omega

theorem merge (r : Int) (hr : 512 ≤ r) (d : Nat → Int) (a b : Int) (ab : a ≤ b)
    (ok : ∀ n, (d n + relative r d a n)%r ∉ forbidden r)
    (k : Nat) (enough : b-a ≤ k) :
    relative r d a k = relative r d b k := by
  have aux : ∀ n : Nat,
      relative r d a n ≤ relative r d b n ∧
      relative r d b n - relative r d a n ≤ max (b-a-n) 0 := by
    intro n
    induction n with
    | zero => simp only [relative]; omega
    | succ n ih =>
      have avoid : (d n + relative r d a n)%r ≠ r-1 := by
        intro z
        apply ok n
        rw [z]
        simp [forbidden]
      have t := shrink r (d n + relative r d a n) (d n + relative r d b n)
        (by omega) (by omega) avoid
      rw [relative,relative]
      omega
  have z := aux k
  omega

#print axioms digit
#print axioms finite
#print axioms two_offsets
#print axioms infinite
#print axioms merge
end AxisDigits

import ExactPlacement
import AxisDigits

/-! Filling the complete intervals strictly between two fixed end roots.
The signed sum is specified on all integers, including the two constant
extensions. Switches count positions, hence also bound occupied intervals. -/

namespace SwitchIntervals
open AxisDigits

def step (f : Int → Int) (i : Int) := f (i+1) - f i

def Solution (r : Int) (m : Nat) (n q : Int) (l h : Bool) : Prop :=
  ∃ (f : Int → Int) (slots : List Int),
    (∀ i, i ≤ 0 → f i = if l then i else 0) ∧
    (∀ i, n ≤ i → f i = q + (if h then i-n else 0)) ∧
    (∀ i, step f i = 0 ∨ step f i = 1) ∧
    slots.length ≤ 3 ∧
    (∀ i ∈ slots, 0 < i ∧ i < n ∧ allowed r (forbidden r) m i) ∧
    ∀ i, step f (i-1) ≠ step f i → i ∈ slots

def ramp (s t i : Int) := max 0 (min (t-s) (i-s))
def total (l h : Bool) (a s t b i : Int) :=
  (if l then min i a else 0) + ramp s t i + (if h then max 0 (i-b) else 0)

theorem difference (l h : Bool) (a s t b i : Int)
    (x : a < s) (y : s < t) (z : t < b) :
    step (total l h a s t b) i =
      if (l = true ∧ i < a) ∨ (s ≤ i ∧ i < t) ∨ (h = true ∧ b ≤ i)
      then 1 else 0 := by
  unfold step total ramp
  cases l <;> cases h <;> simp <;> split <;> omega

def choices (l h : Bool) (a s t b : Int) : List Int :=
  [s,t] ++ (if l then [a] else []) ++ (if h then [b] else [])

theorem change (l h : Bool) (a s t b i : Int)
    (x : a < s) (y : s < t) (z : t < b)
    (chg : step (total l h a s t b) (i-1) ≠ step (total l h a s t b) i) :
    i ∈ choices l h a s t b := by
  rw [difference l h a s t b _ x y z,difference l h a s t b _ x y z] at chg
  cases l <;> cases h <;> simp [choices] at chg ⊢ <;>
    split at chg <;> split at chg <;> omega

theorem positive_offset (r : Int) (m : Nat) (x : Int) (l : 0 ≤ x)
    (ok : allowed r (forbidden r) (m+1) x) : 0 < x := by
  rw [allowed] at ok
  have e : x ≠ 0 := by
    intro eq
    apply ok.1
    simp [eq,forbidden]
  omega

theorem pieces (r : Int) (m : Nat) (n q a s t b : Int) (l h : Bool)
    (notBoth : l = false ∨ h = false)
    (la : 0 < a) (x : a < s) (y : s < t) (z : t < b) (ub : b < n)
    (lengths : q = (if l then a else 0) + (t-s) + (if h then n-b else 0))
    (oa : allowed r (forbidden r) m a) (os : allowed r (forbidden r) m s)
    (ot : allowed r (forbidden r) m t) (ob : allowed r (forbidden r) m b) :
    Solution r m n q l h := by
  refine ⟨total l h a s t b, choices l h a s t b, ?_, ?_, ?_, ?_, ?_,
    fun i => change l h a s t b i x y z⟩
  · intro i e
    cases l <;> cases h <;> simp [total,ramp] <;> omega
  · intro i e
    cases l <;> cases h <;> simp [total,ramp] at lengths ⊢ <;> omega
  · intro i
    rw [difference l h a s t b i x y z]
    split <;> omega
  · cases l <;> cases h <;> simp [choices] at *
  · intro i hi
    simp [choices] at hi
    have poss : i=s ∨ i=t ∨ i=a ∨ i=b := by
      cases l <;> cases h <;> simp at hi <;> omega
    rcases poss with rfl|rfl|rfl|rfl <;> exact ⟨by omega,by omega,by assumption⟩

theorem ordinary (r : Int) (hr : 512 ≤ r) (k : Nat) (n q : Int)
    (div : r^(k+1) ∣ n)
    (lo : 10*r^(k+1) ≤ q) (hi : q ≤ n-10*r^(k+1))
    (l h : Bool) (notBoth : l = false ∨ h = false) :
    Solution r (k+1) n q l h := by
  let R := r^(k+1)
  change R ∣ n at div
  change 10*R ≤ q at lo
  change q ≤ n-10*R at hi
  have rp : 0 < r := by omega
  have pos : 0 < R := Int.pow_pos rp
  obtain ⟨a,_,al,au,_,_,oa,_,_⟩ := two_offsets r hr (k+1) 0
  change a < R at au
  have ap := positive_offset _ _ _ al oa
  let b := n-R+a
  let p := q - (if l then a else 0) - (if h then n-b else 0)
  have low : 8*R ≤ p := by
    unfold p b; split <;> split <;> omega
  have high : p ≤ n-10*R := by
    unfold p b; split <;> split <;> omega
  obtain ⟨u,v,ul,uu,_,_,ou,ov,diff⟩ := two_offsets r hr (k+1) p
  change (v-u)%R = p%R at diff
  change u < R at uu
  let s := 2*R + u
  let t := s + p
  have x : a < s := by unfold s; omega
  have y : s < t := by unfold t; omega
  have z : t < b := by unfold t s b; omega
  have last : b < n := by unfold b; omega
  have size : q = (if l then a else 0) + (t-s) + (if h then n-b else 0) := by
    unfold t p; omega
  refine pieces r (k+1) n q a s t b l h notBoth ap x y z last size oa ?_ ?_ ?_
  · rw [show s = u + r^(k+1)*2 by unfold s R; rw [Int.mul_comm (2:Int)]; omega,
        shift _ _ rp]
    exact ou
  · have sm : (u+p)%R = v%R := by
      rw [Int.add_comm u,←Int.emod_add_emod p R u,←diff,Int.emod_add_emod,
          Int.sub_add_cancel]
    apply (normalize r _ rp _ t).mp
    have tm : t%R = v%R := by
      rw [show t = (u+p)+R*2 by unfold t s; rw [Int.mul_comm (2:Int)]; omega,
          Int.add_mul_emod_self_left,sm]
    rw [show t%r^(k+1) = v%r^(k+1) from tm]
    exact (normalize r _ rp _ v).mpr ov
  · obtain ⟨c,hc⟩ := div
    have eq : b = a + R*(c-1) := by
      unfold b
      rw [Int.mul_sub,Int.mul_one]
      omega
    rw [eq]
    exact (shift r _ rp _ _ _).mpr oa

theorem fill (r : Int) (hr : 512 ≤ r) (k : Nat) (n q : Int)
    (div : r^(k+1) ∣ n)
    (lo : 10*r^(k+1) ≤ q) (hi : q ≤ n-10*r^(k+1))
    (l h : Bool) : Solution r (k+1) n q l h := by
  by_cases e : l = false ∨ h = false
  · exact ordinary r hr k n q div lo hi l h e
  have both : l = true ∧ h = true := by
    cases l <;> cases h <;> simp at *
  rw [both.1,both.2]
  obtain ⟨f,slots,a,b,c,d,ok,changes⟩ :=
    ordinary r hr k n (n-q) div (by omega) (by omega) false false (Or.inl rfl)
  refine ⟨fun i => i - f i,slots,?_,?_,?_,d,ok,?_⟩
  · intro i u; simp [a i u]
  · intro i u; simp [b i u]; omega
  · intro i
    have u := c i
    simp only [step] at u ⊢
    omega
  · intro i chg
    apply changes
    simp only [step] at chg ⊢
    omega

theorem between_roots (r : Int) (hr : 512 ≤ r) (k : Nat) (n D Q e : Int)
    (div : r^(k+1) ∣ n)
    (ends : D-n ≤ 2*r^(k+1)) (ones : 0 ≤ e ∧ e ≤ D-n)
    (lo : 12*r^(k+1) ≤ Q) (hi : Q ≤ D-12*r^(k+1))
    (l h : Bool) : Solution r (k+1) n (Q-e) l h :=
  fill r hr k n (Q-e) div (by omega) (by omega) l h

#print axioms difference
#print axioms change
#print axioms ordinary
#print axioms fill
#print axioms between_roots
end SwitchIntervals

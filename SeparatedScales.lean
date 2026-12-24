import Std

/-! Disjoint tests on the scale axis. The integer part of a binary
logarithm is enough to model the readout. An arbitrary additive error
in logarithmic units is allowed, independently at every test. -/

namespace SeparatedScales

def address (i k : Nat) := 2^i * (2*k+1) - 1

theorem succ (i k : Nat) : address i k + 1 = 2^i * (2*k+1) := by
  have p := Nat.pow_pos (by decide : 0<2) (n:=i)
  have q := Nat.mul_pos p (show 0<2*k+1 by omega)
  unfold address
  omega

theorem far (i k : Nat) : 2*k ≤ address i k := by
  have p := Nat.pow_pos (by decide : 0<2) (n:=i)
  have u := Nat.mul_le_mul_right (2*k+1) p
  have e := succ i k
  omega

theorem disjoint {i j k t : Nat} (lt : i < j) :
    address i k ≠ address j t := by
  intro e
  have h := succ i k
  rw [e,succ] at h
  have pow : 2^j = 2^i * (2*2^(j-i-1)) := by
    rw [←Nat.pow_succ',←Nat.pow_add,show i+(j-i-1+1)=j by omega]
  rw [pow,Nat.mul_assoc] at h
  have d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=i)) h
  rw [Nat.mul_assoc] at d
  omega

theorem injective {i j k t : Nat} (e : address i k = address j t) :
    i=j ∧ k=t := by
  have same : i=j := by
    by_cases l : i<j
    · exact False.elim (disjoint l e)
    by_cases r : j<i
    · exact False.elim (disjoint r e.symm)
    omega
  subst j
  have h := succ i k
  rw [e,succ] at h
  have d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=i)) h
  omega

def amplitude (j : Nat) : Int := 2*(j:Int)+4
def test (j : Nat) (ceiling : Int) : Int := ceiling+(j:Int)+1

/-- base is the floor of the baseline log at this scale, and ceiling
is its ceiling. seen is the floor log of any comparable representative. -/
theorem detects (j k : Nat) (b : Bool) (base ceiling seen : Int)
    (rounding : base ≤ ceiling ∧ ceiling ≤ base+1)
    (err : -(k:Int) ≤ seen - (base + if b then amplitude j else 0) ∧
              seen - (base + if b then amplitude j else 0) ≤ (k:Int))
    (late : k≤j) : test j ceiling ≤ seen ↔ b=true := by
  cases b <;> simp [amplitude,test] at * <;> omega

theorem simultaneous (k : Nat) (A : Nat → Bool)
    (base ceiling seen : Nat → Int)
    (rounding : ∀ j, base j ≤ ceiling j ∧ ceiling j ≤ base j + 1)
    (err : ∀ i t, let j := address i t;
             let target := base j + (if A i then amplitude j else 0);
             -(k:Int) ≤ seen j-target ∧ seen j-target ≤ (k:Int)) :
    (∀ i, let j := address i k;
          test j (ceiling j) ≤ seen j ↔ A i=true) ∧
    (∀ i j, address i k = address j k → i=j) := by
  constructor
  · intro i
    exact detects _ k (A i) _ _ _ (rounding _) (err i k)
      (Nat.le_trans (show k≤2*k by omega) (far i k))
  · exact fun _ _ h => (injective h).1

/-- The stepped denominator would violate monotonicity at 2^6.
Here d=2 and the extra multiplier is one. -/
theorem stepFailure : 63^2 * (6+1) > 64^2 * (5+1) := by decide

#print axioms far
#print axioms injective
#print axioms detects
#print axioms simultaneous
#print axioms stepFailure
end SeparatedScales

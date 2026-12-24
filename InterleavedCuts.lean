import Std

/-! Section 3 of the fixed-degree density theorem. The tests at a
threshold are predicates. This avoids including a theory of real
numbers or assuming any modulus for either sequence. -/

namespace InterleavedCuts

abbrev Test := Nat → Prop

def Tail (P : Test) := ∃ N, ∀ t, N ≤ t → P t
def Often (P : Test) := ∀ N, ∃ t, N ≤ t ∧ P t
def Off (P : Test) : Test := fun i => ¬P i

variable (R F : Test)

/-- The test after the previous minimum. -/
def held : Test
  | 0 => False
  | n+1 => (held n ∨ R n) ∧ F n

def raised (n : Nat) : Prop := held R F n ∨ R n

def output (t : Nat) : Prop :=
  if t % 2 = 0 then raised R F (t/2) else held R F (t/2+1)

theorem even (t : Nat) : output R F (2*t) ↔ raised R F t := by
  simp [output]
theorem odd (t : Nat) : output R F (2*t+1) ↔ held R F (t+1) := by
  unfold output
  rw [if_neg (by omega : ¬ (2*t+1)%2=0),show (2*t+1)/2=t by omega]

theorem lower (r : Often R) (f : Tail F) : Tail (output R F) := by
  obtain ⟨N,h⟩ := f
  obtain ⟨s,ns,rs⟩ := r N
  have keep : ∀ n, s ≤ n → held R F (n+1) := by
    intro n
    induction n with
    | zero =>
      intro sz
      rw [held]
      exact ⟨Or.inr (by rw [show 0=s by omega]; exact rs),h _ (by omega)⟩
    | succ n ih =>
      intro sn
      rw [held]
      refine ⟨?_,h _ (by omega)⟩
      by_cases eq : s=n+1
      · exact Or.inr (by rw [←eq]; exact rs)
      exact Or.inl (ih (by omega))
  refine ⟨2*(s+1),?_⟩
  intro t ht
  unfold output
  split
  · left
    have k := keep (t/2-1) (by omega)
    rwa [show t/2-1+1=t/2 by omega] at k
  · exact keep _ (by omega)

theorem upper (r : Tail (Off R)) (f : Often (Off F)) :
    Tail (Off (output R F)) := by
  obtain ⟨N,h⟩ := r
  obtain ⟨s,ns,fs⟩ := f N
  have keep : ∀ n, s ≤ n → ¬ held R F (n+1) := by
    intro n
    induction n with
    | zero =>
      intro sz k
      have b := (show (held R F 0 ∨ R 0) ∧ F 0 from k).2
      exact fs (by rw [show s=0 by omega]; exact b)
    | succ n ih =>
      intro sn k
      rw [held] at k
      by_cases eq : s=n+1
      · exact fs (by rw [eq]; exact k.2)
      exact k.1.elim (ih (by omega)) (h _ (by omega))
  refine ⟨2*(s+1),?_⟩
  intro t ht v
  unfold output at v
  split at v
  · have k := keep (t/2-1) (by omega)
    rw [show t/2-1+1=t/2 by omega] at k
    exact Or.elim v k (h _ (by omega))
  · exact keep _ (by omega) v

theorem peaks (r : Often R) : Often (output R F) := by
  intro N
  obtain ⟨n,hn,q⟩ := r N
  exact ⟨2*n,by omega,(even R F n).mpr (Or.inr q)⟩

theorem dips (f : Often (Off F)) : Often (Off (output R F)) := by
  intro N
  obtain ⟨n,hn,q⟩ := f N
  refine ⟨2*n+1,by omega,?_⟩
  intro v
  have b := (odd R F n).mp v
  rw [held] at b
  exact q b.2

/-- A positive formula with constants for the fixed computable floor
tests, and atoms for the peaks. No complement or uniform rate is used. -/
inductive Formula where
  | bot
  | top
  | leaf (k : Nat)
  | join (x y : Formula)
  | meet (x y : Formula)

def eval (Q : Test) : Formula → Prop
  | .bot => False
  | .top => True
  | .leaf k => Q k
  | .join x y => eval Q x ∨ eval Q y
  | .meet x y => eval Q x ∧ eval Q y

def term (d : Nat → Bool) : Nat → Formula
  | 0 => .bot
  | n+1 => .meet (.join (term d n) (.leaf n)) (if d n then .top else .bot)

theorem positive (d : Nat → Bool) (h : ∀ i, d i = true ↔ F i) (n : Nat) :
    eval R (term d n) ↔ held R F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [term,held,eval,eval,ih]
    cases e : d n <;> simp [eval,← h n,e]

#print axioms lower
#print axioms upper
#print axioms peaks
#print axioms dips
#print axioms positive
end InterleavedCuts

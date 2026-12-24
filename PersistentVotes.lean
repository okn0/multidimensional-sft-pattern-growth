import Std

/-!
Logical correctness of the five reports, for arbitrary finitely high
vertices in a forest with parents at unbounded heights.
-/
namespace PersistentVotes

def weight (w : Fin 5 → Bool) : Nat :=
  (w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat + (w 4).toNat

def majority (w : Fin 5 → Bool) : Prop := 3 ≤ weight w

theorem weight_mono (u v : Fin 5 → Bool)
    (h : ∀ d, u d = true → v d = true) : weight u ≤ weight v := by
  have hh (d : Fin 5) : (u d).toNat ≤ (v d).toNat := by
    cases a : u d with
    | false => exact Nat.zero_le _
    | true => rw [h d a]; exact Nat.le_refl _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (hh 0) (hh 1)) (hh 2)) (hh 3)) (hh 4)

theorem weight_complement (v : Fin 5 → Bool) :
    weight (fun d => !(v d)) + weight v = 5 := by
  have e (d : Fin 5) : (!(v d)).toNat + (v d).toNat = 1 := by cases v d <;> decide
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  have f := e 4
  dsimp [weight]
  omega

theorem majority_correct (released reports : Fin 5 → Bool) (want : Prop)
    (budget : weight released ≤ 2)
    (faithful : ∀ d, released d = false → (reports d = true ↔ want)) :
    majority reports ↔ want := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro hn
    have h : weight reports ≤ weight released := by
      apply weight_mono
      intro d hd
      cases r : released d with
      | false => exact False.elim (hn ((faithful d r).mp hd))
      | true => rfl
    unfold majority at e
    omega
  · intro h
    have e := weight_mono (fun d => !(released d)) reports
      (fun d hd => (faithful d (by simpa using hd)).mpr h)
    have := weight_complement released
    unfold majority
    omega

/-- Vertices are positive-height owners. Reading a report outside the
index range is immaterial. The monitor need only reject each forbidden
index eventually. No common time bound is assumed. -/
structure System (A : Type) where
  height : A → Nat
  positive : ∀ x, 1 ≤ height x
  parent : A → A
  up : ∀ x, height (parent x) = height x + 1
  claim : A → Prop
  permitted : Nat → Prop
  released : A → Fin 5 → Bool
  report : A → Nat → Fin 5 → Bool
  budget : ∀ x, weight (released x) ≤ 2
  self : ∀ x d, released x d = false →
    (report x (height x - 1) d = true ↔ claim x)
  propagate : ∀ x i d, i + 1 < height x → released x d = false →
    (report x i d = true ↔ ∃ y, parent y = x ∧ majority (report y i))
  monitor : ∀ i, ¬permitted (i+1) → ∃ t : Nat,
    ∀ x, i < height x → t ≤ height x →
      ∀ d, released x d = false → report x i d = false

namespace System
variable {A : Type}

def hasClaim (s : System A) (x : A) (i : Nat) : Nat → Prop
  | 0 => s.height x = i + 1 ∧ s.claim x
  | h+1 => ∃ y, s.parent y = x ∧ s.hasClaim y i h

theorem correct (s : System A) (i n : Nat) (x : A) (h : s.height x = i+n+1) :
    majority (s.report x i) ↔ s.hasClaim x i n := by
  induction n generalizing x with
  | zero =>
    apply majority_correct _ _ _ (s.budget x)
    intro d hd
    have e := s.self x d hd
    rw [show s.height x - 1 = i by omega] at e
    rw [hasClaim]
    exact ⟨fun v => ⟨by omega,e.mp v⟩,fun v => e.mpr v.2⟩
  | succ n ih =>
    apply majority_correct _ _ _ (s.budget x)
    intro d hd
    rw [s.propagate x i d (by omega) hd, hasClaim]
    constructor
    · rintro ⟨y,p,v⟩
      have b := s.up y
      rw [p] at b
      exact ⟨y,p,(ih y (by omega)).mp v⟩
    · rintro ⟨y,p,v⟩
      have b := s.up y
      rw [p] at b
      exact ⟨y,p,(ih y (by omega)).mpr v⟩

theorem witnesses (s : System A) (x : A) (i t : Nat)
    (h : s.height x = i+1) (hx : s.claim x) :
    ∃ y : A, s.height y = i+t+1 ∧ s.hasClaim y i t := by
  induction t with
  | zero => exact ⟨x,h,by rw [hasClaim]; exact ⟨h,hx⟩⟩
  | succ t ih =>
    obtain ⟨y,hy,a⟩ := ih
    refine ⟨s.parent y, ?_, ?_⟩
    · rw [s.up,hy]; omega
    · rw [hasClaim]
      exact ⟨y,rfl,a⟩

theorem no_forbidden (s : System A) (x : A) (hx : s.claim x) :
    s.permitted (s.height x) := by
  apply Classical.byContradiction
  intro h
  let i := s.height x - 1
  have e : s.height x = i+1 := by
    have := s.positive x
    unfold i
    omega
  rw [e] at h
  obtain ⟨t,ht⟩ := s.monitor i h
  obtain ⟨y,hy,f⟩ := s.witnesses x i t e hx
  have m := (s.correct i t y hy).mpr f
  have w : weight (s.report y i) ≤ weight (s.released y) := by
    apply weight_mono
    intro d a
    cases b : s.released y d with
    | true => rfl
    | false =>
      have z := ht y (by omega) (by omega) d b
      rw [z] at a
      contradiction
  have b := s.budget y
  unfold majority at m
  omega

end System

#print axioms majority_correct
#print axioms System.correct
#print axioms System.no_forbidden

end PersistentVotes

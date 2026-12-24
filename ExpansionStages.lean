import Std

/-! Stage construction for a Pi-2 lower cut. Use the predicates
le j i  (the j-th rational is at most the i-th) and
P j u v (one successful witness). The proof does not require the
rationals to be in increasing order. -/

namespace ExpansionStages

theorem bound (P : Nat → Nat → Prop) (n : Nat)
    (h : ∀ i, i<n → ∃ s, P i s) :
    ∃ t, ∀ i, i<n → ∃ s, s≤t ∧ P i s := by
  induction n with
  | zero => exact ⟨0,fun _ v => by omega⟩
  | succ n ih =>
    obtain ⟨t,b⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨s,q⟩ := h n (by omega)
    refine ⟨max s t,?_⟩
    intro i hi
    by_cases eq : i=n
    · rw [eq]; exact ⟨s,by omega,q⟩
    obtain ⟨u,v,w⟩ := b i (by omega)
    exact ⟨u,by omega,w⟩

variable (le : Nat → Nat → Prop) (P : Nat → Nat → Nat → Prop)

def Reached (i m s : Nat) : Prop :=
  m ≤ s ∧ ∀ j, j≤i → le j i → ∀ u, u<m → ∃ v, v≤s ∧ P j u v

def First (i m s : Nat) : Prop :=
  Reached le P i m s ∧ ∀ t, t<s → ¬ Reached le P i m t

def Peak (i s : Nat) : Prop :=
  ∃ m, 1 ≤ m ∧ i ≤ m ∧ First le P i m s

variable {le P} {i j s t m : Nat}

theorem reaches (trueAt : ∀ j, j≤i → le j i → ∀ u, ∃ v, P j u v)
    (m : Nat) : ∃ s, Reached le P i m s := by
  have perJ : ∀ j, j<i+1 →
     ∃ t, le j i → ∀ u, u<m → ∃ v, v≤t ∧ P j u v := by
    intro j h
    by_cases e : le j i
    · obtain ⟨t,g⟩ := bound (P j) m (fun u _ => trueAt _ (by omega) e u)
      exact ⟨t,fun _ => g⟩
    exact ⟨0,fun a => False.elim (e a)⟩
  obtain ⟨t,f⟩ := bound _ _ perJ
  refine ⟨max t m,by omega,?_⟩
  intro j hj h u hu
  obtain ⟨s,hs,g⟩ := f j (by omega)
  obtain ⟨v,hv,q⟩ := g h u hu
  exact ⟨v,by omega,q⟩

theorem earliest (Q : Nat → Prop) (t : Nat) (h : Q t) :
    ∃ s, Q s ∧ ∀ b, b<s → ¬ Q b := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : ∃ j, j<t ∧ Q j
    · obtain ⟨j,hj,g⟩ := b
      exact ih j hj g
    exact ⟨t,h,fun j lt a => b ⟨j,lt,a⟩⟩

theorem recurring (trueAt : ∀ j, j≤i → le j i → ∀ u, ∃ v, P j u v)
    (N : Nat) : ∃ s, N≤s ∧ Peak le P i s := by
  let m := max (max i N) 1
  obtain ⟨t,q⟩ := reaches trueAt m
  obtain ⟨s,g,e⟩ := earliest (Reached le P i m) t q
  have b := g.1
  exact ⟨s,by unfold m at *; omega,m,by unfold m; omega,by unfold m; omega,g,e⟩

theorem single (a : First le P i m s) (b : First le P i m t) : s=t := by
  by_cases lt : t<s
  · exact False.elim (a.2 t lt b.1)
  by_cases gt : s<t
  · exact False.elim (b.2 s gt a.1)
  omega

theorem cap {u : Nat} (f : ∀ v, ¬P j u v) (a : Reached le P i m s)
    (lo : j≤i) (rel : le j i) : m≤u := by
  by_cases l : u<m
  · obtain ⟨v,_,ok⟩ := a.2 j lo rel u l
    exact False.elim (f v ok)
  omega

theorem finiteRectangle (le : Nat → Nat → Prop) (P : Nat → Nat → Nat → Prop)
    (l k : Nat) :
    ∃ t, ∀ i, i<l → ∀ m, m<k → ∀ s, First le P i m s → s≤t := by
  have each : ∀ i m, ∃ t, ∀ s, First le P i m s → s≤t := by
    intro i m
    by_cases q : ∃ s, First le P i m s
    · obtain ⟨s,g⟩ := q
      exact ⟨s,fun _ a => Nat.le_of_eq (single a g)⟩
    exact ⟨0,fun s a => False.elim (q ⟨s,a⟩)⟩
  have row : ∀ i, i<l → ∃ t, ∀ m, m<k → ∀ s, First le P i m s → s≤t := by
    intro i _
    obtain ⟨t,g⟩ := bound _ k (fun m _ => each i m)
    refine ⟨t,?_⟩
    intro m hm s a
    obtain ⟨u,hu,b⟩ := g m hm
    exact Nat.le_trans (b s a) hu
  obtain ⟨t,b⟩ := bound _ l row
  refine ⟨t,?_⟩
  intro i hi m hm s a
  obtain ⟨v,hv,g⟩ := b i hi
  exact Nat.le_trans (g m hm s a) hv

/-- 'high' is the set of indices at or above a fixed strict upper
bound. A single lower rational j, still false, controls all later
indices. Earlier indices may have very late individual failures. -/
theorem stops (high : Nat → Prop) (refl : ∀ i, le i i)
    (bad : ∀ i, high i → ∃ u, ∀ v, ¬P i u v)
    (refute : ∃ j u, (∀ i, high i → le j i) ∧ ∀ v, ¬P j u v) :
    ∃ t, ∀ s, t<s → ∀ i, high i → ¬ Peak le P i s := by
  obtain ⟨j,u,low,f⟩ := refute
  have init : ∀ i, i<j → ∃ v, high i → ∀ w, ¬P i v w := by
    intro i _
    by_cases h : high i
    · obtain ⟨v,g⟩ := bad i h
      exact ⟨v,fun _ => g⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  obtain ⟨v,w⟩ := bound _ j init
  obtain ⟨t,tb⟩ := finiteRectangle le P (max j u+1) (max u v+1)
  refine ⟨t,?_⟩
  rintro s ts i h ⟨m,_,im,b⟩
  have goal : i<max j u+1 ∧ m<max u v+1 := by
    by_cases ij : j≤i
    · have l := cap f b.1 ij (low _ h)
      omega
    obtain ⟨a,ha,g⟩ := w i (by omega)
    have l := cap (g h) b.1 (Nat.le_refl i) (refl i)
    omega
  exact Nat.not_le_of_gt ts (tb i goal.1 m goal.2 s b)

#print axioms recurring
#print axioms single
#print axioms cap
#print axioms stops
end ExpansionStages

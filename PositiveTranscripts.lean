import Std

/-! Deterministic oracle transcripts. A machine can make ordinary steps
and branch on queries, and it can diverge on fictitious answers. Only
positive queries occur in the tests of finite certificates. -/

namespace PositiveTranscripts

inductive Step (σ β : Type) where
  | stop (v : β)
  | next (s : σ)
  | ask (q : Nat) (yes no : σ)

inductive Code where
  | stop
  | next (rest : Code)
  | yes (rest : Code)
  | no (stage : Nat) (rest : Code)

variable {σ β : Type} (M : σ → Step σ β) (A : Nat → Prop)
    (new : Nat → Nat → Bool)

/-- 'new' marks first negative evidence. This is a deterministic
partial single-valued representation of the complement of A. -/
structure Negative : Prop where
  sound : ∀ i s, new i s = true → ¬A i
  existsCode : ∀ i, ¬A i → ∃ s, new i s = true
  first : ∀ i s t, new i s = true → new i t = true → s=t

inductive Halts : σ → β → Prop where
  | done {s v} : M s = .stop v → Halts s v
  | next {s t v} : M s = .next t → Halts t v → Halts s v
  | yes {s a b q v} : M s = .ask q a b → A q → Halts a v → Halts s v
  | no {s a b q v} : M s = .ask q a b → ¬A q → Halts b v → Halts s v

/-- Total for every code. The second component is the list of required
positive questions. Checking a claimed negative never uses the oracle. -/
def parse : Code → σ → Option (β × List Nat)
  | .stop, s => match M s with
    | .stop v => some (v,[])
    | _ => none
  | .next c, s => match M s with
    | .next t => parse c t
    | _ => none
  | .yes c, s => match M s with
    | .ask q a _ => (parse c a).map (fun x => (x.1,q::x.2))
    | _ => none
  | .no i c, s => match M s with
    | .ask q _ b => if new q i then parse c b else none
    | _ => none

def Accepted (s : σ) (c : Code) (v : β) :=
  ∃ qs, parse M new c s = some (v,qs) ∧ ∀ i ∈ qs, A i

variable {M A new} {s : σ} {v : β} {c : Code}

theorem complete (neg : Negative A new) (h : Halts M A s v) :
    ∃ c, Accepted M A new s c v := by
  induction h with
  | done step => exact ⟨.stop,[],by simp [parse,step],by simp⟩
  | next step _ ih =>
    obtain ⟨c,qs,f,g⟩ := ih
    exact ⟨.next c,qs,by simp [parse,step,f],g⟩
  | @yes s a b q v step aq _ ih =>
    obtain ⟨c,qs,f,g⟩ := ih
    refine ⟨.yes c,q::qs,by simp [parse,step,f],?_⟩
    simpa [aq] using (show A q ∧ ∀ i ∈ qs, A i from ⟨aq,g⟩)
  | @no s a b q v step aq _ ih =>
    obtain ⟨c,qs,f,g⟩ := ih
    obtain ⟨i,t⟩ := neg.existsCode q aq
    exact ⟨.no i c,qs,by simp [parse,step,t,f],g⟩

theorem sound (neg : Negative A new) (h : Accepted M A new s c v) :
    Halts M A s v := by
  induction c generalizing s with
  | stop =>
    obtain ⟨qs,f,g⟩ := h
    cases e : M s <;> simp [parse,e] at f
    exact .done (by rw [e,f.1])
  | next c ih =>
    obtain ⟨qs,f,g⟩ := h
    cases e : M s <;> simp [parse,e] at f
    exact .next e (ih ⟨qs,f,g⟩)
  | yes c ih =>
    obtain ⟨qs,f,g⟩ := h
    cases e : M s <;> simp [parse,e] at f
    obtain ⟨w,t,eq,hv,hq⟩ := f
    subst v
    subst qs
    simp at g
    exact .yes e g.1 (ih ⟨t,eq,g.2⟩)
  | no i c ih =>
    obtain ⟨qs,f,g⟩ := h
    cases e : M s <;> simp [parse,e] at f
    exact .no e (neg.sound _ _ f.1) (ih ⟨qs,f.2,g⟩)

theorem unique (neg : Negative A new) (h : Halts M A s v) :
    ∃ c, ∀ {d w}, Accepted M A new s d w → d=c ∧ w=v := by
  induction h with
  | done step =>
    refine ⟨.stop,?_⟩
    intro d w hw
    obtain ⟨qs,f,g⟩ := hw
    cases d <;> simp [parse,step] at f
    exact ⟨rfl,f.1.symm⟩
  | next step _ ih =>
    obtain ⟨c,u⟩ := ih
    refine ⟨.next c,?_⟩
    intro d w hw
    obtain ⟨qs,f,g⟩ := hw
    cases d <;> simp [parse,step] at f
    obtain ⟨rfl,rfl⟩ := u ⟨qs,f,g⟩
    exact ⟨rfl,rfl⟩
  | @yes s a b q v step aq _ ih =>
    obtain ⟨c,u⟩ := ih
    refine ⟨.yes c,?_⟩
    intro d w hw
    obtain ⟨qs,f,g⟩ := hw
    cases d <;> simp [parse,step] at f
    · obtain ⟨x,t,eq,hx,hq⟩ := f
      subst w
      subst qs
      simp at g
      obtain ⟨rfl,rfl⟩ := u ⟨t,eq,g.2⟩
      exact ⟨rfl,rfl⟩
    · exact False.elim (neg.sound q _ f.1 aq)
  | @no s a b q v step aq _ ih =>
    obtain ⟨c,u⟩ := ih
    obtain ⟨i,t⟩ := neg.existsCode q aq
    refine ⟨.no i c,?_⟩
    intro d w hw
    obtain ⟨qs,f,g⟩ := hw
    cases d <;> simp [parse,step] at f
    · obtain ⟨x,xs,eq,hx,hq⟩ := f
      subst qs
      simp at g
      exact False.elim (aq g.1)
    · have ei := neg.first q _ i f.1 t
      obtain ⟨rfl,rfl⟩ := u ⟨qs,f.2,g⟩
      rw [ei]
      exact ⟨rfl,rfl⟩

theorem uniqueSuccess (neg : Negative A new) (h : Halts M A s v) :
    ∃ c, Accepted M A new s c v ∧
      ∀ d w, Accepted M A new s d w → d=c ∧ w=v := by
  obtain ⟨d,g⟩ := complete neg h
  obtain ⟨c,u⟩ := unique neg h
  have e := (u g).1
  rw [e] at g
  exact ⟨c,g,fun _ _ a => u a⟩

#print axioms complete
#print axioms sound
#print axioms uniqueSuccess
end PositiveTranscripts

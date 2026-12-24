import TreeProfile

namespace FiniteEnvelope

open TreeProfile

def win (s : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => s m
  | d+1 => min (win s m d) (s (m+(d+1)))

theorem win_mem (s : Nat → Nat) (m d : Nat) :
    ∃ i, m ≤ i ∧ i ≤ m+d ∧ win s m d = s i := by
  induction d with
  | zero => exact ⟨m,Nat.le_refl _,Nat.le_refl _,rfl⟩
  | succ d ih =>
    rw [win]
    obtain ⟨i,h,t,e⟩ := ih
    by_cases z : win s m d ≤ s (m+(d+1))
    · exact ⟨i,h,by omega,by omega⟩
    · exact ⟨m+(d+1),by omega,by omega,by omega⟩

theorem win_le (s : Nat → Nat) {m d i : Nat} (l : m ≤ i) (r : i ≤ m+d) :
    win s m d ≤ s i := by
  induction d with
  | zero =>
    rw [win, show i=m by omega]
    exact Nat.le_refl _
  | succ d ih =>
    rw [win]
    by_cases e : i=m+(d+1)
    · rw [e]
      omega
    · have := ih (by omega)
      omega

/-- j is the rounded logarithmic target. free m flags a free height m+1.
The last two hypotheses are drift estimates for its difference with
the number of free steps. -/
structure Input where
  j : Nat → Nat
  free : Nat → Bool
  D : Nat
  L : Nat
  rise : ∀ i, j (i+1) ≤ j i + 1
  reserve : ∀ i, freeCount free i ≤ j i
  far : ∀ m i, m + D < i →
    j m - freeCount free m ≤ j i - freeCount free i
  near : ∀ m i, m ≤ i →
    j m - freeCount free m ≤ j i - freeCount free i + L

namespace Input

def raw (a : Input) (i : Nat) := a.j i - freeCount a.free i

def low (a : Input) (m : Nat) := win a.raw m a.D

def cap (a : Input) (m : Nat) := min (m-freeCount a.free m) (a.low m)

theorem free_steps (a : Input) (m : Nat) : freeCount a.free m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [freeCount]
    cases a.free m <;> simp <;> omega

theorem future (a : Input) (m i : Nat) (l : m ≤ i) : a.low m ≤ a.raw i := by
  unfold low
  by_cases h : i ≤ m+a.D
  · exact win_le _ l h
  · exact Nat.le_trans (win_le _ (Nat.le_refl m) (by omega)) (a.far m i (by omega))

theorem stationary (a : Input) (m : Nat) :
    a.low m = min (a.raw m) (a.low (m+1)) := by
  obtain ⟨j,l,_,e⟩ := win_mem a.raw m a.D
  obtain ⟨i,g,_,f⟩ := win_mem a.raw (m+1) a.D
  have r := a.future m m (by omega)
  have s := a.future m i (by omega)
  change a.low m = a.raw j at e
  change a.low (m+1) = a.raw i at f
  by_cases q : j=m
  · rw [q] at e
    omega
  · have := a.future (m+1) j (by omega)
    omega

theorem increments (a : Input) (m : Nat) :
    a.cap m ≤ a.cap (m+1) ∧ a.cap (m+1) ≤ a.cap m + 1 ∧
    (a.free m = true → a.cap (m+1) = a.cap m) := by
  have h := a.stationary m
  have e := a.future (m+1) (m+1) (by omega)
  have f := a.rise m
  have g := a.free_steps m
  unfold cap
  unfold raw at h e
  rw [freeCount] at e ⊢
  cases z : a.free m <;> simp [z] at e ⊢ <;> omega

def plan (a : Input) : Plan where
  uses := a.cap
  start := by simp [cap]
  move m := by have e := a.increments m; omega
  free := a.free
  fixed m := (a.increments m).2.2

theorem questions (a : Input) (m t : Nat) :
    t ≤ a.cap m ↔ t ≤ m - freeCount a.free m ∧
      ∀ i, m ≤ i → i ≤ m+a.D → t + freeCount a.free i ≤ a.j i := by
  unfold cap
  constructor
  · intro e
    refine ⟨by omega,?_⟩
    intro i mi _
    have z := a.future m i mi
    have v := a.reserve i
    unfold raw at z
    omega
  · rintro ⟨p,f⟩
    obtain ⟨i,l,h,z⟩ := win_mem a.raw m a.D
    have := f i l h
    change a.low m = a.raw i at z
    unfold raw at z
    omega

theorem initial (a : Input) (m : Nat) : a.j m ≤ a.j 0 + m := by
  induction m with
  | zero => omega
  | succ i ih =>
    have := a.rise i
    omega

theorem target (a : Input) (m : Nat) :
    a.cap m + freeCount a.free m ≤ a.j m ∧
    a.j m ≤ a.cap m + freeCount a.free m + max (a.j 0) a.L := by
  have v := a.reserve m
  have r := a.future m m (by omega)
  obtain ⟨i,l,_,z⟩ := win_mem a.raw m a.D
  change a.low m = a.raw i at z
  have u := a.near m i l
  have q := a.initial m
  unfold cap
  unfold raw at r z
  omega

theorem sharp (a : Input) (Q h : Nat) (hq : 6 < Q) :
    ∃ t : Tree h, all_subtrees Q a.plan t ∧
      nodes 0 t = bound Q h (a.cap h + freeCount a.free h) :=
  attained Q h a.plan hq

theorem every_layer (a : Input) {Q h k : Nat} (hq : 6 < Q) (hk : k ≤ h)
    {t : Tree h} (ok : all_subtrees Q a.plan t) :
    nodes k t * 6^k ≤ bound Q h (a.cap h + freeCount a.free h) := by
  apply weighted_bound (Nat.le_of_lt hq) hk
  cases t with
  | leaf => trivial
  | branch w f =>
    rw [all_subtrees] at ok
    exact ok.1

end Input

#print axioms Input.future
#print axioms Input.increments
#print axioms Input.questions
#print axioms Input.target
#print axioms Input.sharp
#print axioms Input.every_layer

end FiniteEnvelope

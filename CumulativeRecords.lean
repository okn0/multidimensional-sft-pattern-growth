import Std

/-! Cumulative maximum verification on arbitrary finite families of bit words. -/
namespace CumulativeRecords

abbrev Word := Nat → Nat

def Bits (k : Nat) (w : Word) : Prop := ∀ i, i < k → w i ≤ 1

def count (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => count w n + w n

def diff (p : Word) (i : Nat) := p (i+1) - p i

def Valid (k : Nat) (p : Word) : Prop :=
  p 0 = 0 ∧ ∀ i, i < k → p i ≤ p (i+1) ∧ p (i+1) ≤ p i + 1

theorem counts {k : Nat} {w : Word} (h : Bits k w) : Valid k (count w) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  have e := h i hi
  rw [count]
  omega

theorem bounded {k i : Nat} {p : Word} (h : Valid k p) (hi : i ≤ k) : p i ≤ i := by
  induction i with
  | zero => exact Nat.le_of_eq h.1
  | succ i ih =>
    have a := ih (by omega)
    have b := (h.2 i (by omega)).2
    omega

theorem diff_bits {k : Nat} {p : Word} (h : Valid k p) : Bits k (diff p) := by
  intro i hi
  have := h.2 i hi
  unfold diff
  omega

theorem recover {k i : Nat} {p : Word} (h : Valid k p) (hi : i ≤ k) :
    count (diff p) i = p i := by
  induction i with
  | zero => exact h.1.symm
  | succ i ih =>
    rw [count,ih (by omega),diff]
    have := h.2 i (by omega)
    omega

def merged : List Word → Word
  | [] => fun _ => 0
  | w::ws => fun i => max (count w i) (merged ws i)

def Family (k : Nat) (ws : List Word) : Prop := ∀ w ∈ ws, Bits k w

theorem max_valid {k : Nat} {ws : List Word} (h : Family k ws) :
    Valid k (merged ws) := by
  induction ws with
  | nil =>
    constructor
    · rfl
    · intro i _
      simp [merged]
  | cons w ws ih =>
    have a := counts (h w (by simp))
    have b := ih (fun v hv => h v (by simp [hv]))
    constructor
    · simp [merged,a.1,b.1]
    · intro i hi
      have e := a.2 i hi
      have f := b.2 i hi
      simp only [merged]
      omega

theorem unary {ws : List Word} {i j : Nat} :
    j < merged ws i ↔ ∃ w ∈ ws, j < count w i := by
  induction ws with
  | nil => simp [merged]
  | cons w ws ih =>
    simp only [merged,List.mem_cons]
    constructor
    · intro h
      by_cases p : j < count w i
      · exact ⟨w,.inl rfl,p⟩
      · obtain ⟨v,hv,t⟩ := ih.mp (by omega)
        exact ⟨v,.inr hv,t⟩
    · rintro ⟨v, (rfl|hv), h⟩
      · omega
      · have := ih.mpr ⟨v,hv,h⟩
        omega

/-- Each comparison inspects only the k physical cells of a unary track. -/
def accepted (k : Nat) (ws : List Word) (g : Word) : Prop :=
  Bits k g ∧ ∀ i, i ≤ k → ∀ j, j < k →
    (j < count g i ↔ ∃ w ∈ ws, j < count w i)

theorem unique_counts {k : Nat} {ws : List Word} {g : Word}
    (h : Family k ws) (a : accepted k ws g) (i : Nat) (hi : i ≤ k) :
    count g i = merged ws i := by
  have b := bounded (counts a.1) hi
  have c := bounded (max_valid h) hi
  by_cases r : count g i < merged ws i
  · have x := (a.2 i hi _ (by show count g i < k; omega)).mpr (unary.mp r)
    omega
  by_cases t : merged ws i < count g i
  · have x := unary.mpr ((a.2 i hi _ (by show merged ws i < k; omega)).mp t)
    omega
  omega

theorem accepts {k : Nat} {ws : List Word} (h : Family k ws) :
    accepted k ws (diff (merged ws)) := by
  have v := max_valid h
  refine ⟨diff_bits v, ?_⟩
  intro i hi j _
  rw [recover v hi]
  exact unary

theorem unique_bits {k : Nat} {ws : List Word} {g : Word}
    (h : Family k ws) (a : accepted k ws g) (i : Nat) (hi : i < k) :
    g i = diff (merged ws) i := by
  unfold diff
  rw [← unique_counts h a (i+1) hi, ← unique_counts h a i (by omega), count]
  omega

theorem retained {k : Nat} {ws : List Word} {g w : Word}
    (h : Family k ws) (a : accepted k ws g) (hw : w ∈ ws) (i : Nat) (hi : i ≤ k) :
    count w i ≤ count g i := by
  rw [unique_counts h a i hi]
  by_cases e : merged ws i < count w i
  · have x := unary.mpr ⟨w,hw,e⟩
    omega
  omega

#print axioms max_valid
#print axioms accepts
#print axioms unique_bits
#print axioms retained

end CumulativeRecords

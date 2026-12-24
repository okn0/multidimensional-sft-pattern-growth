import Std

/-! A finite tree with all leaves at height zero. No probabilistic assumptions. -/
namespace TreeProfile

inductive Tree : Nat → Type
  | leaf : Tree 0
  | branch {h : Nat} (w : Nat) (child : Fin w → Tree h) : Tree (h+1)

def total : (w : Nat) → (Fin w → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n (fun i => f (Fin.castSucc i)) + f (Fin.last n)

theorem total_bound (w : Nat) (f : Fin w → Nat) (a b : Nat)
    (p : ∀ i, f i * a ≤ b) : total w f * a ≤ w * b := by
  induction w with
  | zero => simp [total]
  | succ n ih =>
    have g := ih (fun i => f (Fin.castSucc i)) (fun i => p (Fin.castSucc i))
    rw [total,Nat.add_mul,Nat.succ_mul]
    exact Nat.add_le_add g (p _)

theorem total_const (w n : Nat) : total w (fun _ => n) = w*n := by
  induction w with
  | zero => simp [total]
  | succ i ih => rw [total, ih, Nat.succ_mul]

def nodes (k : Nat) {h : Nat} : Tree h → Nat
  | .leaf => 1
  | @Tree.branch j w f =>
    if k=j+1 then 1 else total w (fun i => nodes k (f i))

/-- There are at most Q children, and along each path at most b
nodes of arity greater than six. -/
def within (Q b : Nat) {h : Nat} : Tree h → Prop
  | .leaf => True
  | .branch w f => 0 < w ∧ w ≤ Q ∧
    (if w ≤ 6 then ∀ i, within Q b (f i)
     else 0 < b ∧ ∀ i, within Q (b-1) (f i))

def bound (Q h b : Nat) := 6^(h-b) * Q^(min h b)

theorem small (Q h b : Nat) (hq : 6 ≤ Q) :
    6 * bound Q h b ≤ bound Q (h+1) b := by
  unfold bound
  by_cases p : h < b
  · rw [show h-b=0 by omega,show h+1-b=0 by omega,
        show min h b=h by omega,show min (h+1) b=h+1 by omega,
        Nat.pow_succ]
    simp only [Nat.pow_zero,Nat.one_mul]
    rw [Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ hq
  · rw [show h+1-b=h-b+1 by omega,
        show min h b=b by omega,show min (h+1) b=b by omega,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 6]
    exact Nat.le_refl _

theorem large (Q h b : Nat) : Q * bound Q h b = bound Q (h+1) (b+1) := by
  unfold bound
  rw [show h+1-(b+1)=h-b by omega,
      show min (h+1) (b+1)=min h b + 1 by omega, Nat.pow_succ,
      Nat.mul_comm Q, Nat.mul_assoc]

theorem baseline (Q h b : Nat) (hq : 6 ≤ Q) : 6^h ≤ bound Q h b := by
  induction h with
  | zero => simp [bound]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (small Q j b hq)

theorem layer_bound {Q h b k : Nat} {t : Tree h}
    (hq : 6 ≤ Q) (hk : k ≤ h) (legal : within Q b t) :
    nodes k t * 6^k ≤ bound Q h b := by
  induction t generalizing b with
  | leaf =>
    have : k = 0 := by omega
    simp [this,nodes,bound]
  | @branch j w f ih =>
    rw [nodes]
    by_cases e : k = j+1
    · rw [if_pos e,Nat.one_mul,e]
      exact baseline Q (j+1) b hq
    rw [if_neg e]
    have kl : k ≤ j := by omega
    rw [within] at legal
    obtain ⟨_,q,c⟩ := legal
    by_cases p : w ≤ 6
    · rw [if_pos p] at c
      apply Nat.le_trans (total_bound w _ _ _ (fun i => ih i kl (c i)))
      exact Nat.le_trans (Nat.mul_le_mul_right _ p) (small Q j b hq)
    · rw [if_neg p] at c
      apply Nat.le_trans (total_bound w _ _ _ (fun i => ih i kl (c.2 i)))
      have z := large Q j (b-1)
      rw [show b-1+1=b from Nat.sub_add_cancel c.1] at z
      exact Nat.le_trans (Nat.mul_le_mul_right _ q) (Nat.le_of_eq z)

/-- A legal arity profile for equally branching trees. -/
structure Steps where
  uses : Nat → Nat
  start : uses 0 = 0
  move : ∀ n, uses (n+1) = uses n ∨ uses (n+1) = uses n + 1

theorem Steps.height (s : Steps) (n : Nat) : s.uses n ≤ n := by
  induction n with
  | zero => exact Nat.le_of_eq s.start
  | succ j ih => have := s.move j; omega

def uniform (Q : Nat) (s : Steps) : (h : Nat) → Tree h
  | 0 => .leaf
  | n+1 => .branch (if s.uses (n+1) = s.uses n then 6 else Q)
      (fun _ => uniform Q s n)

theorem uniform_legal (Q : Nat) (s : Steps) (h : Nat) (hq : 6 < Q) :
    within Q (s.uses h) (uniform Q s h) := by
  induction h with
  | zero => trivial
  | succ n ih =>
    have p := s.move n
    rw [uniform,within]
    rcases p with e | e
    · simp only [e,if_true]
      exact ⟨by omega,by omega,fun _ => ih⟩
    · rw [if_neg (by omega : s.uses (n+1) ≠ s.uses n),
          if_neg (by omega : ¬Q ≤ 6),e,Nat.add_sub_cancel]
      exact ⟨by omega,by omega,by omega,fun _ => ih⟩

theorem uniform_sharp (Q : Nat) (s : Steps) (h : Nat) :
    nodes 0 (uniform Q s h) = bound Q h (s.uses h) := by
  induction h with
  | zero => simp [uniform,nodes,bound]
  | succ n ih =>
    rw [uniform,nodes,if_neg (by omega : (0:Nat) ≠ n+1),total_const,ih]
    rcases s.move n with e | e
    · have z := s.height n
      rw [if_pos e,e]
      unfold bound
      rw [show n+1-s.uses n=n-s.uses n+1 by omega,
          show min n (s.uses n)=s.uses n by omega,
          show min (n+1) (s.uses n)=s.uses n by omega,
          Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm 6]
    · rw [if_neg (by omega : s.uses (n+1) ≠ s.uses n),e,large]

/-- A free step at index n is a large split at height n+1 at no charge. -/
def freeCount (free : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => freeCount free n + (free n).toNat

def billed (Q b : Nat) (free : Nat → Bool) {h : Nat} : Tree h → Prop
  | .leaf => True
  | @Tree.branch n w f => 0 < w ∧ w ≤ Q ∧
    (if w ≤ 6 ∨ free n = true then ∀ i, billed Q b free (f i)
     else 0 < b ∧ ∀ i, billed Q (b-1) free (f i))

theorem weaken {Q h b b' : Nat} {t : Tree h} (bb : b ≤ b')
    (a : within Q b t) : within Q b' t := by
  induction t generalizing b b' with
  | leaf => trivial
  | @branch j w f ih =>
    rw [within] at a ⊢
    refine ⟨a.1,a.2.1,?_⟩
    have e := a.2.2
    by_cases p : w ≤ 6
    · rw [if_pos p] at e ⊢
      exact fun i => ih i bb (e i)
    · rw [if_neg p] at e ⊢
      exact ⟨Nat.lt_of_lt_of_le e.1 bb,
        fun i => ih i (Nat.sub_le_sub_right bb 1) (e.2 i)⟩

theorem charge_to_total {Q h b : Nat} {free : Nat → Bool} {t : Tree h}
    (legal : billed Q b free t) : within Q (b + freeCount free h) t := by
  induction t generalizing b with
  | leaf => trivial
  | @branch n w f ih =>
    rw [billed] at legal
    rw [within,freeCount]
    obtain ⟨p,q,a⟩ := legal
    refine ⟨p,q,?_⟩
    by_cases g : w ≤ 6
    · rw [if_pos (Or.inl g)] at a
      rw [if_pos g]
      exact fun i => weaken (by omega) (ih i (a i))
    · rw [if_neg g]
      cases e : free n with
      | true =>
        rw [if_pos (Or.inr e)] at a
        simp only [Bool.toNat_true]
        exact ⟨by omega,fun i => weaken (by omega) (ih i (a i))⟩
      | false =>
        rw [if_neg (by simp [e,g])] at a
        simp only [Bool.toNat_false]
        exact ⟨by omega,fun i => weaken (by omega) (ih i (a.2 i))⟩

theorem weighted_bound {Q h k b : Nat} {free : Nat → Bool} {t : Tree h}
    (hq : 6 ≤ Q) (hk : k ≤ h) (a : billed Q b free t) :
    nodes k t * 6^k ≤ bound Q h (b + freeCount free h) :=
  layer_bound hq hk (charge_to_total a)

structure Plan extends Steps where
  free : Nat → Bool
  fixed : ∀ n, free n = true → uses (n+1) = uses n

def Plan.all (p : Plan) : Steps where
  uses n := p.uses n + freeCount p.free n
  start := by simp [p.start,freeCount]
  move n := by
    rw [freeCount]
    have v := p.move n
    cases e : p.free n with
    | true => have z := p.fixed n e; simp [z,Nat.add_assoc]
    | false => simp only [Bool.toNat_false]; omega

theorem optimal_charge (Q h : Nat) (p : Plan) (hq : 6 < Q) :
    billed Q (p.uses h) p.free (uniform Q p.all h) := by
  induction h with
  | zero => trivial
  | succ n ih =>
    rw [uniform,billed]
    have a : p.all.uses (n+1) =
        p.uses (n+1) + (freeCount p.free n + (p.free n).toNat) :=
      by simp only [Plan.all,freeCount]
    have b : p.all.uses n = p.uses n + freeCount p.free n := rfl
    cases e : p.free n with
    | true =>
      have z := p.fixed n e
      rw [e,Bool.toNat_true] at a
      rw [if_neg (by omega : p.all.uses (n+1) ≠ p.all.uses n),
        if_pos (Or.inr rfl),z]
      exact ⟨by omega,by omega,fun _ => ih⟩
    | false =>
      rw [e,Bool.toNat_false] at a
      rcases p.move n with z | z
      · rw [if_pos (by omega : p.all.uses (n+1) = p.all.uses n),
            if_pos (by simp),z]
        exact ⟨by omega,by omega,fun _ => ih⟩
      · rw [if_neg (by omega : p.all.uses (n+1) ≠ p.all.uses n),
            if_neg (by simp [Nat.not_le.mpr hq]),z,Nat.add_sub_cancel]
        exact ⟨by omega,by omega,by omega,fun _ => ih⟩

def all_subtrees (Q : Nat) (p : Plan) {h : Nat} : Tree h → Prop
  | .leaf => True
  | @Tree.branch n w c =>
    billed Q (p.uses (n+1)) p.free (Tree.branch w c) ∧ ∀ i, all_subtrees Q p (c i)

theorem attained (Q h : Nat) (p : Plan) (hq : 6 < Q) :
    ∃ t : Tree h, all_subtrees Q p t ∧
        nodes 0 t = bound Q h (p.uses h + freeCount p.free h) := by
  refine ⟨uniform Q p.all h,?_,uniform_sharp _ _ _⟩
  induction h with
  | zero => trivial
  | succ n ih =>
    have a := optimal_charge Q (n+1) p hq
    rw [uniform] at a ⊢
    rw [all_subtrees]
    exact ⟨a,fun _ => ih⟩

#print axioms layer_bound
#print axioms uniform_legal
#print axioms uniform_sharp
#print axioms charge_to_total
#print axioms weighted_bound
#print axioms attained

end TreeProfile

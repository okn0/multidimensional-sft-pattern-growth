import ScaledPlacement

/-! Specialize the signed rows of ScaledPlacement to an arbitrary actual
displacement. Repeated coordinates and repeated rows are allowed. -/
namespace CyclicPlacement
open ScaledPlacement ExactPlacement

def rows : List Int → List Int → List (List Int)
  | _, [] => []
  | p, a::v => ((a::v)++p) :: rows (p++[-a]) v

def first (a : Int) (v : List Int) := a :: v.map (fun b => -b)

theorem length_rows (p v : List Int) : (rows p v).length = v.length := by
  induction v generalizing p with
  | nil => rfl
  | cons a v ih => simp [rows,ih]

def Big (d R : Nat) (v : List Int) :=
  v.length=d ∧ ∃ a ∈ v, cost d R < a.natAbs

theorem big_rows (d R : Nat) (p v : List Int) (h : Big d R (v++p)) :
    ∀ w ∈ rows p v, Big d R w := by
  induction v generalizing p with
  | nil => simp [rows]
  | cons a v ih =>
    intro w hw
    rw [rows] at hw
    rcases List.mem_cons.mp hw with eq|e
    · rw [eq]; exact h
    · apply ih _ _ w e
      obtain ⟨l,x,hx,t⟩ := h
      constructor
      · simp at l ⊢; omega
      · rw [List.cons_append] at hx
        rcases List.mem_cons.mp hx with rfl|u
        · exact ⟨-x,by simp,by simpa using t⟩
        · exact ⟨x,by rw [←List.append_assoc]; exact List.mem_append.mpr (Or.inl u),t⟩

theorem big_first (d R : Nat) (a : Int) (v : List Int) (h : Big d R (a::v)) :
    Big d R (first a v) := by
  obtain ⟨l,x,hx,t⟩ := h
  constructor
  · simpa [first] using l
  · rcases List.mem_cons.mp hx with e|e
    · exact ⟨x,by simp [first,e],t⟩
    · exact ⟨-x,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨x,e,rfl⟩)),
        by simpa using t⟩

theorem head_step (a : Int) (v : List Int) :
    nextRow (-1) a (v.map (fun b => -b)) = v ++ [a] := by
  simp [nextRow,List.map_map,Function.comp_def]

theorem tail_step (a : Int) (p v : List Int) :
    nextRow 1 a (v++p) = v++(p++[-a]) := by
  simp [nextRow]

def Tail (R home : Int) : List Int → List Int → List Int → Prop
  | [],[],[] => True
  | a::v,i::o,x::y =>
      Align R i x ∧ Fits R (y.headD home) (x-a) ∧ Tail R home v o y
  | _,_,_ => False

def Feasible (R : Int) (a i x : Int) (v o y : List Int) : Prop :=
  Align R i x ∧ Fits R (y.headD x) (a-x) ∧ Tail R x v o y

theorem tail_path (R : Int) (ps : List (List Int)) (f : List Int → Int → Int)
    (align : ∀ w i, Align R i (f w i))
    (inv : ∀ w a s i j, a::w ∈ ps → nextRow s a w ∈ ps → (s = 1 ∨ s = -1) →
      Fits R (f (nextRow s a w) j) (s*(f (a::w) i-a)))
    (p v o : List Int) (home : Int) (len : o.length=v.length)
    (inside : ∀ w ∈ rows p v, w ∈ ps)
    (endrow : p++v.map (fun b => -b) ∈ ps) :
    ∃ y, y.headD (f (p++v.map (fun b => -b)) home) = f (v++p) (o.headD home) ∧
       Tail R (f (p++v.map (fun b => -b)) home) v o y := by
  induction v generalizing p o with
  | nil =>
    have z : o=[] := List.length_eq_zero_iff.mp len
    exact ⟨[],by simp [z],by simp [z,Tail]⟩
  | cons a v ih =>
    cases o with
    | nil => simp at len
    | cons i o =>
      have head : a::(v++p) ∈ ps := inside _ (by simp [rows])
      have incl : ∀ w ∈ rows (p++[-a]) v, w ∈ ps :=
        fun w e => inside _ (by simp [rows,e])
      have er : p++[-a]++v.map (fun b => -b) ∈ ps := by
        simpa using endrow
      obtain ⟨y,eq,tail⟩ := ih (p++[-a]) o (by simpa using len) incl er
      have next : v++(p++[-a]) ∈ ps := by
        cases v with
        | nil => simpa using er
        | cons z u => exact incl _ (by simp [rows])
      have fit := inv (v++p) a 1 i (o.headD home) head
        (by rw [tail_step]; exact next) (Or.inl rfl)
      rw [tail_step,Int.one_mul,←eq] at fit
      refine ⟨f (a::(v++p)) i :: y,by simp,?_⟩
      rw [Tail]
      exact ⟨align _ _,by simpa using fit,by simpa using tail⟩

/-- For the displacement (a :: v) and the residue vector (i :: o),
the resulting (x :: y) obeys all congruences and all margin inequalities,
including the final edge returning to x. -/
theorem arbitrary_dimension (d R : Nat) (hr : 0<R) (a i : Int) (v o : List Int)
    (len : o.length=v.length) (size : (a::v).length=d)
    (far : ∃ u ∈ (a::v), cost d R < u.natAbs) :
    ∃ x y, Feasible R a i x v o y := by
  let ps := first a v :: rows [a] v
  have dim : (first a v :: rows [a] v).length = d := by
    rw [List.length_cons,length_rows]; exact size
  have bounds : ∀ w ∈ ps, Big d R w := by
    intro w hw
    rcases List.mem_cons.mp hw with eq|e
    · rw [eq]; exact big_first d R a v ⟨size,far⟩
    · apply big_rows d R [a] v _ w e
      constructor
      · simp at size ⊢; omega
      · obtain ⟨u,hu,h⟩ := far
        rcases List.mem_cons.mp hu with hu|hu
        · exact ⟨_,by simp [hu],h⟩
        · exact ⟨_,List.mem_append.mpr (Or.inl hu),h⟩
  obtain ⟨_,f,_,_,align,inv⟩ := placement d R hr ps dim bounds
  have start : first a v ∈ ps := List.mem_cons.mpr (Or.inl rfl)
  have incl : ∀ w ∈ rows [a] v, w ∈ ps := fun w e => List.mem_cons.mpr (Or.inr e)
  obtain ⟨y,eq,tail⟩ := tail_path R ps f align inv [a] v o i len incl start
  have next : v++[a] ∈ ps := by
    cases v with
    | nil => exact start
    | cons x xs => exact incl _ (by simp [rows])
  have fit := inv _ a (-1) i (o.headD i) start
    (by rw [head_step]; exact next) (Or.inr rfl)
  rw [head_step,←eq,Int.neg_mul,Int.one_mul,Int.neg_sub] at fit
  exact ⟨f (first a v) i,y,align _ _,fit,tail⟩

#print axioms big_rows
#print axioms tail_path
#print axioms arbitrary_dimension
end CyclicPlacement

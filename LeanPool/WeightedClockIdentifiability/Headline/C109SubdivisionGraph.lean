/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109MarkPositions
public import LeanPool.WeightedClockIdentifiability.Headline.C109EnergyModel
public import LeanPool.WeightedClockIdentifiability.Headline.C109MarkedChart

/-! The literal Appendix B.2 subdivision is an actual positive controlled
path graph at the next length. The same block formulas serve both carried
halves by reversing the marked edge when it is carried on the left. -/

@[expose] public section

open Matrix C109CycleReduction C109ControlledOrigin C109IsolatedIncidence
open C109MarkPositions C109EnergyModel C109PhysicalReadout
open CXS61.PhysicalResponse CXS61.PositiveResponse

namespace C109SubdivisionGraph

noncomputable section

variable {n : ℕ}

/-- Insert the unique additional coordinate at its ordered position. -/
def insertFin {m : ℕ} (k : Fin (m + 1)) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  Equiv.ofBijective (Sum.elim k.succAbove (fun _ ↦ k)) (by
    constructor
    · intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (Fin.succAbove_right_injective hij)
      · exact (Fin.succAbove_ne _ _ hij).elim
      · exact (Fin.succAbove_ne _ _ hij.symm).elim
      · cases i
        cases j
        rfl
    · intro j
      rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨i,hi⟩
      · exact ⟨.inr (),hj.symm⟩
      · exact ⟨.inl i,hi.symm⟩)

/-- Identify the old hidden vertices and the inserted vertex with the enlarged path. -/
def hidden (i : Path n) : Vertex n ⊕ Unit ≃ Vertex (n + 1) := insertFin (middle i)

/-- The path index of the new, uncarried half of the split edge. -/
def extra (left : Bool) (i : Path n) : Path (n + 1) :=
  if left then i.succ else i.castSucc

/-- Embed the original path indices, skipping the new, uncarried half. -/
def pathMap (left : Bool) (i : Path n) : Path n ↪ Path (n + 1) :=
  Fin.succAboveEmb (extra left i)

/-- Embed the original controls, keeping all three anchors fixed. -/
def edgeMap (left : Bool) (i : Path n) : Control n ↪ Control (n + 1) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (pathMap left i)

/-- Enumerate the enlarged controls by the original ones and the extra split edge. -/
def edges (left : Bool) (i : Path n) : Control n ⊕ Unit ≃ Control (n + 1) :=
  (Equiv.sumAssoc (Fin 3) (Path n) Unit).trans
    (Equiv.sumCongr (Equiv.refl _) (insertFin (extra left i)))

@[simp] theorem hidden_old (i : Path n) (v : Vertex n) :
    hidden i (.inl v) = oldVertex i v := rfl

@[simp] theorem hidden_new (i : Path n) : hidden i (.inr ()) = middle i := rfl

@[simp] theorem edges_old (left : Bool) (i : Path n) (e : Control n) :
    edges left i (.inl e) = edgeMap left i e := by
  cases e <;> rfl

@[simp] theorem edges_new (left : Bool) (i : Path n) :
    edges left i (.inr ()) = path (extra left i) := rfl

/-- The stationary convention is preserved with respect to the original path
orientation even when the local proof uses a reversed marked side. -/
def sign (left : Bool) (i : Path n) (e : Control n) : ℝ :=
  if left ∧ e = path i then -1 else 1

/-- The tail of the split edge in the local orientation. -/
def endpointU (left : Bool) (i : Path n) : Vertex n :=
  if left then i.succ else i.castSucc

/-- The head of the split edge in the local orientation. -/
def endpointV (left : Bool) (i : Path n) : Vertex n :=
  if left then i.castSucc else i.succ

/-- The original forward rate in the local orientation of the split edge. -/
def localA (left : Bool) (i : Path n) (f r : Control n → ℝ) : ℝ :=
  if left then r (path i) else f (path i)

/-- The original reverse rate in the local orientation of the split edge. -/
def localB (left : Bool) (i : Path n) (f r : Control n → ℝ) : ℝ :=
  if left then f (path i) else r (path i)

/-- The exact positive printed rates on the enlarged path, in the displayed
forward direction. The extra control stays at baseline in the carried readings. -/
def forward (left : Bool) (i : Path n) (f : Control n → ℝ) (ε : ℝ) (e : Control (n + 1)) : ℝ :=
  match (edges left i).symm e with
  | .inr _ => if left then ε⁻¹ ^ 2 else ε⁻¹
  | .inl k => if left ∨ k ≠ path i then f k else f k / ε

/-- The reverse rates on the inserted path. -/
def reverse (left : Bool) (i : Path n) (r : Control n → ℝ) (ε : ℝ) (e : Control (n + 1)) : ℝ :=
  match (edges left i).symm e with
  | .inr _ => if left then ε⁻¹ else ε⁻¹ ^ 2
  | .inl k => if left ∧ k = path i then r k / ε else r k

theorem forward_positive (left : Bool) (i : Path n) (f : Control n → ℝ) (ε : ℝ)
    (hf : ∀ e, 0 < f e) (he : 0 < ε) : ∀ e, 0 < forward left i f ε e := by
  intro e
  unfold forward
  rcases (edges left i).symm e with k | u
  · split_ifs <;> positivity [hf k]
  · split_ifs <;> positivity

theorem reverse_positive (left : Bool) (i : Path n) (r : Control n → ℝ) (ε : ℝ)
    (hr : ∀ e, 0 < r e) (he : 0 < ε) : ∀ e, 0 < reverse left i r ε e := by
  intro e
  unfold reverse
  rcases (edges left i).symm e with k | u
  · split_ifs <;> positivity [hr k]
  · split_ifs <;> positivity

@[simp] theorem forward_old (left : Bool) (i : Path n) (f : Control n → ℝ) (ε : ℝ)
    (e : Control n) :
    forward left i f ε (edgeMap left i e) = if left ∨ e ≠ path i then f e else f e / ε := by
  rw [← edges_old,forward,Equiv.symm_apply_apply]

@[simp] theorem reverse_old (left : Bool) (i : Path n) (r : Control n → ℝ) (ε : ℝ)
    (e : Control n) :
    reverse left i r ε (edgeMap left i e) = if left ∧ e = path i then r e / ε else r e := by
  rw [← edges_old,reverse,Equiv.symm_apply_apply]

@[simp] theorem forward_new (left : Bool) (i : Path n) (f : Control n → ℝ) (ε : ℝ) :
    forward left i f ε (path (extra left i)) = if left then ε⁻¹ ^ 2 else ε⁻¹ := by
  rw [← edges_new,forward,Equiv.symm_apply_apply]

@[simp] theorem reverse_new (left : Bool) (i : Path n) (r : Control n → ℝ) (ε : ℝ) :
    reverse left i r ε (path (extra left i)) = if left then ε⁻¹ else ε⁻¹ ^ 2 := by
  rw [← edges_new,reverse,Equiv.symm_apply_apply]

/-- The rooted embedding between old and new physical vertex labelings. -/
def carryVertex (i : Path n) : Fin (n + 4) → Fin (n + 5) :=
  Fin.cases 0 (fun v ↦ (oldVertex i v).succ)

/-- The tail of each controlled edge in the rooted isolated core. -/
def coreTail (n : ℕ) : Control n → Fin (n + 4) := tail (vertexId n)

/-- The head of each controlled edge in the rooted isolated core. -/
def coreHead (n : ℕ) : Control n → Fin (n + 4) := head (vertexId n)

private theorem pathMap_true (i : Path n) : pathMap true i = carryLeft i := rfl
private theorem pathMap_false (i : Path n) : pathMap false i = carryRight i := rfl

/-- Carried labels have the old oriented endpoints even when their ordinal
coordinates have shifted. The retained split edge is the sole exception. -/
theorem tail_carried (left : Bool) (i : Path n) (e : Control n) (he : e ≠ path i) :
    coreTail (n + 1) (edgeMap left i e) = carryVertex i (coreTail n e) := by
  rcases e with e | e
  · fin_cases e
    · rfl
    · rfl
    · change (0 : Vertex (n + 1)).succ = (oldVertex i 0).succ
      rw [oldVertex_zero]
  · have hn : e ≠ i := fun h ↦ he (congrArg path h)
    cases left
    · simp [coreTail,edgeMap,tail,carryVertex,pathMap_false,right_tail i e hn]
    · simp [coreTail,edgeMap,tail,carryVertex,pathMap_true,left_tail]

theorem head_carried (left : Bool) (i : Path n) (e : Control n) (he : e ≠ path i) :
    coreHead (n + 1) (edgeMap left i e) = carryVertex i (coreHead n e) := by
  rcases e with e | e
  · fin_cases e
    · change (0 : Vertex (n + 1)).succ = (oldVertex i 0).succ
      rw [oldVertex_zero]
    · change (Fin.last (n + 3)).succ = (oldVertex i (Fin.last (n + 2))).succ
      rw [oldVertex_last]
    · change (Fin.last (n + 3)).succ = (oldVertex i (Fin.last (n + 2))).succ
      rw [oldVertex_last]
  · have hn : e ≠ i := fun h ↦ he (congrArg path h)
    cases left
    · simp [coreHead,edgeMap,head,carryVertex,pathMap_false,right_head]
    · simp [coreHead,edgeMap,head,carryVertex,pathMap_true,left_head i e hn]

/-- Both local split halves in the original directed path convention. -/
theorem new_endpoints_right (i : Path n) :
    (coreTail (n + 1) (edgeMap false i (path i)) = (middle i).succ ∧
      coreHead (n + 1) (edgeMap false i (path i)) = (oldVertex i i.succ).succ) ∧
    (coreTail (n + 1) (path (extra false i)) = (oldVertex i i.castSucc).succ ∧
      coreHead (n + 1) (path (extra false i)) = (middle i).succ) := by
  simp [coreTail,coreHead,edgeMap,tail,head,extra,pathMap_false,right_old_tail,right_head,
    right_new_tail,middle]

theorem new_endpoints_left (i : Path n) :
    (coreTail (n + 1) (edgeMap true i (path i)) = (oldVertex i i.castSucc).succ ∧
      coreHead (n + 1) (edgeMap true i (path i)) = (middle i).succ) ∧
    (coreTail (n + 1) (path (extra true i)) = (middle i).succ ∧
      coreHead (n + 1) (path (extra true i)) = (oldVertex i i.succ).succ) := by
  simp [coreTail,coreHead,edgeMap,tail,head,extra,pathMap_true,left_tail,left_old_head,
    left_new_head,middle]

end

end C109SubdivisionGraph

end

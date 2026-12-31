/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalProducts
public import LeanPool.BeurlingHelson.FourierWitnessPadding

/-! # Row witnesses for standardized mask histories -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedHistory
open MeasureTheory WeakVarianceCore WeakMeasureCore StrongEntropySelector
open FourierStrongComposition FourierDiagonalCovariance FourierDiagonalMixture
    FourierDiagonalProducts FourierMeasureTransfer
open RelativeSelector RelativeMeasureEntropy FourierActualM10 FourierMaskList FourierWitnessPadding
    FourierAdaptiveCompression FourierRootMixture
open scoped BigOperators

/-- The squared norm of the witness mean of the law `q t` with shifts `s t`. -/
def primitiveValues {α β : Type} [Fintype β]
    (q : α → β → ℝ) (s : α → β → ℝ) : α→ℝ→ℂ :=
  fun t x=>(‖witnessMean (q t) (s t) x‖^2:ℂ)

/-- Witness data for a row: two-level finite laws with diagonal variance bounds whose primitive mask
is the row mask. -/
structure StdRowWitness {α β : Type} [Fintype α] [Fintype β]
    (ν : Measure ℝ) (M lam ε : ℝ) (e : MaskRow)
    (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ) : Prop where
  pnon : ∀ t,0≤p t
  psum : ∑ t,p t=1
  qnon : ∀ t i,0≤q t i
  qsum : ∀ t,∑ i,q t i=1
  primitive : ∀ t,diagBound ν (q t) (fun i=>χ (s t i))
    (varianceWeight (q t) (fun i=>χ (s t i)) (lam/M) ε)
  diag : diagBound ν p (primitiveValues q s)
    (varianceWeight p (primitiveValues q s) (lam/M) ((e.level:ℝ)*ε))
  mask : primitiveMask p q s=e.mask

section History
variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem primitiveValues_eq_center (q : α → β → ℝ) (s : α → β → ℝ) (t : α) :
    vecMean (joint (q t) (fun _=>q t)) (fun st : β×β=>χ (s t st.2-s t st.1))=
      primitiveValues q s t := by
  funext x
  exact witness_square_exact (q t) (s t) x

omit [Fintype α] in
theorem primitiveValues_measurable (q : α → β → ℝ) (s : α → β → ℝ) (t : α) :
    Measurable (primitiveValues q s t) := by
  unfold primitiveValues
  have hm : Measurable (witnessMean (q t) (s t)):=strong_meanM (q t) (fun i=>χ (s t i))
      (fun _=>χ_measurable _)
  exact (Complex.continuous_ofReal.measurable.comp hm.norm).pow_const 2

theorem std_row_raw (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (e : MaskRow) (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ)
    (h : StdRowWitness ν M lam ε e p q s) :
    StdRawWitness ν (lam/M) ((e.level+2:ℝ)*ε) (fun x=>(e.mask x:ℂ)) := by
  let k:=lam/M
  have hk : 0≤k:=div_nonneg hlam hM.le
  let a : α→β×β→ℝ→ℂ:=fun t ij=>χ (s t ij.2-s t ij.1)
  let r : α→β×β→ℝ:=fun t=>joint (q t) (fun _=>q t)
  have hr (t : α) (ij : β×β) : 0≤r t ij:=mul_nonneg (h.qnon _ _) (h.qnon _ _)
  have hrs (t : α) : ∑ ij,r t ij=1:=joint_sum_one _ _ (h.qsum t) (fun _=>h.qsum t)
  have hcenter : (fun t=>vecMean (r t) (a t))=primitiveValues q s:=by
    funext t
    exact primitiveValues_eq_center q s t
  have hPrim (t : α) : diagBound ν (r t) (a t) (diagWeight (r t) (a t) k (2*ε)):=by
    have hh:=h.primitive t
    rw [unit_varianceWeight_eq _ _ _ _ (h.qsum t) (fun _ _=>χ_norm _ _)] at hh
    exact standardized_square_witness ν (q t) (s t) k ε hk hε (h.qnon t) (h.qsum t) hh
  have hBetween : diagBound ν p (fun t=>vecMean (r t) (a t))
      (varianceWeight p (fun t=>vecMean (r t) (a t)) k ((e.level:ℝ)*ε)):=by
    rw [hcenter]
    exact h.diag
  have hh := standardized_raw_mixture ν p r a k (2*ε) ((e.level:ℝ)*ε) hk (by positivity)
      (by positivity)
    h.pnon h.psum hr hrs (fun _ _=>χ_measurable _) (fun _ _ _=>(χ_norm _ _).le) hPrim hBetween
  have heq : 2*ε+(e.level:ℝ)*ε=(e.level+2:ℝ)*ε:=by ring
  rw [heq] at hh
  refine ⟨α×(β×β),inferInstance,flatWeights p q,flatShifts s,
    flatWeights_nonneg p q h.pnon h.qnon,flatWeights_sum p q h.psum h.qsum,?_,hh⟩
  funext x
  rw [primitive_mask_mean,h.mask]

end History

section Pad
variable {α β : Type} [Fintype α] [Fintype β]

theorem variance_padL (p : α → ℝ) (z : α ⊕ β → ℂ) :
    variance (padL p) z=variance p (fun i=>z (Sum.inl i)) := by
  unfold variance cmean
  simp [Fintype.sum_sum_type,padL]

theorem variance_padR (p : β → ℝ) (z : α ⊕ β → ℂ) :
    variance (padR p) z=variance p (fun i=>z (Sum.inr i)) := by
  unfold variance cmean
  simp [Fintype.sum_sum_type,padR]

theorem padL_variance_diagonal {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (p : α → ℝ) (a : α ⊕ β → X → ℂ) (k e : ℝ)
    (h : diagBound ν p (fun t => a (Sum.inl t)) (varianceWeight p (fun t => a (Sum.inl t)) k e)) :
    diagBound ν (padL p) a (varianceWeight (padL p) a k e) := by
  intro f hf hb
  have he : varianceWeight (padL p) a k e=varianceWeight p (fun t=>a (Sum.inl t)) k e:=by
    funext x
    unfold varianceWeight pointVar WeakMeasureCore.pointwiseVariance
    rw [variance_padL]
  rw [variance_padL,he]
  exact h f hf hb

theorem padR_variance_diagonal {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (p : β → ℝ) (a : α ⊕ β → X → ℂ) (k e : ℝ)
    (h : diagBound ν p (fun t => a (Sum.inr t)) (varianceWeight p (fun t => a (Sum.inr t)) k e)) :
    diagBound ν (padR p) a (varianceWeight (padR p) a k e) := by
  intro f hf hb
  have he : varianceWeight (padR p) a k e=varianceWeight p (fun t=>a (Sum.inr t)) k e:=by
    funext x
    unfold varianceWeight pointVar WeakMeasureCore.pointwiseVariance
    rw [variance_padR]
  rw [variance_padR,he]
  exact h f hf hb

end Pad

section PadRow
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem std_row_padL (ν : Measure ℝ) (M lam ε : ℝ) (e : MaskRow)
    (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ) (h : StdRowWitness ν M lam ε e p q s) :
    ∃ P : α⊕γ→ℝ,∃ Q : α⊕γ→β⊕δ→ℝ,∃ Z : α⊕γ→β⊕δ→ℝ,
      StdRowWitness ν M lam ε e P Q Z := by
  classical
  let a0 : α:=Classical.choice (probability_nonempty p h.psum)
  let A : α⊕γ→α:=Sum.elim id (fun _=>a0)
  let P : α⊕γ→ℝ:=padL p
  let Q : α⊕γ→β⊕δ→ℝ:=fun t=>padL (q (A t))
  let Z : α⊕γ→β⊕δ→ℝ:=fun t=>Sum.elim (s (A t)) (fun _=>0)
  have hm (t : α⊕γ) (x : ℝ):witnessMean (Q t) (Z t) x=witnessMean (q (A t)) (s (A t)) x:=
    padL_vecMean (q (A t)) (fun i=>χ (Z t i)) x
  have hinl (t : α) (x : ℝ):witnessMean (Q (Sum.inl t)) (Z (Sum.inl t)) x=witnessMean (q t) (s t)
      x:=hm _ _
  refine ⟨P,Q,Z,⟨padL_nonneg p h.pnon,padL_sum p h.psum,(fun t=>padL_nonneg _ (h.qnon (A t))),
    (fun t=>padL_sum _ (h.qsum (A t))),?_,?_,?_⟩⟩
  · intro t
    exact padL_variance_diagonal ν (q (A t)) (fun i=>χ (Z t i)) _ _ (h.primitive (A t))
  · apply padL_variance_diagonal ν p (primitiveValues Q Z) _ _
    have hh : (fun t=>primitiveValues Q Z (Sum.inl t))=primitiveValues q s:=by
      funext t x
      unfold primitiveValues
      rw [hinl]
    rw [hh]
    exact h.diag
  · funext x
    unfold primitiveMask P
    rw [padL_rmean]
    have hh : (fun t x=>‖witnessMean (Q (Sum.inl t)) (Z (Sum.inl t)) x‖^2)=fun t x=>‖witnessMean
        (q t) (s t) x‖^2:=by
      funext t x
      rw [hinl]
    rw [hh,←show primitiveMask p q s=rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
        from rfl,h.mask]

theorem std_row_padR (ν : Measure ℝ) (M lam ε : ℝ) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ) (h : StdRowWitness ν M lam ε e p q s) :
    ∃ P : α⊕γ→ℝ,∃ Q : α⊕γ→β⊕δ→ℝ,∃ Z : α⊕γ→β⊕δ→ℝ,
      StdRowWitness ν M lam ε e P Q Z := by
  classical
  let a0 : γ:=Classical.choice (probability_nonempty p h.psum)
  let A : α⊕γ→γ:=Sum.elim (fun _=>a0) id
  let P : α⊕γ→ℝ:=padR p
  let Q : α⊕γ→β⊕δ→ℝ:=fun t=>padR (q (A t))
  let Z : α⊕γ→β⊕δ→ℝ:=fun t=>Sum.elim (fun _=>0) (s (A t))
  have hm (t : α⊕γ) (x : ℝ):witnessMean (Q t) (Z t) x=witnessMean (q (A t)) (s (A t)) x:=
    padR_vecMean (q (A t)) (fun i=>χ (Z t i)) x
  have hinr (t : γ) (x : ℝ):witnessMean (Q (Sum.inr t)) (Z (Sum.inr t)) x=witnessMean (q t) (s t)
      x:=hm _ _
  refine ⟨P,Q,Z,⟨padR_nonneg p h.pnon,padR_sum p h.psum,(fun t=>padR_nonneg _ (h.qnon (A t))),
    (fun t=>padR_sum _ (h.qsum (A t))),?_,?_,?_⟩⟩
  · intro t
    exact padR_variance_diagonal ν (q (A t)) (fun i=>χ (Z t i)) _ _ (h.primitive (A t))
  · apply padR_variance_diagonal ν p (primitiveValues Q Z) _ _
    have hh : (fun t=>primitiveValues Q Z (Sum.inr t))=primitiveValues q s:=by
      funext t x
      unfold primitiveValues
      rw [hinr]
    rw [hh]
    exact h.diag
  · funext x
    unfold primitiveMask P
    rw [padR_rmean]
    have hh : (fun t x=>‖witnessMean (Q (Sum.inr t)) (Z (Sum.inr t)) x‖^2)=fun t x=>‖witnessMean
        (q t) (s t) x‖^2:=by
      funext t x
      rw [hinr]
    rw [hh,←show primitiveMask p q s=rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
        from rfl,h.mask]

end PadRow

/-- Every row of `L` has a standardized row witness, all over the same pair of finite index types.
-/
def StdCommonWitnessed (ν : Measure ℝ) (M lam ε : ℝ) (L : List MaskRow) : Prop :=
  ∃ (α β : Type) (fα : Fintype α) (fβ : Fintype β),
    ∀ e∈L,∃ (p : α→ℝ) (q : α→β→ℝ) (s : α→β→ℝ), @StdRowWitness α β fα fβ ν M lam ε e p q s

theorem std_common_empty (ν : Measure ℝ) (M lam ε : ℝ) : StdCommonWitnessed ν M lam ε [] :=
  ⟨Unit,Unit,inferInstance,inferInstance,by simp⟩

theorem std_common_extend {γ δ : Type} [Fintype γ] [Fintype δ]
    (ν : Measure ℝ) (M lam ε : ℝ) (L L' : List MaskRow) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ)
    (hOld : StdCommonWitnessed ν M lam ε L) (hNew : StdRowWitness ν M lam ε e p q s)
    (hMem : ∀ a ∈ L', a ∈ L ∨ a = e) :
    StdCommonWitnessed ν M lam ε L' := by
  obtain ⟨α,β,fα,fβ,hRows⟩:=hOld
  let _ : Fintype α:=fα
  let _ : Fintype β:=fβ
  refine ⟨α⊕γ,β⊕δ,inferInstance,inferInstance,?_⟩
  intro a ha
  rcases hMem a ha with hOldMem|rfl
  · obtain ⟨P,Q,Z,hRow⟩:=hRows a hOldMem
    exact std_row_padL (γ:=γ) (δ:=δ) ν M lam ε a P Q Z hRow
  · exact std_row_padR (α:=α) (β:=β) ν M lam ε _ p q s hNew


end FourierStandardizedHistory

end
end FourierBank

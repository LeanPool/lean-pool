/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Bracket

/-!
# Simultaneous fixed spaces: the initial endpoint

The horizontal Jacobian of the product model is strictly positive on the
fiber of the identity.  We choose the volume form by transporting one
arbitrary horizontal basis to the identity gauge.  No choice of coordinates
on a Grassmannian, and no ordering of the rows, is needed.
-/

@[expose] public section

noncomputable section
namespace IdentitySystem.Fixed
open OAI OAI.KervaireIncidenceCurrent
open Module Matrix ContinuousAlternatingMap

open scoped ContDiff Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- The product of the skew-adjoint tangent spaces of the target matrices. -/
abbrev Sk (K R : ι → Type) :=
  ∀ j, skewAdjoint.submodule ℝ (Mat (K j ⊕ R j))

/-- Assemble the distinguished points in the model fiber from their rowwise gauges. -/
def gauge (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    Frames K R := fun j ↦ (gaugePoint (U j) (V j)).val

omit [Fintype ι] in
lemma gauge_mem (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    gauge U V ∈ unitary (Frames K R) := by
  constructor
  · exact funext fun j ↦ (gaugePoint (U j) (V j)).property.1
  · exact funext fun j ↦ (gaugePoint (U j) (V j)).property.2

lemma initial_smooth :
    ContDiff ℝ ∞ (inc (modelF (K := K) (R := R))) := by
  apply contDiff_inc
  apply contDiff_pi.mpr
  intro j
  have hj : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => q.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (K i)) j).contDiff.comp contDiff_snd
  exact contDiff_diag (K := K j) (L := R j) hj contDiff_const

omit [Fintype ι] in
lemma initial_gauge (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    inc modelF (0, gauge U V) = 1 :=
  funext fun j ↦ model_incidence_gauge 0 (U j) (V j)

omit [Fintype ι] in
lemma initial_fiber (p : unitary (Frames K R)) (hp : inc modelF (0, p.val) = 1) :
    ∃ (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))),
      p.val = gauge U V := by
  choose U V h using fun j ↦ model_fiber_gauge 0 (frameAt p j) (congrFun hp j)
  exact ⟨U, V, funext fun j ↦ congrArg Subtype.val (h j)⟩

/-- The rowwise real linear isomorphism from horizontal to skew target directions at a gauge. -/
def modelEquiv (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    Tangents K R ≃ₗ[ℝ] Sk K R :=
  LinearEquiv.piCongrRight fun j ↦ modelHorizontalEquiv (U j) (V j)

/-- Project each target matrix to its skew-adjoint part. -/
def productSkewPart : Target K R →ₗ[ℝ] Sk K R :=
  LinearMap.piMap fun j ↦ skewPart (I := K j ⊕ R j)

omit [Fintype ι] in
lemma initial_derivative [Finite ι] (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j)))
    (h : Tangents K R) :
    productSkewPart (fderiv ℝ (inc modelF) (0, gauge U V) (0, gauge U V * (dirs h).val)) =
      modelEquiv U V h := by
  let := Fintype.ofFinite ι
  funext j
  let L : (ℝ × Frames K R) →L[ℝ] (ℝ × Alg (K j) (R j)) :=
    (ContinuousLinearMap.fst ℝ ℝ (Frames K R)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ Alg (K i) (R i)) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (Frames K R)))
  let x := ((0 : ℝ), gauge U V)
  let v := ((0 : ℝ), gauge U V * (dirs h).val)
  have h₁ := fderiv_apply (initial_smooth.differentiable (by simp) x) j
  have h₂ := (((contDiff_incidence contDiff_model).differentiable (by simp)
    (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hd : (fderiv ℝ (inc modelF) x v) j =
      fderiv ℝ (incidence model) (L x) (L v) := by
    change ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i ↦ Mat (K i ⊕ R i)) j).comp (fderiv ℝ (inc modelF) x)) v = _
    rw [← h₁]
    change fderiv ℝ (incidence model ∘ L) x v = _
    rw [h₂]
    rfl
  change skewPart ((fderiv ℝ (inc modelF) x v) j) = modelHorizontalEquiv (U j) (V j) (h j)
  rw [hd]
  exact (congrArg (skewPart (I := K j ⊕ R j))
    (fderiv_model_gauge 0 (U j) (V j) (h j))).trans (skewPart_coe _)

variable {n : ℕ}

/-- The basis determines the orientation of the target at the identity. -/
def productVolume (b : Basis (Fin n) ℝ (Tangents K R)) :
    Target K R [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := (b.map (modelEquiv 1 1)).det.compLinearMap productSkewPart
  cont := by
    let c := b.map (modelEquiv 1 1)
    change Continuous (fun v : Fin n → Target K R ↦
      c.det (fun j ↦ productSkewPart (v j)))
    simp only [Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun v : Fin n → Target K R ↦ (c.coord i) (productSkewPart (v j)))
    exact (c.coord i).continuous_of_finiteDimensional.comp
      (productSkewPart.continuous_of_finiteDimensional.comp (continuous_apply j))

/-- Evaluate the basis-determined volume form on the horizontal derivative of the initial map. -/
def initialJacobian (b : Basis (Fin n) ℝ (Tangents K R)) (p : Frames K R) : ℝ :=
  productVolume b (fun i ↦ fderiv ℝ (inc modelF) (0, p) (0, p*(dirs (b i)).val))

lemma continuous_initialJacobian (b : Basis (Fin n) ℝ (Tangents K R)) :
    Continuous (initialJacobian b) := by
  apply (productVolume b).toContinuousMultilinearMap.cont.comp
  apply continuous_pi
  intro i
  exact ((initial_smooth.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_const.prodMk (continuous_id.mul continuous_const))

lemma initialJacobian_gauge (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    initialJacobian b (gauge U V) =
      (b.map (modelEquiv 1 1)).det (fun i ↦ modelEquiv U V (b i)) := by
  change (b.map (modelEquiv 1 1)).det (fun i ↦ productSkewPart
    (fderiv ℝ (inc modelF) (0, gauge U V) (0, gauge U V * (dirs (b i)).val))) = _
  simp only [initial_derivative]

lemma initialJacobian_base (b : Basis (Fin n) ℝ (Tangents K R)) :
    initialJacobian b (gauge 1 1) = 1 := by
  rw [initialJacobian_gauge]
  exact (b.map (modelEquiv 1 1)).det_self

lemma initialJacobian_ne_zero (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    initialJacobian b (gauge U V) ≠ 0 := by
  rw [initialJacobian_gauge]
  exact ((b.map (modelEquiv 1 1)).isUnit_det (b.map (modelEquiv U V))).ne_zero

/-- Continuation is only along the model fiber, whose gauges can be joined
by simultaneous paths of unitary matrices. -/
lemma initialJacobian_pos_gauge (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    0 < initialJacobian b (gauge U V) := by
  choose u hu using fun j ↦ KervaireUnitaryExponential.matrix_exists_smooth_path (U j)
  choose v hv using fun j ↦ KervaireUnitaryExponential.matrix_exists_smooth_path (V j)
  let A (t : ℝ) (j : ι) : unitary (Mat (K j)) := ⟨u j t, (hu j).2.2.2 t⟩
  let B (t : ℝ) (j : ι) : unitary (Mat (R j)) := ⟨v j t, (hv j).2.2.2 t⟩
  let p : ℝ → Frames K R := fun t ↦ gauge (A t) (B t)
  have hc : Continuous p := by
    apply continuous_pi
    intro j
    change Continuous (fun t ↦ ((1 : Mat (K j)), diag (u j t) (v j t), (-1 : Mat (R j))))
    apply continuous_const.prodMk
    apply Continuous.prodMk _ continuous_const
    simp only [diag_eq_corner]
    exact ((in11 (K := K j) (R := R j)).continuous.comp (hu j).1.continuous).add
      ((in22 (K := K j) (R := R j)).continuous.comp (hv j).1.continuous)
  have ha₀ : A 0 = 1 := funext fun j ↦ Subtype.ext (hu j).2.1
  have hb₀ : B 0 = 1 := funext fun j ↦ Subtype.ext (hv j).2.1
  have ha₁ : A 1 = U := funext fun j ↦ Subtype.ext (hu j).2.2.1
  have hb₁ : B 1 = V := funext fun j ↦ Subtype.ext (hv j).2.2.1
  let g (t : ℝ) := initialJacobian b (p t)
  have hg : Continuous g := (continuous_initialJacobian b).comp hc
  have hg₀ : g 0 = 1 := by
    change initialJacobian b (gauge (A 0) (B 0)) = 1
    rw [ha₀, hb₀, initialJacobian_base]
  have hg₁ : g 1 = initialJacobian b (gauge U V) := by
    change initialJacobian b (gauge (A 1) (B 1)) = _
    rw [ha₁, hb₁]
  by_contra hn
  have hle : g 1 ≤ 0 := by rw [hg₁]; exact le_of_not_gt hn
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 from zero_le_one)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hle, by rw [hg₀]; norm_num⟩)
  exact initialJacobian_ne_zero b (A s) (B s) hs

omit [Fintype ι] in
theorem product_model_point :
    ∃ p : unitary (Frames K R), inc modelF (0, p.val) = 1 :=
  ⟨⟨gauge 1 1, gauge_mem 1 1⟩, initial_gauge 1 1⟩

omit [Fintype ι] in
theorem product_model_positive [Finite ι] (b : Basis (Fin n) ℝ (Tangents K R)) :
    ∃ form : Target K R [⋀^Fin n]→L[ℝ] ℝ, ∀ p : unitary (Frames K R),
      inc modelF (0, p.val) = 1 →
      0 < form (fun i ↦ fderiv ℝ (inc modelF) (0, p.val) (0, p.val * (dirs (b i)).val)) := by
  let := Fintype.ofFinite ι
  refine ⟨productVolume b, ?_⟩
  intro p hp
  obtain ⟨U, V, hp'⟩ := initial_fiber p hp
  change 0 < initialJacobian b p.val
  rw [hp']
  exact initialJacobian_pos_gauge b U V

end IdentitySystem.Fixed
end

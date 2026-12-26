/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeHarmonicLinearBlock
public import LeanPool.C173.C173Call34NativeBrightDark
public import LeanPool.C173.C173NativeHomogeneousLikelihood

/-! # The canonical conditional kernel of the actual harmonic state path -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P : Measure Ω}

/-- The actual coordinate of the dark residual as a linear form. -/
def harmonicDarkForm (i : ι) (j : ι) : ℝ :=
  (if j = i then 1 else 0) - (Fintype.card ι : ℝ)⁻¹

omit [Nonempty ι] in
theorem harmonicDarkForm_apply_state (i : ι) (x : ι → ℝ) :
    Call27.linearMode (harmonicDarkForm i) x = x i - (∑ j, x j) / (Fintype.card ι : ℝ) := by
  simp only [Call27.linearMode, harmonicDarkForm, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, div_eq_mul_inv]
  simp [mul_comm]

private theorem harmonicDarkForm_zero_sum (i : ι) : (1 : ι → ℝ) ⬝ᵥ harmonicDarkForm i = 0 := by
  simp [dotProduct, harmonicDarkForm, Finset.sum_sub_distrib]

/-- The canonical conditional law of the full native harmonic graph path
given its literal unweighted observation is translation of its fixed
dark marginal. The equality holds on one observed full-measure set. -/
theorem harmonic_graph_native_conditional_kernel [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let X := path.stateSegment H
    let Q := P.map X
    condDistrib id (Call34.observe (ι := ι) (H := H)) Q =ᵐ[Q.map Call34.observe]
      Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ X)) := by
  let K := harmonicGraphMatrix G α κ
  let X := path.stateSegment H
  let Y := fun w ↦ Call34.observe (X w)
  let Z := fun w ↦ Call34.darkProject (X w)
  let Tag := Horizon (H : ℝ) ⊕ (Horizon (H : ℝ) × ι)
  let form : Tag → ι → ℝ := Sum.elim (fun _ ↦ 1) (fun j ↦ harmonicDarkForm j.2)
  let date : Tag → Horizon (H : ℝ) := Sum.elim id Prod.fst
  let native : Tag → Ω → ℝ :=
    Sum.elim (fun t w ↦ Y w t) (fun j : Horizon (H : ℝ) × ι ↦ fun w ↦ Z w j.1 j.2)
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.2 hH
  have hPos := harmonicGraphMatrix_posDef G hα hκ
  have hBind : ∀ᵐ w ∂P, ∀ j : Tag,
      native j w = Call27.linearMode (form j) (path.state (date j).val w) := by
    filter_upwards [path.stateSegment_ae_extend hHp] with w hw
    have he (s : Horizon (H : ℝ)) : X w s = path.state s.val w := by
      have he' := hw s.val s.property
      rwa [Pathwise.extendPath, projIcc_of_mem hHp.le s.property] at he'
    intro j
    cases j with
    | inl t =>
      change (∑ i, X w t i) = Call27.linearMode 1 (path.state t.val w)
      simp only [he, Call27.linearMode, Pi.one_apply, one_mul]
    | inr k =>
      change X w k.1 k.2 - (∑ i, X w k.1 i) / (Fintype.card ι : ℝ) =
        Call27.linearMode (harmonicDarkForm k.2) (path.state k.1.val w)
      rw [he, harmonicDarkForm_apply_state]
  have hG : IsGaussianProcess native P := by
    constructor
    intro I
    have hF := native_harmonic_linear_block K hPos hT path hind hH
      (fun j : I ↦ form j.val) (fun j : I ↦ (date j.val).val) (fun j : I ↦ (date j.val).property)
    refine hF.congr ?_
    filter_upwards [hBind] with w hw
    ext j
    exact (hw j.val).symm
  have hOne : K *ᵥ (1 : ι → ℝ) = α • 1 := by
    ext i
    simpa [K, mulVec, dotProduct] using harmonicGraphMatrix_row G α κ i
  have hC (s t : Horizon (H : ℝ)) (i : ι) :
      cov[fun w ↦ Y w s, fun w ↦ Z w t i; P] = 0 := by
    let U := fun w ↦ Call27.linearMode 1 (path.state s.val w)
    let V := fun w ↦ Call27.linearMode (harmonicDarkForm i) (path.state t.val w)
    have hU : (fun w ↦ Y w s) =ᵐ[P] U := by
      filter_upwards [hBind] with w hw using hw (Sum.inl s)
    have hV : (fun w ↦ Z w t i) =ᵐ[P] V := by
      filter_upwards [hBind] with w hw using hw (Sum.inr (t,i))
    have h := native_harmonic_eigen_linear_covariance K hPos hT path hind hH
      (1 : ι → ℝ) (harmonicDarkForm i) hα hOne s.property t.property
    rw [harmonicDarkForm_zero_sum, mul_zero] at h
    change cov[U, V; P] = 0 at h
    calc
      _ = cov[U, V; P] := by
        simp only [covariance, integral_congr_ae hU, integral_congr_ae hV]
        apply integral_congr_ae
        filter_upwards [hU,hV] with w hwu hwv
        rw [hwu, hwv]
      _ = 0 := h
  exact Call34.nativeState_condDistrib_of_blocks (path.stateSegment_aemeasurable hHp) hG hC

/-- The verified native Eq. (19) observed density, now expressed using the
fixed dark harmonic path law shifted by the actual observation. -/
theorem homogeneous_graph_observed_likelihood_shifted {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ u T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H) :
    let X := path.stateSegment H
    let Q := P.map X
    let D := P.map (Call34.darkProject ∘ X)
    let r := fun x ↦ ENNReal.ofReal
      (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u x)
    (P'.map (target.stateSegment H)).map Call34.observe =
      (Q.map Call34.observe).withDensity (fun y ↦ ∫⁻ x, r x ∂Call34.shiftedDarkKernel D y) := by
  dsimp only
  have h := homogeneous_graph_observed_likelihood G hα hκ hu hT path target hH
  refine h.trans (withDensity_congr_ae ?_)
  filter_upwards [harmonic_graph_native_conditional_kernel G hα hκ hT path hind hH] with y hy
  exact congrArg (fun μ : Measure (StatePath ι H) ↦ ∫⁻ x,
    ENNReal.ofReal (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u x)
      ∂μ) hy

end
end C173

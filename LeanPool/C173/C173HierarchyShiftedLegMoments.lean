/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyGlobalDark
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Centered arbitrary physical row evaluations on the actual native
regular-graph harmonic path. -/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace C173.Hierarchy
open RootDensity (harmonicGraphMatrix)

variable {U Ω : Type} [Fintype U] [DecidableEq U] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual centered L² law of an arbitrary fixed matrix row applied
to the native harmonic state at a physical date. -/
theorem native_regular_matrix_row_centered (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (M : Matrix U U ℝ) (i : U) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    MemLp (fun w ↦ (M *ᵥ path.state t w) i) 2 P ∧
      (∫ w, (M *ᵥ path.state t w) i ∂P) = 0 := by
  let K := harmonicGraphMatrix G α κ
  let hK := RootDensity.harmonicGraphMatrix_posDef G hα hκ
  let W := (adjacency_hermitian G).eigenvectorUnitary
  let v := adjacencyMode G
  let rate (j : U) := hierarchyRate α κ d ((adjacency_hermitian G).eigenvalues j)
  have he (j : U) : K *ᵥ v j = rate j • v j := adjacencyMode_stiffness_eigen G hd α κ j
  have hr (j : U) : 0 < rate j := adjacencyMode_rate_pos G hd hα hκ j
  have hm (j : U) : (∫ w, Call27.linearMode (v j) (path.state t w) ∂P) = 0 := by
    obtain ⟨hS, hs⟩ := native_harmonic_mode_law_and_covariance K hK hT path hind hH
      (fun _ : Bool ↦ v j) (fun _ ↦ rate j) (fun _ ↦ t)
      (fun _ ↦ he j) (fun _ ↦ hr j) (fun _ ↦ ht)
    let f := EuclideanSpace.proj (𝕜 := ℝ) true
    have hf := hs.integral_comp f.continuous.aestronglyMeasurable
    have hP := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ Bool)) (i := true) hS
    have hp := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ Bool)
      (harmonicModeCovariance T (fun _ : Bool ↦ v j) (fun _ ↦ rate j) (fun _ ↦ t)))
      hP.measurable.aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ) _)
    rw [hP.map_eq] at hp
    simp only [id_eq, integral_id_gaussianReal, WithLp.ofLp_zero, Pi.zero_apply] at hp
    exact hf.trans hp.symm
  have hL (j : U) : MemLp (fun w ↦ Call27.linearMode (v j) (path.state t w)) 2 P :=
    ((native_harmonic_linear_block K hK hT path hind hH v (fun _ ↦ t) (fun _ ↦ ht)).eval
      j).memLp_two
  have hExpand (x : U → ℝ) : (M *ᵥ x) i =
      ∑ j, (M * (↑W : Matrix U U ℝ)) i j * Call27.linearMode (v j) x := by
    let Y := fun j ↦ Call27.linearMode (v j) x
    have hmode : Y = (star (↑W : Matrix U U ℝ)) *ᵥ x := by
      funext j
      simp only [Y, Call27.linearMode, Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, star_trivial, W,
        Matrix.IsHermitian.eigenvectorUnitary_apply, v, adjacencyMode]
    have hW : (↑W : Matrix U U ℝ) * star (↑W : Matrix U U ℝ) = 1 :=
      Unitary.mul_star_self_of_mem W.property
    have hres : (↑W : Matrix U U ℝ) *ᵥ Y = x := by
      rw [hmode, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    change (M *ᵥ x) i = ∑ j, (M * (↑W : Matrix U U ℝ)) i j * Y j
    conv_lhs => rw [← hres]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [hExpand]
  constructor
  · exact memLp_finsetSum _ (fun j _ ↦ (hL j).const_mul _)
  · rw [integral_finsetSum _ (fun j _ ↦ ((hL j).const_mul _).integrable (by norm_num))]
    simp only [integral_const_mul, hm, mul_zero, Finset.sum_const_zero]

end C173.Hierarchy

namespace C173.Hierarchy
open Pathwise
open RootDensity (harmonicGraphMatrix)

variable {U Ω : Type} [Fintype U] [DecidableEq U]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal transformed spatial row evaluated at its original clock and
site. The transformation acts on the state, not on the label assignment. -/
def eq24Legs {H : ℝ} {L : Type} (K : Matrix U U ℝ)
    (a : L → ℕ) (i : L → U) (t : L → Horizon H) :
    StatePath U H → L → ℝ :=
  nativePathLegs (fun p ↦ (K ^ (a p)) (i p)) t

private theorem eq24Leg_measurable {H : ℝ} {L : Type} (K : Matrix U U ℝ)
    (a : L → ℕ) (i : L → U) (t : L → Horizon H) (p : L) :
    Measurable (fun x ↦ eq24Legs K a i t x p) := by
  change Measurable (fun x : StatePath U H ↦ Call27.linearMode
    ((K ^ (a p)) (i p)) (x (t p)))
  have h : Measurable (Call27.linearMode ((K ^ (a p)) (i p))) :=
    Finset.univ.measurable_fun_sum fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  exact h.comp (ContinuousMap.measurable_eval (t p))

private theorem stiffness_constant_pow (G : SimpleGraph U) [DecidableRel G.Adj]
    (α κ z : ℝ) (n : ℕ) :
    (harmonicGraphMatrix G α κ) ^ n *ᵥ (fun _ ↦ z) = fun _ ↦ α ^ n * z := by
  have hb (z : ℝ) : harmonicGraphMatrix G α κ *ᵥ (fun _ ↦ z) = fun _ ↦ α * z := by
    funext i
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
      RootDensity.harmonicGraphMatrix_row]
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, hn, hb]
    funext i
    rw [pow_succ']
    ring

private theorem covariance_congr_shift_ae {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f f' g g' : A → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    cov[f, g; μ] = cov[f', g'; μ] := by
  unfold ProbabilityTheory.covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

/-- Native conditional means and transformed dark covariances for the
actual shifted kernel. No mean, covariance, Brownian replacement, or
new dark Gaussian is provided by the caller. -/
theorem native_eq24_shifted_leg_moments (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) {L : Type} (a : L → ℕ) (i : L → U)
    (t : L → Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let V := eq24Legs (harmonicGraphMatrix G α κ) a i t
    (∀ p, (∫ x, V x p ∂μ) = α ^ (a p) * (y (t p)/(Fintype.card U : ℝ))) ∧
    (∀ p q, cov[fun x ↦ V x p, fun x ↦ V x q; μ] =
      (hierarchyDark U *
        (adjacency_hermitian G).cfc
          (hierarchySpectralKernel α κ T d (a p) (a q) (t p).val (t q).val) *
        (hierarchyDark U).transpose) (i p) (i q)) := by
  let K := harmonicGraphMatrix G α κ
  let X := path.stateSegment H
  let D := Call34.darkProject (ι := U) (H := (H : ℝ)) ∘ X
  let V := eq24Legs K a i t
  let lift := Call34.brightLift (ι := U) y
  let W (w : Ω) := D w + lift
  let Z (p : L) (w : Ω) := ((K ^ (a p) * hierarchyDark U) *ᵥ path.state (t p).val w) (i p)
  let m (p : L) := α ^ (a p) * (y (t p)/(Fintype.card U : ℝ))
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hProj : Continuous (Call34.darkProject (ι := U) (H := (H : ℝ))) := by
    have hlift : Continuous (Call34.brightLift (ι := U) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    have hobs : Continuous (Call34.observe (ι := U) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    exact continuous_id.sub (hlift.comp hobs)
  have hD : AEMeasurable D P := hProj.measurable.comp_aemeasurable
    (path.stateSegment_aemeasurable hHp)
  have hAdd : Measurable (fun z : StatePath U H ↦ z + lift) := measurable_id.add_const _
  have hW : AEMeasurable W P := hAdd.comp_aemeasurable hD
  let _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD).2
    inferInstance
  have hμ : Call34.shiftedDarkKernel (P.map D) y = P.map W := by
    rw [Call34.shiftedDarkKernel_apply, AEMeasurable.map_map_of_aemeasurable hAdd.aemeasurable hD]
    rfl
  have hV (p : L) : Measurable (fun x ↦ V x p) := eq24Leg_measurable K a i t p
  have hRep (p : L) : (fun w ↦ V (W w) p) =ᵐ[P] fun w ↦ Z p w + m p := by
    filter_upwards [path.stateSegment_ae_extend hHp] with w hw
    have he := hw (t p).val (t p).property
    simp only [extendPath, projIcc_of_mem hHp.le (t p).property] at he
    have hdark : (D w) (t p) = hierarchyDark U *ᵥ path.state (t p).val w := by
      funext j
      let : Nonempty U := ⟨j⟩
      change X w (t p) j - (∑ k, X w (t p) k) / (Fintype.card U : ℝ) = _
      rw [show X w (t p) = path.state (t p).val w from he, hierarchyDark_apply]
    have hb : lift (t p) = fun _ ↦ y (t p)/(Fintype.card U : ℝ) := rfl
    change (K ^ (a p) *ᵥ ((D w) (t p) + lift (t p))) (i p) = Z p w + m p
    rw [hdark, hb, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec,
      stiffness_constant_pow G α κ]
  have hz (p : L) : MemLp (Z p) 2 P ∧ (∫ w, Z p w ∂P) = 0 :=
    native_regular_matrix_row_centered G hd hα hκ hT path hind hH (K ^ (a p) * hierarchyDark
      U) (i p) (t p).property
  change (∀ p, (∫ x, V x p ∂Call34.shiftedDarkKernel (P.map D) y) = m p) ∧
    (∀ p q, cov[fun x ↦ V x p, fun x ↦ V x q; Call34.shiftedDarkKernel (P.map D) y] = _)
  rw [hμ]
  constructor
  · intro p
    rw [integral_map hW (hV p).aestronglyMeasurable, integral_congr_ae (hRep p),
      integral_add ((hz p).1.integrable (by norm_num)) (integrable_const _), (hz p).2]
    simp
  · intro p q
    rw [covariance_map_fun (hV p).aestronglyMeasurable (hV q).aestronglyMeasurable hW,
      covariance_congr_shift_ae (hRep p) (hRep q),
      covariance_add_const_left ((hz p).1.integrable (by norm_num)),
      covariance_add_const_right ((hz q).1.integrable (by norm_num))]
    have hzForm (l : L) : Z l = fun w ↦
        (hierarchyDark U *ᵥ (K ^ (a l) *ᵥ path.state (t l).val w)) (i l) := by
      funext w
      let : Nonempty U := ⟨i l⟩
      change ((K ^ (a l) * hierarchyDark U) *ᵥ path.state (t l).val w) (i l) = _
      rw [← dark_mul_stiffness_pow G hd α κ (a l), ← Matrix.mulVec_mulVec]
    change cov[Z p, Z q; P] = _
    rw [hzForm, hzForm]
    exact native_regular_modal_covariance G hd hα hκ hT path hind hH
      (hierarchyDark U) (hierarchyDark U) (a p) (a q) (i p) (i q) (t p).property (t q).property

end C173.Hierarchy

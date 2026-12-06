/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Full.ScalarMoment
public import LeanPool.C182DirectionalRank.C182Rank.ExteriorGram
public import LeanPool.C182DirectionalRank.C182Rank.CanonicalSectorFeatures

/-! Literal untagged Fourier kernel of one finite-volume band on a physical
observation region. R, if desired, is absorbed into the supplied bandwidth. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap C182Fredholm C182Rank U22P
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182Full
/-- A site in the untagged model with `d + 1` Euclidean coordinates and one real coordinate. -/
abbrev Site (d : ℕ) := TensorSpace (d+1) × ℝ
/-- Fourier kernel integrating the plane wave for `x - y` over the charted band. -/
def scalarK {d : ℕ} (Ω : Set (Site d)) (x y : Site d) : ℂ :=
  ∫ ξ in chartBand Ω, Complex.exp (((2*Real.pi*⟪ξ,
      WithLp.toLp 2 x - WithLp.toLp 2 y⟫_ℝ : ℝ) : ℂ)*Complex.I)
/-- Evaluation vector at `x` for the untagged finite-volume Fourier band. -/
def scalarE {d : ℕ} {Ω : Set (Site d)} (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) (x : Site
    d) :=
  sectorEvaluation ho fo (WithLp.toLp 2 x)
theorem scalarK_cont {d : ℕ} {Ω : Set (Site d)} (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) :
    Continuous (fun z : Site d × Site d => scalarK Ω z.1 z.2) := by
  let : IsFiniteMeasure ((volume : Measure (capChart d)).restrict (chartBand Ω)) :=
    isFiniteMeasure_restrict.mpr (chartBand_finite ho fo).ne
  unfold scalarK
  apply continuous_of_dominated (bound:=fun _=>1)
  · intro z; exact (by fun_prop : Continuous (fun ξ : capChart d => Complex.exp
      (((2*Real.pi*⟪ξ, WithLp.toLp 2 z.1-WithLp.toLp 2 z.2⟫_ℝ : ℝ) :
          ℂ)*Complex.I))).aestronglyMeasurable
  · intro _;exact Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop
theorem scalarE_cont {d : ℕ} {Ω : Set (Site d)} (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) :
    Continuous (scalarE ho fo) := by
  let E := scalarE ho fo
  let K (z : Site d × Site d) := scalarK Ω z.1 z.2
  have kc : Continuous K := scalarK_cont ho fo
  have hek (x y) : ⟪E x,E y⟫_ℂ = K (x,y) := sectorEvaluation_inner ho fo _ _
  refine continuous_iff_continuousAt.mpr fun c => ?_
  have nd (x : Site d) : ‖E x-E c‖ = Real.sqrt ((K (x,x)).re - 2*(K (x,c)).re + (K (c,c)).re) := by
    rw [← Real.sqrt_sq (norm_nonneg (E x-E c)), @norm_sub_sq ℂ]
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), hek];congr 1
  have cont : Continuous (fun x : Site d => ‖E x-E c‖) := by simp only [nd];fun_prop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero] using (cont.continuousAt (x:=c)).tendsto
theorem scalar_gram_entry {d : ℕ} {Ω : Set (Site d)} (ho : MeasurableSet Ω) (fo : capMeasure d Ω <
    ⊤)
    (A : Set (Site d)) (v w : pocketSector d Ω) :
    (∫ x, ⟪v,scalarE ho fo x⟫_ℂ * conj ⟪w,scalarE ho fo x⟫_ℂ ∂(capMeasure d).restrict A)
    = ⟪v, gram (exteriorRestriction d Ω A) w⟫_ℂ := by
  let T := exteriorRestriction d Ω A
  change _ = ⟪v,adjoint T (T w)⟫_ℂ
  rw [adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrictL2_rep (capMeasure d) A v.val, restrictL2_rep (capMeasure d) A w.val,
    ae_restrict_of_ae (sectorEvaluation_inner_ae ho fo
        v),ae_restrict_of_ae (sectorEvaluation_inner_ae ho fo w)] with x hv hw ev ew
  change _ = ⟪restrictL2 (capMeasure d) A v.val x,restrictL2 (capMeasure d) A w.val x⟫_ℂ
  rw [hv,hw,ev,ew,RCLike.inner_apply'];simp [scalarE,inner_conj_symm]
theorem scalar_fourier_count_cylinder {d : ℕ} {Ω A : Set (Site d)} (ho : MeasurableSet Ω)
    (fo : capMeasure d Ω < ⊤) (fa : capMeasure d A < ⊤) {I : Type*} [DecidableEq I]
    (b : HilbertBasis I ℂ (pocketSector d Ω)) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (law : FactorialLaw ((capMeasure d).restrict A) (scalarK Ω) ρ) :
    Tendsto (fun s : Finset I => (compression (ContinuousLinearMap.id ℂ _-gram
        (exteriorRestriction d Ω A)) b s).det.re)
      atTop (𝓝 (ρ.real {0})) := by
  let : IsFiniteMeasure ((capMeasure d).restrict A) := isFiniteMeasure_restrict.mpr fa.ne
  have eq : featureKernel (scalarE ho fo) = scalarK Ω :=
    funext fun x => funext fun y => sectorEvaluation_inner ho fo _ _
  exact scalar_feature_hole _ _ (scalarE_cont ho fo) (fun x=>(sectorEvaluation_norm_sq ho fo _).le)
    _ (scalar_gram_entry ho fo A) b ρ (eq.symm ▸ law)
end C182Full

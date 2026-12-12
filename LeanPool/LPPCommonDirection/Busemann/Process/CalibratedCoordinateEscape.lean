/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.CalibratedConfinement
public import LeanPool.LPPCommonDirection.Busemann.Process.LatticeCocycleTriangleShape
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Process.RecoveringCocycleSupport
public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeSupportGaps
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceContactInterval
public import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointSequenceBounds
public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateAllStarts
public import LeanPool.LPPCommonDirection.Martin2004.Statements.ShapeFacts
public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape
import LeanPool.LPPCommonDirection.Busemann.Probability.CocycleIntegrability
import LeanPool.LPPCommonDirection.Martin2004.Frozen.Martin.Shape
import LeanPool.LPPCommonDirection.Martin2004.Shape.MartinShapeExpectedRate
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentLowerTail
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentTail
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.NonconstantVariance
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.SqrtTailMoments
import Mathlib.Tactic

/-!
# Coordinate escape for calibrated endpoints

Under the moment and nondegeneracy assumptions, both coordinates of every calibrated endpoint
family tend to infinity on one common event. The proof combines Theorem 4.3 of
arXiv:1510.00860v1 with the random supporting drift in Lemma 4.5(a) of arXiv:1810.03580v3.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.Busemann

/-- Under the iid nonpoint-mass absolute-moment assumptions, every calibrated
finite-path family has both signed endpoint coordinates diverging. The
almost-sure event is fixed before the start, endpoints, or paths are chosen.
arXiv:1510.00860v1, Theorem 4.3 and Appendix A (A.6); the random support
step is arXiv:1810.03580v3, Lemma 4.5(a). -/
theorem ae_calibrated_endpoints_tendsto_coordinates_of_action
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → Environment)
    (hzero : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hShift : ∀ z, MeasurePreserving (T z) P P)
    (hWeightsMeas : Measurable weights)
    (hMarginal : P.map weights = environmentLaw μ)
    (hWeightsShift : ∀ z x ω, weights (T z ω) x = weights ω (z + x))
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hRec : recoversWeightMapAE P weights B)
    (hInt₁ : Integrable (B 0 (1, 0)) P)
    (hInt₂ : Integrable (B 0 (0, 1)) P) :
    ∀ᵐ ω ∂P, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
          B ((p n).vertex k.castSucc) ((p n).vertex k.succ) ω =
            weights ω ((p n).vertex k.castSucc)) →
        Tendsto (fun n => x.1 + ((d n).1 : ℤ)) atTop atTop ∧
        Tendsto (fun n => x.2 + ((d n).2 : ℤ)) atTop atTop := by
  classical
  -- The absolute moment supplies both Martin tails and the unique shape.
  let momentOrder : ℝ := Classical.choose hmoment
  have hMomentSpec := Classical.choose_spec hmoment
  have hOrder : 2 < momentOrder := by
    simpa only [momentOrder] using hMomentSpec.1
  have hMoment :
      (∫⁻ t, ENNReal.ofReal (|t| ^ momentOrder) ∂μ) < ∞ := by
    simpa only [momentOrder] using hMomentSpec.2
  have hPositive :=
    ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment
      μ hOrder hMoment
  have hNegative :=
    ProbabilityBasics.integrated_sqrt_lower_tail_lt_top_of_absolute_moment
      μ hOrder hMoment
  obtain ⟨g, hgShape, _⟩ :=
    LPPDifferentiability.exists_unique_shape_martin μ hNegative hPositive.2
  have hg : IsExpectedRateShape μ g :=
    LPPDifferentiability.Martin.martin_shape_tendsto_expected_rate
      μ hNegative hPositive.2 g hgShape
  -- Nonpoint-mass gives the positive variance in assumption (2.1) of arXiv:1810.03580v3.
  -- This supplies the nondegeneracy assumption for Lemma 4.5(a).
  have hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ t ∂μ, t = c :=
    (LPPStatements.notAPointMass_iff_not_ae_const μ).mp hμ
  have hSecondMoment :=
    LPPDifferentiability.sqrt_tail_integrable_sq μ hNegative hPositive.2
  have hVariance :=
    ProbabilityBasics.integral_centered_sq_pos_of_not_ae_const
      μ hSecondMoment hnonconstant
  -- Two integrable origin edges control every signed cocycle increment.
  have hInt : ∀ x y : Lattice, Integrable (B x y) P :=
    integrable_cocycle_of_integrable_origin_edges
      P T B hShift hB hInt₁ hInt₂
  -- The unique shape supplies continuity, homogeneity and concavity.
  have hGeometry := expected_rate_shape_geometry_of_absolute_moment
    μ g hmoment hg
  have hHom : ∀ (c : ℝ≥0) (z : Quadrant),
      g (c • z) = (c : ℝ) * g z := by
    intro c z
    change g (c * z.1, c * z.2) = (c : ℝ) * g z
    exact hGeometry.2.1 c z
  have hConc : ∀ (x y : Quadrant) (a b : ℝ≥0), a + b = 1 →
      (a : ℝ) * g x + (b : ℝ) * g y ≤ g (a • x + b • y) := by
    intro x y a b hab
    change (a : ℝ) * g x + (b : ℝ) * g y ≤
      g (a * x.1 + b * y.1, a * x.2 + b * y.2)
    exact hGeometry.2.2 x y a b hab
  -- Use conditional edge means on the original full-action invariant sigma algebra.
  let mΩ0 : MeasurableSpace Ω := inferInstance
  let I : MeasurableSpace Ω := @latticeInvariantSigma Ω mΩ0 T
  let : MeasurableSpace Ω := mΩ0
  have hI : I ≤ mΩ0 :=
    (iInf_le (fun z : Lattice => @MeasurableSpace.invariants Ω mΩ0 (T z))
      (0 : Lattice)).trans (MeasurableSpace.invariants_le (T 0))
  let : IsFiniteMeasure (P.trim hI) := inferInstance
  let : SigmaFinite (P.trim hI) := inferInstance
  let u : Fin 2 → Ω → ℝ := fun i => P[B 0 (finiteEdgeStep i) | I]
  let Δ : ℕ → Finset Lattice := fun n => insert 0
    (((Finset.Icc (0 : ℤ) (n : ℤ)).product
      (Finset.Icc (0 : ℤ) (n : ℤ))).filter
        (fun v => v.1 + v.2 ≤ (n : ℤ)))
  -- The action triangle estimate controls all origin increments at once.
  have hTriangleRaw := ae_uniform_recovering_cocycle_triangle_shape_of_action
    μ hmoment P T weights hWeightsMeas hMarginal hzero hadd hShift B hB hInt hRec
  change ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
    (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _)
      (fun v => |B 0 v ω -
        (u 0 ω * (v.1 : ℝ) + u 1 ω * (v.2 : ℝ))|) / (n : ℝ))
      atTop (𝓝 0) at hTriangleRaw
  have hTriangle := hTriangleRaw
  -- Lemma 4.5(a) of arXiv:1810.03580v3 gives support for the random conditional drift,
  -- not its mean.
  have hJR :=
    recovering_cocycle_support_and_invariant_tilt Ω P μ T weights B g
      hzero (fun z w ω => (hadd z w ω).symm) hShift hWeightsMeas hMarginal hWeightsShift
      hmoment hVariance hg hB hRec hInt₁ hInt₂
  have hSupport : ∀ᵐ ω ∂P, ∃ ξ : InteriorDirection,
      (u 0 ω, u 1 ω) ∈ quadrantSuperdifferential g ξ.1 := by
    filter_upwards [hJR.1] with ω hω
    obtain ⟨ξ, hξ⟩ := hω
    refine ⟨ξ, ?_⟩
    have hpair :
        -(-P[B 0 (1, 0) | latticeInvariantSigma T] ω,
          -P[B 0 (0, 1) | latticeInvariantSigma T] ω) =
          (P[B 0 (1, 0) | latticeInvariantSigma T] ω,
            P[B 0 (0, 1) | latticeInvariantSigma T] ω) := by
      ext <;> simp
    rw [hpair] at hξ
    change (P[B 0 (1, 0) | I] ω, P[B 0 (0, 1) | I] ω) ∈
      quadrantSuperdifferential g ξ.1
    exact hξ
  -- The all-start passage-shape event transfers through the weight factor.
  have hShapeEnv := LPP.ae_normalized_passage_shape_all_starts
    μ hNegative hPositive.2 g hg
  have hWeightPreserving : MeasurePreserving weights P (environmentLaw μ) :=
    ⟨hWeightsMeas, hMarginal⟩
  have hShape := hWeightPreserving.quasiMeasurePreserving.ae hShapeEnv
  -- Pull both origin estimates back to every signed start before choosing paths.
  have hTriangleAll : ∀ᵐ ω ∂P, ∀ x : Lattice,
      Tendsto (fun n : ℕ =>
        (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _)
          (fun v => |B 0 v (T x ω) -
            (u 0 (T x ω) * (v.1 : ℝ) + u 1 (T x ω) * (v.2 : ℝ))|) /
            (n : ℝ)) atTop (𝓝 0) := by
    apply ae_all_iff.mpr
    intro x
    exact (hShift x).quasiMeasurePreserving.ae hTriangle
  have hSupportAll : ∀ᵐ ω ∂P, ∀ x : Lattice,
      ∃ ξ : InteriorDirection,
        (u 0 (T x ω), u 1 (T x ω)) ∈ quadrantSuperdifferential g ξ.1 := by
    apply ae_all_iff.mpr
    intro x
    exact (hShift x).quasiMeasurePreserving.ae hSupport
  have hCov : ∀ᵐ ω ∂P, ∀ x v : Lattice,
      B x (x + v) ω = B 0 v (T x ω) := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro v
    simpa only [zero_add, add_comm v x] using hB.2.1 0 v x
  -- One common sample event precedes all starts and all path families.
  filter_upwards [hShape, hTriangleAll, hSupportAll, hCov, hB.2.2, hRec]
    with ω hShapeω hTriangleω hSupportω hCovω hAddω hRecoverω
  intro x d hlen p hcal
  -- At this start the conditional drift gives a local interior support tilt.
  obtain ⟨ξ, hξ⟩ := hSupportω x
  have hSupportAt :
      SupportsAt g ξ (-u 0 (T x ω), -u 1 (T x ω)) := by
    change ∀ z : Quadrant,
      -(-u 0 (T x ω)) * ((ξ.1.1 : ℝ) - (z.1 : ℝ)) +
        -(-u 1 (T x ω)) * ((ξ.1.2 : ℝ) - (z.2 : ℝ)) ≤ g ξ.1 - g z
    intro z
    simpa only [neg_neg] using hξ z
  let hLocal : SupportTilt g :=
    ⟨(-u 0 (T x ω), -u 1 (T x ω)), ⟨ξ, hSupportAt⟩⟩
  have hGaps := support_tilt_strict_axis_gaps_of_absolute_moment
    μ hmoment hnonconstant g hg hLocal
  obtain ⟨left, right, hLeft, hRight, hLeftMin, hRightMax, hContact⟩ :=
    exists_support_face_interval_with_contact_characterization
      g hGeometry.1 hConc hHom hLocal hGaps.1 hGaps.2
  have hQ : Continuous (fun t : ℝ =>
      ((Real.toNNReal t, Real.toNNReal (1 - t)) : Quadrant)) := by
    exact continuous_real_toNNReal.prodMk
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
  have hContinuous : ContinuousOn (fun t : ℝ =>
      g (Real.toNNReal t, Real.toNNReal (1 - t))) (Set.Icc 0 1) :=
    (hGeometry.1.comp hQ).continuousOn
  -- The shape event supplies passage convergence from this signed start.
  let ρ : ℕ → ℝ := fun n => ((d n).1 : ℝ) / (n : ℝ)
  have hPassage : Tendsto (fun n =>
      lastPassage (weights ω) x (d n) / (n : ℝ) -
        g (Real.toNNReal (ρ n), Real.toNNReal (1 - ρ n))) atTop (𝓝 0) := by
    simpa only [ρ] using hShapeω x d hlen
  have hAtTriangle (n : ℕ) : (((d n).1 : ℤ), ((d n).2 : ℤ)) ∈ Δ n :=
    natural_point_mem_lattice_triangle (hlen n)
  -- Covariance and the triangle bound control the centered endpoint increment.
  have hCenteredAbs : Tendsto (fun n : ℕ =>
      |B x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ω -
        (u 0 (T x ω) * ((d n).1 : ℝ) +
          u 1 (T x ω) * ((d n).2 : ℝ))| / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n =>
      div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ?_ (hTriangleω x)
    filter_upwards [] with n
    have hPoint := Finset.le_sup'
      (fun v : Lattice => |B 0 v (T x ω) -
        (u 0 (T x ω) * (v.1 : ℝ) + u 1 (T x ω) * (v.2 : ℝ))|)
      (hAtTriangle n)
    have hCovPoint := hCovω x
      (((d n).1 : ℤ), ((d n).2 : ℤ))
    have hEndpointPoint :
        |B x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ω -
          (u 0 (T x ω) * ((d n).1 : ℝ) +
            u 1 (T x ω) * ((d n).2 : ℝ))| ≤
          (Δ n).sup' (by dsimp [Δ]; exact Finset.insert_nonempty _ _)
            (fun v : Lattice => |B 0 v (T x ω) -
              (u 0 (T x ω) * (v.1 : ℝ) + u 1 (T x ω) * (v.2 : ℝ))|) := by
      rw [hCovPoint]
      exact hPoint
    exact div_le_div_of_nonneg_right hEndpointPoint (Nat.cast_nonneg n)
  have hCentered : Tendsto (fun n : ℕ =>
      (B x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ω -
        (u 0 (T x ω) * ((d n).1 : ℝ) +
          u 1 (T x ω) * ((d n).2 : ℝ))) / (n : ℝ))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    change Tendsto (fun n : ℕ =>
      |(B x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ω -
        (u 0 (T x ω) * ((d n).1 : ℝ) +
          u 1 (T x ω) * ((d n).2 : ℝ))) / (n : ℝ)|)
      atTop (𝓝 0)
    convert hCenteredAbs using 1
    ext n
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  -- The local tilt is the negative of the conditional mean pair.
  have hEndpoint : Tendsto (fun n =>
      (B x (x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ω +
        hLocal.1.1 * ((d n).1 : ℝ) +
        hLocal.1.2 * ((d n).2 : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    convert hCentered using 1
    ext n
    simp only [hLocal]
    ring
  -- Calibrated confinement gives two-sided contact-interval bands.
  have hBands := calibrated_endpoints_confined_to_contact_interval
    (weights ω) (fun a b => B a b ω) hAddω hRecoverω g hLocal left right x d hlen p hcal
    hContinuous hContact hPassage hEndpoint
  -- Convert the contact bands to convergence toward the face interval.
  have hApproaches : approachesFaceInterval d left right :=
    approachesFaceInterval_of_contact_bands d left right hlen hBands
  -- The interval is interior, so both natural coordinates and their signed translates diverge.
  have hCoordinates := approachesFaceInterval_tendsto_coordinates d left right hApproaches
  have hFirstInt : Tendsto (fun n => ((d n).1 : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hCoordinates.1
  have hSecondInt : Tendsto (fun n => ((d n).2 : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hCoordinates.2
  exact ⟨tendsto_atTop_add_const_left atTop x.1 hFirstInt,
    tendsto_atTop_add_const_left atTop x.2 hSecondInt⟩

end LPP.Busemann

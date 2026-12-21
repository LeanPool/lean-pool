/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridMixedMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridPointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactHolderMomentTails
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactHolderTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.FourDimensionalBoxCovering
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Brownian temporal grid tightness -/

@[expose] public section

namespace PathLaws.DL

/-- A closed-cell interpolant is bounded by a common bound on its four
vertices, using `temporalGridBilinear_weights` (DOV §11). -/
theorem abs_temporalGridBilinear_le (a b c d u v R : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) :
    |temporalGridBilinear a b c d u v| ≤ R := by
  -- The four closed-cell weights are nonnegative and sum to one.
  obtain ⟨h₀, h₁, h₂, h₃, hsum⟩ := temporalGridBilinear_weights u v hu0 hu1 hv0 hv1
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  obtain ⟨hc₀, hc₁⟩ := abs_le.mp hc
  obtain ⟨hd₀, hd₁⟩ := abs_le.mp hd
  -- Multiply the upper and lower bounds by the corresponding weights.
  have hla := mul_le_mul_of_nonneg_left ha₀ h₀
  have hlb := mul_le_mul_of_nonneg_left hb₀ h₁
  have hlc := mul_le_mul_of_nonneg_left hc₀ h₂
  have hld := mul_le_mul_of_nonneg_left hd₀ h₃
  have hua := mul_le_mul_of_nonneg_left ha₁ h₀
  have hub := mul_le_mul_of_nonneg_left hb₁ h₁
  have huc := mul_le_mul_of_nonneg_left hc₁ h₂
  have hud := mul_le_mul_of_nonneg_left hd₁ h₃
  apply abs_le.mpr
  dsimp only [temporalGridBilinear]
  constructor <;> nlinarith [hsum]


open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem measurableSet_abs_eval_gt {X : Type*} [MetricSpace X] (x : X) (R : ℝ) :
    MeasurableSet {f : C(X, ℝ) | R < |f x|} :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (ContinuousMap.measurable_eval x))

/-- The completed law of the continuous field inherits the four vertex tails
from `brownian_public_grid_point_tail` on a closed physical cell (DOV §11). -/
theorem brownian_temporal_grid_field_point_tail (b : ℝ) (hb : 0 < b) :
    ∃ C₀ C₁ K c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ 0 < c ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ)/3) * (2*b+1) ≤ 1/(2*b))
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n*(t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n*(s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ)
      (a : (BrownianGridBox b × TemporalGridPhysicalInterval N t₀ (1 / n)) ×
        TemporalGridPhysicalInterval M s₀ (1 / n)) (m : ℝ) (_hm : 0 ≤ m),
      (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω))
        {f | C₀ + C₁*m < |f a|} ≤ ENNReal.ofReal (4*K*Real.exp (-c*m^((3:ℝ)/2))) := by
  obtain ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, htail⟩ := brownian_public_grid_point_tail b hb
  refine ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale hgap hupper hℓ hk Ω _ μ _ B hB hind a m hm
  rcases a with ⟨⟨z,t⟩,s⟩
  have hδ : 0 < 1/n := by positivity
  -- Closed cells include terminal vertices and shared boundaries.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_physical_cell_cover N t₀ (1 / n) hδ t
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_physical_cell_cover M s₀ (1 / n) hδ s
  have hu := temporalGrid_physical_cell_fraction t₀ (1 / n) t i hδ hi0 hi1
  have hv := temporalGrid_physical_cell_fraction s₀ (1 / n) s j hδ hj0 hj1
  let R := C₀ + C₁*m
  let V (a : Fin (N+2)) (d : Fin (M+2)) (ω : Ω) :=
    brownianPublicGridReadout B b n z.1 z.2 (t₀ + (a.val : ℝ)/n) (s₀ + (d.val : ℝ)/n)
      (ℓ₀ - (a.val : ℤ)) (k₀ - (d.val : ℤ)) hb hn (hgap a d) (hupper a d)
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale (hℓ a) (hk d) ω
  let i₀ : Fin (N+2) := ⟨i, by omega⟩
  let i₁ : Fin (N+2) := ⟨i.val+1, by omega⟩
  let j₀ : Fin (M+2) := ⟨j, by omega⟩
  let j₁ : Fin (M+2) := ⟨j.val+1, by omega⟩
  let E (a : Fin (N+2)) (d : Fin (M+2)) := {ω | R < |V a d ω|}
  have hvertex (a : Fin (N+2)) (d : Fin (M+2)) :
      μ (E a d) ≤ ENNReal.ofReal (K * Real.exp (-c*m^((3:ℝ)/2))) := by
    -- Finite probability mass converts the real-valued tail to ENNReal.
    rw [← ofReal_measureReal (measure_ne_top μ (E a d))]
    exact ENNReal.ofReal_le_ofReal (htail n z.1 z.2 _ _ _ _ hn (hgap a d) (hupper a d)
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale (hℓ a) (hk d) μ B hB hind m hm)
  have hcover : {ω | R < |brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
    hupper hℓ hk ω ((z,t),s)|} ⊆
      E i₀ j₀ ∪ E i₁ j₀ ∪ E i₀ j₁ ∪ E i₁ j₁ := by
    intro ω hω
    by_contra hnot
    have hnone : ¬ R < |V i₀ j₀ ω| ∧ ¬ R < |V i₁ j₀ ω| ∧
        ¬ R < |V i₀ j₁ ω| ∧ ¬ R < |V i₁ j₁ ω| := by
      simpa only [Set.mem_union, Set.mem_ofPred_eq, E, not_or, and_assoc] using hnot
    have hbound := abs_temporalGridBilinear_le (V i₀ j₀ ω) (V i₁ j₀ ω)
      (V i₀ j₁ ω) (V i₁ j₁ ω) _ _ R hu.1 hu.2 hv.1 hv.2
      (le_of_not_gt hnone.1) (le_of_not_gt hnone.2.1)
      (le_of_not_gt hnone.2.2.1) (le_of_not_gt hnone.2.2.2)
    change R < |brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
      hk ω ((z,t),s)| at hω
    have heq := brownianTemporalGridContinuousMap_eq_readouts B b n t₀ s₀ ℓ₀ k₀ N M
      hb hn hscale hgap hupper hℓ hk ω z t s i j (by omega) (by omega) hi0 hi1 hj0 hj1
    exact (not_lt_of_ge (by simpa only [V, i₀, i₁, j₀, j₁] using hbound)) (by simpa only [heq] using
      hω)
  -- Transfer the event to the sample space and use the union bound, without corner independence.
  rw [brownianTemporalGrid_map_completion B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk μ hB]
  rw [Measure.map_apply_of_aemeasurable
    (aemeasurable_brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
      hℓ hk μ hB)
    (measurableSet_abs_eval_gt ((z, t), s) R)]
  calc
    _ ≤ μ (E i₀ j₀ ∪ E i₁ j₀ ∪ E i₀ j₁ ∪ E i₁ j₁) := measure_mono hcover
    _ ≤ μ (E i₀ j₀) + μ (E i₁ j₀) + μ (E i₀ j₁) + μ (E i₁ j₁) := by
      calc
        _ ≤ μ (E i₀ j₀ ∪ E i₁ j₀ ∪ E i₀ j₁) + μ (E i₁ j₁) := measure_union_le _ _
        _ ≤ (μ (E i₀ j₀ ∪ E i₁ j₀) + μ (E i₀ j₁)) + μ (E i₁ j₁) := by
          gcongr
          exact measure_union_le _ _
        _ ≤ _ := by gcongr; exact measure_union_le _ _
    _ ≤ _ := by
      have h := add_le_add (add_le_add (add_le_add (hvertex i₀ j₀) (hvertex i₁ j₀)) (hvertex i₀ j₁))
        (hvertex i₁ j₁)
      convert h using 1
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      rw [show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num, add_mul]
      simp only [add_mul, one_mul]


/-- Literal physical-coordinate inclusion of a common domain into a mesh
rectangle, using `BrownianGridBox` and `TemporalGridPhysicalInterval`. -/
def brownianGridPhysicalInclusion (K : Set (Fin 4 → ℝ)) (b t s δ : ℝ) (N M : ℕ)
    (hx : ∀ x ∈ K, x 0 ∈ Set.Icc (-b) b)
    (hy : ∀ x ∈ K, x 1 ∈ Set.Icc (-b) b)
    (ht : ∀ x ∈ K, x 2 ∈ TemporalGridPhysicalInterval N t δ)
    (hs : ∀ x ∈ K, x 3 ∈ TemporalGridPhysicalInterval M s δ)
    (x : K) : (BrownianGridBox b × TemporalGridPhysicalInterval N t δ) ×
      TemporalGridPhysicalInterval M s δ :=
  (((⟨x.val 0, hx x x.property⟩, ⟨x.val 1, hy x x.property⟩),
    ⟨x.val 2, ht x x.property⟩), ⟨x.val 3, hs x x.property⟩)

/-- The physical-coordinate inclusion preserves the sup distance, by
`dist_pi_le_iff` and `Prod.dist_eq`. -/
theorem brownianGridPhysicalInclusion_isometry (K : Set (Fin 4 → ℝ)) (b t s δ : ℝ)
    (N M : ℕ) (hx : ∀ x ∈ K, x 0 ∈ Set.Icc (-b) b)
    (hy : ∀ x ∈ K, x 1 ∈ Set.Icc (-b) b)
    (ht : ∀ x ∈ K, x 2 ∈ TemporalGridPhysicalInterval N t δ)
    (hs : ∀ x ∈ K, x 3 ∈ TemporalGridPhysicalInterval M s δ) :
    Isometry (brownianGridPhysicalInclusion K b t s δ N M hx hy ht hs) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [brownianGridPhysicalInclusion, Prod.dist_eq, Subtype.dist_eq]
  -- Compare the product maximum with the sup metric on the four coordinates.
  apply le_antisymm
  · apply max_le
    · apply max_le
      · apply max_le <;> exact dist_le_pi_dist _ _ _
      · exact dist_le_pi_dist _ _ _
    · exact dist_le_pi_dist _ _ _
  · apply (dist_pi_le_iff (by positivity)).2
    intro i
    fin_cases i
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _


/-- Restriction along a continuous inclusion pushes a point tail forward,
using `Measure.map_apply` and continuous precomposition (DOV §11). -/
theorem continuousMap_precomp_point_tail {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (ι : C(X, Y)) (μ : Measure C(Y, ℝ)) (x : X) (R : ℝ) :
    (μ.map (fun f : C(Y, ℝ) => f.comp ι)) {f | R < |f x|} =
      μ {f | R < |f (ι x)|} := by
  -- Evaluation after restriction is evaluation at the included point.
  rw [Measure.map_apply (ContinuousMap.continuous_precomp ι).measurable
    (measurableSet_abs_eval_gt x R)]
  rfl

/-- Restriction along a continuous inclusion pushes increment moments forward,
using `lintegral_map` and continuous precomposition (DOV §11). -/
theorem continuousMap_precomp_increment_moment {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (ι : C(X, Y)) (μ : Measure C(Y, ℝ)) (x y : X) (p : ℝ)
    (hp : 0 ≤ p) :
    ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂(μ.map (fun f : C(Y, ℝ) => f.comp ι)) =
      ∫⁻ f, ENNReal.ofReal (dist (f (ι x)) (f (ι y)) ^ p) ∂μ := by
  -- Pull the measurable increment integrand back through precomposition.
  have hmeas : Measurable (fun f : C(X, ℝ) => ENNReal.ofReal (dist (f x) (f y) ^ p)) := by
    exact ((Real.continuous_rpow_const hp).measurable.comp
      ((ContinuousMap.measurable_eval x).dist (ContinuousMap.measurable_eval y))).ennreal_ofReal
  exact lintegral_map' hmeas.aemeasurable (ContinuousMap.continuous_precomp
    ι).measurable.aemeasurable


variable {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
variable (K : Set (Fin 4 → ℝ)) (b n t s : ℝ) (ℓ k : ℤ) (N M : ℕ)
variable (hb : 0 < b) (hn : 1 ≤ n)
variable (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
variable (hgap : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  1 / b ≤ (s + (j.val : ℝ) / n) - (t + (i.val : ℝ) / n))
variable (hupper : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  (s + (j.val : ℝ) / n) - (t + (i.val : ℝ) / n) ≤ 2 * b)
variable (hℓ : ∀ i : Fin (N + 2), ((ℓ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t + (i.val : ℝ) / n))
variable (hk : ∀ j : Fin (M + 2), ((k - (j.val : ℤ) : ℤ) : ℝ) = -n * (s + (j.val : ℝ) / n))
variable (hx : ∀ x ∈ K, x 0 ∈ Set.Icc (-b) b)
variable (hy : ∀ x ∈ K, x 1 ∈ Set.Icc (-b) b)
variable (ht : ∀ x ∈ K, x 2 ∈ TemporalGridPhysicalInterval N t (1 / n))
variable (hs : ∀ x ∈ K, x 3 ∈ TemporalGridPhysicalInterval M s (1 / n))

/-- The actual continuous grid field restricted to the same physical coordinates
by `brownianGridPhysicalInclusion` (DOV §11). -/
noncomputable def brownianTemporalGridRestrictedMap (ω : Ω) : C(K, ℝ) :=
  (brownianTemporalGridContinuousMap B b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk ω).comp
    ⟨brownianGridPhysicalInclusion K b t s (1 / n) N M hx hy ht hs,
      (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).continuous⟩

/-- Restricting the actual grid field is a.e. measurable by
`aemeasurable_brownianTemporalGridContinuousMap` and continuous precomposition. -/
theorem aemeasurable_brownianTemporalGridRestrictedMap [MeasurableSpace Ω]
    (μ : Measure Ω) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    AEMeasurable (brownianTemporalGridRestrictedMap B K b n t s ℓ k N M hb hn hscale hgap hupper hℓ
      hk hx hy ht hs) μ := by
  -- Continuous precomposition preserves the a.e. measurable field map.
  exact (ContinuousMap.continuous_precomp ⟨_, (brownianGridPhysicalInclusion_isometry K b t s
    (1 / n) N M hx hy ht hs).continuous⟩).measurable.comp_aemeasurable
      (aemeasurable_brownianTemporalGridContinuousMap B b n t s ℓ k N M hb hn hscale hgap hupper hℓ
        hk μ hB)

/-- The completed restricted-field law is the pushforward of the completed
field law by continuous precomposition, using `Measure.map_map` (DOV §11). -/
theorem brownianTemporalGridRestrictedMap_law [MeasurableSpace Ω]
    (μ : Measure Ω) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianTemporalGridRestrictedMap B K b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk hx hy ht
        hs ω) =
    (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianTemporalGridContinuousMap B b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk ω)).map
      (fun f => f.comp ⟨brownianGridPhysicalInclusion K b t s (1 / n) N M hx hy ht hs,
        (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).continuous⟩) := by
  -- Compose the measurable completed-source field with the restriction map.
  rw [Measure.map_map (ContinuousMap.continuous_precomp ⟨_,
    (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).continuous⟩).measurable
    (measurable_brownianTemporalGridContinuousMap B b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk μ
      hB)]
  rfl


/-- Restriction preserves the joint moment bound of
`brownian_temporal_grid_field_law_mixed_moment` on the physical sup metric. -/
theorem brownianTemporalGridRestrictedMap_moment [MeasurableSpace Ω] [CompactSpace K]
    (htime : ∀ i : Fin (N+2), |t+(i.val:ℝ)/n| ≤ b)
    (hstime : ∀ j : Fin (M+2), |s+(j.val:ℝ)/n| ≤ b)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ) (p : ℝ) (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : K,
      ∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p) ∂(μ.completion.map
        (fun ω : NullMeasurableSpace Ω μ => brownianTemporalGridRestrictedMap B K b n t s ℓ k N M
          hb hn hscale hgap hupper hℓ hk hx hy ht hs ω)) ≤
        ENNReal.ofReal (A * dist x y ^ (p/6)) := by
  obtain ⟨A, hA, hmoment⟩ := brownian_temporal_grid_field_law_mixed_moment b hb p hp
  refine ⟨A, hA, fun x y => ?_⟩
  let ι : C(K, (BrownianGridBox b × TemporalGridPhysicalInterval N t (1 / n)) ×
      TemporalGridPhysicalInterval M s (1 / n)) :=
    ⟨brownianGridPhysicalInclusion K b t s (1 / n) N M hx hy ht hs,
      (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).continuous⟩
  -- Push evaluation moments through restriction, then preserve the sup distance.
  rw [brownianTemporalGridRestrictedMap_law B K b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk hx hy
    ht hs μ hB]
  change (∫⁻ f : C(K, ℝ), ENNReal.ofReal (dist (f x) (f y)^p) ∂Measure.map (fun f :
    C((BrownianGridBox b × TemporalGridPhysicalInterval N t (1 / n)) ×
      TemporalGridPhysicalInterval M s (1 / n), ℝ) => f.comp ι) _) ≤ _
  rw [continuousMap_precomp_increment_moment ι _ x y p (by linarith)]
  have h := hmoment n t s ℓ k N M hn hscale htime hstime hgap hupper hℓ hk μ B hB hind (ι x) (ι y)
  have hdist : dist (ι x) (ι y) = dist x y :=
    (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).dist_eq x y
  rw [hdist] at h
  exact h


/-- Restriction preserves the one-point bound of
`brownian_temporal_grid_field_point_tail` at every physical coordinate. -/
theorem brownianTemporalGridRestrictedMap_point_tail [MeasurableSpace Ω] [CompactSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ) :
    ∃ C₀ C₁ D c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < D ∧ 0 < c ∧
    ∀ (x : K) (m : ℝ), 0 ≤ m →
      (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        brownianTemporalGridRestrictedMap B K b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk hx hy
          ht hs ω))
        {f | C₀+C₁*m < |f x|} ≤ ENNReal.ofReal (4*D*Real.exp (-c*m^((3:ℝ)/2))) := by
  obtain ⟨C₀, C₁, D, c, hC₀, hC₁, hD, hc, htail⟩ := brownian_temporal_grid_field_point_tail b hb
  refine ⟨C₀, C₁, D, c, hC₀, hC₁, hD, hc, fun x m hm => ?_⟩
  let ι : C(K, (BrownianGridBox b × TemporalGridPhysicalInterval N t (1 / n)) ×
      TemporalGridPhysicalInterval M s (1 / n)) :=
    ⟨brownianGridPhysicalInclusion K b t s (1 / n) N M hx hy ht hs,
      (brownianGridPhysicalInclusion_isometry K b t s (1 / n) N M hx hy ht hs).continuous⟩
  -- Transfer the event to the original completed-field law.
  rw [brownianTemporalGridRestrictedMap_law B K b n t s ℓ k N M hb hn hscale hgap hupper hℓ hk hx hy
    ht hs μ hB]
  change (Measure.map (fun f : C((BrownianGridBox b × TemporalGridPhysicalInterval N t (1 / n)) ×
      TemporalGridPhysicalInterval M s (1 / n), ℝ) => f.comp ι) _) {f | C₀+C₁*m < |f x|} ≤ _
  rw [continuousMap_precomp_point_tail ι _ x (C₀+C₁*m)]
  exact htail n t s ℓ k N M hn hscale hgap hupper hℓ hk μ B hB hind (ι x) m hm


/-- A guarded physical mesh containing the common coordinate domain (DOV §11).
All vertices retain the scale, gap, time and row-label certificates used by
`brownian_temporal_grid_field_law_mixed_moment`. -/
structure BrownianPhysicalMesh (K : Set (Fin 4 → ℝ)) (b : ℝ) where
  /-- The reciprocal physical spacing between successive time vertices. -/
  n : ℝ
  /-- The first start-time vertex. -/
  t : ℝ
  /-- The first end-time vertex. -/
  s : ℝ
  /-- The Brownian row label at the first start-time vertex. -/
  ℓ : ℤ
  /-- The Brownian row label at the first end-time vertex. -/
  k : ℤ
  /-- One less than the number of start-time interpolation cells. -/
  N : ℕ
  /-- One less than the number of end-time interpolation cells. -/
  M : ℕ
  hn : 1 ≤ n
  hscale : 2*n^(-(1:ℝ)/3)*(2*b+1) ≤ 1/(2*b)
  htime : ∀ i : Fin (N+2), |t+(i.val:ℝ)/n| ≤ b
  hstime : ∀ j : Fin (M+2), |s+(j.val:ℝ)/n| ≤ b
  hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2), 1/b ≤ (s+(j.val:ℝ)/n)-(t+(i.val:ℝ)/n)
  hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2), (s+(j.val:ℝ)/n)-(t+(i.val:ℝ)/n) ≤ 2*b
  hℓ : ∀ i : Fin (N+2), ((ℓ-(i.val:ℤ):ℤ):ℝ) = -n*(t+(i.val:ℝ)/n)
  hk : ∀ j : Fin (M+2), ((k-(j.val:ℤ):ℤ):ℝ) = -n*(s+(j.val:ℝ)/n)
  hx : ∀ x ∈ K, x 0 ∈ Set.Icc (-b) b
  hy : ∀ x ∈ K, x 1 ∈ Set.Icc (-b) b
  ht : ∀ x ∈ K, x 2 ∈ TemporalGridPhysicalInterval N t (1 / n)
  hs : ∀ x ∈ K, x 3 ∈ TemporalGridPhysicalInterval M s (1 / n)

/-- The actual restricted interpolant indexed by a `BrownianPhysicalMesh`. -/
noncomputable def BrownianPhysicalMesh.field {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    {K : Set (Fin 4 → ℝ)} {b : ℝ} (hb : 0 < b) (g : BrownianPhysicalMesh K b) : Ω → C(K, ℝ) :=
  brownianTemporalGridRestrictedMap B K b g.n g.t g.s g.ℓ g.k g.N g.M hb g.hn g.hscale
    g.hgap g.hupper g.hℓ g.hk g.hx g.hy g.ht g.hs

/-- The completed laws of all guarded meshes share the moment constant from
`brownian_temporal_grid_field_law_mixed_moment` (DOV §11). -/
theorem brownianPhysicalMesh_uniform_moment {K : Set (Fin 4 → ℝ)} [CompactSpace K]
    (b : ℝ) (hb : 0 < b) (p : ℝ) (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : BrownianPhysicalMesh K b)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)), (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p) ∂(μ.completion.map
        (fun ω : NullMeasurableSpace Ω μ => g.field B hb ω)) ≤
        ENNReal.ofReal (A * dist x y ^ (p/6)) := by
  -- Choose the moment constant before introducing the guarded mesh.
  obtain ⟨A, hA, hmoment⟩ := brownian_temporal_grid_field_law_mixed_moment b hb p hp
  refine ⟨A, hA, ?_⟩
  intro g Ω _ μ _ B hB hind x y
  let ι : C(K, (BrownianGridBox b × TemporalGridPhysicalInterval g.N g.t (1/g.n)) ×
      TemporalGridPhysicalInterval g.M g.s (1/g.n)) :=
    ⟨brownianGridPhysicalInclusion K b g.t g.s (1/g.n) g.N g.M g.hx g.hy g.ht g.hs,
      (brownianGridPhysicalInclusion_isometry K b g.t g.s (1/g.n) g.N g.M g.hx g.hy g.ht
        g.hs).continuous⟩
  -- Push the original bound through restriction and preserve physical distance.
  change (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p) ∂(μ.completion.map
    (fun ω : NullMeasurableSpace Ω μ => brownianTemporalGridRestrictedMap B K b g.n g.t g.s g.ℓ g.k
      g.N g.M
      hb g.hn g.hscale g.hgap g.hupper g.hℓ g.hk g.hx g.hy g.ht g.hs ω))) ≤ _
  rw [brownianTemporalGridRestrictedMap_law B K b g.n g.t g.s g.ℓ g.k g.N g.M hb g.hn g.hscale
    g.hgap g.hupper g.hℓ g.hk g.hx g.hy g.ht g.hs μ hB]
  change (∫⁻ f : C(K, ℝ), ENNReal.ofReal (dist (f x) (f y)^p) ∂Measure.map
    (fun f : C((BrownianGridBox b × TemporalGridPhysicalInterval g.N g.t (1/g.n)) ×
      TemporalGridPhysicalInterval g.M g.s (1/g.n), ℝ) => f.comp ι) _) ≤ _
  rw [continuousMap_precomp_increment_moment ι _ x y p (by linarith)]
  have h := hmoment g.n g.t g.s g.ℓ g.k g.N g.M g.hn g.hscale g.htime g.hstime
    g.hgap g.hupper g.hℓ g.hk μ B hB hind (ι x) (ι y)
  have hdist : dist (ι x) (ι y) = dist x y :=
    (brownianGridPhysicalInclusion_isometry K b g.t g.s (1/g.n) g.N g.M g.hx g.hy g.ht g.hs).dist_eq
      x y
  rw [hdist] at h
  exact h


/-- The completed laws of all guarded meshes share the point-tail constants of
`brownian_temporal_grid_field_point_tail` (DOV §11). -/
theorem brownianPhysicalMesh_uniform_point_tail {K : Set (Fin 4 → ℝ)} [CompactSpace K]
    (b : ℝ) (hb : 0 < b) :
    ∃ C₀ C₁ D c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < D ∧ 0 < c ∧
    ∀ (g : BrownianPhysicalMesh K b) {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (x : K) (m : ℝ), 0 ≤ m →
      (μ.completion.map (fun ω : NullMeasurableSpace Ω μ => g.field B hb ω))
        {f | C₀+C₁*m < |f x|} ≤ ENNReal.ofReal (4*D*Real.exp (-c*m^((3:ℝ)/2))) := by
  -- Choose the point-tail constants before introducing the mesh.
  obtain ⟨C₀, C₁, D, c, hC₀, hC₁, hD, hc, htail⟩ := brownian_temporal_grid_field_point_tail b hb
  refine ⟨C₀, C₁, D, c, hC₀, hC₁, hD, hc, ?_⟩
  intro g Ω _ μ _ B hB hind x m hm
  let ι : C(K, (BrownianGridBox b × TemporalGridPhysicalInterval g.N g.t (1/g.n)) ×
      TemporalGridPhysicalInterval g.M g.s (1/g.n)) :=
    ⟨brownianGridPhysicalInclusion K b g.t g.s (1/g.n) g.N g.M g.hx g.hy g.ht g.hs,
      (brownianGridPhysicalInclusion_isometry K b g.t g.s (1/g.n) g.N g.M g.hx g.hy g.ht
        g.hs).continuous⟩
  -- Pull the point event through the continuous restriction.
  change (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
    brownianTemporalGridRestrictedMap B K b g.n g.t g.s g.ℓ g.k g.N g.M hb g.hn g.hscale
      g.hgap g.hupper g.hℓ g.hk g.hx g.hy g.ht g.hs ω)) {f | C₀+C₁*m < |f x|} ≤ _
  rw [brownianTemporalGridRestrictedMap_law B K b g.n g.t g.s g.ℓ g.k g.N g.M hb g.hn g.hscale
    g.hgap g.hupper g.hℓ g.hk g.hx g.hy g.ht g.hs μ hB]
  change (Measure.map (fun f : C((BrownianGridBox b × TemporalGridPhysicalInterval g.N g.t (1/g.n))
    ×
    TemporalGridPhysicalInterval g.M g.s (1/g.n), ℝ) => f.comp ι) _) {f | C₀+C₁*m < |f x|} ≤ _
  rw [continuousMap_precomp_point_tail ι _ x (C₀+C₁*m)]
  exact htail g.n g.t g.s g.ℓ g.k g.N g.M g.hn g.hscale g.hgap g.hupper g.hℓ g.hk μ B hB hind (ι x)
    m hm


/-- The guarded restricted laws have uniform Hölder tails, by
`brownianPhysicalMesh_uniform_moment`, `four_dimensional_box_coveringNumber_le`
and `uniform_holder_tails_of_increment_moments` (DOV §11). -/
theorem brownianPhysicalMesh_uniform_holder_tails {K : Set (Fin 4 → ℝ)} [CompactSpace K]
    (b R : ℝ) (hb : 0 < b) (hR : 0 < R)
    (hbox : ∀ x ∈ K, ∀ i, |x i| ≤ R)
    {I Ω : Type*} [MeasurableSpace Ω] (g : I → BrownianPhysicalMesh K b)
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (B : I → ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i j, IsTwoSidedBrownianReal (B i j) (μ i))
    (hind : ∀ i, iIndepFun (B i) (μ i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i,
      ((μ i).completion.map (fun ω : NullMeasurableSpace Ω (μ i) => (g i).field (B i) hb ω))
        {f | ∃ x y, L * dist x y ^ ((1:ℝ)/60) < dist (f x) (f y)} ≤ ENNReal.ofReal ε := by
  -- A single thirtieth-moment constant applies to every guarded mesh.
  obtain ⟨A, hA, hmoment⟩ := brownianPhysicalMesh_uniform_moment (K := K) b hb 30 (by norm_num)
  obtain ⟨_, hcover⟩ := four_dimensional_box_coveringNumber_le K R hR hbox
  -- Apply the four-dimensional Kolmogorov bound with q = 30/6 and α = 1/60.
  apply uniform_holder_tails_of_increment_moments ((4*R)^4) 4 30 5 A (by positivity)
    (by norm_num) (by norm_num) (by norm_num) hA hcover
    (fun i => (μ i).completion.map (fun ω : NullMeasurableSpace Ω (μ i) => (g i).field (B i) hb ω))
    ?_ (1/60) (by norm_num) ε hε
  intro i x y
  simpa only [show (30 : ℝ) / 6 = 5 by norm_num] using
    hmoment (g i) (μ i) (B i) (hB i) (hind i) x y


/-- The stretched exponential in `brownianPhysicalMesh_uniform_point_tail`
can be made smaller than any positive real tolerance. -/
theorem brownian_stretched_exponential_small (D c ε : ℝ)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ m : ℝ, 0 ≤ m ∧ 4*D*Real.exp (-c*m^((3:ℝ)/2)) ≤ ε := by
  -- The positive power diverges and its negative exponential tends to zero.
  have hpow := tendsto_rpow_atTop (show (0:ℝ) < 3/2 by norm_num)
  have hexp : Filter.Tendsto (fun m : ℝ => 4*D*Real.exp (-c*m^((3:ℝ)/2)))
      Filter.atTop (nhds 0) := by
    have ht := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hc))
    simpa only [mul_zero, Function.comp_apply, neg_mul] using ht.const_mul (4*D)
  have hsmall := hexp.eventually (eventually_lt_nhds hε)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max m 0, le_max_right _ _, le_of_lt (hm _ (le_max_left _ _))⟩


/-- A positive extended tolerance contains a positive real tolerance, using
`ENNReal.ofReal_toReal` (DOV §11). -/
theorem exists_pos_real_ofReal_le (ρ : ℝ≥0∞) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ρ := by
  by_cases htop : ρ = ⊤
  · exact ⟨1, by norm_num, by simp [htop]⟩
  · refine ⟨ρ.toReal, ENNReal.toReal_pos hρ.ne' htop, ?_⟩
    exact (ENNReal.ofReal_toReal htop).le

/-- The probability law of the actual continuous field restricted to the common
physical domain, using `BrownianPhysicalMesh.field`. -/
noncomputable def BrownianPhysicalMesh.law {K : Set (Fin 4 → ℝ)} {b : ℝ}
    (hb : 0 < b) (g : BrownianPhysicalMesh K b) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ)) :
    ProbabilityMeasure C(K, ℝ) :=
  have hprob : IsProbabilityMeasure μ.completion := ⟨by
    change μ Set.univ = 1
    exact measure_univ⟩
  ⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ => g.field B hb ω), inferInstance⟩

/-- The actual restricted Brownian grid laws form a uniformly tight family, by
`brownianPhysicalMesh_uniform_point_tail`, `brownianPhysicalMesh_uniform_holder_tails`
and `isTightMeasureSet_of_holder_tails` (DOV §11). -/
theorem brownianPhysicalMesh_laws_tight {K : Set (Fin 4 → ℝ)} [CompactSpace K] [Nonempty K]
    (b R : ℝ) (hb : 0 < b) (hR : 0 < R) (hbox : ∀ x ∈ K, ∀ i, |x i| ≤ R)
    {I Ω : Type*} [MeasurableSpace Ω] (g : I → BrownianPhysicalMesh K b)
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (B : I → ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i j, IsTwoSidedBrownianReal (B i j) (μ i)) (hind : ∀ i, iIndepFun (B i) (μ i)) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(K, ℝ) => (P : Measure C(K, ℝ))) ''
      Set.range (fun i => (g i).law hb (μ i) (B i))) := by
  classical
  let x₀ : K := Classical.choice inferInstance
  -- Point tails use constants chosen uniformly over every mesh and sample law.
  obtain ⟨C₀,C₁,D,c,hC₀,hC₁,hD,hc,htail⟩ := brownianPhysicalMesh_uniform_point_tail (K := K) b hb
  apply isTightMeasureSet_of_holder_tails x₀ (1/60) (by norm_num)
  · intro ρ hρ
    obtain ⟨ε, hε, hερ⟩ := exists_pos_real_ofReal_le ρ hρ
    obtain ⟨m, hm, hmε⟩ := brownian_stretched_exponential_small D c ε hc hε
    refine ⟨C₀+C₁*m, by positivity, ?_⟩
    rintro P ⟨i, rfl⟩
    exact (htail (g i) (μ i) (B i) (hB i) (hind i) x₀ m hm).trans
      ((ENNReal.ofReal_le_ofReal hmε).trans hερ)
  · -- Hölder tails are uniform using the four-dimensional covering bound.
    intro ρ hρ
    obtain ⟨ε, hε, hερ⟩ := exists_pos_real_ofReal_le ρ hρ
    obtain ⟨L, hL, hLtail⟩ := brownianPhysicalMesh_uniform_holder_tails b R hb hR hbox g μ B hB hind
      ε hε
    refine ⟨L, hL, ?_⟩
    rintro P ⟨i, rfl⟩
    exact (hLtail i).trans hερ

end PathLaws.DL

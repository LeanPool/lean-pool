/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanNearChamberLimit

/-! # Brownian melon entrance limit -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace PathLaws.DL

/-- A linear drift on a nonnegative path, used in BBO §5.4. -/
def linearRowDrift (c : ℝ) : NonnegativePath :=
  ⟨fun t => c * (t : ℝ), continuous_const.mul NNReal.continuous_coe⟩

/-- Add scaled linear drifts to the individual Wiener rows, BBO §5.4. -/
def driftRows {n : ℕ} (ξ : Fin n → ℝ) (r : ℝ) (w : Fin n → NonnegativePath) :
    Fin n → NonnegativePath :=
  fun j => w j + r • linearRowDrift (ξ j)

/-- The drifted rows depend jointly continuously on the scale and paths, BBO §5.4. -/
theorem continuous_driftRows_joint {n : ℕ} (ξ : Fin n → ℝ) :
    Continuous (fun p : ℝ × (Fin n → NonnegativePath) => driftRows ξ p.1 p.2) := by
  -- Check continuity in each row in the product topology.
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp continuous_snd).add (continuous_fst.smul continuous_const)

/-- The actual drifted melon pushforward of independent Wiener rows, BBO §5.4. -/
noncomputable def driftedMelonLaw {n : ℕ} (ξ : Fin n → ℝ) (r : ℝ) :
    ProbabilityMeasure (Fin n → NonnegativePath) :=
  (brownianRowLaw n).map (pitmanCanonicalAction ∘ driftRows ξ r)

/-- The actual drifted melon law is weakly continuous in drift, BBO §5.4. -/
theorem continuous_driftedMelonLaw {n : ℕ} (ξ : Fin n → ℝ) :
    Continuous (driftedMelonLaw ξ) := by
  -- The canonical action and the drifted rows are jointly continuous.
  have hjoint : Continuous (fun p : ℝ × (Fin n → NonnegativePath) =>
      pitmanCanonicalAction (driftRows ξ p.1 p.2)) :=
    continuous_pitmanCanonicalAction.comp (continuous_driftRows_joint ξ)
  have hmap (r : ℝ) : Continuous (pitmanCanonicalAction ∘ driftRows ξ r) :=
    hjoint.comp (continuous_const.prodMk continuous_id)
  -- Test weak convergence with bounded continuous functions and dominated convergence.
  apply continuous_iff_continuousAt.mpr
  intro r
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hI (s : ℝ) :
      (∫ w, f w ∂(driftedMelonLaw ξ s : Measure (Fin n → NonnegativePath))) =
        ∫ w, f (pitmanCanonicalAction (driftRows ξ s w))
          ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath)) :=
    integral_map (hmap s).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hI]
  apply Continuous.continuousAt
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro s
    exact (f.continuous.comp (hmap s)).measurable.aestronglyMeasurable
  · intro s
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact ae_of_all _ fun w => f.continuous.comp
      (hjoint.comp (continuous_id.prodMk (continuous_const (y := w))))

/-- The drifted pushforward tends to the actual zero-drift melon law, BBO §5.4. -/
theorem tendsto_driftedMelonLaw_zero {n : ℕ} (ξ : Fin n → ℝ) :
    Tendsto (driftedMelonLaw ξ) (𝓝 0) (𝓝 (brownianMelonLaw n)) := by
  -- At zero drift the row map is the identity.
  have hzero : driftedMelonLaw ξ 0 = brownianMelonLaw n := by
    unfold driftedMelonLaw brownianMelonLaw
    congr 1
    funext w
    change pitmanCanonicalAction (driftRows ξ 0 w) = pitmanCanonicalAction w
    have hw : driftRows ξ 0 w = w := by
      funext i
      simp [driftRows]
    rw [hw]
  -- Specialize weak continuity to zero.
  rw [← hzero]
  exact (continuous_driftedMelonLaw ξ).continuousAt

/-- A uniform coordinate estimate bounds the compact row distance, BBO §5.4. -/
theorem compactRow_dist_le_of_pointwise {n : ℕ} {T : ℝ≥0}
    (f g : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i t, |f i t - g i t| ≤ δ) : dist f g ≤ δ := by
  -- Bound first the product norm and then each compact supremum norm.
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hδ).2
  intro i
  apply (ContinuousMap.norm_le _ hδ).2
  intro t
  simpa only [Pi.sub_apply, ContinuousMap.sub_apply, Real.norm_eq_abs] using h i t

/-- A bounded Lipschitz test transfers an almost-sure coupling bound, BBO §5.4. -/
theorem dist_integral_comp_le_of_ae_dist {Ω X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : X →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    {F G : Ω → X} (hF : Measurable F) (hG : Measurable G)
    {δ : ℝ} (hδ : ∀ᵐ ω ∂P, dist (F ω) (G ω) ≤ δ) :
    Integrable (fun w => f (F w)) P ∧ Integrable (fun w => f (G w)) P ∧
      dist (∫ w, f (F w) ∂P) (∫ w, f (G w) ∂P) ≤ (L : ℝ) * δ := by
  -- Boundedness gives both integrability claims on the probability space.
  have hIF : Integrable (fun w => f (F w)) P :=
    (f.integrable (μ := P.map F)).comp_measurable hF
  have hIG : Integrable (fun w => f (G w)) P :=
    (f.integrable (μ := P.map G)).comp_measurable hG
  refine ⟨hIF, hIG, ?_⟩
  -- Integrate the pointwise Lipschitz estimate.
  rw [dist_eq_norm, ← integral_sub hIF hIG]
  have hb : ∀ᵐ w ∂P, ‖f (F w) - f (G w)‖ ≤ (L : ℝ) * δ := by
    filter_upwards [hδ] with w hw
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hw L.coe_nonneg)
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hb

/-- A closed distance bound survives passage to limits, BBO §5.4. -/
theorem dist_limit_le_of_eventually_le {ι X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} [l.NeBot] {F G : ι → X} {x y : X} {d : ℝ}
    (hF : Tendsto F l (𝓝 x)) (hG : Tendsto G l (𝓝 y))
    (h : ∀ᶠ i in l, dist (F i) (G i) ≤ d) : dist x y ≤ d :=
  le_of_tendsto (hF.dist hG) h

/-- The reverse of the equally spaced ascending start in BBO Theorem 5.6. -/
def reversedSpacedStart {n : ℕ} (ε : ℝ) (i : Fin n) : ℝ :=
  ε * ((Fin.rev i : Fin n).val : ℝ)

/-- Survival from the reversed equally spaced start bounds the centered chamber
  defect by the spacing times the rank, as used in BBO Theorem 5.6. -/
theorem reversed_spaced_survival_near_chamber {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Fin n → NonnegativePath)
    (hsurv : ∀ t, StrictAnti (fun i => reversedSpacedStart ε i + f i t)) :
    ∀ i j : Fin n, i ≤ j → ∀ t, f j t ≤ f i t + ε * n := by
  intro i j hij t
  -- The shifted chamber order gives the defect in terms of the starting gap.
  have hord : reversedSpacedStart ε j + f j t ≤ reversedSpacedStart ε i + f i t := by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (hsurv t hij).le
  -- Each starting coordinate lies between zero and spacing times the rank.
  have hlow : 0 ≤ reversedSpacedStart ε j := by
    exact mul_nonneg hε (Nat.cast_nonneg _)
  have hupp : reversedSpacedStart ε i ≤ ε * n := by
    apply mul_le_mul_of_nonneg_left _ hε
    exact_mod_cast (Nat.le_of_lt (Fin.rev i).isLt)
  linarith

/-- The canonical Q-after-D image of a surviving centered input has a uniform
spacing error on every compact prefix, by `canonicalFutureWord_near_chamber_bound`
and BBO Theorem 5.6. -/
theorem reversed_spaced_survival_inversion_bound (n : ℕ)
    (f : Fin (n + 1) → NonnegativePath) (μ : Fin (n + 1) → ℝ)
    (hμ : StrictAnti μ) (hz : ∀ j, f j 0 = 0)
    (hs : ∀ η > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |f j t - μ j * (t : ℝ)| ≤ η * (t : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsurv : ∀ t, StrictAnti (fun i => reversedSpacedStart ε i + f i t))
    (a : ℝ≥0) :
    ∀ j t, t ≤ a →
      |futureWordQAction (Equiv.refl _) (pitmanCanonicalWord (n + 1)).reverse
        (futureWordDInfiniteStage f μ hμ hz hs [] (pitmanCanonicalWord (n + 1)).reverse rfl).val
        j t - f j t| ≤
        ((3 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length *
          (∑ k : Fin (n + 1), rootCoordinateWeight k) *
          ((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1)) * (ε * (n + 1)) := by
  -- Apply the accepted inversion estimate to the explicit chamber defect.
  apply canonicalFutureWord_near_chamber_bound n f μ hμ hz hs (ε * (n + 1))
    (mul_nonneg hε (by positivity))
  simpa only [Nat.cast_add, Nat.cast_one] using reversed_spaced_survival_near_chamber hε f hsurv

end PathLaws.DL

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianReverseFirstPassageLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout

/-! # Airy backward readout limit -/

@[expose] public section

namespace PathLaws.DL

/-- DOV E:Azkx and E:Azkx2: reflection of time and reversal of the
chronological row order convert the negative backward readout to a forward
last-passage value, using `backwardFirstPassage_eq_neg_lastPassage` and
`lastPassage_reverse`. -/
theorem neg_backwardFirstPassage_reflect {k : ℕ} (f : RowProfiles k)
    (x z : ℝ) (hx : 0 ≤ x) :
    -backwardFirstPassage f ⟨(z - x, z), by linarith⟩ =
      lastPassage (fun i => (f i.rev).comp
        ⟨fun t => -t, continuous_neg⟩) ⟨(-z, x - z), by linarith⟩ := by
  -- Negation exchanges backward first passage and last passage.
  rw [backwardFirstPassage_eq_neg_lastPassage, neg_neg]
  -- Reflection reverses both the interval and chronological row order.
  have h := lastPassage_reverse 0 (negatedRows f) ⟨(z - x, z), by linarith⟩
  have hp : R_z 0 (negatedRows f) = (fun i => (f i.rev).comp
      ⟨fun t => -t, continuous_neg⟩) := by
    funext i
    ext t
    simp [R_z, negatedRows]
  have hi : reverseTimeInterval 0 ⟨(z - x, z), by linarith⟩ =
      ⟨(-z, x - z), by linarith⟩ := by
    apply Subtype.ext
    simp only [reverseTimeInterval, zero_sub]
    congr 1; ring
  rw [hp, hi] at h
  exact h.symm


open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- DOV E:FnzkW and E:Azkx: weak convergence of the actual normalized top
rows implies weak convergence of the centered finite Brownian readout, using
`rescaledBrownian_melon_reverse_firstPassage_law` and
`continuous_backwardFirstPassage`. -/
theorem rescaledBrownian_backward_readout_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → ProbabilityMeasure Ω)
    (k : ℕ) (n : ℕ → ℕ) (hk : ∀ m, k ≤ n m)
    (B : ∀ m, Fin (n m + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ m i, IsTwoSidedBrownianReal (B m i) (μ m).toMeasure)
    (hind : ∀ m, iIndepFun (B m) (μ m).toMeasure)
    (x z : ℝ) (hx : 0 < x)
    (hclock : ∀ m, 2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n m + 1, by omega⟩ z)
    (P : ProbabilityMeasure (RowProfiles k)) :
    let M := fun m ω => pitmanCanonicalAction (fun i =>
      (B m i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
    let rows := fun m ω (i : Fin (k + 1)) =>
      rescaledBrownianMelonRow ⟨n m + 1, by omega⟩ (M m ω ⟨i.val, by have := hk m; omega⟩)
    Tendsto (fun m => (μ m).map (rows m)) atTop (𝓝 P) →
    Tendsto (fun m => (μ m).map (fun ω =>
      rescaledMelonScale ⟨n m + 1, by omega⟩ *
        (lastPassage (k := n m - k) (fun j =>
          (M m ω (⟨j.val, by omega⟩ : Fin (n m + 1)).rev).comp
            ⟨Real.toNNReal, continuous_real_toNNReal⟩)
          ⟨(2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)),
            rescaledMelonTime ⟨n m + 1, by omega⟩ z), (hclock m).le⟩ -
          M m ω ⟨k, by have := hk m; omega⟩
            (rescaledMelonTime ⟨n m + 1, by omega⟩ z).toNNReal) +
        2 * x * (n m + 1 : ℝ) ^ (1 / 3 : ℝ))) atTop
      (𝓝 (P.map (fun f => -backwardFirstPassage f ⟨(z - x, z), by linarith⟩))) := by
  intro M rows hlim
  let J : TimeInterval := ⟨(z - x, z), by linarith⟩
  let V : RowProfiles k → ℝ := fun f => -backwardFirstPassage f J
  have hV : Continuous V :=
    (continuous_backwardFirstPassage.comp (continuous_id.prodMk continuous_const)).neg
  -- The continuous mapping theorem transfers weak convergence of the top rows.
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hV
  have hm (m : ℕ) : AEMeasurable (rows m) (μ m).toMeasure := by
    apply AEMeasurable.of_eval
    intro i
    apply (continuous_rescaledBrownianMelonRow _).measurable.comp_aemeasurable
    change AEMeasurable ((fun p => p ⟨i.val, by have := hk m; omega⟩) ∘ M m) (μ m).toMeasure
    apply (measurable_pi_apply _).comp_aemeasurable
    apply continuous_pitmanCanonicalAction.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro j
    exact (ContinuousMap.continuous_precomp
      (⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : C(ℝ≥0, ℝ))).measurable.comp_aemeasurable
        (hB m j).aemeasurable_and_zero_provider.1
  -- The finite reverse-melon identity identifies each actual readout law.
  have heq (m : ℕ) : (μ m).map (fun ω =>
      rescaledMelonScale ⟨n m + 1, by omega⟩ *
        (lastPassage (k := n m - k) (fun j =>
          (M m ω (⟨j.val, by omega⟩ : Fin (n m + 1)).rev).comp
            ⟨Real.toNNReal, continuous_real_toNNReal⟩)
          ⟨(2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)),
            rescaledMelonTime ⟨n m + 1, by omega⟩ z), (hclock m).le⟩ -
          M m ω ⟨k, by have := hk m; omega⟩
            (rescaledMelonTime ⟨n m + 1, by omega⟩ z).toNNReal) +
        2 * x * (n m + 1 : ℝ) ^ (1 / 3 : ℝ)) = ((μ m).map (rows m)).map V := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [AEMeasurable.map_map_of_aemeasurable hV.measurable.aemeasurable (hm m)]
    exact rescaledBrownian_melon_reverse_firstPassage_law (μ m).toMeasure (hk m)
      (B m) (hB m) (hind m) x z hx (hclock m)
  simpa only [← heq] using ht

/-- A common affine correction telescopes through the paths in DOV E:Azkx2. -/
theorem lastPassage_common_affine {k : ℕ} (f g : RowProfiles k)
    (a b : ℝ) (xy : TimeInterval)
    (hg : ∀ i t, g i t = f i t + a * t + b) :
    lastPassage g xy = lastPassage f xy + a * (xy.val.2 - xy.val.1) := by
  -- The common correction cancels in every adjacent row gap.
  have hgap : gapSum g (xy := xy) = gapSum f := by
    funext t
    unfold gapSum gap
    apply Finset.sum_congr rfl
    intro i _
    rw [hg, hg]
    ring
  -- The endpoint representation telescopes the remaining correction.
  rw [lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary,
    lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary, hgap, hg, hg]
  ring

/-- DOV E:Azkx2: detrended translation contributes exactly `2 * z * x`.
The hypothesis is the profile relation obtained by translating the parabolically
corrected rows. -/
theorem lastPassage_detrended_translate {k : ℕ} (f g : RowProfiles k)
    (x z : ℝ) (hx : 0 ≤ x)
    (hg : ∀ i t, g i t = f i (t - z) - 2 * z * t + z ^ 2) :
    lastPassage f ⟨(-z, x - z), by linarith⟩ =
      lastPassage g ⟨(0, x), hx⟩ + 2 * z * x := by
  let h : RowProfiles k := fun i => (f i).comp
    ⟨fun t => t - z, continuous_id.sub continuous_const⟩
  -- Translate the weak jump simplex and its endpoints.
  have ht := lastPassage_translate_rows f h (-z) (x - z) (by linarith)
    (fun _ => 0) (by intro i t _; simp [h, sub_eq_add_neg, add_comm])
  have hi : (⟨(0, x - z - -z), sub_nonneg.mpr (show -z ≤ x - z by linarith)⟩ :
      TimeInterval) = ⟨(0, x), hx⟩ := by
    apply Subtype.ext
    simp
  rw [hi] at ht
  -- The shared linear term telescopes along every path.
  have ha := lastPassage_common_affine g h (2 * z) (-z ^ 2) ⟨(0, x), hx⟩ (by
    intro i t
    change f i (t - z) = g i t + (2 * z) * t + (-z ^ 2)
    rw [hg]
    ring)
  rw [ht, ha]
  simp

/-- DOV L:reverseW and E:Azkx2: reflection and centered translation of the
Airy row law identify the backward readout with the centered forward readout.
The two displayed measure equalities are the profile-level symmetry laws. -/
theorem airy_backward_readout_law {k : ℕ} (P : ProbabilityMeasure (RowProfiles k))
    (x z : ℝ) (hx : 0 ≤ x)
    (hreflect : Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => -t, continuous_neg⟩) P.toMeasure = P.toMeasure)
    (htranslate : Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
        ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩) P.toMeasure = P.toMeasure) :
    P.map (fun f => -backwardFirstPassage f ⟨(z - x, z), by linarith⟩) =
    P.map (fun f => lastPassage (fun i => f i.rev) ⟨(0, x), hx⟩ + 2 * z * x) := by
  let R : RowProfiles k → RowProfiles k := fun f i =>
    (f i).comp ⟨fun t => -t, continuous_neg⟩
  let T : RowProfiles k → RowProfiles k := fun f i =>
    (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
      ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩
  let F : RowProfiles k → ℝ := fun f =>
    lastPassage (fun i => f i.rev) ⟨(-z, x - z), by linarith⟩
  let G : RowProfiles k → ℝ := fun f =>
    lastPassage (fun i => f i.rev) ⟨(0, x), hx⟩ + 2 * z * x
  have hR : Measurable R := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      (⟨fun t : ℝ => -t, continuous_neg⟩ : C(ℝ, ℝ))).comp (continuous_apply i)
  have hT : Measurable T := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp
      (⟨fun t : ℝ => t - z, continuous_id.sub continuous_const⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).add continuous_const
  have hF : Measurable F := by
    apply Continuous.measurable
    exact continuous_lastPassage.comp ((continuous_pi fun i => continuous_apply i.rev).prodMk
      continuous_const)
  have hG : Measurable G := by
    apply Continuous.measurable
    exact (continuous_lastPassage.comp ((continuous_pi fun i => continuous_apply i.rev).prodMk
      continuous_const)).add continuous_const
  -- Reflection identifies the backward functional pointwise.
  have hFR : (fun f => -backwardFirstPassage f ⟨(z - x, z), by linarith⟩) = F ∘ R := by
    funext f
    exact neg_backwardFirstPassage_reflect f x z hx
  -- Translation and the common affine correction give the forward functional.
  have hGT : F = G ∘ T := by
    funext f
    exact lastPassage_detrended_translate (fun i => f i.rev) (fun i => T f i.rev)
      x z hx (by intro i t; simp [T]; ring)
  -- Push forward the two profile symmetries through the readout maps.
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [hFR, ← Measure.map_map hF hR, hreflect, hGT,
    ← Measure.map_map hG hT, htranslate]

/-- DOV L:reverseW and E:Azkx2: the Brownian readout converges to the
centered forward Airy readout under the two profile symmetry laws, using
`rescaledBrownian_backward_readout_tendsto` and `airy_backward_readout_law`. -/
theorem rescaledBrownian_centered_forward_readout_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → ProbabilityMeasure Ω)
    (k : ℕ) (n : ℕ → ℕ) (hk : ∀ m, k ≤ n m)
    (B : ∀ m, Fin (n m + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ m i, IsTwoSidedBrownianReal (B m i) (μ m).toMeasure)
    (hind : ∀ m, iIndepFun (B m) (μ m).toMeasure)
    (x z : ℝ) (hx : 0 < x)
    (hclock : ∀ m, 2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n m + 1, by omega⟩ z)
    (P : ProbabilityMeasure (RowProfiles k))
    (hreflect : Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => -t, continuous_neg⟩) P.toMeasure = P.toMeasure)
    (htranslate : Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
        ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩) P.toMeasure = P.toMeasure) :
    let M := fun m ω => pitmanCanonicalAction (fun i =>
      (B m i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
    let rows := fun m ω (i : Fin (k + 1)) =>
      rescaledBrownianMelonRow ⟨n m + 1, by omega⟩ (M m ω ⟨i.val, by have := hk m; omega⟩)
    Tendsto (fun m => (μ m).map (rows m)) atTop (𝓝 P) →
    Tendsto (fun m => (μ m).map (fun ω =>
      rescaledMelonScale ⟨n m + 1, by omega⟩ *
        (lastPassage (k := n m - k) (fun j =>
          (M m ω (⟨j.val, by omega⟩ : Fin (n m + 1)).rev).comp
            ⟨Real.toNNReal, continuous_real_toNNReal⟩)
          ⟨(2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)),
            rescaledMelonTime ⟨n m + 1, by omega⟩ z), (hclock m).le⟩ -
          M m ω ⟨k, by have := hk m; omega⟩
            (rescaledMelonTime ⟨n m + 1, by omega⟩ z).toNNReal) +
        2 * x * (n m + 1 : ℝ) ^ (1 / 3 : ℝ))) atTop
      (𝓝 (P.map (fun f => lastPassage (fun i => f i.rev) ⟨(0, x), hx.le⟩ + 2 * z * x))) := by
  intro M rows hlim
  -- Transfer the Brownian limit through the distributional readout identity.
  have h := rescaledBrownian_backward_readout_tendsto μ k n hk B hB hind x z hx hclock P hlim
  rw [airy_backward_readout_law P x z hx.le hreflect htranslate] at h
  exact h

end PathLaws.DL

end

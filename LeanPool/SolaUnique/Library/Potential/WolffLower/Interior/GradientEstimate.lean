/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.SupersolutionMoments
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.NegativePowerEnergy
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# The local gradient estimate

Caccioppoli and the moment bounds control the local integral of
`|Dv|^(p-1)` by the essential infimum on the inner ball.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

private theorem WI2_scaled_annulus_cutoff {n : ℕ} {η₀ : (Fin n → ℝ) → ℝ}
    (hη₀s : ContDiff ℝ ∞ η₀) (hη₀r : ∀ z, 0 ≤ η₀ z ∧ η₀ z ≤ 1)
    (hη₀1 : ∀ z, len z ≤ 1 → η₀ z = 1) (hη₀ne : ∀ z, η₀ z ≠ 0 → len z < 33 / 32)
    {M : ℝ} (hM : ∀ z, len (fun i => fderiv ℝ η₀ z (Pi.single i 1)) ≤ M)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ y ∈ (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), η y = 1) ∧
      tsupport η ⊆ (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) ∧
      (∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ (3 / 4 * M) / r) ∧
      (∀ y, y ∉ (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) →
        (fun i => fderiv ℝ η y (Pi.single i 1)) = 0) ∧ (∀ y, 0 ≤ η y) := by
  set M' := 3 / 4 * M with hM'
  -- the cutoff: `1` on `B(x, 4r/3)`, support in `B(x, 11r/8)`, gradient at most `M'/r`
  have hs0 : 0 < 4 / 3 * r := by positivity
  set η : (Fin n → ℝ) → ℝ := fun y => η₀ ((4 / 3 * r)⁻¹ • (y - x)) with hηdef
  have hηs : ContDiff ℝ ∞ η :=
    hη₀s.comp ((contDiff_id.sub contDiff_const).const_smul (4 / 3 * r)⁻¹)
  have hlenA : ∀ y, len ((4 / 3 * r)⁻¹ • (y - x)) = (4 / 3 * r)⁻¹ * len (y - x) := fun y => by
    rw [PLaplace.len_smul, abs_inv, abs_of_pos hs0]
  have hη1 : ∀ y ∈ (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), η y = 1 := by
    intro y hy
    refine hη₀1 _ ?_
    rw [hlenA, inv_mul_le_iff₀ hs0, mul_one]
    exact (show len (y - x) < 4 / 3 * r from hy).le
  have hηne : ∀ y, η y ≠ 0 → len (y - x) < 11 / 8 * r := by
    intro y hy
    have h := hη₀ne _ hy
    rw [hlenA, inv_mul_lt_iff₀ hs0] at h
    linarith
  have htsη : tsupport η ⊆ {y | len (y - x) ≤ 11 / 8 * r} :=
    closure_minimal (fun y hy => (hηne y hy).le)
      (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
          continuous_const)
  have hηc : HasCompactSupport η :=
    (PLaplace.isCompact_euclidClosedBall x _).of_isClosed_subset (isClosed_tsupport _) htsη
  have htsB17 : tsupport η ⊆ (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 17 / 12 * r
    have h : len (y - x) ≤ 11 / 8 * r := htsη hy
    linarith
  have hDη : ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M' / r := by
    intro y
    rw [hηdef, WI2_fderiv_scaled hη₀s x (4 / 3 * r) y, PLaplace.len_smul, abs_inv, abs_of_pos hs0]
    calc (4 / 3 * r)⁻¹ * len (fun i => fderiv ℝ η₀ ((4 / 3 * r)⁻¹ • (y - x)) (Pi.single i 1))
        ≤ (4 / 3 * r)⁻¹ * M := mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 hs0.le)
      _ = M' / r := by
          rw [hM']
          field_simp
  have hDη0 : ∀ y, y ∉ (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) →
      (fun i => fderiv ℝ η y (Pi.single i 1)) = 0 := by
    intro y hy
    funext i
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ η z (Pi.single i 1))
      (fun h => hy (htsB17 (tsupport_fderiv_apply_subset ℝ _ h)))
  have hη0 : ∀ y, 0 ≤ η y := fun y => (hη₀r _).1
  exact ⟨η, hηs, hηc, hη1, htsB17, hDη, hDη0, hη0⟩

private theorem WI2_gradient_scale_algebra {n : ℕ} {r p a d Cc M' K₁ K₂ L : ℝ}
    (hr : 0 < r) (hD0 : 0 < d) (hM'0 : 0 ≤ M')
    (hLP : L ^ (p / (p - 1)) = r * d ^ a)
    (hLp : L ^ p = (r * d ^ a) ^ (p - 1)) :
    L ^ (p / (p - 1)) * (Cc * ((M' / r) ^ p * (K₁ * r ^ n * d ^ (p - 1 - a)))) +
      (L ^ p)⁻¹ * (K₂ * r ^ n * d ^ ((1 + a) * (p - 1))) =
      (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) * d ^ (p - 1) := by
  -- the algebra of the exponents
  have hrr : r ^ p = r ^ (p - 1) * r := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hr2 : r ^ ((n : ℝ) - p + 1) * r ^ (p - 1) = r ^ n := by
    rw [← Real.rpow_add hr, show (n : ℝ) - p + 1 + (p - 1) = (n : ℝ) by ring, Real.rpow_natCast]
  have hD1 : d ^ a * d ^ (p - 1 - a) = d ^ (p - 1) := by
    rw [← Real.rpow_add hD0]
    ring_nf
  have hD2 : d ^ (p - 1) * d ^ (a * (p - 1)) = d ^ ((1 + a) * (p - 1)) := by
    rw [← Real.rpow_add hD0]
    ring_nf
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  have hrp1 : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr _
  have hDa : 0 < d ^ (a * (p - 1)) := Real.rpow_pos_of_pos hD0 _
  have hLp' : (L ^ p)⁻¹ = (r ^ (p - 1) * d ^ (a * (p - 1)))⁻¹ := by
    rw [hLp, Real.mul_rpow hr.le (Real.rpow_nonneg hD0.le _), ← Real.rpow_mul hD0.le]
  rw [hLP, hLp', Real.div_rpow hM'0 hr.le, ← hD2, ← hD1]
  rw [← hr2]
  field_simp
  rw [hrr]
  ring

/-- **Gradient estimate for nonnegative supersolutions on a ball.** For `2 < p < n` and `κ ≥ 1`
there is `C ≥ 1` such that for every field with
coercivity `ν > 0` and growth `κν` on `Q`, every ball with `B(x, 2r) ⊆ Q`, every weak
supersolution `(v, H)` in `B(x, 2r)` with `v ≥ 0` a.e. there, and `m` the essential infimum of `v`
on `B(x, r)`: `|H|^{p-1}` is integrable on `B(x, 4r/3)` and
`∫_{B(x, 4r/3)} |H|^{p-1} ≤ C r^{n-p+1} m^{p-1}`. The conventions are those of
`Positive.weakHarnack`. For `δ > 0`, with `V = v + δ` and `m_δ = m + δ`: the Caccioppoli
inequality for `V^{-1-a}` (`PLaplace.WI2_cacc_neg`, small `a > 0`) with a cutoff equal to `1` on
`B(x, 4r/3)` and supported in `B(x, 11r/8)`, the moment bounds of `PLaplace.WI2_moment_le` for
the exponents `p - 1 - a` and `(1 + a)(p - 1)`, and the scaled Young inequality
`PLaplace.WI2_young_split` with `L = (r m_δ^a)^{(p-1)/p}` give the bound with `m_δ`; let
`δ → 0`. -/
theorem WI2_super_grad_le_ball (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution (euclidBall x (2 * r)) p b v H →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ m : ℝ, essInf (fun y => (v y : EReal))
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) →
        IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
          C * r ^ ((n : ℝ) - p + 1) * m ^ (p - 1) := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  -- the small exponent `a`
  set a := min (1 / 2) (p / (2 * ((n : ℝ) - p))) with ha_def
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_half : a ≤ 1 / 2 := min_le_left _ _
  have ha_np : a < p / ((n : ℝ) - p) :=
    (min_le_right _ _).trans_lt (div_lt_div_of_pos_left (by linarith) hnp (by linarith))
  have hT : (n : ℝ) * (p - 1) / ((n : ℝ) - p) = (p - 1) * (1 + p / ((n : ℝ) - p)) := by
    field_simp
    ring
  have hX : 0 < p / ((n : ℝ) - p) := by positivity
  have hq₁ : 0 < p - 1 - a ∧ p - 1 - a < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    refine ⟨by linarith, ?_⟩
    rw [hT]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < p - 1) hX]
  have hq₂ : 0 < (1 + a) * (p - 1) ∧ (1 + a) * (p - 1) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    refine ⟨by positivity, ?_⟩
    rw [hT]
    nlinarith [mul_lt_mul_of_pos_left ha_np (by linarith : (0 : ℝ) < p - 1)]
  obtain ⟨Cc, hCc0, hCc⟩ := WI2_cacc_neg n p κ a hp1 (by linarith) ha0
  obtain ⟨K₁, hK₁0, hK₁⟩ := WI2_moment_le n p κ ⟨hp2, hpn⟩ hκ hq₁
  obtain ⟨K₂, hK₂0, hK₂⟩ := WI2_moment_le n p κ ⟨hp2, hpn⟩ hκ hq₂
  obtain ⟨η₀, hη₀s, hη₀r, hη₀1, hη₀ne, -, M, hM0, hM⟩ :=
    WI2_exists_unit_cutoff n (c := 33 / 32) (by norm_num)
  set M' := 3 / 4 * M with hM'
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨max 1 (Cc * M' ^ p * K₁ + K₂), le_max_left _ _, ?_⟩
  intro Q b ν hν hb x r hr hBQ v H hv hv0 m hm
  have hB43_2 := PLaplace.euclidBall_mono x (r := 4 / 3 * r) (s := 2 * r) (by linarith)
  have hB17_2 := PLaplace.euclidBall_mono x (r := 17 / 12 * r) (s := 2 * r) (by linarith)
  have hB43_17 := PLaplace.euclidBall_mono x (r := 4 / 3 * r) (s := 17 / 12 * r) (by linarith)
  have hBm43 : MeasurableSet (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) :=
    (euclidBall x (4 / 3 * r)).isOpen.measurableSet
  have hBm17 : MeasurableSet (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) :=
    (euclidBall x (17 / 12 * r)).isOpen.measurableSet
  have hm0 : 0 ≤ m := by
    have h : (0 : EReal) ≤
        essInf (fun y => (v y : EReal)) (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
      refine le_essInf_of_ae_le 0 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (PLaplace.euclidBall_mono x (r := r) (s := 2 * r) (by linarith)) hv0]
        with y hy
      exact_mod_cast hy
    rw [hm] at h
    exact_mod_cast h
  have hrnz : volume.restrict (euclidBall x r : Set (Fin n → ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact PLaplace.volume_euclidBall_ne_zero x hr
  obtain ⟨η, hηs, hηc, hη1, htsB17, hDη, hDη0, hη0⟩ :=
    WI2_scaled_annulus_cutoff hη₀s hη₀r hη₀1 hη₀ne hM x hr
  -- integrability of the gradient on `B(x, 4r/3)`
  have hcl := Positive.Z3_closure_euclidBall_subset x (4 / 3 * r)
  have hHm : MemLp H (ENNReal.ofReal p)
      (volume.restrict (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))) :=
    hv.2.1.2.1 (euclidBall x (4 / 3 * r))
      ((PLaplace.isCompact_euclidClosedBall x _).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans fun y (hy : len (y - x) ≤ 4 / 3 * r) => (show len (y - x) < 2 * r by linarith))
  have hHaesm : AEStronglyMeasurable (fun y => len (H y) ^ (p - 1))
      (volume.restrict (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))) :=
    ((PLaplace.continuous_len.comp_aestronglyMeasurable
        hHm.aestronglyMeasurable).aemeasurable.pow_const
      _).aestronglyMeasurable
  -- the bound for a fixed `δ > 0`
  have hmain : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
        volume ∧
      ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
        (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) * (m + δ) ^ (p - 1) := by
    intro δ hδ
    have hmδ : essInf (fun y => ((v y + δ : ℝ) : EReal))
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = ((m + δ : ℝ) : EReal) := by
      have h := WI2_essInf_sub_const hrnz hm (-δ)
      simpa only [sub_neg_eq_add] using h
    have hD0 : 0 < m + δ := by linarith
    obtain ⟨hI1, hJ1⟩ := hK₁ Q b ν hν hb x r hr hBQ v H hv hv0 δ hδ (m + δ) hmδ
    obtain ⟨hI2, hJ2⟩ := hK₂ Q b ν hν hb x r hr hBQ v H hv hv0 δ hδ (m + δ) hmδ
    obtain ⟨hIc, hJc⟩ := hCc Q b ν hν hb (euclidBall x (2 * r)) hBQ v H hv hv0 δ hδ η hηs hηc
      (htsB17.trans hB17_2) hη0
    have hVpos : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
        0 < v y + δ := hv0.mono fun y hy => by linarith
    -- the right side of the Caccioppoli inequality
    have hR : ∫ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)),
        (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p ≤
        (M' / r) ^ p * ∫ y in (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ (p - 1 - a) := by
      have hg : Integrable (fun y => (M' / r) ^ p * (euclidBall x (17 / 12 * r) :
          Set (Fin n → ℝ)).indicator (fun y => (v y + δ) ^ (p - 1 - a)) y)
          (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) :=
        (IntegrableOn.integrable_indicator
          (μ := volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ)))
          (hI1.mono_measure Measure.restrict_le_self) hBm17).const_mul _
      refine (integral_mono_of_nonneg ?_ hg ?_).trans_eq ?_
      · filter_upwards [hVpos] with y hy
        exact mul_nonneg (Real.rpow_pos_of_pos hy _).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      · filter_upwards [hVpos] with y hy
        by_cases hy17 : y ∈ (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ))
        · rw [Set.indicator_of_mem hy17, mul_comm ((M' / r) ^ p)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hDη y) (by linarith))
            (Real.rpow_pos_of_pos hy _).le
        · rw [Set.indicator_of_notMem hy17, hDη0 y hy17]
          simp [len, dot, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [integral_const_mul, integral_indicator hBm17, Measure.restrict_restrict hBm17,
          Set.inter_eq_left.2 hB17_2]
    -- the scaled Young inequality on `B(x, 4r/3)`
    have hrD : 0 < r * (m + δ) ^ a := by positivity
    set L := (r * (m + δ) ^ a) ^ ((p - 1) / p) with hL
    have hL0 : 0 < L := Real.rpow_pos_of_pos hrD _
    have hp1' : 0 < p - 1 := by linarith
    have hLP : L ^ (p / (p - 1)) = r * (m + δ) ^ a := by
      rw [hL, ← Real.rpow_mul hrD.le, show (p - 1) / p * (p / (p - 1)) = 1 by field_simp,
        Real.rpow_one]
    have hLp : L ^ p = (r * (m + δ) ^ a) ^ (p - 1) := by
      rw [hL, ← Real.rpow_mul hrD.le, show (p - 1) / p * p = p - 1 by field_simp]
    have heP : (1 + a) * (p - 1) / p * (p / (p - 1)) = 1 + a := by field_simp
    have hep : (1 + a) * (p - 1) / p * p = (1 + a) * (p - 1) := by field_simp
    have hF1 : IntegrableOn (fun y => len (H y) ^ p * (v y + δ) ^ (-(1 + a)))
        (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) volume := by
      have h1 : IntegrableOn (fun y => η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))))
          (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume := hIc
      refine (h1.mono_set hB43_2).congr_fun (fun y hy => ?_) hBm43
      simp only [hη1 y hy, Real.one_rpow, one_mul]
    have hF2 : IntegrableOn (fun y => (v y + δ) ^ ((1 + a) * (p - 1)))
        (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) volume := hI2.mono_set hB43_17
    have hG : IntegrableOn (fun y => L ^ (p / (p - 1)) * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) +
        (L ^ p)⁻¹ * (v y + δ) ^ ((1 + a) * (p - 1)))
        (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) volume :=
      (hF1.const_mul _).add (hF2.const_mul _)
    have hYoung : ∀ᵐ y ∂(volume.restrict (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))),
        len (H y) ^ (p - 1) ≤ L ^ (p / (p - 1)) * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) +
          (L ^ p)⁻¹ * (v y + δ) ^ ((1 + a) * (p - 1)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB43_2 hVpos] with y hy
      have h := WI2_young_split (e := (1 + a) * (p - 1) / p) (h := len (H y)) hp1 hL0
        (Real.sqrt_nonneg _) hy
      rwa [heP, hep] at h
    have hHint : IntegrableOn (fun y => len (H y) ^ (p - 1))
        (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) volume :=
      hG.mono' hHaesm (hYoung.mono fun y hy => by
        have hl : 0 ≤ len (H y) ^ (p - 1) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
        rw [Real.norm_of_nonneg hl]
        exact hy)
    refine ⟨hHint, ?_⟩
    have hJ : ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
        L ^ (p / (p - 1)) * (∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
          len (H y) ^ p * (v y + δ) ^ (-(1 + a))) +
        (L ^ p)⁻¹ * ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ ((1 + a) * (p - 1)) := by
      refine (integral_mono_ae hHint hG hYoung).trans_eq ?_
      rw [integral_add (hF1.const_mul _) (hF2.const_mul _), integral_const_mul, integral_const_mul]
    have hJ1' : ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
        len (H y) ^ p * (v y + δ) ^ (-(1 + a)) ≤
        Cc * ((M' / r) ^ p * (K₁ * r ^ n * (m + δ) ^ (p - 1 - a))) := by
      have hnn : 0 ≤ᵐ[volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))]
          fun y => η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) :=
        hVpos.mono fun y hy => mul_nonneg (Real.rpow_nonneg (hη0 y) _)
          (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_pos_of_pos hy _).le)
      calc ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
            len (H y) ^ p * (v y + δ) ^ (-(1 + a))
          = ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
              η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) :=
            setIntegral_congr_fun hBm43 fun y hy => by simp only [hη1 y hy, Real.one_rpow, one_mul]
        _ ≤ ∫ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)),
              η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) :=
            setIntegral_mono_set hIc hnn (ae_of_all _ hB43_2)
        _ ≤ Cc * ∫ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)),
              (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := hJc
        _ ≤ Cc * ((M' / r) ^ p * ∫ y in (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)),
              (v y + δ) ^ (p - 1 - a)) := mul_le_mul_of_nonneg_left hR hCc0.le
        _ ≤ Cc * ((M' / r) ^ p * (K₁ * r ^ n * (m + δ) ^ (p - 1 - a))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ1 (by positivity)) hCc0.le
    have hJ2' : ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)),
        (v y + δ) ^ ((1 + a) * (p - 1)) ≤ K₂ * r ^ n * (m + δ) ^ ((1 + a) * (p - 1)) := by
      refine (setIntegral_mono_set hI2 ?_ (ae_of_all _ hB43_17)).trans hJ2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB17_2 hVpos] with y hy
      exact (Real.rpow_pos_of_pos hy _).le
    calc ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1)
        ≤ L ^ (p / (p - 1)) * (Cc * ((M' / r) ^ p * (K₁ * r ^ n * (m + δ) ^ (p - 1 - a)))) +
          (L ^ p)⁻¹ * (K₂ * r ^ n * (m + δ) ^ ((1 + a) * (p - 1))) :=
          hJ.trans (add_le_add (mul_le_mul_of_nonneg_left hJ1' (Real.rpow_nonneg hL0.le _))
            (mul_le_mul_of_nonneg_left hJ2' (inv_nonneg.2 (Real.rpow_nonneg hL0.le _))))
      _ = _ := WI2_gradient_scale_algebra hr hD0 hM'0 hLP hLp
  refine ⟨(hmain 1 one_pos).1, ?_⟩
  have hlim : Tendsto (fun δ : ℝ => (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) *
      (m + δ) ^ (p - 1)) (𝓝[>] 0)
      (𝓝 ((Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) * m ^ (p - 1))) := by
    have hc : Continuous (fun δ : ℝ => (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) *
        (m + δ) ^ (p - 1)) :=
      continuous_const.mul ((Real.continuous_rpow_const (q := p - 1) (by linarith)).comp
        (continuous_const.add continuous_id))
    have h := hc.tendsto 0
    simp only [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hbound := ge_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => (hmain δ hδ).2)
  calc ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1)
      ≤ (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) * m ^ (p - 1) := hbound
    _ ≤ max 1 (Cc * M' ^ p * K₁ + K₂) * r ^ ((n : ℝ) - p + 1) * m ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hm0 _)

/-- **Reduction of the gradient estimate on `U` to the normalized one on the ball.** Restrict the
supersolution to `B(x, 2r)`, subtract `ℓ`, and take `κ = max 1 (Λ/ν)`. -/
theorem WI2_super_grad_of_ball {n : ℕ} (p : ℝ) (ν Λ : ℝ) (hν : 0 < ν)
    (hball : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν' : ℝ), 0 < ν' →
      Positive.StructureOn Q p ν' (max 1 (Λ / ν) * ν') b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution (euclidBall x (2 * r)) p b v H →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ m : ℝ, essInf (fun y => (v y : EReal))
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) →
        IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
          C * r ^ ((n : ℝ) - p + 1) * m ^ (p - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution U p b v H →
      ∀ ℓ m : ℝ, (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), ℓ ≤ v y) →
        essInf (fun y => (v y : EReal)) (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) =
          (m : EReal) →
        IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
          C * r ^ ((n : ℝ) - p + 1) * (m - ℓ) ^ (p - 1) := by
  obtain ⟨C, hC1, hC⟩ := hball
  refine ⟨C, hC1, ?_⟩
  intro U b hb x r hr hsub v H hv ℓ m hℓ hmEq
  have hΛκ : Λ ≤ max 1 (Λ / ν) * ν := by
    calc Λ = Λ / ν * ν := by field_simp
      _ ≤ max 1 (Λ / ν) * ν := mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le
  have hBU : euclidBall x (2 * r) ≤ U :=
    SetLike.coe_subset_coe.1 fun y (hy : len (y - x) < 2 * r) =>
      hsub (show len (y - x) ≤ 2 * r from hy.le)
  have hv' := WI2_isSupersolution_sub_const (WI2_isSupersolution_restrict hBU hv) ℓ
  have hnn : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y - ℓ :=
    hℓ.mono fun y hy => sub_nonneg.2 hy
  have hrnz : volume.restrict (euclidBall x r : Set (Fin n → ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    have hx : x ∈ (euclidBall x r : Set (Fin n → ℝ)) := by
      change len (x - x) < r
      simp [len, dot, hr]
    exact (euclidBall x r).isOpen.measure_ne_zero volume ⟨x, hx⟩
  exact hC U b ν hν (WI2_structureOn_mono hΛκ hb) x r hr hBU (fun y => v y - ℓ) H hv' hnn
    (m - ℓ) (WI2_essInf_sub_const hrnz hmEq ℓ)

/-- **Gradient estimate for supersolutions.** For `2 < p < n` and `ν, Λ > 0` there is
`C = C(n, p, ν, Λ) ≥ 1` such that for every open `U`, structural field `b` on `U`, closed ball
`Bc(x, 2r) ⊆ U`, `r > 0`, weak supersolution `(v, H)` in `U`, and reals `ℓ ≤ v` a.e. on
`B(x, 2r)` and `m` the essential infimum of `v` on `B(x, r)`: `|H|^{p-1}` is integrable on
`B(x, 4r/3)` and `∫_{B(x, 4r/3)} |H|^{p-1} ≤ C r^{n-p+1} (m - ℓ)^{p-1}`. It follows from the
normalized estimate on the ball. -/
theorem WI2_super_grad_le {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution U p b v H →
      ∀ ℓ m : ℝ, (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), ℓ ≤ v y) →
        essInf (fun y => (v y : EReal)) (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) =
          (m : EReal) →
        IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
          C * r ^ ((n : ℝ) - p + 1) * (m - ℓ) ^ (p - 1) :=
  WI2_super_grad_of_ball p ν Λ hν
    (WI2_super_grad_le_ball n p (max 1 (Λ / ν)) ⟨hp, hpn⟩ (le_max_left _ _))

end PLaplace

end

/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Recurrence
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Energy
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# The De Giorgi `Lᵖ`–`L^∞` bound between two radii

`essSup_posPart_le_rpow_mean`: for `2 < p < n` and `κ ≥ 1` there are `C ≥ 1` and `γ = n / p`
such that for every weak subsolution `v` of a structural field in `Q` and every pair of radii
`0 < ρ < σ` with `{|y - x| ≤ σ} ⊆ Q`, `(v₊)^p` is integrable on `B(x, σ)` and
`ess sup_{B(x, ρ)} v₊ ≤ C (σ / (σ - ρ))^γ (⨍_{B(x, σ)} (v₊)^p)^{1/p}`.

The levels are measured in `Lᵖ` norms, using the volume bound `|B(x, σ)| ≤ (2σ)^n`.
1. Cutoffs (`PLaplace.exists_cutoff`): `η = S((R² - |y - x|²)/(R² - r²))` with Mathlib's smooth
   transition `S` equals `1` on `B̄(x, r)`, vanishes off `B̄(x, R)`, and `|Dη| ≤ M / (R - r)`.
2. Jets: the truncated positive part `min((v - l)₊, 2K) = T_K(v - l - K) + K` is a local jet
   (`U3_posPart_min_locJet`, from `trunc_locJet` and constant shifts `PLaplace.add_const_locJet`);
   the product rule with a smooth cutoff (`PLaplace.hasWeakGradient_smooth_mul`) puts `η w` in
   `W^{1,p}(Q)`
   and, with compact support, in `W^{1,p}_0(Q)` (`mem_zeroTraceSubspace_of_isCompact`), so
   `sobolev_zero` bounds `‖η w‖_{p*}` (`PLaplace.sobolev_mul`).
3. One step (`U3_step`), radii `r₁ < r₀`, levels `l₀ < l₁`: the energy bound
   `upperLevel_energy_le`, Hölder on `{v > l₁}` (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`,
   exponent `1/p - 1/p* = 1/n`), Chebyshev (`meas_ge_le_mul_pow_eLpNorm_eNorm`) and Fatou as
   `K → ∞` (`Lp.eLpNorm_lim_le_liminf_eLpNorm`) give
   `‖(v - l₁)₊‖_{Lᵖ(B_{r₁})} ≤ C (r₀ - r₁)⁻¹ (l₁ - l₀)^{-p/n} ‖(v - l₀)₊‖_{Lᵖ(B_{r₀})}^{1 + p/n}`.
4. Iteration with `ρ_j = ρ + (σ - ρ) 2^{-j}`, `k_j = k - k 2^{-j}`: `Z_{j+1} ≤ a b^j Z_j^{1 + δ}`,
   `δ = p/n`, `a = K (σ - ρ)⁻¹ k^{-δ}`, `b = 2^{1 + δ}` (`U3_coeff`). For every
   `k > C₀ (σ/(σ - ρ))^{n/p} (⨍ (v₊)^p)^{1/p}` the smallness holds (`U3_small`), so
   `tendsto_zero_of_level_recurrence` gives `(v - k)₊ = 0` a.e. on `B(x, ρ)`; letting `k` decrease
   to the bound gives the claim.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section U3Helpers

open Metric
open scoped ENNReal NNReal

/-! ### Local jets -/

/-- The truncated positive part `min ((u - k)₊) (2K) = T_K(u - k - K) + K` is a local jet with
gradient `1_{|u - k - K| < K} G`. -/
theorem U3_posPart_min_locJet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr u G) (k K : ℝ) (hK : 0 < K) :
    MemSobolevLoc Q r hr (fun x => min (max (u x - k) 0) (2 * K))
      (fun x => if |u x - (k + K)| < K then G x else 0) := by
  have h1 := PLaplace.add_const_locJet (trunc_locJet hr K hK (PLaplace.add_const_locJet h (-(k +
      K)))) K
  have e1 : (fun x => trunc K hK (u x + -(k + K)) + K) =
      fun x => min (max (u x - k) 0) (2 * K) := by
    funext x
    simp only [trunc]
    rcases le_total (u x - k) 0 with h0 | h0 <;> rcases le_total (u x - k) (2 * K) with h2 | h2
    · rw [max_eq_right h0, min_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    · linarith
    · rw [max_eq_left h0, min_eq_left h2, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h0, min_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have e2 : (fun x => if |u x + -(k + K)| < K then G x else 0) =
      fun x => if |u x - (k + K)| < K then G x else 0 := by
    funext x
    rw [← sub_eq_add_neg]
  rw [e1, e2] at h1
  exact h1

/-! ### Integrability and measurability -/

/-! ### One step of the iteration -/

private theorem U3_capped_iteration_bound
    (n : ℕ)
    (p : ℝ)
    (hp1 : 1 < p)
    (CS : ℝ)
    (M : ℝ)
    (A : ℝ)
    (hCS : 0 < CS)
    (hA : 0 ≤ A)
    (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (hS : ∀ (w : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → Fin n → ℝ), MemSobolevLoc Q p hp1.le w H → ∀
      (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ ↑Q → eLpNorm (fun
      x => η x * w x) (ENNReal.ofReal (↑n * p / (↑n - p))) (volume.restrict ↑Q) ≤ ENNReal.ofReal
      CS * eLpNorm (fun x => len (η x • H x + w x • fun i => (fderiv ℝ η x) (Pi.single i 1)))
      (ENNReal.ofReal p) (volume.restrict ↑Q))
    (v : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Fin n → ℝ)
    (hv : MemSobolevLoc Q p hp1.le v G)
    (x : Fin n → ℝ)
    (r1 : ℝ)
    (r0 : ℝ)
    (l0 : ℝ)
    (l1 : ℝ)
    (hl : l0 < l1)
    (hP1 : 1 ≤ ENNReal.ofReal p)
    (hP0 : ENNReal.ofReal p ≠ 0)
    (hPt : (ENNReal.ofReal p).toReal = p)
    (hps : p ≤ ↑n * p / (↑n - p))
    (hPs : (ENNReal.ofReal (↑n * p / (↑n - p))).toReal = ↑n * p / (↑n - p))
    (hexp : 1 / p - 1 / (↑n * p / (↑n - p)) = 1 / (n : ℝ))
    (B1 : Set (Fin n → ℝ))
    (B1Definition : B1 = ↑(euclidBall x r1))
    (B0 : Set (Fin n → ℝ))
    (B0Definition : B0 = ↑(euclidBall x r0))
    (hB1m : MeasurableSet B1)
    (hB1B0 : B1 ⊆ B0)
    (hB1Q : B1 ⊆ ↑Q)
    (hvB1 : MemLp v (ENNReal.ofReal p) (volume.restrict B1))
    (η : (Fin n → ℝ) → ℝ)
    (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hη0 : ∀ (y : Fin n → ℝ), 0 ≤ η y)
    (L : ℝ)
    (LDefinition : L = 2 * M / (r0 - r1))
    (hηQ : tsupport η ⊆ ↑Q)
    (hK : IsCompact (tsupport η))
    (hKm : MeasurableSet (tsupport η))
    (hηB1 : ∀ y ∈ B1, η y = 1)
    (Dη : (Fin n → ℝ) → Fin n → ℝ)
    (DηDefinition : Dη = fun y i => (fderiv ℝ η y) (Pi.single i 1))
    (hDηK : ∀ y ∉ tsupport η, Dη y = 0)
    (hDηc : Continuous Dη)
    (g' : (Fin n → ℝ) → ℝ)
    (g'Definition : g' = fun y => max (v y - l1) 0)
    (g0 : (Fin n → ℝ) → ℝ)
    (g0Definition : g0 = fun y => max (v y - l0) 0)
    (H' : (Fin n → ℝ) → Fin n → ℝ)
    (H'Definition : H' = fun y => if l1 < v y then G y else 0)
    (X : (Fin n → ℝ) → ℝ)
    (XDefinition : X = fun y => η y * len (H' y))
    (Y : (Fin n → ℝ) → ℝ)
    (YDefinition : Y = fun y => g' y * len (Dη y))
    (N0 : ℝ≥0∞)
    (N0Definition : N0 = eLpNorm g0 (ENNReal.ofReal p) (volume.restrict B0))
    (hg'0 : ∀ (y : Fin n → ℝ), 0 ≤ g' y)
    (hg00 : ∀ (y : Fin n → ℝ), 0 ≤ g0 y)
    (hX0 : ∀ (y : Fin n → ℝ), 0 ≤ X y)
    (hY0 : ∀ (y : Fin n → ℝ), 0 ≤ Y y)
    (hpc : ∀ (c : ℝ), Continuous fun t => max (t - c) 0)
    (hXY : eLpNorm X (ENNReal.ofReal p) (volume.restrict ↑Q) ≤ ENNReal.ofReal (A ^ (1 / p)) *
      eLpNorm Y (ENNReal.ofReal p) (volume.restrict ↑Q))
    (hYB : eLpNorm Y (ENNReal.ofReal p) (volume.restrict ↑Q) ≤ ENNReal.ofReal L * N0) :
    eLpNorm g' (ENNReal.ofReal p) (volume.restrict B1) ≤ ENNReal.ofReal (CS * (A ^ (1 / p) + 1) *
      L) * N0 * ((ENNReal.ofReal (l1 - l0))⁻¹ ^ p * N0 ^ p) ^ (1 / (n : ℝ)) := by
  subst B1Definition
  let B1 : Set (Fin n → ℝ) := ↑(euclidBall x r1)
  subst B0Definition
  let B0 : Set (Fin n → ℝ) := ↑(euclidBall x r0)
  subst LDefinition
  let L : ℝ := 2 * M / (r0 - r1)
  subst DηDefinition
  let Dη : (Fin n → ℝ) → Fin n → ℝ := fun y i => (fderiv ℝ η y) (Pi.single i 1)
  subst g'Definition
  let g' : (Fin n → ℝ) → ℝ := fun y => max (v y - l1) 0
  subst g0Definition
  let g0 : (Fin n → ℝ) → ℝ := fun y => max (v y - l0) 0
  subst H'Definition
  let H' : (Fin n → ℝ) → Fin n → ℝ := fun y => if l1 < v y then G y else 0
  subst XDefinition
  let X : (Fin n → ℝ) → ℝ := fun y => η y * len (H' y)
  subst YDefinition
  let Y : (Fin n → ℝ) → ℝ := fun y => g' y * len (Dη y)
  subst N0Definition
  let N0 : ℝ≥0∞ := eLpNorm g0 (ENNReal.ofReal p) (volume.restrict B0)
  have hbound : ∀ N : ℕ, eLpNorm (fun y => min (g' y) (2 * ((N : ℝ) + 1))) (ENNReal.ofReal p)
      (volume.restrict B1) ≤
      ENNReal.ofReal CS * ((ENNReal.ofReal (A ^ (1 / p)) + 1) * (ENNReal.ofReal L * N0)) *
        ((ENNReal.ofReal (l1 - l0))⁻¹ ^ p * N0 ^ p) ^ (1 / (n : ℝ)) := by
    intro N
    have hKN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hjet := U3_posPart_min_locJet hp1.le hv l1 ((N : ℝ) + 1) hKN0
    set KN : ℝ := (N : ℝ) + 1 with hKN
    set wN : (Fin n → ℝ) → ℝ := fun y => min (g' y) (2 * KN) with hwN
    set HN : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun y => if |v y - (l1 + KN)| < KN then G y else 0 with hHN
    have hSN := hS wN HN hjet η hη hηc hηQ
    have hwNK : MemLp wN (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
      PLaplace.memLp_of_isCompact hjet.1 hK hηQ
    have hHNK : MemLp HN (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
      PLaplace.memLp_of_isCompact hjet.2.1 hK hηQ
    -- the gradient of `η wN`
    have hgm : AEStronglyMeasurable (fun y => len (η y • HN y + wN y • Dη y))
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
      refine (PLaplace.aestronglyMeasurable_of_vanish hKm
          (PLaplace.continuous_len.comp_aestronglyMeasurable
        ((hη.continuous.aestronglyMeasurable.smul hHNK.aestronglyMeasurable).add
          (hwNK.aestronglyMeasurable.smul hDηc.aestronglyMeasurable))) fun y hy => ?_).restrict
      change len (η y • HN y + wN y • Dη y) = 0
      have hzero : Dη y = 0 := hDηK y hy
      rw [image_eq_zero_of_notMem_tsupport hy, hzero]
      simp [PLaplace.len_zero]
    have hgrad : eLpNorm (fun y => len (η y • HN y + wN y • Dη y)) (ENNReal.ofReal p)
        (volume.restrict (Q : Set (Fin n → ℝ))) ≤
        (ENNReal.ofReal (A ^ (1 / p)) + 1) * (ENNReal.ofReal L * N0) := by
      have hpt : ∀ y, ‖len (η y • HN y + wN y • Dη y)‖ ≤ ‖(X + Y) y‖ := by
        intro y
        rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg (hX0 y) (hY0 y))]
        refine (PLaplace.len_add_le _ _).trans ?_
        rw [PLaplace.len_smul, PLaplace.len_smul, abs_of_nonneg (hη0 y),
          abs_of_nonneg (le_min (hg'0 y) (by linarith))]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (hη0 y))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (PLaplace.len_nonneg _))
        simp only [hHN]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (by linarith [(abs_lt.1 h1).1]) h2
        · rw [PLaplace.len_zero]
          exact PLaplace.len_nonneg _
        · exact le_rfl
      calc eLpNorm (fun y => len (η y • HN y + wN y • Dη y)) (ENNReal.ofReal p)
            (volume.restrict (Q : Set (Fin n → ℝ)))
          ≤ eLpNorm (X + Y) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
            eLpNorm_mono hgm hpt
        _ ≤ eLpNorm X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) +
            eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
            eLpNorm_add_le hP1
        _ ≤ ENNReal.ofReal (A ^ (1 / p)) *
              eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) +
            eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
            add_le_add hXY le_rfl
        _ = (ENNReal.ofReal (A ^ (1 / p)) + 1) *
              eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by ring
        _ ≤ (ENNReal.ofReal (A ^ (1 / p)) + 1) * (ENNReal.ofReal L * N0) := by gcongr
    -- Hölder on `{v > l₁}` and Chebyshev
    set S : Set (Fin n → ℝ) := {y | l1 < v y} with hSdef
    have hwNm : AEStronglyMeasurable (fun y => η y * wN y) (volume.restrict B1) :=
      hη.continuous.aestronglyMeasurable.mul
        (((hpc l1).min continuous_const).comp_aestronglyMeasurable hvB1.aestronglyMeasurable)
    have e1 : eLpNorm wN (ENNReal.ofReal p) (volume.restrict B1) =
        eLpNorm (fun y => η y * wN y) (ENNReal.ofReal p) (volume.restrict B1) :=
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hB1m fun y hy => by
        change wN y = η y * wN y
        rw [hηB1 y hy, one_mul])
    have hsupp : Function.support (fun y => η y * wN y) ⊆ S := by
      intro y hy
      by_contra h
      apply hy
      have h' : ¬ l1 < v y := h
      have h0 : g' y = 0 := max_eq_right (by linarith [not_lt.1 h'])
      change η y * min (g' y) (2 * KN) = 0
      rw [h0, min_eq_left (by linarith), mul_zero]
    have e2 : eLpNorm (fun y => η y * wN y) (ENNReal.ofReal p) (volume.restrict B1) =
        eLpNorm (fun y => η y * wN y) (ENNReal.ofReal p) ((volume.restrict B1).restrict S) :=
      (eLpNorm_restrict_eq_of_support_subset hwNm hsupp).symm
    have hHol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume.restrict B1).restrict S)
      (ENNReal.ofReal_le_ofReal hps) hwNm.restrict
    rw [hPt, hPs, hexp, Measure.restrict_apply_univ] at hHol
    have hmono : eLpNorm (fun y => η y * wN y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        ((volume.restrict B1).restrict S) ≤
        eLpNorm (fun y => η y * wN y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict (Q : Set (Fin n → ℝ))) :=
      eLpNorm_mono_measure _ (Measure.restrict_le_self.trans (Measure.restrict_mono hB1Q le_rfl))
    have hcheb : volume.restrict B1 S ≤ (ENNReal.ofReal (l1 - l0))⁻¹ ^ p * N0 ^ p := by
      have hε : ENNReal.ofReal (l1 - l0) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      have h := meas_ge_le_mul_pow_eLpNorm_eNorm (volume.restrict B0) hP0 ENNReal.ofReal_ne_top
        (f := g0) hε (fun h => absurd h ENNReal.ofReal_ne_top)
      rw [hPt] at h
      refine le_trans ?_ h
      refine (Measure.le_iff'.1 (Measure.restrict_mono hB1B0 le_rfl) S).trans
        (measure_mono fun y hy => ?_)
      have hy' : l1 < v y := hy
      change ENNReal.ofReal (l1 - l0) ≤ ‖g0 y‖ₑ
      rw [Real.eNorm_eq_ofReal (hg00 y)]
      exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (by linarith))
    calc eLpNorm (fun y => min (g' y) (2 * KN)) (ENNReal.ofReal p) (volume.restrict B1)
        = eLpNorm (fun y => η y * wN y) (ENNReal.ofReal p) ((volume.restrict B1).restrict S) :=
          e1.trans e2
      _ ≤ eLpNorm (fun y => η y * wN y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            ((volume.restrict B1).restrict S) * volume.restrict B1 S ^ (1 / (n : ℝ)) := hHol
      _ ≤ ENNReal.ofReal CS * ((ENNReal.ofReal (A ^ (1 / p)) + 1) * (ENNReal.ofReal L * N0)) *
            ((ENNReal.ofReal (l1 - l0))⁻¹ ^ p * N0 ^ p) ^ (1 / (n : ℝ)) := by
          gcongr
          exact hmono.trans (hSN.trans (mul_le_mul' le_rfl hgrad))
  -- Fatou as the truncation height tends to infinity
  have hlim : ∀ y, Tendsto (fun N : ℕ => min (g' y) (2 * ((N : ℝ) + 1))) atTop (𝓝 (g' y)) := by
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈g' y⌉₊] with N hN
    have h1 : g' y ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact (min_eq_left (by linarith)).symm
  have hmeasN : ∀ N : ℕ, AEStronglyMeasurable (fun y => min (g' y) (2 * ((N : ℝ) + 1)))
      (volume.restrict B1) := fun N =>
    ((hpc l1).min continuous_const).comp_aestronglyMeasurable hvB1.aestronglyMeasurable
  have hg'm : AEStronglyMeasurable g' (volume.restrict B1) :=
    (hpc l1).comp_aestronglyMeasurable hvB1.aestronglyMeasurable
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) hmeasN g' hg'm
    (ae_of_all _ hlim)
  refine hF.trans ((liminf_le_of_frequently_le' (Frequently.of_forall hbound)).trans
    (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (mul_nonneg hCS.le (add_nonneg (Real.rpow_nonneg hA _) zero_le_one)),
    ENNReal.ofReal_mul hCS.le, ENNReal.ofReal_add (Real.rpow_nonneg hA _) zero_le_one,
    ENNReal.ofReal_one]
  ring

/-- One De Giorgi step between the radii `r₁ < r₀` and the levels `l₀ < l₁`: with a cutoff `η`
between `B_{r₁}` and `B_{(r₀ + r₁)/2}`, the Sobolev inequality for `η min((v - l₁)₊, 2K)`, the
energy bound, Hölder on `{v > l₁}`, Chebyshev, and Fatou as `K → ∞` give
`‖(v - l₁)₊‖_{Lᵖ(B_{r₁})} ≤ C (r₀ - r₁)⁻¹ ‖(v - l₀)₊‖_{Lᵖ(B_{r₀})}
  ((l₁ - l₀)^{-p} ‖(v - l₀)₊‖_{Lᵖ(B_{r₀})}^p)^{1/n}`. -/
theorem U3_step {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) {CS M A : ℝ}
    (hCS : 0 < CS) (hM : 0 < M) (hA : 0 ≤ A) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hS : ∀ (w : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p hp1.le w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal CS * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))))
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M / (R - r))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : MemSobolevLoc Q p hp1.le v G)
    (hE : ∀ (k : ℝ) (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (if k < v x then G x else 0) ^ p) ≤
          A * ∫ x in (Q : Set (Fin n → ℝ)),
            max (v x - k) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
    {x : Fin n → ℝ} {r1 r0 : ℝ} (hr1 : 0 < r1) (hr : r1 < r0)
    (hQ : {y : Fin n → ℝ | len (y - x) ≤ r0} ⊆ (Q : Set (Fin n → ℝ))) {l0 l1 : ℝ}
    (hl : l0 < l1) :
    eLpNorm (fun y => max (v y - l1) 0) (ENNReal.ofReal p)
        (volume.restrict (euclidBall x r1 : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (CS * (A ^ (1 / p) + 1) * (2 * M / (r0 - r1))) *
        eLpNorm (fun y => max (v y - l0) 0) (ENNReal.ofReal p)
          (volume.restrict (euclidBall x r0 : Set (Fin n → ℝ))) *
        ((ENNReal.ofReal (l1 - l0))⁻¹ ^ p *
          eLpNorm (fun y => max (v y - l0) 0) (ENNReal.ofReal p)
            (volume.restrict (euclidBall x r0 : Set (Fin n → ℝ))) ^ p) ^ (1 / (n : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hp0' : p ≠ 0 := hp0.ne'
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hnp' : (n : ℝ) - p ≠ 0 := hnp.ne'
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hPt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hps : p ≤ (n : ℝ) * p / ((n : ℝ) - p) := by
    rw [le_div_iff₀ hnp]
    nlinarith
  have hPs : (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))).toReal =
      (n : ℝ) * p / ((n : ℝ) - p) :=
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hn0.le hp0.le) hnp.le)
  have hexp : 1 / p - 1 / ((n : ℝ) * p / ((n : ℝ) - p)) = 1 / (n : ℝ) := by
    field_simp
    ring
  set B1 : Set (Fin n → ℝ) := (euclidBall x r1 : Set (Fin n → ℝ)) with hB1
  set B0 : Set (Fin n → ℝ) := (euclidBall x r0 : Set (Fin n → ℝ)) with hB0
  have hB1m : MeasurableSet B1 := (euclidBall x r1).isOpen.measurableSet
  have hB0m : MeasurableSet B0 := (euclidBall x r0).isOpen.measurableSet
  have hB1B0 : B1 ⊆ B0 := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) hr)
  have hCB : IsCompact {y : Fin n → ℝ | len (y - x) ≤ r0} := PLaplace.isCompact_euclidClosedBall
      x r0
  have hB0CB : B0 ⊆ {y : Fin n → ℝ | len (y - x) ≤ r0} := fun y hy =>
    le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
  have hB1Q : B1 ⊆ (Q : Set (Fin n → ℝ)) := (hB1B0.trans hB0CB).trans hQ
  have hvCB : MemLp v (ENNReal.ofReal p) (volume.restrict {y : Fin n → ℝ | len (y - x) ≤ r0}) :=
    PLaplace.memLp_of_isCompact hv.1 hCB hQ
  have hvB0 : MemLp v (ENNReal.ofReal p) (volume.restrict B0) :=
    hvCB.mono_measure (Measure.restrict_mono hB0CB le_rfl)
  have hvB1 : MemLp v (ENNReal.ofReal p) (volume.restrict B1) :=
    hvB0.mono_measure (Measure.restrict_mono hB1B0 le_rfl)
  -- the cutoff
  obtain ⟨η, hη, hηc, hηs, hη0, hη1, hηone, hDη⟩ :=
    hcut x r1 ((r0 + r1) / 2) hr1.le (by linarith)
  have hRL : M / ((r0 + r1) / 2 - r1) = 2 * M / (r0 - r1) := by
    rw [show (r0 + r1) / 2 - r1 = (r0 - r1) / 2 by ring]
    field_simp
  rw [hRL] at hDη
  set L := 2 * M / (r0 - r1) with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hηB0 : tsupport η ⊆ B0 := hηs.trans fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_le_of_lt hy (by linarith))
  have hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ)) := hηB0.trans (hB0CB.trans hQ)
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hKm : MeasurableSet (tsupport η) := hK.measurableSet
  have hηB1 : ∀ y ∈ B1, η y = 1 := fun y hy => hηone y (le_of_lt (PLaplace.mem_euclidBall_iff.1 hy))
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ η y (Pi.single i 1) with hDηdef
  have hDηK : ∀ y, y ∉ tsupport η → Dη y = 0 := fun y hy => by
    have : y ∉ tsupport (fderiv ℝ η) := fun h => hy (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDηdef, image_eq_zero_of_notMem_tsupport this]
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the functions
  set g' : (Fin n → ℝ) → ℝ := fun y => max (v y - l1) 0 with hg'
  set g0 : (Fin n → ℝ) → ℝ := fun y => max (v y - l0) 0 with hg0
  set H' : (Fin n → ℝ) → (Fin n → ℝ) := fun y => if l1 < v y then G y else 0 with hH'
  set X : (Fin n → ℝ) → ℝ := fun y => η y * len (H' y) with hX
  set Y : (Fin n → ℝ) → ℝ := fun y => g' y * len (Dη y) with hY
  set N0 := eLpNorm g0 (ENNReal.ofReal p) (volume.restrict B0) with hN0
  have hg'0 : ∀ y, 0 ≤ g' y := fun y => le_max_right _ _
  have hg00 : ∀ y, 0 ≤ g0 y := fun y => le_max_right _ _
  have hg'g0 : ∀ y, g' y ≤ g0 y := fun y => max_le_max (by linarith) le_rfl
  have hX0 : ∀ y, 0 ≤ X y := fun y => mul_nonneg (hη0 y) (PLaplace.len_nonneg _)
  have hY0 : ∀ y, 0 ≤ Y y := fun y => mul_nonneg (hg'0 y) (PLaplace.len_nonneg _)
  have hpc : ∀ c : ℝ, Continuous fun t : ℝ => max (t - c) 0 := fun c =>
    (continuous_id.sub continuous_const).max continuous_const
  -- membership in `Lᵖ(Q)`
  have hfinK : IsFiniteMeasure (volume.restrict (tsupport η)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hvK : MemLp v (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    hvCB.mono_measure (Measure.restrict_mono (hηB0.trans hB0CB) le_rfl)
  have hGK : MemLp G (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hv.2.1 hK hηQ
  have hg'K : MemLp g' (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    (hvK.sub (memLp_const l1)).pos_part
  have hH'K : MemLp H' (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    hGK.of_le (PLaplace.aestronglyMeasurable_ite hvK.aestronglyMeasurable
        hGK.aestronglyMeasurable l1)
      (Eventually.of_forall fun y => by
        simp only [hH']
        split_ifs <;> simp)
  have hXQ : MemLp X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun y hy => by
      simp only [hX]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    refine (PLaplace.memLp_len hH'K).mono'
      (hη.continuous.aestronglyMeasurable.mul (PLaplace.memLp_len hH'K).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hX0 y)]
    exact mul_le_of_le_one_left (PLaplace.len_nonneg _) (hη1 y)
  have hYm : AEStronglyMeasurable Y volume := by
    refine PLaplace.aestronglyMeasurable_of_vanish hKm
      (hg'K.aestronglyMeasurable.mul (PLaplace.continuous_len.comp hDηc).aestronglyMeasurable)
      fun y hy => ?_
    simp only [hY]
    rw [hDηK y hy, PLaplace.len_zero, mul_zero]
  have hYQ : MemLp Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun y hy => by
      simp only [hY]
      rw [hDηK y hy, PLaplace.len_zero, mul_zero]
    refine (hg'K.const_mul L).mono' hYm.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hY0 y)]
    calc g' y * len (Dη y) ≤ g' y * L := mul_le_mul_of_nonneg_left (hDη y) (hg'0 y)
      _ = L * g' y := mul_comm _ _
  -- the energy bound in `Lᵖ` form
  have hEn := hE l1 η hη hηc hηQ hη0
  have eX : eLpNorm X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) =
      ENNReal.ofReal ((∫ y in (Q : Set (Fin n → ℝ)), η y ^ p * len (H' y) ^ p) ^ (1 / p)) := by
    rw [PLaplace.eLpNorm_eq_integral hp0 hXQ hX0]
    congr 3
    funext y
    exact Real.mul_rpow (hη0 y) (PLaplace.len_nonneg _)
  have eY : eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) =
      ENNReal.ofReal ((∫ y in (Q : Set (Fin n → ℝ)), g' y ^ p * len (Dη y) ^ p) ^ (1 / p)) := by
    rw [PLaplace.eLpNorm_eq_integral hp0 hYQ hY0]
    congr 3
    funext y
    exact Real.mul_rpow (hg'0 y) (PLaplace.len_nonneg _)
  have hXY : eLpNorm X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (A ^ (1 / p)) *
        eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    have hI : 0 ≤ ∫ y in (Q : Set (Fin n → ℝ)), g' y ^ p * len (Dη y) ^ p :=
      integral_nonneg fun y =>
        mul_nonneg (Real.rpow_nonneg (hg'0 y) _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    rw [eX, eY, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _), ← Real.mul_rpow hA hI]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun y =>
      mul_nonneg (Real.rpow_nonneg (hη0 y) _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)) hEn
      (by positivity))
  have hYB : eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal L * N0 := by
    calc eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ)))
        ≤ eLpNorm Y (ENNReal.ofReal p) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (L • B0.indicator g0) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono hYm fun y => ?_
          by_cases hy : y ∈ B0
          · rw [Pi.smul_apply, Set.indicator_of_mem hy, smul_eq_mul,
              Real.norm_of_nonneg (hY0 y), Real.norm_of_nonneg (mul_nonneg hL0 (hg00 y))]
            calc g' y * len (Dη y) ≤ g0 y * L :=
                  mul_le_mul (hg'g0 y) (hDη y) (PLaplace.len_nonneg _) (hg00 y)
              _ = L * g0 y := mul_comm _ _
          · have hyK : y ∉ tsupport η := fun h => hy (hηB0 h)
            have : Y y = 0 := by
              simp only [hY]
              rw [hDηK y hyK, PLaplace.len_zero, mul_zero]
            rw [this, norm_zero]
            exact norm_nonneg _
      _ = ENNReal.ofReal L * N0 := by
          rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hB0m.nullMeasurableSet,
            Real.eNorm_eq_ofReal hL0]
  -- the truncated levels
  exact U3_capped_iteration_bound n p hp1 CS M A hCS hA Q hS v G hv x r1 r0 l0 l1 hl hP1 hP0 hPt
    hps hPs hexp B1 rfl B0 rfl hB1m hB1B0 hB1Q hvB1 η hη hηc hη0 L rfl hηQ hK hKm hηB1 Dη rfl hDηK
    hDηc g' rfl g0 rfl H' hH' X rfl Y rfl N0 rfl hg'0 hg00 hX0 hY0 hpc hXY hYB

/-! ### Real-valued bookkeeping -/

/-- The one-step bound in real numbers. -/
theorem U3_toReal_step {N1 N0 : ℝ≥0∞} {c d p n : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hp : 0 < p)
    (hn : 0 < n) (hN0 : N0 ≠ ⊤)
    (h : N1 ≤ ENNReal.ofReal c * N0 * ((ENNReal.ofReal d)⁻¹ ^ p * N0 ^ p) ^ (1 / n)) :
    N1.toReal ≤ c * d ^ (-(p / n)) * N0.toReal ^ (1 + p / n) := by
  have hfin : ENNReal.ofReal c * N0 * ((ENNReal.ofReal d)⁻¹ ^ p * N0 ^ p) ^ (1 / n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN0)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hn.le)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hd).ne'))
          (ENNReal.rpow_ne_top_of_nonneg hp.le hN0)))
  refine (ENNReal.toReal_mono hfin h).trans (le_of_eq ?_)
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd.le]
  have hz : 0 ≤ N0.toReal := ENNReal.toReal_nonneg
  have hpn : 0 < 1 + p / n := by
    have := div_pos hp hn
    linarith
  rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.2 hd.le) _) (Real.rpow_nonneg hz _),
    ← Real.rpow_mul (inv_nonneg.2 hd.le), ← Real.rpow_mul hz, Real.inv_rpow hd.le,
    Real.rpow_add' hz hpn.ne', Real.rpow_one, Real.rpow_neg hd.le]
  have : p * (1 / n) = p / n := by ring
  rw [this]
  ring

theorem U3_two_pow_rpow (j : ℕ) (δ : ℝ) : ((2 : ℝ) ^ j) ^ δ = ((2 : ℝ) ^ δ) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- The coefficient of the `j`-th step: radii `ρ + s 2^{-j}`, levels `k - k 2^{-j}`. -/
theorem U3_coeff {B M s k ρ δ : ℝ} (hs : 0 < s) (hk : 0 < k) (j : ℕ) :
    B * (2 * M / (ρ + s / 2 ^ j - (ρ + s / 2 ^ (j + 1)))) *
        (k - k / 2 ^ (j + 1) - (k - k / 2 ^ j)) ^ (-δ) =
      B * 2 * M * 2 * 2 ^ δ * s⁻¹ * k ^ (-δ) * (2 * 2 ^ δ) ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : ρ + s / 2 ^ j - (ρ + s / 2 ^ (j + 1)) = s / 2 ^ (j + 1) := by
    rw [pow_succ]
    field_simp
    ring
  have e2 : k - k / 2 ^ (j + 1) - (k - k / 2 ^ j) = k / 2 ^ (j + 1) := by
    rw [pow_succ]
    field_simp
    ring
  have e3 : ((2 : ℝ) ^ (j + 1)) ^ (-δ) = (((2 : ℝ) ^ δ) ^ (j + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), U3_two_pow_rpow]
  rw [e1, e2, Real.div_rpow hk.le (by positivity), e3, pow_succ, pow_succ, mul_pow]
  have h3 : (0 : ℝ) < 2 ^ δ := by positivity
  field_simp

/-- The smallness condition of the recurrence follows from the choice of the level `k`. -/
theorem U3_small {K b δ s σ m q Z k : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ) (hs : 0 < s)
    (hσ : 0 < σ) (hk : 0 < k)
    (hZ : Z ≤ 2 ^ (1 / δ) * σ ^ (1 / δ) * m ^ q)
    (hkC : 2 ^ (1 / δ) * K ^ (1 / δ) * b ^ (1 / δ ^ 2) * (σ / s) ^ (1 / δ) * m ^ q ≤ k) :
    Z ≤ (K * s⁻¹ * k ^ (-δ)) ^ (-1 / δ) * b ^ (-1 / δ ^ 2) := by
  have hKe : 0 < K ^ (1 / δ) := Real.rpow_pos_of_pos hK _
  have hse : 0 < s ^ (1 / δ) := Real.rpow_pos_of_pos hs _
  have hbe : 0 < b ^ (1 / δ ^ 2) := Real.rpow_pos_of_pos hb _
  have hrhs : (K * s⁻¹ * k ^ (-δ)) ^ (-1 / δ) * b ^ (-1 / δ ^ 2) =
      (K ^ (1 / δ))⁻¹ * s ^ (1 / δ) * k * (b ^ (1 / δ ^ 2))⁻¹ := by
    have e1 : -1 / δ = -(1 / δ) := by ring
    have e2 : -1 / δ ^ 2 = -(1 / δ ^ 2) := by ring
    rw [e1, e2, Real.mul_rpow (by positivity) (Real.rpow_nonneg hk.le _),
      Real.mul_rpow hK.le (inv_nonneg.2 hs.le), ← Real.rpow_mul hk.le, Real.rpow_neg hK.le,
      Real.rpow_neg (inv_nonneg.2 hs.le), Real.inv_rpow hs.le, inv_inv, Real.rpow_neg hb.le]
    have e3 : -δ * -(1 / δ) = 1 := by field_simp
    rw [e3, Real.rpow_one]
  rw [hrhs]
  rw [Real.div_rpow hσ.le hs.le] at hkC
  calc Z ≤ 2 ^ (1 / δ) * σ ^ (1 / δ) * m ^ q := hZ
    _ = (K ^ (1 / δ))⁻¹ * s ^ (1 / δ) * (b ^ (1 / δ ^ 2))⁻¹ *
          (2 ^ (1 / δ) * K ^ (1 / δ) * b ^ (1 / δ ^ 2) * (σ ^ (1 / δ) / s ^ (1 / δ)) * m ^ q) := by
        field_simp
    _ ≤ (K ^ (1 / δ))⁻¹ * s ^ (1 / δ) * (b ^ (1 / δ ^ 2))⁻¹ * k :=
        mul_le_mul_of_nonneg_left hkC (by positivity)
    _ = (K ^ (1 / δ))⁻¹ * s ^ (1 / δ) * k * (b ^ (1 / δ ^ 2))⁻¹ := by ring

end U3Helpers

/-- De Giorgi `Lᵖ`–`L^∞` bound between two concentric balls. For
`2 < p < n` and `κ ≥ 1` there are `C ≥ 1` and `γ > 0` such that for every structural field, weak
subsolution `v` in `Q` and radii `0 < ρ < σ` with `closedB x σ ⊆ Q`, `(v₊)^p` is integrable on
`B(x, σ)` and `ess sup_{B(x, ρ)} v₊ ≤ C (σ / (σ - ρ))^γ (⨍_{B(x, σ)} (v₊)^p)^(1/p)`. -/
theorem essSup_posPart_le_rpow_mean (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (ρ σ : ℝ), 0 < ρ → ρ < σ →
        {y : Fin n → ℝ | len (y - x) ≤ σ} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0 ^ p) (euclidBall x σ : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) ≤
            ((C * (σ / (σ - ρ)) ^ γ *
              (⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p) : ℝ) :
                EReal) := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : 2 ≤ n := by
    have h : (2 : ℝ) < n := by linarith
    exact_mod_cast h.le
  obtain ⟨A, hA, hE⟩ := upperLevel_energy_le n p κ ⟨hp2, hpn⟩ hκ
  obtain ⟨CS, hCS, hS⟩ := PLaplace.sobolev_mul hn2 hp1.le hpn
  obtain ⟨M, hM, hcut⟩ := PLaplace.exists_cutoff n
  set δ : ℝ := p / n with hδ
  have hδ0 : 0 < δ := div_pos hp0 hn0
  set K₂ : ℝ := CS * (A ^ (1 / p) + 1) * 2 * M * 2 * 2 ^ δ with hK₂
  have hK₂0 : 0 < K₂ := by
    have h1 : 0 < A ^ (1 / p) + 1 := by linarith [Real.rpow_nonneg hA.le (1 / p)]
    have h2 : (0 : ℝ) < 2 ^ δ := by positivity
    simp only [hK₂]
    positivity
  set bb : ℝ := 2 * 2 ^ δ with hbb
  have hbb1 : 1 < bb := by
    have : (1 : ℝ) ≤ 2 ^ δ := Real.one_le_rpow (by norm_num) hδ0.le
    linarith
  set C₀ : ℝ := 2 ^ (1 / δ) * K₂ ^ (1 / δ) * bb ^ (1 / δ ^ 2) with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    have h1 := Real.rpow_nonneg hK₂0.le (1 / δ)
    have h2 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ bb) (1 / δ ^ 2)
    simp only [hC₀]
    positivity
  refine ⟨max C₀ 1, 1 / δ, le_max_right _ _, by positivity, ?_⟩
  intro Q b ν hν hSt v G hsub x ρ σ hρ hρσ hQ
  obtain ⟨hpv, hvjet, -⟩ := id hsub
  have hv : MemSobolevLoc Q p hp1.le v G := hvjet
  have hE' := hE Q b ν hν hSt v G hsub
  have hS' := hS Q
  have hs : 0 < σ - ρ := by linarith
  have hσ : 0 < σ := by linarith
  have hCB : IsCompact {y : Fin n → ℝ | len (y - x) ≤ σ} := PLaplace.isCompact_euclidClosedBall x σ
  have hvCB : MemLp v (ENNReal.ofReal p)
      (volume.restrict {y : Fin n → ℝ | len (y - x) ≤ σ}) :=
    PLaplace.memLp_of_isCompact hv.1 hCB hQ
  have hfinCB : IsFiniteMeasure (volume.restrict {y : Fin n → ℝ | len (y - x) ≤ σ}) :=
    isFiniteMeasure_restrict.2 hCB.measure_lt_top.ne
  have hballCB : ∀ r, r ≤ σ →
      (euclidBall x r : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ σ} := fun r hr y hy =>
    le_trans (le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)) hr
  have hgL : ∀ c r, r ≤ σ → MemLp (fun y => max (v y - c) 0) (ENNReal.ofReal p)
      (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := fun c r hr =>
    ((hvCB.sub (memLp_const c)).pos_part).mono_measure
      (Measure.restrict_mono (hballCB r hr) le_rfl)
  -- integrability
  have hv0 : MemLp (fun y => max (v y) 0) (ENNReal.ofReal p)
      (volume.restrict (euclidBall x σ : Set (Fin n → ℝ))) :=
    hvCB.pos_part.mono_measure (Measure.restrict_mono (hballCB σ le_rfl) le_rfl)
  have hint : IntegrableOn (fun y => max (v y) 0 ^ p) (euclidBall x σ : Set (Fin n → ℝ))
      volume := by
    have h := hv0.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    refine h.congr (Eventually.of_forall fun y => ?_)
    change ‖max (v y) 0‖ ^ p = max (v y) 0 ^ p
    rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine ⟨hint, ?_⟩
  -- the mean and the volume of the ball
  set m : ℝ := ⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p with hm
  have hVpos : 0 < volume.real (euclidBall x σ : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (PLaplace.volume_euclidBall_ne_zero x hσ)
      (PLaplace.volume_euclidBall_lt_top x hσ).ne
  have hVle := PLaplace.real_volume_euclidBall_le x hσ
  have hInt0 : 0 ≤ ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p :=
    integral_nonneg fun y => Real.rpow_nonneg (le_max_right _ _) _
  have hIm : ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p =
      volume.real (euclidBall x σ : Set (Fin n → ℝ)) * m := by
    rw [hm, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
  have hm0 : 0 ≤ m := by
    rw [hm, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hVpos.le) hInt0
  have hZ0 : (eLpNorm (fun y => max (v y) 0) (ENNReal.ofReal p)
      (volume.restrict (euclidBall x σ : Set (Fin n → ℝ)))).toReal ≤
      2 ^ (1 / δ) * σ ^ (1 / δ) * m ^ (1 / p) := by
    rw [PLaplace.eLpNorm_eq_integral hp0 hv0 (fun y => le_max_right _ _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hInt0 _), hIm]
    have he : ((2 * σ) ^ n) ^ (1 / p) = 2 ^ (1 / δ) * σ ^ (1 / δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by norm_num) hσ.le]
      have : (n : ℝ) * (1 / p) = 1 / δ := by
        rw [hδ]
        field_simp
      rw [this]
    calc (volume.real (euclidBall x σ : Set (Fin n → ℝ)) * m) ^ (1 / p)
        ≤ ((2 * σ) ^ n * m) ^ (1 / p) :=
          Real.rpow_le_rpow (mul_nonneg hVpos.le hm0) (mul_le_mul_of_nonneg_right hVle hm0)
            (by positivity)
      _ = 2 ^ (1 / δ) * σ ^ (1 / δ) * m ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) hm0, he]
  -- the level `k` above the right-hand side
  have key : ∀ k : ℝ, C₀ * (σ / (σ - ρ)) ^ (1 / δ) * m ^ (1 / p) < k →
      essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
        (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) ≤ (k : EReal) := by
    intro k hk
    have hT0 : 0 ≤ C₀ * (σ / (σ - ρ)) ^ (1 / δ) * m ^ (1 / p) :=
      mul_nonneg (mul_nonneg hC₀0 (Real.rpow_nonneg (div_nonneg hσ.le hs.le) _))
        (Real.rpow_nonneg hm0 _)
    have hk0 : 0 < k := lt_of_le_of_lt hT0 hk
    set ρj : ℕ → ℝ := fun j => ρ + (σ - ρ) / 2 ^ j with hρj
    set kj : ℕ → ℝ := fun j => k - k / 2 ^ j with hkj
    set N : ℕ → ENNReal := fun j => eLpNorm (fun y => max (v y - kj j) 0) (ENNReal.ofReal p)
      (volume.restrict (euclidBall x (ρj j) : Set (Fin n → ℝ))) with hN
    have hρj_le : ∀ j, ρj j ≤ σ := fun j => by
      have : (σ - ρ) / 2 ^ j ≤ σ - ρ := div_le_self hs.le (one_le_pow₀ (by norm_num))
      simp only [hρj]
      linarith
    have hρ_le : ∀ j, ρ ≤ ρj j := fun j => by
      have : 0 ≤ (σ - ρ) / 2 ^ j := div_nonneg hs.le (by positivity)
      simp only [hρj]
      linarith
    have hNfin : ∀ j, N j ≠ ⊤ := fun j => (hgL (kj j) (ρj j) (hρj_le j)).eLpNorm_ne_top
    set a : ℝ := K₂ * (σ - ρ)⁻¹ * k ^ (-δ) with ha
    have ha0 : 0 < a := mul_pos (mul_pos hK₂0 (inv_pos.2 hs)) (Real.rpow_pos_of_pos hk0 _)
    have hstep : ∀ j : ℕ, (N (j + 1)).toReal ≤ a * bb ^ j * (N j).toReal ^ (1 + δ) := by
      intro j
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have h2j' : (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
      have hr1 : 0 < ρj (j + 1) := add_pos hρ (div_pos hs (by positivity))
      have hr : ρj (j + 1) < ρj j := by
        have : (σ - ρ) / 2 ^ (j + 1) < (σ - ρ) / 2 ^ j := by
          rw [h2j']
          exact div_lt_div_of_pos_left hs h2j (by linarith)
        simp only [hρj]
        linarith
      have hl : kj j < kj (j + 1) := by
        have : k / 2 ^ (j + 1) < k / 2 ^ j := by
          rw [h2j']
          exact div_lt_div_of_pos_left hk0 h2j (by linarith)
        simp only [hkj]
        linarith
      have hQj : {y : Fin n → ℝ | len (y - x) ≤ ρj j} ⊆ (Q : Set (Fin n → ℝ)) := fun y hy =>
        hQ (le_trans hy (hρj_le j))
      have h := U3_step hp1 hpn hCS hM hA.le hS' hcut hv hE' hr1 hr hQj hl
      have h' := U3_toReal_step
        (mul_nonneg (mul_nonneg hCS.le (by linarith [Real.rpow_nonneg hA.le (1 / p)]))
          (div_nonneg (by linarith) (by linarith)))
        (sub_pos.2 hl) hp0 hn0 (hNfin j) h
      refine h'.trans (le_of_eq ?_)
      have hc := U3_coeff (B := CS * (A ^ (1 / p) + 1)) (M := M) (ρ := ρ) (δ := δ) hs hk0 j
      simp only [hρj, hkj]
      rw [hc]
    have hsmall : (N 0).toReal ≤ a ^ (-1 / δ) * bb ^ (-1 / δ ^ 2) := by
      have e1 : ρj 0 = σ := by
        simp only [hρj]
        ring
      have e2 : kj 0 = 0 := by
        simp only [hkj]
        ring
      have hN0 : N 0 = eLpNorm (fun y => max (v y) 0) (ENNReal.ofReal p)
          (volume.restrict (euclidBall x σ : Set (Fin n → ℝ))) := by
        change eLpNorm (fun y => max (v y - kj 0) 0) (ENNReal.ofReal p)
          (volume.restrict (euclidBall x (ρj 0) : Set (Fin n → ℝ))) = _
        rw [e1, e2]
        simp only [sub_zero]
      rw [hN0]
      refine U3_small hK₂0 (by linarith) hδ0 hs hσ hk0 hZ0 (le_of_lt ?_)
      exact hk
    have hlim := tendsto_zero_of_level_recurrence (Y := fun j => (N j).toReal) ha0 hbb1 hδ0
      (fun j => ENNReal.toReal_nonneg) hstep hsmall
    -- the limit level
    set T := eLpNorm (fun y => max (v y - k) 0) (ENNReal.ofReal p)
      (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) with hT
    have hTj : ∀ j, T ≤ N j := fun j => by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy =>
          PLaplace.mem_euclidBall_iff.2
        (lt_of_lt_of_le (PLaplace.mem_euclidBall_iff.1 hy) (hρ_le j))) le_rfl)).trans ?_
      refine eLpNorm_mono
        (((hvCB.sub (memLp_const k)).pos_part).mono_measure
          (Measure.restrict_mono (hballCB (ρj j) (hρj_le j)) le_rfl)).aestronglyMeasurable
        fun y => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (le_max_right _ _)]
      have : 0 ≤ k / 2 ^ j := div_nonneg hk0.le (by positivity)
      exact max_le_max (by simp only [hkj]; linarith) le_rfl
    have hTfin : T ≠ ⊤ := ne_top_of_le_ne_top (hNfin 0) (hTj 0)
    have hTr : T.toReal ≤ 0 :=
      ge_of_tendsto' hlim fun j => ENNReal.toReal_mono (hNfin j) (hTj j)
    have hTz : T = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hTr ENNReal.toReal_nonneg) with h | h
      · exact h
      · exact absurd h hTfin
    have hae := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 hTz
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae] with y hy
    have hy' : max (v y - k) 0 = 0 := hy
    have hvk : v y ≤ k := by
      have := le_max_left (v y - k) 0
      linarith
    exact EReal.coe_le_coe_iff.2 (max_le hvk hk0.le)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact absurd hc not_lt_bot
  | coe c =>
      refine key c (lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.1 hc))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_nonneg hσ.le hs.le) _)) (Real.rpow_nonneg hm0 _)
  | top => exact le_top

end PLaplace.Positive

end

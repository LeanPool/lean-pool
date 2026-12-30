/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Contact.Rate.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! A uniform rate witness for the contact recurrence (pl:598–617). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem rateWitness_log_floor_ge {h ξ : ℝ} (hh : 1 < h)
    (hlarge : 2 ≤ h ^ (ξ / 8)) :
    (ξ / 8) * Real.log h ≤ Real.log (⌊h ^ (ξ / 4)⌋₊ : ℝ) := by
  have hh₀ : 0 < h := zero_lt_one.trans hh
  have hpow : h ^ (ξ / 4) = (h ^ (ξ / 8)) ^ 2 := by
    rw [sq, ← Real.rpow_add hh₀]
    congr 1
    ring
  -- Above 2, the square loses at most one when rounded down.
  have hfloor : h ^ (ξ / 8) ≤ (⌊h ^ (ξ / 4)⌋₊ : ℝ) := by
    have hlt : (h ^ (ξ / 8)) ^ 2 < (⌊h ^ (ξ / 4)⌋₊ : ℝ) + 1 :=
      hpow.symm.trans_lt (Nat.lt_floor_add_one _)
    nlinarith only [hlt, hlarge, mul_nonneg (sub_nonneg.mpr hlarge)
      (Real.rpow_nonneg hh₀.le (ξ / 8))]
  rw [← Real.log_rpow hh₀]
  exact Real.log_le_log (Real.rpow_pos_of_pos hh₀ _) hfloor

private theorem rateWitness_secant_le {K a M d H S : ℝ} (ha : 0 < a) (haK : a < K)
    (hM : 0 < M) (hd : 0 < d) (hH : 0 < H) (hS : d * H ≤ S)
    (hlarge : (100 * M) * d ^ (-K) ≤ H ^ (K - a)) :
    S ^ (-K) ≤ H ^ (-a) / (100 * M) := by
  have hdenom : 0 < 100 * M := mul_pos (by norm_num) hM
  have hK : 0 < K := ha.trans haK
  calc
    S ^ (-K) ≤ (d * H) ^ (-K) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hd hH) hS (neg_nonpos.mpr hK.le)
    _ = d ^ (-K) * H ^ (-K) := Real.mul_rpow hd.le hH.le
    _ ≤ H ^ (-a) / (100 * M) := by
      apply (le_div_iff₀ hdenom).2
      calc
        _ = ((100 * M) * d ^ (-K)) * H ^ (-K) := by ring
        _ ≤ H ^ (K - a) * H ^ (-K) :=
          mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hH.le _)
        _ = H ^ (-a) := by
          rw [← Real.rpow_add hH]
          congr 1
          ring

private theorem rateWitness_target_bounds {a ξ c h : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hh : 0 < h) (hlog : 1 ≤ Real.log h) (hs : 0 < ⌊h ^ (ξ / 4)⌋₊)
    (hlarge : 1 / c < h ^ (ξ / 2)) :
    0 < Real.log h ^ (-a) * h / ⌈h ^ ξ * h⌉₊ ∧
      Real.log h ^ (-a) * h / ⌈h ^ ξ * h⌉₊ <
        c * (1 / (⌊h ^ (ξ / 4)⌋₊ : ℝ)) ^ 2 := by
  let s : ℝ := ⌊h ^ (ξ / 4)⌋₊
  let b := Real.log h ^ (-a)
  have hs₀ : 0 < s := by
    dsimp [s]
    exact_mod_cast hs
  have hb : 0 < b := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _
  have hbOne : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr ha.le)
  have hL : 0 < h ^ ξ := Real.rpow_pos_of_pos hh _
  have hell : h ^ ξ * h ≤ (⌈h ^ ξ * h⌉₊ : ℝ) := Nat.le_ceil _
  have hsq : s ^ 2 ≤ h ^ (ξ / 2) := by
    calc
      s ^ 2 ≤ (h ^ (ξ / 4)) ^ 2 :=
        pow_le_pow_left₀ hs₀.le (Nat.floor_le (Real.rpow_nonneg hh.le _)) 2
      _ = h ^ (ξ / 2) := by
        rw [sq, ← Real.rpow_add hh]
        congr 1
        ring
  have hcross : s ^ 2 < c * h ^ ξ := by
    have hbig := (div_lt_iff₀ hc).1 hlarge
    calc
      s ^ 2 ≤ h ^ (ξ / 2) := hsq
      _ = 1 * h ^ (ξ / 2) := (one_mul _).symm
      _ < (h ^ (ξ / 2) * c) * h ^ (ξ / 2) :=
        mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hh _)
      _ = c * h ^ ξ := by
        rw [mul_comm _ c, mul_assoc, ← Real.rpow_add hh]
        congr 2
        ring
  refine ⟨div_pos (mul_pos hb hh) ((mul_pos hL hh).trans_le hell), ?_⟩
  calc
    b * h / ⌈h ^ ξ * h⌉₊ ≤ h / (h ^ ξ * h) :=
      div_le_div₀ hh.le (mul_le_of_le_one_left hh.le hbOne) (mul_pos hL hh) hell
    _ = 1 / h ^ ξ := by field_simp
    _ < c / s ^ 2 := by
      apply (div_lt_div_iff₀ hL (sq_pos_of_pos hs₀)).2
      simpa only [one_mul] using hcross
    _ = c * (1 / s) ^ 2 := by rw [div_pow, one_pow, mul_one_div]

private theorem eventually_rateWitness_scales {K a M ξ A B c : ℝ} {s₀ : ℕ}
    (ha : 0 < a) (haK : a < K) (hM : 0 < M) (hξ : 0 < ξ)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ h : ℝ in atTop,
      let s := ⌊h ^ (ξ / 4)⌋₊
      let v : ℝ := Real.log h ^ (-a) * h / ⌈h ^ ξ * h⌉₊
      s₀ ≤ s ∧ 0 < 1 / (s : ℝ) ∧ 1 / (s : ℝ) < A ∧ 1 / (s : ℝ) < B / 2 ∧
        0 < v ∧ v < c * (1 / (s : ℝ)) ^ 2 ∧
        Real.log (s : ℝ) ^ (-K) ≤ Real.log h ^ (-a) / (100 * M) := by
  have hsTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop
    (show 0 < ξ / 4 by positivity))
  let N := max s₀ (⌈max (1 / A) (1 / (B / 2))⌉₊ + 1)
  have hsLarge : ∀ᶠ h : ℝ in atTop, N ≤ ⌊h ^ (ξ / 4)⌋₊ :=
    hsTop.eventually (eventually_ge_atTop N)
  have hquarter : ∀ᶠ h : ℝ in atTop, 2 ≤ h ^ (ξ / 8) :=
    (tendsto_rpow_atTop (show 0 < ξ / 8 by positivity)).eventually (eventually_ge_atTop 2)
  have hhalf : ∀ᶠ h : ℝ in atTop, 1 / c < h ^ (ξ / 2) :=
    (tendsto_rpow_atTop (show 0 < ξ / 2 by positivity)).eventually (eventually_gt_atTop _)
  have hlog : ∀ᶠ h : ℝ in atTop, 1 ≤ Real.log h :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hgap : ∀ᶠ h : ℝ in atTop, (100 * M) * (ξ / 8) ^ (-K) ≤ Real.log h ^ (K - a) :=
    ((tendsto_rpow_atTop (sub_pos.mpr haK)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsLarge, hquarter, hhalf, hlog, hgap] with
    h hh hs hquarter hhalf hlog hgap
  let s := ⌊h ^ (ξ / 4)⌋₊
  have hceil := Nat.le_ceil (max (1 / A) (1 / (B / 2)))
  have hsCeil : (⌈max (1 / A) (1 / (B / 2))⌉₊ : ℝ) < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right s₀ _).trans hs))
  have hsA := (le_max_left (1 / A) (1 / (B / 2))).trans_lt (hceil.trans_lt hsCeil)
  have hsB := (le_max_right (1 / A) (1 / (B / 2))).trans_lt (hceil.trans_lt hsCeil)
  have hs₀ : 0 < (s : ℝ) := (one_div_pos.mpr hA).trans hsA
  have hpos : 0 < s := by exact_mod_cast hs₀
  obtain ⟨hv, hvquad⟩ := rateWitness_target_bounds ha hc (zero_lt_one.trans hh) hlog hpos hhalf
  refine ⟨(le_max_left _ _).trans hs, one_div_pos.mpr hs₀,
    (div_lt_iff₀ hs₀).2 ?_, (div_lt_iff₀ hs₀).2 ?_, hv, hvquad, ?_⟩
  · simpa only [mul_comm] using (div_lt_iff₀ hA).1 hsA
  · simpa only [mul_comm] using (div_lt_iff₀ (half_pos hB)).1 hsB
  · exact rateWitness_secant_le ha haK hM (by positivity) (zero_lt_one.trans_le hlog)
      (rateWitness_log_floor_ge hh hquarter) hgap

/-- `r:choice` and the rate witness of `r:onevstwo` (pl:598–612) at `b = (log h)^{-a}`, `L = h^ξ`,
`ℓ = ⌈L h⌉`. -/
theorem eventually_rate_witness_of_rateFlat (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K a : ℝ) (ha : 0 < a) (haK : a < K) (hR : RateFlat P μ K)
    (aMax M ξ : ℝ) (haMax : 0 < aMax) (hM : 1 ≤ M) (hξ : 0 < ξ) :
    ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h → ∀ k : ℤ, |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
      corRadius k z.val = ⌈h ^ ξ * h⌉₊ →
      ∃ τ ∈ Ioo 0 aMax,
        corRate P μ k z τ = ((Real.log h ^ (-a) * h / ⌈h ^ ξ * h⌉₊ : ℝ) : EReal) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ τ →
          corRate P μ k z t ≤ corRate P μ k z s +
            ((Real.log h ^ (-a) / (100 * M) * (t - s) : ℝ) : EReal) := by
  obtain ⟨B, c, hB, hc, hprops⟩ := corRate_properties_of_useful F hU P hP μ hμ
  obtain ⟨s₀, hflat⟩ := hR
  -- The scale conditions are independent of the chart and lattice direction.
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1
    (eventually_rateWitness_scales (s₀ := s₀) ha haK (zero_lt_one.trans_le hM) hξ haMax hB hc)
  refine ⟨h₀, fun h hh k hk z _ => ?_⟩
  let s := ⌊h ^ (ξ / 4)⌋₊
  let u : ℝ := 1 / (s : ℝ)
  let v : ℝ := Real.log h ^ (-a) * h / ⌈h ^ ξ * h⌉₊
  let r := corRate P μ k z
  let g := fun t => (r t).toReal
  obtain ⟨hs, hu, huA, huB, hv, hvquad, hsec⟩ := hh₀ h hh
  obtain ⟨hfinite, _, _, hcont, hzero, hquad⟩ := hprops k hk z
  have hsub : Icc 0 u ⊆ Iio B :=
    fun t ht => ht.2.trans_lt (huB.trans (half_lt_self hB))
  have hgzero : g 0 = 0 := by
    change (corRate P μ k z 0).toReal = 0
    rw [hzero 0 le_rfl, EReal.toReal_zero]
  have hmem : v ∈ Icc (g 0) (g u) := by
    rw [hgzero]
    exact ⟨hv.le, hvquad.le.trans (hquad u ⟨hu.le, huB.le⟩)⟩
  obtain ⟨τ, hτ, heq⟩ := intermediate_value_Icc hu.le (hcont.mono hsub) hmem
  change g τ = v at heq
  have hτpos : 0 < τ := by
    apply lt_of_le_of_ne hτ.1
    intro he
    rw [← he, hgzero] at heq
    exact hv.ne heq
  have ⟨hn, hf, _⟩ := hfinite τ (hsub hτ)
  have hrate : r τ = (v : EReal) := by
    rw [← heq, EReal.coe_toReal hf.ne ((EReal.bot_lt_coe 0).trans_le hn).ne']
  refine ⟨τ, ⟨hτpos, hτ.2.trans_lt huA⟩, hrate, fun x y hx hxy hyτ => ?_⟩
  exact (hflat s hs k hk z x y hx hxy (hyτ.trans hτ.2)).2.trans
    (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr hxy))) _)

end FPPCurvature

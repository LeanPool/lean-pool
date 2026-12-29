/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Moments
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import LeanPool.SolaUnique.Library.Common.Mollification

/-!
# One weak gradient for all caps and exponents

For `2 < p < n`, `0 < ν ≤ Λ`, a structural strictly monotone field on the open `Q` and a
superharmonic `u`, there is one `G` that is the weak gradient of `(u x).toReal` in
`W^{1,s}_loc(Q)` for every `1 ≤ s < n(p-1)/(n-1)`, such that every real cap `min(u, k)` lies in
`W^{1,p}_loc(Q)` with gradient `1_{u<k} G`; these gradients tend to `G` a.e., and the caps and their
gradients converge in `Lˢ(D)` on every compactly contained open `D`
`PLaplace.Positive.exists_weakGradient_upperCaps`.

The proof.
1. One gradient (`SR3_cap_jet`, `PLaplace.weakGradient_ae_eq_of_memLpLoc`). For `j ≤ k`, `min(u,
j) = min(min(u, k), j)`;
   the chain rule (`lipschitz_comp_locJet`) and the vanishing of the gradient on the level set
   `{min(u, k) = j}` (`grad_zero_on_null_preimage`) make `1_{u<j} G_k` a gradient of the cap at
   level `j`, and weak gradients are unique (`weakGradient_ae_eq`). The integer caps (the upper
   truncation theorem) are
   glued into `G x = G_{⌊u x⌋₊ + 1}(x)`; a real cap is compared with the integer cap above it.
2. Weighted Caccioppoli (`PLaplace.negativePower_energy_le`). On a ball `B(x, 2r) ⋐ Q` with `u ≥
m`, the shifted caps
   `v_K = min(u, K) - m ≥ 0` are supersolutions; testing with `η^N (v_K + 1)^(-a)`, `N ≥ p` a
   natural number (a smooth weight, so the product rule `PLaplace.smooth_mul_locJet` applies), and
   extending the sign from smooth tests by mollification
   (`PLaplace.integral_dot_signedPower_nonneg`) gives
   `∫ η^N (v_K + 1)^(-a-1) |G_K|^p ≤ C ∫ (v_K + 1)^(p-1-a) |∇η|^p`, bounded uniformly in `K` by the
   moments of `u` (local integrability and gradient moments).
3. Local `Lˢ` bound (`SR3_ball`). The weighted arithmetic-geometric mean inequality
(`PLaplace.rpow_le_weighted_rpow_add`)
   gives `|G_K|^s ≤ (v_K + 1)^(-a-1) |G_K|^p + (v_K + 1)^((1+a)s/(p-s))`; for
   `1 ≤ s < n(p-1)/(n-1)` the exponent `a > 0` is chosen with `(1+a)s/(p-s) < n(p-1)/(n-p)`.
   Monotone convergence in `K` then bounds `∫_B |G|^s`; a compact cover gives `G ∈ Lˢ_loc`.
4. Limits. The weak identity for `(u x).toReal` and the `Lˢ(D)` convergences follow by dominated
   convergence (`tendsto_integral_of_dominated_convergence`, `SR3_tendsto_eLpNorm`), with the
   bounds `|min(u, k)| ≤ |u|`, `|min(u, k) - u| ≤ |u|` for `k ≥ 0` and `|1_{u<k} G| ≤ |G|`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section SR3_helpers

open Metric
open scoped Convolution ENNReal NNReal

/-! ### Caps of extended reals -/

/-- `min(min(a, k), j) = min(a, j)` for `j ≤ k`, through the real versions. -/
theorem SR3_cap_min {a : EReal} (ha : a ≠ ⊥) {j k : ℝ} (hjk : j ≤ k) :
    min (min a (k : EReal)).toReal j = (min a (j : EReal)).toReal := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | coe t =>
    rw [← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_min,
      EReal.toReal_coe, EReal.toReal_coe, min_assoc, min_eq_right hjk]
  | top =>
    rw [min_eq_right le_top, min_eq_right le_top, EReal.toReal_coe, EReal.toReal_coe,
      min_eq_right hjk]

theorem SR3_cap_lt {a : EReal} (ha : a ≠ ⊥) {j k : ℝ} (hjk : j ≤ k) :
    (min a (k : EReal)).toReal < j ↔ a < (j : EReal) := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | coe t =>
    rw [← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe, EReal.coe_lt_coe_iff,
      min_lt_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  | top =>
    rw [min_eq_right le_top, EReal.toReal_coe]
    exact ⟨fun h => absurd h (not_lt.2 hjk), fun h => absurd h (not_lt.2 le_top)⟩

/-- For `0 ≤ k` and finite `a`, the cap is dominated by `|a|`, and so is its distance to `a`. -/
theorem SR3_cap_abs {a : EReal} (ha : a ≠ ⊥) (hat : a ≠ ⊤) {k : ℝ} (hk : 0 ≤ k) :
    |(min a (k : EReal)).toReal| ≤ |a.toReal| ∧
      |(min a (k : EReal)).toReal - a.toReal| ≤ |a.toReal| := by
  lift a to ℝ using ⟨hat, ha⟩
  rw [← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe, EReal.toReal_coe]
  rcases le_total a k with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    exact ⟨le_rfl, abs_nonneg _⟩
  · rw [min_eq_right h, abs_of_nonneg hk, abs_of_nonneg (hk.trans h),
      abs_of_nonpos (by linarith)]
    constructor <;> linarith

/-! ### Weak gradients of caps -/

/-- The cap at a lower level `j ≤ k` of a function whose cap at level `k` is a local jet with
gradient `H` is a local jet with gradient `1_{u < j} H`. -/
theorem SR3_cap_jet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → EReal} (hu : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥) {j k : ℝ}
    (hjk : j ≤ k) {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr (fun x => (min (u x) (k : EReal)).toReal) H) :
    MemSobolevLoc Q r hr (fun x => (min (u x) (j : EReal)).toReal)
      (fun x => if u x < (j : EReal) then H x else 0) := by
  have hF : LipschitzWith 1 (fun t : ℝ => min t j) := LipschitzWith.id.min_const j
  have hc := lipschitz_comp_locJet hr h hF
  have hz := grad_zero_on_null_preimage hr h (Z := {j}) Real.volume_singleton
  refine PLaplace.memSobolevLoc_congr hc (fun x hx => SR3_cap_min (hu x hx) hjk) ?_
  filter_upwards [hz, ae_restrict_mem Q.isOpen.measurableSet] with x hzx hxQ
  have hlt := SR3_cap_lt (hu x hxQ) hjk
  change deriv (fun t : ℝ => min t j) (min (u x) (k : EReal)).toReal • H x = _
  rcases lt_trichotomy (min (u x) (k : EReal)).toReal j with h1 | h1 | h1
  · have hd : deriv (fun t : ℝ => min t j) (min (u x) (k : EReal)).toReal = 1 := by
      have hev : (fun t : ℝ => min t j) =ᶠ[𝓝 (min (u x) (k : EReal)).toReal] fun t => t := by
        filter_upwards [Iio_mem_nhds h1] with t ht using min_eq_left ht.le
      rw [hev.deriv_eq, deriv_id'']
    rw [hd, one_smul, ite_eq_left (hlt.1 h1)]
  · rw [hzx h1, smul_zero]
    split_ifs <;> rfl
  · have hd : deriv (fun t : ℝ => min t j) (min (u x) (k : EReal)).toReal = 0 := by
      have hev : (fun t : ℝ => min t j) =ᶠ[𝓝 (min (u x) (k : EReal)).toReal] fun _ => j := by
        filter_upwards [Ioi_mem_nhds h1] with t ht using min_eq_right ht.le
      rw [hev.deriv_eq, deriv_const]
    rw [hd, zero_smul, ite_eq_right (fun h => absurd (hlt.2 h) (not_lt.2 h1.le))]

/-- Dominated convergence in `Lˢ`, `0 < s < ∞`, along `atTop` on `ℝ`: a family eventually
dominated by a fixed `g ∈ Lˢ` and tending to `0` a.e. tends to `0` in `Lˢ`. -/
theorem SR3_tendsto_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : ℝ} (hs : 0 < s) {F : ℝ → α → E} {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal s) μ) (hF : ∀ᶠ k in atTop, AEStronglyMeasurable (F k) μ)
    (hb : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, ‖F k x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  have hs' : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hs
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ s ∂μ ≠ ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hs' ENNReal.ofReal_ne_top
      hg.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hs.le] at h
    exact h.ne
  have key : Tendsto (fun k => ∫⁻ x, ‖F k x‖ₑ ^ s ∂μ) atTop (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ s)
      (hF.mono fun k hk => hk.eNorm.pow_const s) (hb.mono fun k hk => hk.mono fun x hx => ?_)
      hfin (hlim.mono fun x hx => ?_)
    · exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 (hx.trans (Real.le_norm_self _))) hs.le
    · have h1 : Tendsto (fun k => ‖F k x‖ₑ) atTop (𝓝 0) := by
        have h0 := (continuous_eNorm.tendsto (0 : E)).comp hx
        rw [eNorm_zero] at h0
        exact h0
      have h2 := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
      rwa [ENNReal.zero_rpow_of_pos hs] at h2
  rw [lintegral_zero] at key
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto 0).comp key
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hs)] at h3
  refine h3.congr' ?_
  filter_upwards [hF] with k hk
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hs' ENNReal.ofReal_ne_top hk,
    ENNReal.toReal_ofReal hs.le]

/-! ### The local `Lˢ` bound -/

private theorem SR3_choose_exponent {n p s : ℝ} (hp : 2 < p) (hpn : 0 < n - p)
    (hps : 0 < p - s) (hs0 : 0 < s)
    (hq0 : s / (p - s) < n * (p - 1) / (n - p)) :
    ∃ a : ℝ, 0 < a ∧ a < p - 1 ∧
      (1 + a) * s / (p - s) < n * (p - 1) / (n - p) ∧
      0 < (1 + a) * s / (p - s) ∧ 0 < p - 1 - a ∧
      p - 1 - a < n * (p - 1) / (n - p) := by
  have hq0pos := div_pos hs0 hps
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min ((p - 1) / 2)
      ((n * (p - 1) / (n - p) - s / (p - s)) / (2 * (s / (p - s)))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hap : a < p - 1 := by
    rw [ha]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hqc : (1 + a) * s / (p - s) < n * (p - 1) / (n - p) := by
    have e : (1 + a) * s / (p - s) = (1 + a) * (s / (p - s)) := by rw [mul_div_assoc]
    rw [e]
    have h2 : a * (s / (p - s)) ≤ (n * (p - 1) / (n - p) - s / (p - s)) / 2 := by
      have h3 := mul_le_mul_of_nonneg_right (ha.trans_le (min_le_right _ _)) hq0pos.le
      calc a * (s / (p - s)) ≤ (n * (p - 1) / (n - p) - s / (p - s)) /
            (2 * (s / (p - s))) * (s / (p - s)) := h3
        _ = (n * (p - 1) / (n - p) - s / (p - s)) / 2 := by
            field_simp
    nlinarith
  have hq : 0 < (1 + a) * s / (p - s) := div_pos (mul_pos (by linarith) hs0) hps
  have he : 0 < p - 1 - a := by linarith
  have hec : p - 1 - a < n * (p - 1) / (n - p) := by
    rw [lt_div_iff₀ hpn]
    nlinarith
  exact ⟨a, ha0, hap, hqc, hq, he, hec⟩

private theorem SR3_memLp_of_weighted_caps {n : ℕ} {B : Set (Fin n → ℝ)}
    {p s a m C0 R : ℝ} (hs0 : 0 < s) (hsp : s < p) (hq : 0 < (1 + a) * s / (p - s))
    {u : (Fin n → ℝ) → EReal} {G : (Fin n → ℝ) → (Fin n → ℝ)} {K0 : ℕ}
    (hv0 : ∀ K : ℕ, ∀ᵐ y ∂volume.restrict B,
      0 ≤ (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m)
    (hvw : ∀ K : ℕ, ∀ᵐ y ∂volume.restrict B,
      (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m ≤ ‖(u y).toReal - m‖)
    (hA : ∀ K : ℕ, ∫⁻ x in B,
      ENNReal.ofReal (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
        len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) ≤
      ENNReal.ofReal (C0 * R))
    (hwB : MemLp (fun x => ‖(u x).toReal - m‖) (ENNReal.ofReal ((1 + a) * s / (p - s)))
      (volume.restrict B))
    (hMfin : ENNReal.ofReal (C0 * R) + ∫⁻ x in B,
      ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s))) < ⊤)
    (hgB : ∀ K : ℕ, MemLp (fun x => if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)
      (ENNReal.ofReal p) (volume.restrict B))
    (hev : ∀ᵐ x ∂volume.restrict B, ∀ᶠ K in atTop, u x < (((K + K0 : ℕ) : ℝ) : EReal)) :
    MemLp G (ENNReal.ofReal s) (volume.restrict B) := by
  have hbound : ∀ K : ℕ, ∫⁻ x in B,
      ‖(if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s ≤
      ENNReal.ofReal (C0 * R) + ∫⁻ x in B,
        ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s))) := by
    intro K
    have hvB := hv0 K
    have hvwB := hvw K
    calc ∫⁻ x in B,
          ‖(if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s
        ≤ ∫⁻ x in B,
          (ENNReal.ofReal (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
            len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) +
          ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s)))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hvB, hvwB] with x hx hxw
          have hU : 0 < (min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1 := by linarith
          have hsplit := PLaplace.rpow_le_weighted_rpow_add (a := a) hs0 hsp hU
            (PLaplace.len_nonneg (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0))
          have hmono : ((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^
              ((1 + a) * s / (p - s)) ≤ (‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s)) :=
            Real.rpow_le_rpow hU.le (by linarith) hq.le
          rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hU.le _)
            (Real.rpow_nonneg (PLaplace.len_nonneg _) _)) (Real.rpow_nonneg (by positivity) _),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          refine (Real.rpow_le_rpow (norm_nonneg _) (PLaplace.norm_le_len _) hs0.le).trans ?_
          linarith
      _ = (∫⁻ x in B,
          ENNReal.ofReal (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
            len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) +
          ∫⁻ x in B,
            ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s))) :=
          lintegral_add_right' _ (((hwB.aestronglyMeasurable.aemeasurable.add_const 1).pow_const
            _).ennreal_ofReal)
      _ ≤ _ := add_le_add (hA K) le_rfl
  have hGmeas : AEStronglyMeasurable G (volume.restrict B) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun K => (hgB K).aestronglyMeasurable) ?_
    filter_upwards [hev] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with K hK
    rw [ite_eq_left hK]
  have hmonoK : ∀ x, Monotone fun K : ℕ =>
      ‖(if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s := by
    intro x K K' hKK'
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le (EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (by omega)))) h2
    · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
      exact zero_le
    · exact le_rfl
  have hsupeq : ∀ᵐ x ∂(volume.restrict B), ‖G x‖ₑ ^ s =
      ⨆ K : ℕ, ‖(if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s := by
    filter_upwards [hev] with x hx
    obtain ⟨K, hK⟩ := hx.exists
    refine le_antisymm (le_iSup_of_le K (by rw [ite_eq_left hK])) (iSup_le fun K' => ?_)
    split_ifs
    · exact le_rfl
    · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
      exact zero_le
  have hint : ∫⁻ x in B, ‖G x‖ₑ ^ s ≤
      ENNReal.ofReal (C0 * R) + ∫⁻ x in B,
        ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s))) := by
    rw [lintegral_congr_ae hsupeq, lintegral_iSup'
      (fun K => (hgB K).aestronglyMeasurable.eNorm.pow_const s)
      (ae_of_all _ fun x => hmonoK x)]
    exact iSup_le hbound
  have hs' : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hs0
  have hfinal : eLpNorm G (ENNReal.ofReal s) (volume.restrict B) < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs' ENNReal.ofReal_ne_top hGmeas,
      ENNReal.toReal_ofReal hs0.le]
    exact hint.trans_lt hMfin
  exact (memLp_iff_eLpNorm_of_ne_zero hs').2 hfinal

/-- Around each point of `Q` there is a ball on which `G ∈ Lˢ`, `1 ≤ s < n(p-1)/(n-1)`, when
every integer cap is a supersolution with gradient `1_{u < k} G`. -/
theorem SR3_ball {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ)
    (hb : StructureOn Q p ν Λ b) {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u)
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊤) (hmom : ∀ t : ℝ, 0 < t → t <
    (n : ℝ) * (p - 1) / ((n : ℝ) - p) → ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact
    (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
    MemLp (fun x => (u x).toReal) (ENNReal.ofReal t) (volume.restrict (V : Set (Fin n → ℝ))))
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hsup : ∀ k : ℕ, IsSupersolution Q p b
    (fun x => (min (u x) ((k : ℝ) : EReal)).toReal)
    (fun x => if u x < ((k : ℝ) : EReal) then G x else 0)) {s : ℝ} (hs1 : 1 ≤ s)
    (hs : s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1)) {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ (Q : Set (Fin n → ℝ))) : ∃ r : ℝ, 0 < r ∧ MemLp G (ENNReal.ofReal s)
    (volume.restrict (ball x0 r)) := by
  -- exponents
  have hp1 : 1 < p := by linarith [hp.1]
  have hpn : 0 < (n : ℝ) - p := by linarith [hp.2]
  have hn1 : 0 < (n : ℝ) - 1 := by linarith [hp.1, hp.2]
  have hs0 : 0 < s := by linarith
  have hsp : s < p := hs.trans ((div_lt_iff₀ hn1).2 (by nlinarith [hp.2]))
  have hps : 0 < p - s := sub_pos.2 hsp
  have hq0 : s / (p - s) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [div_lt_div_iff₀ hps hpn]
    have h1 : s * ((n : ℝ) - 1) < (n : ℝ) * (p - 1) := (lt_div_iff₀ hn1).1 hs
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < p)]
  obtain ⟨a, ha0, hap, hqc, hq, he, hec⟩ := SR3_choose_exponent hp.1 hpn hps hs0 hq0
  -- the balls
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 Q.isOpen x0 hx0
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = ε / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr_def]; positivity
  have hKQ : closedBall x0 (2 * r) ⊆ (Q : Set (Fin n → ℝ)) :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hεQ
  obtain ⟨z, hz, hzmin⟩ := (hu.2.2.2.1.mono hKQ).exists_isMinOn
    ⟨x0, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x0 (2 * r))
  obtain ⟨m, -, hmz⟩ :=
    EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hu.2.2.1 z (hKQ hz)))
  have hlow : ∀ y ∈ closedBall x0 (2 * r), (m : EReal) ≤ u y := fun y hy =>
    hmz.le.trans (isMinOn_iff.1 hzmin y hy)
  let W : TopologicalSpace.Opens (Fin n → ℝ) := ⟨ball x0 (2 * r), isOpen_ball⟩
  have hWQ : (W : Set (Fin n → ℝ)) ⊆ Q := ball_subset_closedBall.trans hKQ
  have hWc : IsCompact (closure (W : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x0 (2 * r)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hWcQ : closure (W : Set (Fin n → ℝ)) ⊆ Q := closure_ball_subset_closedBall.trans hKQ
  have hWfin : volume (W : Set (Fin n → ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  let B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨ball x0 r, isOpen_ball⟩
  have hBW : (B : Set (Fin n → ℝ)) ⊆ W := ball_subset_ball (by linarith)
  have hBc : IsCompact (closure (B : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x0 r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hBcQ : closure (B : Set (Fin n → ℝ)) ⊆ Q :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hKQ)
  have hBfin : volume (B : Set (Fin n → ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  -- the comparison function `w = |u - m|`
  have hwmem : ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
      ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
        closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
        MemLp (fun x => ‖(u x).toReal - m‖) (ENNReal.ofReal t)
          (volume.restrict (V : Set (Fin n → ℝ))) := by
    intro t ht htc V hVc hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    exact ((hmom t ht htc V hVc hVQ).sub (memLp_const m)).norm
  -- the shifted caps
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = ⌈m⌉₊ := ⟨_, rfl⟩
  have hmL : ∀ K : ℕ, m ≤ ((K + K0 : ℕ) : ℝ) := fun K => by
    rw [hK0]
    exact (Nat.le_ceil m).trans (Nat.cast_le.2 (Nat.le_add_left _ _))
  have hvsup : ∀ K : ℕ, IsSupersolution W p b
      (fun y => (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m)
      (fun x => if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) := fun K =>
    PLaplace.isSupersolution_mono (PLaplace.isSupersolution_add_const (hsup (K + K0)) (-m)) hWQ
  have hv0 : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      0 ≤ (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m := by
    intro K
    filter_upwards [ae_restrict_mem (W : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet]
      with y hy
    have hly := hlow y (ball_subset_closedBall hy)
    have h1 : (m : EReal) ≤ min (u y) (((K + K0 : ℕ) : ℝ) : EReal) :=
      le_min hly (EReal.coe_le_coe_iff.2 (hmL K))
    rw [← PLaplace.coe_toReal_min_eq hly (hmL K), EReal.coe_le_coe_iff] at h1
    linarith
  have hvw : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m ≤ ‖(u y).toReal - m‖ := by
    intro K
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hfin,
      ae_restrict_mem (W : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet] with y hyt hy
    have hly := hlow y (ball_subset_closedBall hy)
    have h1 : (min (u y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal ≤ (u y).toReal :=
      EReal.toReal_le_toReal (min_le_left _ _)
        ((EReal.bot_lt_coe m).trans_le (le_min hly (EReal.coe_le_coe_iff.2 (hmL K)))).ne' hyt
    rw [Real.norm_eq_abs]
    linarith [le_abs_self ((u y).toReal - m)]
  -- structure constants and the cutoff
  have hκ : 0 < Λ / ν := div_pos (hνΛ.1.trans_le hνΛ.2) hνΛ.1
  have hstructW : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ Λ / ν * ν * len ξ ^ (p - 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hb.2.2] with x hx ξ
    rw [div_mul_cancel₀ Λ hνΛ.1.ne']
    exact hx ξ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈p⌉₊ := ⟨_, rfl⟩
  have hpN : p ≤ N := by rw [hN]; exact Nat.le_ceil p
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = a / (2 * N * (Λ / ν)) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσ_def]; positivity
  have hNσ : (N : ℝ) * (Λ / ν) * σ = a / 2 := by
    have h0 : (N : ℝ) * (Λ / ν) ≠ 0 := (mul_pos hNpos hκ).ne'
    rw [hσ_def, show 2 * (N : ℝ) * (Λ / ν) = 2 * ((N : ℝ) * (Λ / ν)) by ring,
      mul_div_assoc', mul_comm, mul_div_mul_right _ _ h0]
  let ψ : ContDiffBump x0 := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hψW : tsupport ψ ⊆ (W : Set (Fin n → ℝ)) := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (show 3 * r / 2 < 2 * r by linarith)
  have hψB : ∀ x ∈ ball x0 r, ψ x = 1 := fun x hx =>
    ψ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hcore := fun K : ℕ => PLaplace.negativePower_energy_le (N := N) hp1 hpN hκ ha0 hap hσ hNσ
      hνΛ.1 hstructW
    (hvsup K) (hv0 K) one_pos (ψ.contDiff (n := ⊤)) ψ.hasCompactSupport hψW (fun x => ψ.nonneg)
    (fun x => ψ.le_one)
  -- the uniform right-hand side
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      ((ψ.contDiff (n := ⊤)).continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p := by
    refine (ψ.hasCompactSupport.fderiv ℝ).mono fun x hx h0 => hx ?_
    have hp0 : p ≠ 0 := ne_of_gt (by linarith)
    simp [h0, len, dot, Real.zero_rpow hp0]
  obtain ⟨CB, hCB⟩ := hB_cont.bounded_above_of_compact_support hB_supp
  have hRint : Integrable (fun x => (‖(u x).toReal - m‖ + 1) ^ (p - 1 - a) *
      len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    Integrable.mul_bdd (c := CB)
      (PLaplace.integrableOn_rpow hWfin he he.le le_rfl one_pos (hwmem _ he hec W hWc hWcQ)
        (ae_of_all _ fun y => norm_nonneg _))
      hB_cont.aestronglyMeasurable (ae_of_all _ fun x => hCB x)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∫ x in (W : Set (Fin n → ℝ)),
      (‖(u x).toReal - m‖ + 1) ^ (p - 1 - a) * len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p :=
    ⟨_, rfl⟩
  obtain ⟨C0, hC0_def⟩ : ∃ C0 : ℝ, C0 = 2 * N * (Λ / ν) * σ ^ (1 - p) / a := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := by rw [hC0_def]; positivity
  have hA : ∀ K : ℕ, ∫⁻ x in (B : Set (Fin n → ℝ)),
      ENNReal.ofReal (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
        len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) ≤
      ENNReal.ofReal (C0 * R) := by
    intro K
    have hRK : (∫ x in (W : Set (Fin n → ℝ)),
        ((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (p - 1 - a) *
          len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) ≤ R := by
      rw [hR]
      refine integral_mono_of_nonneg ?_ hRint ?_
      · filter_upwards [hv0 K] with x hx
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg
          (PLaplace.len_nonneg _) _)
      · filter_upwards [hv0 K, hvw K] with x hx hxw
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) he.le)
          (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    calc ∫⁻ x in (B : Set (Fin n → ℝ)),
          ENNReal.ofReal (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
            len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)
        = ∫⁻ x in (B : Set (Fin n → ℝ)), ENNReal.ofReal (ψ x ^ N *
            (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) :=
          setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx => by
            simp only [hψB x hx, one_pow, one_mul]
      _ ≤ ∫⁻ x in (W : Set (Fin n → ℝ)), ENNReal.ofReal (ψ x ^ N *
            (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) :=
          lintegral_mono_set hBW
      _ = ENNReal.ofReal (∫ x in (W : Set (Fin n → ℝ)), ψ x ^ N *
            (((min (u x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) := by
          refine (ofReal_integral_eq_lintegral_ofReal (hcore K).1 ?_).symm
          filter_upwards [hv0 K] with x hx
          exact mul_nonneg (pow_nonneg ψ.nonneg _) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
      _ ≤ ENNReal.ofReal (C0 * R) := by
          refine ENNReal.ofReal_le_ofReal ((hcore K).2.trans ?_)
          rw [hC0_def]
          exact mul_le_mul_of_nonneg_left hRK (by positivity)
  -- the second piece
  have hwB : MemLp (fun x => ‖(u x).toReal - m‖) (ENNReal.ofReal ((1 + a) * s / (p - s)))
      (volume.restrict (B : Set (Fin n → ℝ))) := hwmem _ hq hqc B hBc hBcQ
  have hqint : IntegrableOn (fun x => (‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s)))
      (B : Set (Fin n → ℝ)) :=
    PLaplace.integrableOn_rpow hBfin hq hq.le le_rfl one_pos hwB (ae_of_all _ fun y =>
        norm_nonneg _)
  have hMfin : ENNReal.ofReal (C0 * R) + ∫⁻ x in (B : Set (Fin n → ℝ)),
      ENNReal.ofReal ((‖(u x).toReal - m‖ + 1) ^ ((1 + a) * s / (p - s))) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hqint.lintegral_lt_top⟩
  -- passage to the limit `K → ∞`
  have hgB : ∀ K : ℕ, MemLp (fun x => if u x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)
      (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) := fun K =>
    (hsup (K + K0)).2.1.2.1 B hBc hBcQ
  have hev : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ᶠ K in atTop,
      u x < (((K + K0 : ℕ) : ℝ) : EReal) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hBW.trans hWQ) hfin,
      ae_restrict_mem (B : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet] with x hxt hx
    have hxb : u x ≠ ⊥ := hu.2.2.1 x (hBW.trans hWQ hx)
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat K0)).eventually_gt_atTop (u x).toReal] with K hK
    rw [← EReal.coe_toReal hxt hxb]
    exact EReal.coe_lt_coe_iff.2 hK
  exact ⟨r, hr, SR3_memLp_of_weighted_caps hs0 hsp hq
    (fun K => ae_restrict_of_ae_restrict_of_subset hBW (hv0 K))
    (fun K => ae_restrict_of_ae_restrict_of_subset hBW (hvw K)) hA hwB hMfin hgB hev⟩

end SR3_helpers

private theorem SR3_lt_of_toReal_lt {e : EReal} (h1 : e ≠ ⊥) (h2 : e ≠ ⊤) {k : ℝ}
    (hk : e.toReal < k) : e < (k : EReal) := by
  rw [← EReal.coe_toReal h2 h1]
  exact EReal.coe_lt_coe_iff.2 hk

/-- A function which is in `Lᵖ` near every point of a compact set is in `Lᵖ` of the set. -/
private theorem SR3_memLp_of_locally {n : ℕ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {p : ENNReal}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ MemLp G p (volume.restrict (Metric.ball x r))) :
    MemLp G p (volume.restrict K) := by
  refine IsCompact.induction_on hK ?_ ?_ ?_ ?_
  · simp
  · intro A A' hAA' hA'
    exact hA'.mono_measure (Measure.restrict_mono hAA' le_rfl)
  · intro A A' hA hA'
    exact (hA.add_measure hA').mono_measure (Measure.restrict_union_le _ _)
  · intro x hx
    obtain ⟨r, hr, hLp⟩ := h x hx
    exact ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), hLp⟩

section ExistsWeakGradientUpperCaps

variable {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}

/-- Under the same hypotheses there is one `G` that is the weak gradient of the real version of
`u` in `W^{1,s}_loc(Q)` for every `1 ≤ s < n(p - 1)/(n - 1)`, such that for every real `k` the cap
`min(u, k)` lies in `W^{1,p}_loc(Q)` with gradient `1_{u < k} G`; these gradients tend to `G`
a.e. on `Q` as `k → ∞`, and the caps and their gradients converge to `u`, `G` in `Lˢ` on every
compactly contained open set. -/
theorem exists_weakGradient_upperCaps
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
        MemSobolevLoc Q s hs (fun x => (u x).toReal) G) ∧
      (∀ k : ℝ, MemSobolevLoc Q p (by linarith [hp.1])
        (fun x => (min (u x) (k : EReal)).toReal)
        (fun x => if u x < (k : EReal) then G x else 0)) ∧
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
        Tendsto (fun k : ℝ => if u x < (k : EReal) then G x else 0) atTop (𝓝 (G x))) ∧
      ∀ s : ℝ, 1 ≤ s → s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
        ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
          closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
          Tendsto (fun k : ℝ => eLpNorm
              (fun x => (min (u x) (k : EReal)).toReal - (u x).toReal) (ENNReal.ofReal s)
              (volume.restrict (D : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
          Tendsto (fun k : ℝ => eLpNorm
              (fun x => (if u x < (k : EReal) then G x else 0) - G x) (ENNReal.ofReal s)
              (volume.restrict (D : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := by linarith [hp.1]
  obtain ⟨hfinAE, hmom⟩ := finiteAE_locLp_of_bSuper hp hνΛ hb hm hu
  have hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥ := hu.2.2.1
  choose Gc hGc using fun k : ℕ => super_upperCap_of_bSuper hp hνΛ hb hm hu (k : ℝ)
  have hGcS : ∀ k : ℕ, MemSobolevLoc Q p hp1
      (fun x => (min (u x) ((k : ℝ) : EReal)).toReal) (Gc k) := fun k => (hGc k).2.1
  have hcons : ∀ j k : ℕ, j ≤ k → Gc j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => if u x < ((j : ℝ) : EReal) then Gc k x else 0 := fun j k hjk =>
    PLaplace.weakGradient_ae_eq_of_memLpLoc (hGcS j) (SR3_cap_jet hbot (Nat.cast_le.2 hjk) (hGcS k))
  obtain ⟨G, hG⟩ : ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      G = fun x => Gc (⌊(u x).toReal⌋₊ + 1) x := ⟨_, rfl⟩
  have hGk : ∀ k : ℕ, Gc k =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => if u x < ((k : ℝ) : EReal) then G x else 0 := by
    intro k
    have hall : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ j l : ℕ, j ≤ l →
        Gc j x = if u x < ((j : ℝ) : EReal) then Gc l x else 0 := by
      rw [ae_all_iff]
      intro j
      rw [ae_all_iff]
      intro l
      by_cases hjl : j ≤ l
      · filter_upwards [hcons j l hjl] with x hx _ using hx
      · exact ae_of_all _ fun x h => absurd h hjl
    filter_upwards [hall, hfinAE] with x hx hxf
    have hN : u x < (((⌊(u x).toReal⌋₊ + 1 : ℕ) : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hxf.2 hxf.1, EReal.coe_lt_coe_iff]
      push_cast
      exact Nat.lt_floor_add_one _
    rw [hG]
    change Gc k x = if u x < ((k : ℝ) : EReal) then Gc (⌊(u x).toReal⌋₊ + 1) x else 0
    rcases le_total k (⌊(u x).toReal⌋₊ + 1) with hkN | hNk
    · exact hx k _ hkN
    · have h1 := hx _ k hNk
      rw [ite_eq_left hN] at h1
      have hk : u x < ((k : ℝ) : EReal) :=
        hN.trans_le (EReal.coe_le_coe_iff.2 (Nat.cast_le.2 hNk))
      rw [ite_eq_left hk, h1]
  have hcl2 : ∀ k : ℝ, MemSobolevLoc Q p hp1 (fun x => (min (u x) (k : EReal)).toReal)
      (fun x => if u x < (k : EReal) then G x else 0) := by
    intro k
    have hkK : k ≤ ((⌈k⌉₊ : ℕ) : ℝ) := Nat.le_ceil k
    refine PLaplace.memSobolevLoc_congr (SR3_cap_jet hbot hkK (hGcS ⌈k⌉₊)) (fun x _ => rfl) ?_
    filter_upwards [hGk ⌈k⌉₊] with x hx
    by_cases h : u x < (k : EReal)
    · rw [ite_eq_left h, ite_eq_left h, hx, ite_eq_left (h.trans_le (EReal.coe_le_coe_iff.2 hkK))]
    · rw [ite_eq_right h, ite_eq_right h]
  have hsupk : ∀ k : ℕ, IsSupersolution Q p b (fun x => (min (u x) ((k : ℝ) : EReal)).toReal)
      (fun x => if u x < ((k : ℝ) : EReal) then G x else 0) := fun k =>
    PLaplace.isSupersolution_congr (hGc k) (hGk k)
  have hcl3 : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      Tendsto (fun k : ℝ => if u x < (k : EReal) then G x else 0) atTop (𝓝 (G x)) := by
    filter_upwards [hfinAE] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (u x).toReal] with k hk
    rw [ite_eq_left (SR3_lt_of_toReal_lt hx.1 hx.2 hk)]
  have hn1 : (1 : ℝ) < n := by linarith [hp.1, hp.2]
  have hc_lt : ∀ s : ℝ, s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      s < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := fun s hs =>
    hs.trans (div_lt_div_of_pos_left (by nlinarith [hp.1, hp.2]) (by linarith [hp.2])
      (by linarith [hp.1]))
  have hGloc : ∀ (s : ℝ) (hs1 : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemLpLoc Q s hs1 G := by
    intro s hs1 hs V hVc hVQ
    have key : MemLp G (ENNReal.ofReal s) (volume.restrict (closure (V : Set (Fin n → ℝ)))) :=
      SR3_memLp_of_locally hVc fun x hx => SR3_ball hp hνΛ hb hu (hfinAE.mono fun x h => h.2) hmom
        hsupk hs1 hs (hVQ hx)
    exact key.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hcl1 : ∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemSobolevLoc Q s hs (fun x => (u x).toReal) G := by
    intro s hs1 hs
    refine ⟨fun V hVc hVQ => hmom s (by linarith) (hc_lt s hs) V hVc hVQ, hGloc s hs1 hs, ?_⟩
    intro i φ hφ hφc hφQ
    obtain ⟨V, hKV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open hφc.isCompact hφQ
    have hVm : MeasurableSet (V : Set (Fin n → ℝ)) := V.isOpen.measurableSet
    have hVfin : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    have hs1' : (1 : ENNReal) ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs1
    have hu1 : Integrable (fun x => (u x).toReal) (volume.restrict (V : Set (Fin n → ℝ))) :=
      (hmom s (by linarith) (hc_lt s hs) V hVc hVQ).integrable hs1'
    have hG1 : Integrable G (volume.restrict (V : Set (Fin n → ℝ))) :=
      (hGloc s hs1 hs V hVc hVQ).integrable hs1'
    have hdc : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨Cd, hCd⟩ := hdc.bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) _)
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hI1 : Integrable (fun x => (u x).toReal * fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (Integrable.mul_bdd (c := Cd) hu1 hdc.aestronglyMeasurable (ae_of_all _ fun x => hCd x))
        Q.isOpen.measurableSet fun x hx => ?_
      have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx.2 (hKV (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp
    have hI2 : Integrable (fun x => G x i * φ x) (volume.restrict (Q : Set (Fin n → ℝ))) := by
      have hGi : Integrable (fun x => G x i) (volume.restrict (V : Set (Fin n → ℝ))) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hG1
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (Integrable.mul_bdd (c := Cφ) hGi hφ.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => hCφ x))
        Q.isOpen.measurableSet fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKV h), mul_zero]
    have hW : ∀ k : ℕ, Integrable (fun x => (min (u x) ((k : ℝ) : EReal)).toReal *
          fderiv ℝ φ x (Pi.single i 1)) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        Integrable (fun x => (if u x < ((k : ℝ) : EReal) then G x else 0) i * φ x)
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), (min (u x) ((k : ℝ) : EReal)).toReal *
            fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Q : Set (Fin n → ℝ)), (if u x < ((k : ℝ) : EReal) then G x else 0) i * φ x :=
      fun k => (hcl2 k).2.2 i φ hφ hφc hφQ
    have hev : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
        ∀ᶠ k : ℕ in atTop, u x < ((k : ℝ) : EReal) := by
      filter_upwards [hfinAE] with x hx
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (u x).toReal]
        with k hk
      exact SR3_lt_of_toReal_lt hx.1 hx.2 hk
    have hA : Tendsto (fun k : ℕ => ∫ x in (Q : Set (Fin n → ℝ)),
        (min (u x) ((k : ℝ) : EReal)).toReal * fderiv ℝ φ x (Pi.single i 1)) atTop
        (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), (u x).toReal * fderiv ℝ φ x (Pi.single i 1))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖(u x).toReal * fderiv ℝ φ x (Pi.single i 1)‖)
        (fun k => (hW k).1.aestronglyMeasurable) hI1.norm (fun k => ?_) ?_
      · filter_upwards [hfinAE] with x hx
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (SR3_cap_abs hx.1 hx.2 (Nat.cast_nonneg k)).1
          (abs_nonneg _)
      · filter_upwards [hev] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with k hk
        rw [min_eq_left hk.le]
    have hB : Tendsto (fun k : ℕ => ∫ x in (Q : Set (Fin n → ℝ)),
        (if u x < ((k : ℝ) : EReal) then G x else 0) i * φ x) atTop
        (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), G x i * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖G x i * φ x‖)
        (fun k => (hW k).2.1.aestronglyMeasurable) hI2.norm (fun k => ?_) ?_
      · refine ae_of_all _ fun x => ?_
        split_ifs
        · exact le_rfl
        · simp only [Pi.zero_apply, zero_mul, norm_zero]
          exact norm_nonneg _
      · filter_upwards [hev] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with k hk
        rw [ite_eq_left hk]
    have hseq : (fun k : ℕ => ∫ x in (Q : Set (Fin n → ℝ)),
        (min (u x) ((k : ℝ) : EReal)).toReal * fderiv ℝ φ x (Pi.single i 1)) =
        fun k : ℕ => -∫ x in (Q : Set (Fin n → ℝ)),
          (if u x < ((k : ℝ) : EReal) then G x else 0) i * φ x :=
      funext fun k => (hW k).2.2
    rw [hseq] at hA
    exact ⟨hI1, hI2, tendsto_nhds_unique hA hB.neg⟩
  refine ⟨G, hcl1, hcl2, hcl3, fun s hs1 hs D hDc hDQ => ⟨?_, ?_⟩⟩
  · have hDQ' : (D : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hDQ
    have huD := hmom s (by linarith) (hc_lt s hs) D hDc hDQ
    refine SR3_tendsto_eLpNorm (by linarith) huD.norm
      (Eventually.of_forall fun k =>
        ((hcl2 k).1 D hDc hDQ).aestronglyMeasurable.sub huD.aestronglyMeasurable) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with k hk
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ' hfinAE] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (SR3_cap_abs hx.1 hx.2 hk).2
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ' hfinAE] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (u x).toReal] with k hk
      have hle : u x ≤ (k : EReal) := (SR3_lt_of_toReal_lt hx.1 hx.2 hk).le
      rw [min_eq_left hle, sub_self]
  · have hDQ' : (D : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hDQ
    have hGD := hGloc s hs1 hs D hDc hDQ
    refine SR3_tendsto_eLpNorm (by linarith) hGD.norm
      (Eventually.of_forall fun k =>
        ((hcl2 k).2.1 D hDc hDQ).aestronglyMeasurable.sub hGD.aestronglyMeasurable)
      (Eventually.of_forall fun k => ae_of_all _ fun x => ?_) ?_
    · change ‖(if u x < (k : EReal) then G x else 0) - G x‖ ≤ ‖G x‖
      split_ifs
      · rw [sub_self, norm_zero]
        exact norm_nonneg _
      · rw [zero_sub, norm_neg]
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ' hcl3] with x hx
      simpa using hx.sub_const (G x)

end ExistsWeakGradientUpperCaps

end PLaplace.Positive

end

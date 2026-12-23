/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Oscillation decay of weak solutions

`osc_le_rpow_mul_osc`: for `2 < p < n` and `κ ≥ 1` there are `C ≥ 1` and `β ∈ (0, 1)` such that
every weak solution `h` (a sub- and a supersolution with the same gradient `G`) in `B(x, R) ⊆ Q`
of a structural equation has finite essential extrema on every `B(x, t)`, `t < R`, and
`ω(r) ≤ C (r/s)^β ω(s)` for `0 < r ≤ s < R`, where `ω(ρ) = ess sup_{B(x,ρ)} h - ess inf_{B(x,ρ)} h`.

* Finite extrema: the closed ball `B̄(x, t)` is compact and is covered by finitely many balls
  `B(z, (R - t)/4)`, `z ∈ B̄(x, t)`, whose closed doubles lie in `B(x, R)`; the local subsolution
  bound
  bounds `h` above on each of them. The same applied to `-h`, a subsolution for the reflected field
  `b⁻(y, ξ) = -b(y, -ξ)` (which satisfies the same structure conditions), bounds `h` below.
* One step: for `s < R`, `h - m_s` (a supersolution for `b`) and `M_s - h` (a supersolution for
  `b⁻`) are nonnegative on `B(x, s)`; the weak Harnack inequality at radius `s/2` with `q = 1`
  (admissible since `n(p-1)/(n-p) > 1`) bounds their means on `B(x, s/2)`, which add up to `ω(s)`,
  by `C_H` times their essential infima, which add up to at most `ω(s) - ω(s/2)`. Hence
  `ω(s/2) ≤ θ ω(s)` with `θ = 1 - 1/max(C_H, 3) ∈ (1/2, 1)`.
* Iteration: `ω(s/2^k) ≤ θ^k ω(s)`; with `2^k ≤ s/r < 2^(k+1)`, monotonicity of `ω` and
  `θ = (1/2)^β`, `β = log θ / log (1/2) ∈ (0, 1)`, this gives `ω(r) ≤ 2 (r/s)^β ω(s)`.
-/

public section

section HD1Helpers

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace PLaplace.Positive

/-! ### Euclidean length and balls -/

theorem HD1_dot_neg_right {n : ℕ} (a w : Fin n → ℝ) : dot a (-w) = -dot a w := by
  unfold dot
  simp [Finset.sum_neg_distrib]

theorem HD1_isCompact_closedLenBall {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    IsCompact {y : Fin n → ℝ | len (y - x) ≤ t} := by
  refine (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
      continuous_const) ?_
  intro y hy
  have hy' : len (y - x) ≤ t := hy
  have h0 : 0 ≤ t := (Real.sqrt_nonneg _).trans hy'
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (PLaplace.abs_apply_le_len (y - x) i).trans hy'

theorem HD1_volume_euclidBall_pos {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < volume (euclidBall x ρ : Set (Fin n → ℝ)) :=
  (euclidBall x ρ).isOpen.measure_pos volume ⟨x, PLaplace.mem_euclidBall_self x hρ⟩

theorem HD1_volume_euclidBall_lt_top {n : ℕ} (x : Fin n → ℝ) (ρ : ℝ) :
    volume (euclidBall x ρ : Set (Fin n → ℝ)) < ⊤ :=
  (measure_mono (fun y hy => le_of_lt (show len (y - x) < ρ from hy))).trans_lt
    (HD1_isCompact_closedLenBall x ρ).measure_lt_top

theorem HD1_restrict_ne_zero {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)) ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero]
  exact (HD1_volume_euclidBall_pos x hρ).ne'

/-! ### Essential extrema with real values -/

theorem HD1_essSup_spec {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h1 : essSup (fun y => (f y : EReal)) μ ≠ ⊥) (h2 : essSup (fun y => (f y : EReal)) μ ≠ ⊤) :
    (∀ᵐ y ∂μ, f y ≤ (essSup (fun y => (f y : EReal)) μ).toReal) ∧
      ∀ c : ℝ, (∀ᵐ y ∂μ, f y ≤ c) → (essSup (fun y => (f y : EReal)) μ).toReal ≤ c := by
  have hc : (((essSup (fun y => (f y : EReal)) μ).toReal : ℝ) : EReal) =
      essSup (fun y => (f y : EReal)) μ := EReal.coe_toReal h2 h1
  refine ⟨?_, fun c hc' => ?_⟩
  · filter_upwards [ae_le_essSup (f := fun y => (f y : EReal)) (μ := μ)] with y hy
    exact EReal.coe_le_coe_iff.1 (hy.trans_eq hc.symm)
  · have hle : essSup (fun y => (f y : EReal)) μ ≤ (c : EReal) :=
      essSup_le_of_ae_le (c : EReal) (by
        filter_upwards [hc'] with y hy
        exact EReal.coe_le_coe_iff.2 hy)
    exact EReal.coe_le_coe_iff.1 (hc.trans_le hle)

theorem HD1_essInf_spec {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h1 : essInf (fun y => (f y : EReal)) μ ≠ ⊥) (h2 : essInf (fun y => (f y : EReal)) μ ≠ ⊤) :
    (∀ᵐ y ∂μ, (essInf (fun y => (f y : EReal)) μ).toReal ≤ f y) ∧
      ∀ c : ℝ, (∀ᵐ y ∂μ, c ≤ f y) → c ≤ (essInf (fun y => (f y : EReal)) μ).toReal := by
  have hc : (((essInf (fun y => (f y : EReal)) μ).toReal : ℝ) : EReal) =
      essInf (fun y => (f y : EReal)) μ := EReal.coe_toReal h2 h1
  refine ⟨?_, fun c hc' => ?_⟩
  · filter_upwards [ae_essInf_le (f := fun y => (f y : EReal)) (μ := μ)] with y hy
    exact EReal.coe_le_coe_iff.1 (hc.trans_le hy)
  · have hle : (c : EReal) ≤ essInf (fun y => (f y : EReal)) μ :=
      le_essInf_of_ae_le (c : EReal) (by
        filter_upwards [hc'] with y hy
        exact EReal.coe_le_coe_iff.2 hy)
    exact EReal.coe_le_coe_iff.1 (hle.trans_eq hc.symm)

theorem HD1_essSup_ne_bot {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    (f : α → ℝ) : essSup (fun y => (f y : EReal)) μ ≠ ⊥ := by
  intro h
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨y, hy⟩ := (ae_le_essSup (f := fun y => (f y : EReal)) (μ := μ)).exists
  rw [h] at hy
  exact EReal.coe_ne_bot (f y) (le_bot_iff.1 hy)

theorem HD1_essInf_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    (f : α → ℝ) : essInf (fun y => (f y : EReal)) μ ≠ ⊤ := by
  intro h
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨y, hy⟩ := (ae_essInf_le (f := fun y => (f y : EReal)) (μ := μ)).exists
  rw [h] at hy
  exact EReal.coe_ne_top (f y) (top_le_iff.1 hy)

/-- A bound on every small ball whose closed double lies in `B(x, R)` gives a bound on
`B(x, t)`, `t < R`, through a finite cover of the compact `B̄(x, t)`. -/
theorem HD1_ae_le_of_cover {n : ℕ} {v : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {R t : ℝ}
    (htR : t < R)
    (hloc : ∀ (z : Fin n → ℝ) (r : ℝ), 0 < r →
      {y : Fin n → ℝ | len (y - z) ≤ 2 * r} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      ∃ K : ℝ, ∀ᵐ y ∂(volume.restrict (euclidBall z r : Set (Fin n → ℝ))), v y ≤ K) :
    ∃ K : ℝ, ∀ᵐ y ∂(volume.restrict (euclidBall x t : Set (Fin n → ℝ))), v y ≤ K := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (R - t) / 4 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hsub : ∀ z ∈ {y : Fin n → ℝ | len (y - x) ≤ t},
      {y : Fin n → ℝ | len (y - z) ≤ 2 * r} ⊆ (euclidBall x R : Set (Fin n → ℝ)) := by
    intro z hz y hy
    change len (y - x) < R
    have h1 : len (y - x) ≤ len (y - z) + len (z - x) := by
      have := PLaplace.len_add_le (y - z) (z - x)
      rwa [sub_add_sub_cancel] at this
    have h2 : len (y - z) ≤ 2 * r := hy
    have h3 : len (z - x) ≤ t := hz
    linarith
  have hloc' : ∀ z ∈ {y : Fin n → ℝ | len (y - x) ≤ t}, ∃ K : ℝ,
      ∀ᵐ y ∂(volume.restrict (euclidBall z r : Set (Fin n → ℝ))), v y ≤ K :=
    fun z hz => hloc z r hr0 (hsub z hz)
  choose! Kf hKf using hloc'
  obtain ⟨T, hTK, hcov⟩ := (HD1_isCompact_closedLenBall x t).elim_nhds_subcover
    (fun z => (euclidBall z r : Set (Fin n → ℝ)))
    (fun z _ => (euclidBall z r).isOpen.mem_nhds (PLaplace.mem_euclidBall_self z hr0))
  refine ⟨∑ z ∈ T, |Kf z|, ?_⟩
  have hU : ∀ᵐ y ∂(volume.restrict (⋃ z ∈ T, (euclidBall z r : Set (Fin n → ℝ)))),
      v y ≤ ∑ z ∈ T, |Kf z| := by
    rw [ae_restrict_biUnion_finset_iff]
    intro z hz
    filter_upwards [hKf z (hTK z hz)] with y hy
    exact hy.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |Kf z|) (fun _ _ => abs_nonneg _) hz))
  exact ae_restrict_of_ae_restrict_of_subset
    (fun y hy => hcov (show len (y - x) ≤ t from le_of_lt hy)) hU

/-! ### Structure conditions and weak solutions -/

/-- The reflected field `b⁻(y, ξ) = -b(y, -ξ)` satisfies the same structure conditions. -/
theorem HD1_structureOn_neg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (h : StructureOn Q p ν Λ b) :
    StructureOn Q p ν Λ (fun y ξ => -b y (-ξ)) := by
  obtain ⟨hp, ⟨hmeas, hcont⟩, hst⟩ := h
  refine ⟨hp, ⟨fun z => (hmeas (-z)).neg, ?_⟩, ?_⟩
  · filter_upwards [hcont] with y hy
    exact (hy.comp continuous_neg).neg
  · filter_upwards [hst] with y hy ξ
    obtain ⟨h1, h2⟩ := hy (-ξ)
    rw [PLaplace.len_neg] at h1 h2
    rw [HD1_dot_neg_right] at h1
    change ν * len ξ ^ p ≤ dot (-b y (-ξ)) ξ ∧ len (-b y (-ξ)) ≤ Λ * len ξ ^ (p - 1)
    rw [PLaplace.dot_neg_left, PLaplace.len_neg]
    exact ⟨by linarith, h2⟩

/-- If `(u, G)` is a subsolution for `b`, then `(-u, -G)` is a supersolution for `b⁻`. -/
theorem HD1_isSupersolution_neg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSubsolution Q p b u G) :
    IsSupersolution Q p (fun y ξ => -b y (-ξ)) (fun y => -u y) (fun y => -G y) := by
  obtain ⟨hp, hS, htest⟩ := h
  refine ⟨hp, PLaplace.memSobolevLoc_neg hS, fun φ hφ hφc hφQ hφ0 => ?_⟩
  obtain ⟨h1, h2⟩ := htest φ hφ hφc hφQ hφ0
  have e : (fun x => dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      fun x => -dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    funext x
    rw [neg_neg, PLaplace.dot_neg_left]
  change Integrable (fun x => dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    0 ≤ ∫ x in (Q : Set (Fin n → ℝ)),
      dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1))
  rw [e, integral_neg]
  exact ⟨h1.neg, by linarith⟩

/-- If `(u, G)` is a supersolution for `b`, then `(-u, -G)` is a subsolution for `b⁻`. -/
theorem HD1_isSubsolution_neg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b u G) :
    IsSubsolution Q p (fun y ξ => -b y (-ξ)) (fun y => -u y) (fun y => -G y) := by
  obtain ⟨hp, hS, htest⟩ := h
  refine ⟨hp, PLaplace.memSobolevLoc_neg hS, fun φ hφ hφc hφQ hφ0 => ?_⟩
  obtain ⟨h1, h2⟩ := htest φ hφ hφc hφQ hφ0
  have e : (fun x => dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      fun x => -dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    funext x
    rw [neg_neg, PLaplace.dot_neg_left]
  change Integrable (fun x => dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    ∫ x in (Q : Set (Fin n → ℝ)),
      dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0
  rw [e, integral_neg]
  exact ⟨h1.neg, by linarith⟩

/-! ### Means and the iteration -/

theorem HD1_average_add {n : ℕ} {S : Set (Fin n → ℝ)} (hS0 : volume S ≠ 0) (hS1 : volume S ≠ ⊤)
    {f g : (Fin n → ℝ) → ℝ} {c : ℝ} (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hfg : (fun y => f y + g y) =ᵐ[volume.restrict S] fun _ => c) :
    (⨍ y in S, f y) + (⨍ y in S, g y) = c := by
  have hpos : 0 < volume.real S := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hS0 hS1
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_add, ← integral_add hf hg,
    integral_congr_ae hfg, setIntegral_const, smul_eq_mul]
  field_simp

theorem HD1_beta_pos {θ : ℝ} (h0 : 1 / 2 < θ) (h1 : θ < 1) :
    0 < Real.log θ / Real.log (1 / 2) :=
  div_pos_of_neg_of_neg (Real.log_neg (by linarith) h1) (Real.log_neg (by norm_num) (by norm_num))

theorem HD1_beta_lt_one {θ : ℝ} (h0 : 1 / 2 < θ) :
    Real.log θ / Real.log (1 / 2) < 1 := by
  rw [div_lt_one_of_neg (Real.log_neg (by norm_num) (by norm_num))]
  exact Real.log_lt_log (by norm_num) h0

/-- Dyadic iteration: a halving contraction with factor `θ ∈ (1/2, 1)` for a nonnegative
nondecreasing `ω` gives `ω(r) ≤ 2 (r/s)^β ω(s)` with `β = log θ / log (1/2)`. -/
theorem HD1_decay_of_halving {R θ : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1) (w : ℝ → ℝ)
    (hnn : ∀ s, 0 < s → s < R → 0 ≤ w s)
    (hmono : ∀ r s, 0 < r → r ≤ s → s < R → w r ≤ w s)
    (hhalf : ∀ s, 0 < s → s < R → w (s / 2) ≤ θ * w s) :
    ∀ r s, 0 < r → r ≤ s → s < R →
      w r ≤ 2 * (r / s) ^ (Real.log θ / Real.log (1 / 2)) * w s := by
  intro r s hr hrs hsR
  have hs : 0 < s := hr.trans_le hrs
  have hθpos : 0 < θ := by linarith
  have hiter : ∀ k : ℕ, w (s / 2 ^ k) ≤ θ ^ k * w s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : 0 < s / 2 ^ k := by positivity
      have hkR : s / 2 ^ k < R :=
        lt_of_le_of_lt (div_le_self hs.le (one_le_pow₀ (by norm_num))) hsR
      have e : s / 2 ^ (k + 1) = s / 2 ^ k / 2 := by rw [pow_succ, div_div]
      rw [e, pow_succ]
      calc w (s / 2 ^ k / 2) ≤ θ * w (s / 2 ^ k) := hhalf _ hk0 hkR
        _ ≤ θ * (θ ^ k * w s) := mul_le_mul_of_nonneg_left ih hθpos.le
        _ = θ ^ k * θ * w s := by ring
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr).2 hrs) (by norm_num : (1 : ℝ) < 2)
  have hrk : r ≤ s / 2 ^ k := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hr).1 hk1
    linarith
  have hsk : s < 2 ^ (k + 1) * r := (div_lt_iff₀ hr).1 hk2
  set β : ℝ := Real.log θ / Real.log (1 / 2) with hβ
  have hβ0 : 0 < β := HD1_beta_pos hθ0 hθ1
  have hβ1 : β < 1 := HD1_beta_lt_one hθ0
  have hθeq : (1 / 2 : ℝ) ^ β = θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hβ,
      mul_div_cancel₀ _ (Real.log_neg (by norm_num) (by norm_num)).ne, Real.exp_log hθpos]
  have hθk : θ ^ k = ((1 / 2 : ℝ) ^ k) ^ β := by
    rw [← hθeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hhalfk : (1 / 2 : ℝ) ^ k ≤ 2 * (r / s) := by
    rw [one_div_pow, div_le_iff₀ (by positivity),
      show 2 * (r / s) * 2 ^ k = (2 ^ (k + 1) * r) / s by rw [pow_succ]; ring,
      le_div_iff₀ hs]
    linarith
  have hθk' : θ ^ k ≤ 2 * (r / s) ^ β := by
    rw [hθk]
    calc ((1 / 2 : ℝ) ^ k) ^ β ≤ (2 * (r / s)) ^ β :=
          Real.rpow_le_rpow (by positivity) hhalfk hβ0.le
      _ = 2 ^ β * (r / s) ^ β := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (r / s) ^ β :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hβ1.le)
            (by positivity)
  calc w r ≤ w (s / 2 ^ k) := hmono r _ hr hrk
        (lt_of_le_of_lt (div_le_self hs.le (one_le_pow₀ (by norm_num))) hsR)
    _ ≤ θ ^ k * w s := hiter k
    _ ≤ 2 * (r / s) ^ β * w s := mul_le_mul_of_nonneg_right hθk' (hnn s hs hsR)

end PLaplace.Positive

end HD1Helpers

open MeasureTheory Filter Topology

namespace PLaplace.Positive

/-- Decay of essential oscillation for weak solutions. For `2 < p < n` and `κ ≥ 1` there are `C ≥
1` and
`β ∈ (0, 1)` such that every weak solution `h` in `B(x, R) ≤ Q` of a structural equation has
finite essential extrema on each `B(x, t)`, `t < R`, and
`osc_{B(x,r)} h ≤ C (r/s)^β osc_{B(x,s)} h` for `0 < r ≤ s < R` (local boundedness of both signs,
weak Harnack at `q = 1` for the two shifts, dyadic iteration). -/
theorem osc_le_rpow_mul_osc (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ C β : ℝ, 1 ≤ C ∧ 0 < β ∧ β < 1 ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
        StructureOn Q p ν (κ * ν) b →
        ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x R ≤ Q →
        ∀ (h : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
          IsSubsolution (euclidBall x R) p b h G → IsSupersolution (euclidBall x R) p b h G →
          (∀ t : ℝ, 0 < t → t < R →
            (essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
              essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤) ∧
            (essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
              essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤)) ∧
          ∀ r s : ℝ, 0 < r → r ≤ s → s < R →
            (essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))).toReal -
              (essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))).toReal ≤
            C * (r / s) ^ β *
              ((essSup (fun y => (h y : EReal))
                  (volume.restrict (euclidBall x s : Set (Fin n → ℝ)))).toReal -
                (essInf (fun y => (h y : EReal))
                  (volume.restrict (euclidBall x s : Set (Fin n → ℝ)))).toReal) := by
  obtain ⟨hp2, hpn⟩ := hp
  have hn : (0 : ℝ) < n := by linarith
  have hnp : (0 : ℝ) < n - p := by linarith
  have hq : (0 : ℝ) < 1 ∧ (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    refine ⟨one_pos, ?_⟩
    rw [lt_div_iff₀ hnp]
    nlinarith [mul_pos (sub_pos.2 hp2) (by linarith : (0 : ℝ) < n + 1)]
  obtain ⟨CU, -, hU5⟩ := essSup_posPart_le_mean n p κ ⟨hp2, hpn⟩ hκ
  obtain ⟨CH, hCH, hZ6⟩ := weakHarnack n p κ 1 ⟨hp2, hpn⟩ hκ hq
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max CH 3 := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hD ▸ le_max_right _ _
  have hCHD : CH ≤ D := hD ▸ le_max_left _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - 1 / D := ⟨_, rfl⟩
  have hθ1 : θ < 1 := by
    have : 0 < 1 / D := by positivity
    linarith
  have hθ0 : 1 / 2 < θ := by
    have : 1 / D ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hD3
    linarith
  refine ⟨2, Real.log θ / Real.log (1 / 2), by norm_num, HD1_beta_pos hθ0 hθ1,
    HD1_beta_lt_one hθ0, ?_⟩
  intro Q b ν hν hS x R hR hQ h G hsub hsup
  have hQR : (euclidBall x R : Set (Fin n → ℝ)) ⊆ Q := SetLike.coe_subset_coe.2 hQ
  have hSR : StructureOn (euclidBall x R) p ν (κ * ν) b := PLaplace.structureOn_mono hS hQR
  have hSRn : StructureOn (euclidBall x R) p ν (κ * ν) (fun y ξ => -b y (-ξ)) :=
    HD1_structureOn_neg hSR
  have hSn : StructureOn Q p ν (κ * ν) (fun y ξ => -b y (-ξ)) := HD1_structureOn_neg hS
  -- local boundedness from above, through a finite cover
  have hbound : ∀ (b' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v : (Fin n → ℝ) → ℝ)
      (G' : (Fin n → ℝ) → (Fin n → ℝ)), StructureOn (euclidBall x R) p ν (κ * ν) b' →
      IsSubsolution (euclidBall x R) p b' v G' → ∀ t : ℝ, t < R →
      ∃ K : ℝ, ∀ᵐ y ∂(volume.restrict (euclidBall x t : Set (Fin n → ℝ))), v y ≤ K := by
    intro b' v G' hS' hv t htR
    refine HD1_ae_le_of_cover htR fun z r hr hzr => ?_
    obtain ⟨-, hle⟩ := hU5 (euclidBall x R) b' ν hν hS' v G' hv z r hr hzr
    refine ⟨CU * ⨍ y in (euclidBall z (2 * r) : Set (Fin n → ℝ)), max (v y) 0, ?_⟩
    filter_upwards [ae_le_essSup (f := fun y => ((max (v y) 0 : ℝ) : EReal))
      (μ := volume.restrict (euclidBall z r : Set (Fin n → ℝ)))] with y hy
    exact (le_max_left _ _).trans (EReal.coe_le_coe_iff.1 (hy.trans hle))
  have hup := hbound b h G hSR hsub
  have hlow := hbound _ (fun y => -h y) (fun y => -G y) hSRn (HD1_isSubsolution_neg hsup)
  have hfin : ∀ t : ℝ, 0 < t → t < R →
      (essSup (fun y => (h y : EReal))
          (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
        essSup (fun y => (h y : EReal))
          (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤) ∧
      (essInf (fun y => (h y : EReal))
          (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
        essInf (fun y => (h y : EReal))
          (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤) := by
    intro t ht0 htR
    have hμ := HD1_restrict_ne_zero x ht0
    obtain ⟨K1, hK1⟩ := hup t htR
    obtain ⟨K2, hK2⟩ := hlow t htR
    refine ⟨⟨HD1_essSup_ne_bot hμ h, ?_⟩, ⟨?_, HD1_essInf_ne_top hμ h⟩⟩
    · refine ne_top_of_le_ne_top (EReal.coe_ne_top K1) (essSup_le_of_ae_le _ ?_)
      filter_upwards [hK1] with y hy
      exact EReal.coe_le_coe_iff.2 hy
    · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-K2)) (le_essInf_of_ae_le _ ?_)
      filter_upwards [hK2] with y hy
      have hy' : -h y ≤ K2 := hy
      exact EReal.coe_le_coe_iff.2 (by linarith)
  refine ⟨hfin, ?_⟩
  -- the real-valued extrema
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun ρ => (essSup (fun y => (h y : EReal))
      (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)))).toReal := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun ρ => (essInf (fun y => (h y : EReal))
      (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)))).toReal := ⟨_, rfl⟩
  have hMr : ∀ ρ, M ρ = (essSup (fun y => (h y : EReal))
      (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)))).toReal := fun ρ => by rw [hM]
  have hmr : ∀ ρ, m ρ = (essInf (fun y => (h y : EReal))
      (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)))).toReal := fun ρ => by rw [hm]
  have hMspec : ∀ ρ, 0 < ρ → ρ < R →
      (∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))), h y ≤ M ρ) ∧
      ∀ c : ℝ, (∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))), h y ≤ c) →
        M ρ ≤ c := by
    intro ρ hρ0 hρR
    rw [hMr]
    exact HD1_essSup_spec (hfin ρ hρ0 hρR).1.1 (hfin ρ hρ0 hρR).1.2
  have hmspec : ∀ ρ, 0 < ρ → ρ < R →
      (∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))), m ρ ≤ h y) ∧
      ∀ c : ℝ, (∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))), c ≤ h y) →
        c ≤ m ρ := by
    intro ρ hρ0 hρR
    rw [hmr]
    exact HD1_essInf_spec (hfin ρ hρ0 hρR).2.1 (hfin ρ hρ0 hρR).2.2
  -- nonnegativity and monotonicity of the oscillation
  have hnn : ∀ s, 0 < s → s < R → 0 ≤ M s - m s := by
    intro s hs0 hsR
    have : (ae (volume.restrict (euclidBall x s : Set (Fin n → ℝ)))).NeBot :=
      ae_neBot.2 (HD1_restrict_ne_zero x hs0)
    obtain ⟨y, hy1, hy2⟩ := ((hMspec s hs0 hsR).1.and (hmspec s hs0 hsR).1).exists
    linarith
  have hmono : ∀ r s, 0 < r → r ≤ s → s < R → M r - m r ≤ M s - m s := by
    intro r s hr hrs hsR
    have hs0 : 0 < s := hr.trans_le hrs
    have h1 : M r ≤ M s := (hMspec r hr (hrs.trans_lt hsR)).2 _
      (ae_restrict_of_ae_restrict_of_subset (PLaplace.euclidBall_mono x hrs) (hMspec s hs0 hsR).1)
    have h2 : m s ≤ m r := (hmspec r hr (hrs.trans_lt hsR)).2 _
      (ae_restrict_of_ae_restrict_of_subset (PLaplace.euclidBall_mono x hrs) (hmspec s hs0 hsR).1)
    linarith
  -- the one-step contraction at `s / 2`
  have hhalf : ∀ s, 0 < s → s < R → M (s / 2) - m (s / 2) ≤ θ * (M s - m s) := by
    intro s hs0 hsR
    have hs2 : 2 * (s / 2) = s := by ring
    have hs20 : 0 < s / 2 := by positivity
    have hs2R : s / 2 < R := by linarith
    have hBs : (euclidBall x s : Set (Fin n → ℝ)) ⊆ euclidBall x R :=
      PLaplace.euclidBall_mono x hsR.le
    have hBsQ : euclidBall x (2 * (s / 2)) ≤ Q := by
      rw [hs2]
      exact SetLike.coe_subset_coe.1 (hBs.trans hQR)
    have hB2 : (euclidBall x (s / 2) : Set (Fin n → ℝ)) ⊆ euclidBall x s :=
      PLaplace.euclidBall_mono x (by linarith)
    -- `h - m_s`, a nonnegative supersolution for `b`
    have hsup1 : IsSupersolution (euclidBall x (2 * (s / 2))) p b (fun y => h y + -m s) G := by
      rw [hs2]
      exact PLaplace.isSupersolution_add_const (PLaplace.isSupersolution_mono hsup hBs) _
    have hnn1 : ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), 0 ≤ h y + -m s := by
      filter_upwards [(hmspec s hs0 hsR).1] with y hy
      linarith
    have hnn1' : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * (s / 2)) : Set (Fin n → ℝ))),
        0 ≤ h y + -m s := by
      rw [hs2]
      exact hnn1
    obtain ⟨hint1, m₁, -, hm₁, hav1⟩ :=
      hZ6 Q b ν hν hS x (s / 2) hs20 hBsQ (fun y => h y + -m s) G hsup1 hnn1'
    -- `M_s - h`, a nonnegative supersolution for `b⁻`
    have hsup2 : IsSupersolution (euclidBall x (2 * (s / 2))) p (fun y ξ => -b y (-ξ))
        (fun y => -h y + M s) (fun y => -G y) := by
      rw [hs2]
      exact PLaplace.isSupersolution_add_const
        (PLaplace.isSupersolution_mono (HD1_isSupersolution_neg hsub) hBs) _
    have hnn2 : ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), 0 ≤ -h y + M s := by
      filter_upwards [(hMspec s hs0 hsR).1] with y hy
      linarith
    have hnn2' : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * (s / 2)) : Set (Fin n → ℝ))),
        0 ≤ -h y + M s := by
      rw [hs2]
      exact hnn2
    obtain ⟨hint2, m₂, -, hm₂, hav2⟩ :=
      hZ6 Q _ ν hν hSn x (s / 2) hs20 hBsQ (fun y => -h y + M s) (fun y => -G y) hsup2 hnn2'
    simp only [Real.rpow_one, div_one] at hint1 hint2 hav1 hav2
    -- the essential infima
    have hi1 : m₁ + m s ≤ m (s / 2) := by
      refine (hmspec (s / 2) hs20 hs2R).2 _ ?_
      filter_upwards [ae_essInf_le (f := fun y => ((h y + -m s : ℝ) : EReal))
        (μ := volume.restrict (euclidBall x (s / 2) : Set (Fin n → ℝ)))] with y hy
      rw [hm₁] at hy
      have := EReal.coe_le_coe_iff.1 hy
      linarith
    have hi2 : m₂ + M (s / 2) ≤ M s := by
      have : M (s / 2) ≤ M s - m₂ := by
        refine (hMspec (s / 2) hs20 hs2R).2 _ ?_
        filter_upwards [ae_essInf_le (f := fun y => ((-h y + M s : ℝ) : EReal))
          (μ := volume.restrict (euclidBall x (s / 2) : Set (Fin n → ℝ)))] with y hy
        rw [hm₂] at hy
        have := EReal.coe_le_coe_iff.1 hy
        linarith
      linarith
    -- the means add up to the oscillation on `B(x, s)`
    have hsum : (⨍ y in (euclidBall x (s / 2) : Set (Fin n → ℝ)), max (h y + -m s) 0) +
        (⨍ y in (euclidBall x (s / 2) : Set (Fin n → ℝ)), max (-h y + M s) 0) = M s - m s := by
      refine HD1_average_add (HD1_volume_euclidBall_pos x hs20).ne'
        (HD1_volume_euclidBall_lt_top x _).ne hint1 hint2 ?_
      have h1 := ae_restrict_of_ae_restrict_of_subset hB2 hnn1
      have h2 := ae_restrict_of_ae_restrict_of_subset hB2 hnn2
      filter_upwards [h1, h2] with y hy1 hy2
      rw [max_eq_left hy1, max_eq_left hy2]
      ring
    have hosc : M s - m s ≤ CH * ((M s - m s) - (M (s / 2) - m (s / 2))) := by
      have hm12 : m₁ + m₂ ≤ (M s - m s) - (M (s / 2) - m (s / 2)) := by linarith
      have := mul_le_mul_of_nonneg_left hm12 (by linarith : (0 : ℝ) ≤ CH)
      rw [mul_add] at this
      linarith
    have hCH0 : 0 < CH := by linarith
    have ha := hnn s hs0 hsR
    have hdiv : (M s - m s) / CH ≤ (M s - m s) - (M (s / 2) - m (s / 2)) := by
      rw [div_le_iff₀ hCH0]
      linarith
    have hdD : (M s - m s) / D ≤ (M s - m s) / CH :=
      div_le_div_of_nonneg_left ha hCH0 hCHD
    have hθa : θ * (M s - m s) = (M s - m s) - (M s - m s) / D := by
      rw [hθ]
      ring
    linarith
  intro r s hr hrs hsR
  have key := HD1_decay_of_halving hθ0 hθ1 (fun ρ => M ρ - m ρ) hnn hmono hhalf r s hr hrs hsR
  rw [hMr r, hmr r, hMr s, hmr s] at key
  exact key

end PLaplace.Positive

end

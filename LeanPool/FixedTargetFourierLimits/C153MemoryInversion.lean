/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Asymptotic inversion of the finite memory certificate

The scalar argument in Appendix A.4 of C153 v0.11 gives the constant in
Eq. (11) from the certificate log expansion in Theorem 2.
-/

@[expose] public section

namespace C153.Memory

open Asymptotics Filter Set
open scoped ENNReal Topology

/-- A pointwise bound suitable for inverting the leading certificate exponent. -/
private theorem inversion_bound {R C L q : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hL : 0 < L) (hlog : 0 < Real.log L) (hq : 0 < q)
    (hlarge : (2 * R)⁻¹ ≤ Real.log L)
    (hfeas : L ≤ q ^ 2 * (4 * R * Real.log q + C)) :
    Real.sqrt ((2 * R + C / Real.log L)⁻¹) ≤ q * Real.sqrt (Real.log L / L) := by
  have hratio : 0 ≤ Real.log L / L := by positivity
  have hden : 0 < 2 * R + C / Real.log L := by positivity
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hratio]
  rcases le_or_gt L (q ^ 2) with hbig | hsmall
  · calc
      (2 * R + C / Real.log L)⁻¹ ≤ (2 * R)⁻¹ := by
        exact (inv_le_inv₀ hden (by positivity)).2 (le_add_of_nonneg_right (by positivity))
      _ ≤ Real.log L := hlarge
      _ = L * (Real.log L / L) := by field_simp
      _ ≤ q ^ 2 * (Real.log L / L) := mul_le_mul_of_nonneg_right hbig hratio
  · have hqlog : Real.log q ≤ Real.log L / 2 := by
      have h := Real.log_le_log (pow_pos hq 2) hsmall.le
      rw [Real.log_pow] at h
      norm_num at h
      linarith
    have hupper : L ≤ q ^ 2 * (2 * R * Real.log L + C) :=
      hfeas.trans <| mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg q)
    rw [inv_le_iff_one_le_mul₀ hden]
    have hs : (q ^ 2 * (Real.log L / L)) * (2 * R + C / Real.log L) =
        q ^ 2 * (2 * R * Real.log L + C) / L := by
      field_simp
    rw [hs, le_div_iff₀ hL, one_mul]
    exact hupper

/-- A feasible error tending to zero forces the scaled size lower bound of Eq. (11).

`E` is the certificate at a fixed jump radius and diffusion parameter. The statement uses an
extended-real liminf to include diverging scaled sizes. The finite-certificate estimate itself
enters through `hfeas` and the logarithmic expansion through `hexp`. -/
theorem certificate_liminf {R : ℝ} (hR : 0 < R) (E : ℕ → ℝ) (Q : ℝ → ℕ)
    (hQ : Tendsto Q (𝓝[>] (0 : ℝ)) atTop)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < E (Q ε) ∧ E (Q ε) ≤ ε)
    (hexp : (fun q : ℕ => Real.log ((E q)⁻¹) - 4 * R * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2)) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal
        ((Q ε : ℝ) * Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε))))
        (𝓝[>] (0 : ℝ)) := by
  let L : ℝ → ℝ := fun ε => Real.log (1 / ε)
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    exact Real.tendsto_log_atTop.comp hinv
  have hlog : Tendsto (fun ε => Real.log (L ε)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hL
  obtain ⟨C, hC, herr⟩ := hexp.exists_nonneg
  let B : ℝ → ℝ := fun ε => Real.sqrt ((2 * R + C / Real.log (L ε))⁻¹)
  have hsmall : Tendsto (fun ε => (Real.log (L ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hden : Tendsto (fun ε => 2 * R + C / Real.log (L ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * R)) := by
    simpa [div_eq_mul_inv] using (hsmall.const_mul C).const_add (2 * R)
  have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (1 / Real.sqrt (2 * R))) := by
    simpa [B, Real.sqrt_inv, one_div] using (hden.inv₀ (by positivity)).sqrt
  rw [← (ENNReal.tendsto_ofReal hB).liminf_eq]
  refine liminf_le_liminf ?_ ⟨0, by simp⟩ ⟨⊤, fun _ _ => le_top⟩
  have hQpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ Q ε := hQ.eventually_ge_atTop 1
  filter_upwards [hL.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    hlog.eventually_ge_atTop ((2 * R)⁻¹), hQpos, hfeas, hQ.eventually herr.bound]
    with ε hLε hlogε hlarge hq hε herrε
  refine ENNReal.ofReal_le_ofReal (inversion_bound hR hC hLε hlogε (by exact_mod_cast hq)
    hlarge ?_)
  have hlogcert : L ε ≤ Real.log ((E (Q ε))⁻¹) := by
    change Real.log (1 / ε) ≤ _
    rw [one_div]
    exact Real.log_le_log (inv_pos.2 (hε.1.trans_le hε.2))
      ((inv_le_inv₀ (hε.1.trans_le hε.2) hε.1).2 hε.2)
  have hbound := (le_abs_self _).trans herrε
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hbound
  linarith

end C153.Memory

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.MinkowskiReal
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.TradeOff
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# KC-19c1: the moment of the chain at one scale

Interface of helper item KC-19c1. With `λ = q - Q (1 + 1/k)`, `ρ = max ν 1`,
`K_V = 2^ν B^{1+1/k} (3k)^q Δ^q` and `K_W = 2^ν (2 B 2^Q)^{1+1/k} (2k)^q Δ^q`, the cross supremum
at scale `m` and the link suprema at scales `m + j` give
`∫ (V_m + 2 ∑' j, W_{m+j})^ν ≤ A (K_V^{1/ρ} + 2 K_W^{1/ρ} / (1 - 2^{-λ/ρ}))^ρ 2^{-m λ}`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

private theorem scale_algebra {A ν q C D Δ Q p : ℝ} (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) (n : ℕ) :
    2 ^ ν * (C * 2 ^ ((n : ℝ) * Q)) ^ p * A *
        (D * (Δ / 2 ^ n)) ^ q =
      A * (2 ^ ν * C ^ p * D ^ q * Δ ^ q) *
        2 ^ (-((n : ℝ) * (q - Q * p))) := by
  rw [Real.mul_rpow hC (by positivity), Real.mul_rpow hD (by positivity),
    Real.div_rpow hΔ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  have he : -((n : ℝ) * (q - Q * p)) = (n : ℝ) * Q * p - (n : ℝ) * q := by ring
  rw [he, Real.rpow_sub (by norm_num)]
  ring

private theorem root_scale {A K L ρ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (n : ℕ) :
    (A ^ (1 / ρ) * K ^ (1 / ρ) * 2 ^ (-((n : ℝ) * L / ρ))) ^ ρ =
      A * K * 2 ^ (-((n : ℝ) * L)) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA, ← Real.rpow_mul hK, ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hρ.ne', Real.rpow_one, Real.rpow_one]
  congr 2
  field_simp

/-- Cross and link suprema at one scale satisfy a geometric moment bound
(Krätschmer–Urusov, Theorem 1.1, chaining step). -/
theorem kc_metric_scale_moment_le {Θ S Ω : Type*} [MetricSpace Θ] [DecidableEq Θ]
    [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {μ : Measure Ω} (X : Θ → Ω → S) (hX : ∀ u, Measurable (X u))
    {A ν q : ℝ} (hA : 0 ≤ A) (hν : 0 < ν) (hq : 0 < q)
    (hmom : ∀ u v : Θ, ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
      ENNReal.ofReal (A * dist u v ^ q))
    (N : ℕ → Finset Θ) {B Q Δ : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δ)
    (hN : ∀ n, ((N n).card : ℝ) ≤ B * 2 ^ ((n : ℝ) * Q)) (k : ℕ) (hk : 0 < k)
    (hkq : Q * (1 + 1 / (k : ℝ)) < q) (m : ℕ) :
    ∫⁻ ω, ((⨆ (s : ↥(N m)) (t : {t : ↥(N m) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ m))}),
          edist (X s ω) (X t ω)) +
        2 * ∑' j, ⨆ (s : ↥(N (m + j) ∪ N (m + j + 1)))
          (t : {t : ↥(N (m + j) ∪ N (m + j + 1)) //
            edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ (m + j)))}), edist (X s ω) (X t ω)) ^ ν ∂μ ≤
      ENNReal.ofReal (A *
        ((2 ^ ν * B ^ (1 + 1 / (k : ℝ)) * (3 * (k : ℝ)) ^ q * Δ ^ q) ^ (1 / max ν 1) +
          2 * (2 ^ ν * (2 * B * 2 ^ Q) ^ (1 + 1 / (k : ℝ)) * (2 * (k : ℝ)) ^ q * Δ ^ q) ^
              (1 / max ν 1) /
            (1 - 2 ^ (-((q - Q * (1 + 1 / (k : ℝ))) / max ν 1)))) ^ max ν 1 *
        2 ^ (-((m : ℝ) * (q - Q * (1 + 1 / (k : ℝ)))))) := by
  classical
  let p : ℝ := 1 + 1 / (k : ℝ)
  let L : ℝ := q - Q * p
  let ρ : ℝ := max ν 1
  let KV : ℝ := 2 ^ ν * B ^ p * (3 * (k : ℝ)) ^ q * Δ ^ q
  let KW : ℝ := 2 ^ ν * (2 * B * 2 ^ Q) ^ p * (2 * (k : ℝ)) ^ q * Δ ^ q
  let r : ℝ := 2 ^ (-(L / ρ))
  let V : Ω → ℝ≥0∞ := fun ω => ⨆ (s : ↥(N m))
    (t : {t : ↥(N m) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ m))}),
      edist (X s ω) (X t ω)
  let W : ℕ → Ω → ℝ≥0∞ := fun n ω => ⨆ (s : ↥(N n ∪ N (n + 1)))
    (t : {t : ↥(N n ∪ N (n + 1)) // edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ n))}),
      edist (X s ω) (X t ω)
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  have hL : 0 < L := sub_pos.mpr hkq
  have hKV : 0 ≤ KV := by dsimp [KV, p]; positivity
  have hKW : 0 ≤ KW := by dsimp [KW, p]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (div_pos hL
    hρ))
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hVm : Measurable V := by
    apply Measurable.iSup
    intro s
    apply Measurable.iSup
    intro t
    exact (hX s).edist (hX t)
  have hWm : ∀ n, Measurable (W n) := by
    intro n
    apply Measurable.iSup
    intro s
    apply Measurable.iSup
    intro t
    exact (hX s).edist (hX t)
  have hVbound : ∫⁻ ω, V ω ^ ν ∂μ ≤ ENNReal.ofReal (A * KV * 2 ^ (-((m : ℝ) * L))) := by
    have h := lintegral_iSup_pairs_rpow_le_ofReal X hX hA hν hq hmom
      (N m) (hN m) (by positivity : 0 ≤ 3 * (Δ / 2 ^ m)) k hk
    have he : (k : ℝ) * (3 * (Δ / 2 ^ m)) = (3 * (k : ℝ)) * (Δ / 2 ^ m) := by ring
    rw [he, scale_algebra hB (by positivity) hΔ m] at h
    exact h
  have hWbound : ∀ n, ∫⁻ ω, W n ω ^ ν ∂μ ≤ ENNReal.ofReal (A * KW * 2 ^ (-((n : ℝ) * L))) := by
    intro n
    have hpow : (2 : ℝ) ^ ((n : ℝ) * Q) ≤ 2 ^ (((n : ℝ) + 1) * Q) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hQ]
    have hcard : ((N n ∪ N (n + 1)).card : ℝ) ≤ (2 * B * 2 ^ Q) * 2 ^ ((n : ℝ) * Q) := by
      have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_union_le (N n) (N (n + 1)))
      rw [Nat.cast_add] at hc
      have hn := hN n
      have hn1 := hN (n + 1)
      rw [Nat.cast_add, Nat.cast_one] at hn1
      have hmono := mul_le_mul_of_nonneg_left hpow hB
      have hadd : ((n : ℝ) + 1) * Q = (n : ℝ) * Q + Q := by ring
      rw [hadd, Real.rpow_add (by norm_num)] at hn1 hmono
      nlinarith only [hc, hn, hn1, hmono]
    have h := lintegral_iSup_pairs_rpow_le_ofReal X hX hA hν hq hmom
      (N n ∪ N (n + 1)) hcard (by positivity : 0 ≤ 2 * (Δ / 2 ^ n)) k hk
    have he : (k : ℝ) * (2 * (Δ / 2 ^ n)) = (2 * (k : ℝ)) * (Δ / 2 ^ n) := by ring
    rw [he, scale_algebra (by positivity) (by positivity) hΔ n] at h
    exact h
  let a : ℝ := A ^ (1 / ρ) * KV ^ (1 / ρ) * 2 ^ (-((m : ℝ) * L / ρ))
  let b : ℝ := A ^ (1 / ρ) * KW ^ (1 / ρ) * 2 ^ (-((m : ℝ) * L / ρ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hgeom : ∀ j : ℕ, b * r ^ j =
      A ^ (1 / ρ) * KW ^ (1 / ρ) * 2 ^ (-(((m + j : ℕ) : ℝ) * L / ρ)) := by
    intro j
    dsimp [b, r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_assoc (A ^ (1 / ρ) * KW ^ (1 / ρ)),
      ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring
  have hbs : Summable (fun j : ℕ => b * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left b
  have hts : ∫⁻ ω, (∑' j, W (m + j) ω) ^ ν ∂μ ≤
      ENNReal.ofReal ((b / (1 - r)) ^ ρ) := by
    have h := lintegral_rpow_tsum_le_ofReal (fun j => (hWm (m + j)).aemeasurable)
      hν (fun j => mul_nonneg hb (pow_nonneg hr0 j)) hbs (fun j => by
        rw [hgeom j, root_scale hA hKW hρ]
        exact hWbound (m + j))
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at h
    exact h
  have hsum := lintegral_rpow_add_le_ofReal hVm.aemeasurable
    (aemeasurable_const.mul (AEMeasurable.tsum (fun j => (hWm (m + j)).aemeasurable))) hν ha
    (mul_nonneg (by norm_num) (div_nonneg hb (sub_pos.mpr hr1).le))
    (by rw [root_scale hA hKV hρ]; exact hVbound)
    (lintegral_rpow_two_mul_le_ofReal hν (div_nonneg hb (sub_pos.mpr hr1).le) hts)
  have he : (a + 2 * (b / (1 - r))) ^ ρ =
      A * (KV ^ (1 / ρ) + 2 * KW ^ (1 / ρ) / (1 - r)) ^ ρ *
        2 ^ (-((m : ℝ) * L)) := by
    have hf : a + 2 * (b / (1 - r)) = A ^ (1 / ρ) *
        (KV ^ (1 / ρ) + 2 * KW ^ (1 / ρ) / (1 - r)) *
          2 ^ (-((m : ℝ) * L / ρ)) := by
      dsimp [a, b]
      ring
    rw [hf, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA, one_div_mul_cancel hρ.ne', Real.rpow_one,
      ← Real.rpow_mul (by norm_num)]
    congr 2
    field_simp
  rw [he] at hsum
  exact hsum


end PathLaws

end

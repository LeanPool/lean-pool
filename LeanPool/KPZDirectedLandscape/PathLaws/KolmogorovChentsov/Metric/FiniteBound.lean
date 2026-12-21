/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Nets
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Pointwise
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.ScaleMoment
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# KC-19c2: the Krätschmer–Urusov bound on finite sets, constant chosen before `Θ`

Interface of helper item KC-19c2 (assembly from KC-18, KC-19a and KC-19c1).
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

/-- The Hölder ratio on every finite set has a uniform moment bound, with
the constant chosen before the index space (Krätschmer–Urusov, Theorem 1.1). -/
theorem kc_metric_finite_bound (C₀ Q ν q : ℝ) (hC₀ : 0 < C₀) (hQ : 0 < Q) (hν : 0 < ν)
    (hQq : Q < q) :
    ∃ L : ℝ → ℝ → ℝ,
    ∀ (Θ : Type u) [MetricSpace Θ], TotallyBounded (Set.univ : Set Θ) →
      (∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set Θ) →
        (Metric.coveringNumber η (Set.univ : Set Θ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q))) →
    ∀ (S : Type v) [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
      [BorelSpace S],
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω),
    ∀ X : Θ → Ω → S, (∀ u, Measurable (X u)) →
    ∀ A : ℝ, 0 < A →
      (∀ u v : Θ,
        ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * dist u v ^ q)) →
      ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν), ∀ J : Finset Θ,
        ∫⁻ ω, (⨆ (u : ↥J) (v : ↥J) (_ : u ≠ v),
            ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) ∂μ ≤
          ENNReal.ofReal (A * L θ (Metric.diam (Set.univ : Set Θ))) := by
  classical
  let k : ℝ → ℕ := fun θ => ⌈2 * Q / (q - Q - θ * ν)⌉₊
  let ell : ℝ → ℝ := fun θ => q - Q * (1 + 1 / (k θ : ℝ))
  let B : ℝ → ℝ := fun Δ => C₀ * 2 ^ Q * Δ ^ (-Q)
  let K : ℝ → ℝ → ℝ := fun θ Δ =>
    (2 ^ ν * B Δ ^ (1 + 1 / (k θ : ℝ)) * (3 * (k θ : ℝ)) ^ q * Δ ^ q) ^
        (1 / max ν 1) +
      2 * (2 ^ ν * (2 * B Δ * 2 ^ Q) ^ (1 + 1 / (k θ : ℝ)) *
          (2 * (k θ : ℝ)) ^ q * Δ ^ q) ^ (1 / max ν 1) /
        (1 - 2 ^ (-(ell θ / max ν 1)))
  let L : ℝ → ℝ → ℝ := fun θ Δ =>
    K θ Δ ^ max ν 1 * Δ ^ (-(θ * ν)) * 2 ^ (θ * ν) /
      (1 - 2 ^ (-(ell θ - θ * ν)))
  refine ⟨L, ?_⟩
  intro Θ instΘ htb hcov S instS sepS measS borelS Ω measΩ μ X hX A hA hmom θ hθ J
  have hp : 0 < θ * ν := mul_pos hθ.1 hν
  have hgap : 0 < q - Q - θ * ν := by
    have ht := (lt_div_iff₀ hν).mp hθ.2
    linarith
  have hk : 0 < k θ := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hQ) hgap)
  have hkr : 0 < (k θ : ℝ) := Nat.cast_pos.mpr hk
  have hceil : 2 * Q / (q - Q - θ * ν) ≤ (k θ : ℝ) := Nat.le_ceil _
  have hfrac : Q / (k θ : ℝ) ≤ (q - Q - θ * ν) / 2 := by
    have hc := (div_le_iff₀ hgap).mp hceil
    apply (div_le_iff₀ hkr).mpr
    nlinarith
  have hellp : θ * ν < ell θ := by
    dsimp [ell]
    rw [mul_add, mul_one, mul_one_div]
    linarith
  have hkq : Q * (1 + 1 / (k θ : ℝ)) < q := by
    have hh := lt_trans hp hellp
    dsimp [ell] at hh
    linarith
  let Δ : ℝ := Metric.diam (Set.univ : Set Θ)
  by_cases hpair : ∃ u ∈ J, ∃ v ∈ J, u ≠ v
  · obtain ⟨u, _, v, _, huv⟩ := hpair
    have hΔ : 0 < Δ := Metric.diam_pos ⟨u, Set.mem_univ u, v, Set.mem_univ v, huv⟩ htb.isBounded
    obtain ⟨N, φ, hN, hφ, hstat⟩ := exists_kc_net_chain hC₀ hcov hΔ J
    let V : ℕ → Ω → ℝ≥0∞ := fun m ω =>
      ⨆ (s : ↥(N m)) (t : {t : ↥(N m) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ m))}),
        edist (X s ω) (X t ω)
    let W : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ⨆ (s : ↥(N n ∪ N (n + 1)))
        (t : {t : ↥(N n ∪ N (n + 1)) // edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ n))}),
        edist (X s ω) (X t ω)
    let F : ℕ → Ω → ℝ≥0∞ := fun m ω => (V m ω + 2 * ∑' j, W (m + j) ω) ^ ν
    let c : ℕ → ℝ := fun m => (Δ / 2 ^ (m + 1)) ^ (-(θ * ν))
    have hFm : ∀ m, AEMeasurable (F m) μ := by
      intro m
      apply AEMeasurable.pow_const
      apply AEMeasurable.add
      · apply AEMeasurable.iSup
        intro s
        apply AEMeasurable.iSup
        intro t
        exact ((hX s).edist (hX t)).aemeasurable
      · apply aemeasurable_const.mul
        apply AEMeasurable.tsum
        intro j
        apply AEMeasurable.iSup
        intro s
        apply AEMeasurable.iSup
        intro t
        exact ((hX s).edist (hX t)).aemeasurable
    have hpoint : ∀ ω, (⨆ (u : ↥J) (v : ↥J) (_ : u ≠ v),
        ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) ≤
          ∑' m, ENNReal.ofReal (c m) * F m ω := by
      intro ω
      refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
      exact kc_metric_pointwise (fun u => X u ω) J hΔ
        (fun a _ b _ => Metric.dist_le_diam_of_mem htb.isBounded (Set.mem_univ a) (Set.mem_univ b))
        N φ hφ hstat hν hp u.property v.property (Subtype.val_injective.ne huv)
    have hm : ∀ m, ∫⁻ ω, F m ω ∂μ ≤
        ENNReal.ofReal (A * K θ Δ ^ max ν 1 * 2 ^ (-((m : ℝ) * ell θ))) := by
      intro m
      exact kc_metric_scale_moment_le (B := B Δ) X hX hA.le hν (hQ.trans hQq) hmom N
        (by dsimp [B]; positivity) hQ.le hΔ.le hN (k θ) hk hkq m
    let r : ℝ := 2 ^ (-(ell θ - θ * ν))
    let D : ℝ := A * K θ Δ ^ max ν 1 * Δ ^ (-(θ * ν)) * 2 ^ (θ * ν)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hρ : 0 < max ν 1 := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
    have hden : 0 < 1 - (2 : ℝ) ^ (-(ell θ / max ν 1)) := by
      apply sub_pos.mpr
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (neg_neg_of_pos (div_pos (hp.trans hellp) hρ))
    have hK : 0 ≤ K θ Δ := by dsimp [K, B]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have halgebra : ∀ m, c m * (A * K θ Δ ^ max ν 1 * 2 ^ (-((m : ℝ) * ell θ))) = D * r ^ m := by
      intro m
      have hc : c m = Δ ^ (-(θ * ν)) * 2 ^ (θ * ν + (m : ℝ) * (θ * ν)) := by
        dsimp [c]
        rw [Real.div_rpow hΔ.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        have he : ((m + 1 : ℕ) : ℝ) * -(θ * ν) = -(θ * ν + (m : ℝ) * (θ * ν)) := by
          push_cast
          ring
        rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      rw [hc]
      dsimp [D, r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have he : (θ * ν + (m : ℝ) * (θ * ν)) + -((m : ℝ) * ell θ) =
          θ * ν + (-(ell θ - θ * ν) * (m : ℝ)) := by ring
      calc
        _ = A * K θ Δ ^ max ν 1 * Δ ^ (-(θ * ν)) *
            (2 ^ (θ * ν + (m : ℝ) * (θ * ν)) * 2 ^ (-((m : ℝ) * ell θ))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num), he, Real.rpow_add (by norm_num)]; ring
    calc
      _ ≤ ∫⁻ ω, ∑' m, ENNReal.ofReal (c m) * F m ω ∂μ := lintegral_mono hpoint
      _ = ∑' m, ENNReal.ofReal (c m) * ∫⁻ ω, F m ω ∂μ := by
        rw [lintegral_tsum (f := fun m ω => ENNReal.ofReal (c m) * F m ω) (fun m
          => aemeasurable_const.mul (hFm m))]
        congr 1
        funext m
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑' m, ENNReal.ofReal (D * r ^ m) := by
        apply ENNReal.tsum_le_tsum
        intro m
        calc
          _ ≤ ENNReal.ofReal (c m) * ENNReal.ofReal
              (A * K θ Δ ^ max ν 1 * 2 ^ (-((m : ℝ) * ell θ))) := mul_le_mul_right (hm m) _
          _ = _ := by rw [← ENNReal.ofReal_mul (by dsimp [c]; positivity), halgebra]
      _ = ENNReal.ofReal (A * L θ Δ) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hD (pow_nonneg hr0 m))
          ((summable_geometric_of_lt_one hr0 hr1).mul_left D), tsum_mul_left,
          tsum_geometric_of_lt_one hr0 hr1]
        congr 1
        dsimp [D, L, r]
        ring
  · have he : ∀ ω, (⨆ (u : ↥J) (v : ↥J) (_ : u ≠ v),
        ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) = 0 := by
      intro ω
      apply le_antisymm _ (zero_le)
      refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
      exact False.elim (hpair ⟨u, u.property, v, v.property, Subtype.val_injective.ne huv⟩)
    simp only [he, lintegral_zero]
    exact zero_le


end PathLaws

end

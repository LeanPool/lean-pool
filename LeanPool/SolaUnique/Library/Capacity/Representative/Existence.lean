/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Maximal
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# Precise representatives

Every `w ∈ W^{1,p}(ℝⁿ)`, `n ≥ 1`, `1 < p`, has a Borel quasi continuous representative `f` whose
ball means `⨍_{B(x,r)} |w - f(x)|` tend to zero as `r ↓ 0` quasi everywhere (`exists_preciseRep`).

* Balls. The Euclidean ball `euclidBall x r` lies in the sup-metric ball of the same radius
  (`euclidBall_subset_ball`), so it has finite volume, positive volume for `r > 0`, and `Lᵖ`
  functions
  are integrable on it.
* Pointwise lemmas. For `φ, ψ` continuous at `x` with all ball means of `|φ - g|`, `|ψ - g|`
  bounded by `a`, `b`, `|φ x - ψ x| ≤ a + b` (`PR3_abs_sub_le`); and the means of `|g - c|` are
  eventually `≤ a + η + |φ x - c|` (`PR3_eventually_avg_le`).
* Construction. Meyers–Serrin gives smooth `φ_k` with `‖φ_k - w‖` so small that the
  maximal-function superlevel sets `E_k = {∃ r > 0, 2^{-k} < ⨍_{B(x,r)} |φ_k - w|}` have capacity
  `≤ 2^{-(k+1)}` (the capacitary maximal estimate). Off `U_m = ⋃_{k ≥ m} E_k` (capacity `≤
  2^{-m}`, capacity subadditivity), consecutive
  differences are `≤ 2 · 2^{-k}`, so `φ_k` converges geometrically (`PR3_conv`), uniformly, and the
  ball means of `|w - lim φ_k(x)|` tend to zero (`PR3_tendsto_avg`).
* The limsup `⋂_m U_m` is polar; on a Borel polar hull `H` of it the representative is `0`.
  It is Borel as a pointwise limit of the Borel functions `1_{Hᶜ} φ_k`, quasi continuous by
  uniform convergence off an open superset of `U_m ∪ H` (`capacity_union_polar_le`), and equal to
  `w` a.e. since a subsequence of `φ_k` converges a.e. to `w` (convergence in measure).
  The construction is `PR3_preciseRep`; the target `exists_preciseRep` applies it.
* Chebyshev bound (for). Every quasi continuous representative `f` of `w` has
  `capacity p {t < |f|} ≤ C t^{-p} ‖w‖^p` with the capacitary maximal estimate's constant
  (`capacity_superlevel_le_of_quasiContinuousRep`):
  `f` agrees q.e. with the constructed representative (quasi-everywhere uniqueness), at whose good
  points
  `t < |f x|` forces a ball mean of `|w|` above `t`.
-/

public section

section PR3Balls

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- Averages over a set of positive finite measure are monotone up to a constant. -/
theorem PR3_avg_le {B : Set (Fin n → ℝ)} (hBm : MeasurableSet B) (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {u v : (Fin n → ℝ) → ℝ} (hu : IntegrableOn u B)
    (hv : IntegrableOn v B) {K : ℝ} (h : ∀ y ∈ B, u y ≤ v y + K) :
    ⨍ y in B, u y ≤ (⨍ y in B, v y) + K := by
  have hV : 0 < volume.real B := ENNReal.toReal_pos hB0 hBt
  have hK : IntegrableOn (fun _ => K) B := integrableOn_const hBt
  have hle : ∫ y in B, u y ≤ ∫ y in B, (v y + K) :=
    setIntegral_mono_on hu (hv.add hK) hBm h
  rw [integral_add hv hK, setIntegral_const, smul_eq_mul] at hle
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real B)⁻¹ * ∫ y in B, u y
      ≤ (volume.real B)⁻¹ * ((∫ y in B, v y) + volume.real B * K) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hV.le)
    _ = _ := by field_simp

theorem PR3_avg_nonneg (B : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) :
    0 ≤ ⨍ y in B, |u y| := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => abs_nonneg _)

end PLaplace.Capacity

end PR3Balls

section PR3Pointwise

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- Two functions continuous at `x` whose ball means of the distance to `g` are bounded by `a`
and `b` differ at `x` by at most `a + b`. -/
theorem PR3_abs_sub_le {g φ ψ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hφ : ContinuousAt φ x)
    (hψ : ContinuousAt ψ x) (hg : ∀ r, IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)))
    (hφi : ∀ r, IntegrableOn φ (euclidBall x r : Set (Fin n → ℝ)))
    (hψi : ∀ r, IntegrableOn ψ (euclidBall x r : Set (Fin n → ℝ))) {a b : ℝ}
    (ha : ∀ r, 0 < r → ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |φ y - g y| ≤ a)
    (hb : ∀ r, 0 < r → ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |ψ y - g y| ≤ b) :
    |φ x - ψ x| ≤ a + b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hφ (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hψ (η / 2) (half_pos hη)
  have hr : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hpt : ∀ y ∈ (euclidBall x (min δ₁ δ₂) : Set (Fin n → ℝ)),
      |φ x - ψ x| ≤ (|φ y - g y| + |ψ y - g y|) + η := by
    intro y hy
    have hd : dist y x < min δ₁ δ₂ := euclidBall_subset_ball x _ hy
    have e₁ := h₁ (hd.trans_le (min_le_left _ _))
    have e₂ := h₂ (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at e₁ e₂
    have f₁ := abs_lt.1 e₁
    have f₂ := abs_lt.1 e₂
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [le_abs_self (φ y - g y), neg_abs_le (φ y - g y), le_abs_self (ψ y - g y),
        neg_abs_le (ψ y - g y)]
    · linarith [le_abs_self (φ y - g y), neg_abs_le (φ y - g y), le_abs_self (ψ y - g y),
        neg_abs_le (ψ y - g y)]
  have hB0 := volume_euclidBall_ne_zero x hr
  have hBt := volume_euclidBall_ne_top x (min δ₁ δ₂)
  have i₁ := ((hφi (min δ₁ δ₂)).sub (hg (min δ₁ δ₂))).abs
  have i₂ := ((hψi (min δ₁ δ₂)).sub (hg (min δ₁ δ₂))).abs
  have h := PR3_avg_le (u := fun _ => |φ x - ψ x|)
    (v := fun y => |φ y - g y| + |ψ y - g y|) (measurableSet_euclidBall x _) hB0 hBt
    (integrableOn_const hBt) (i₁.add i₂) hpt
  rw [setAverage_const hB0 hBt] at h
  have hadd : ⨍ y in (euclidBall x (min δ₁ δ₂) : Set (Fin n → ℝ)),
      (|φ y - g y| + |ψ y - g y|) =
      (⨍ y in (euclidBall x (min δ₁ δ₂) : Set (Fin n → ℝ)), |φ y - g y|) +
        ⨍ y in (euclidBall x (min δ₁ δ₂) : Set (Fin n → ℝ)), |ψ y - g y| :=
    average_add i₁ i₂
  rw [hadd] at h
  linarith [ha _ hr, hb _ hr]

/-- If the ball means of `|φ - g|` are bounded by `a` and `φ` is continuous at `x`, then the small
ball means of `|g - c|` are eventually at most `a + η + |φ x - c|`. -/
theorem PR3_eventually_avg_le {g φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hφ : ContinuousAt φ x)
    (hg : ∀ r, IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)))
    (hφi : ∀ r, IntegrableOn φ (euclidBall x r : Set (Fin n → ℝ))) {a : ℝ}
    (ha : ∀ r, 0 < r → ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |φ y - g y| ≤ a)
    (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |g y - c| ≤ a + (η + |φ x - c|) := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hφ η hη
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hB0 := volume_euclidBall_ne_zero x hr.1
  have hBt := volume_euclidBall_ne_top x r
  have hpt : ∀ y ∈ (euclidBall x r : Set (Fin n → ℝ)),
      |g y - c| ≤ |φ y - g y| + (η + |φ x - c|) := by
    intro y hy
    have hd : dist y x < r := euclidBall_subset_ball x r hy
    have e := h (hd.trans hr.2)
    rw [Real.dist_eq] at e
    have f := abs_lt.1 e
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [le_abs_self (φ y - g y), neg_abs_le (φ y - g y), le_abs_self (φ x - c),
        neg_abs_le (φ x - c)]
    · linarith [le_abs_self (φ y - g y), neg_abs_le (φ y - g y), le_abs_self (φ x - c),
        neg_abs_le (φ x - c)]
  have h' := PR3_avg_le (u := fun y => |g y - c|) (v := fun y => |φ y - g y|)
    (measurableSet_euclidBall x r) hB0 hBt ((hg r).sub (integrableOn_const hBt)).abs
    ((hφi r).sub (hg r)).abs hpt
  linarith [ha r hr.1]

/-- Off the tail `⋃ i, E (i + m)`, the approximants converge geometrically. -/
theorem PR3_conv {g : (Fin n → ℝ) → ℝ} {φ : ℕ → (Fin n → ℝ) → ℝ} {E : ℕ → Set (Fin n → ℝ)}
    (hφc : ∀ k, Continuous (φ k))
    (hg : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)))
    (hφi : ∀ (k : ℕ) (x : Fin n → ℝ) (r : ℝ),
      IntegrableOn (φ k) (euclidBall x r : Set (Fin n → ℝ)))
    (hE : ∀ (k : ℕ) (x : Fin n → ℝ), x ∉ E k → ∀ r, 0 < r →
      ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |φ k y - g y| ≤ (1 / 2 : ℝ) ^ k)
    {m : ℕ} {x : Fin n → ℝ} (hx : x ∉ ⋃ i, E (i + m)) :
    ∃ L : ℝ, Tendsto (fun k => φ k x) atTop (𝓝 L) ∧
      ∀ i, |φ (i + m) x - L| ≤ 4 * (1 / 2 : ℝ) ^ (i + m) := by
  have hxi : ∀ i, x ∉ E (i + m) := fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  have hd : ∀ i, dist (φ (i + m) x) (φ (i + 1 + m) x) ≤
      (2 * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [Real.dist_eq]
    have h := PR3_abs_sub_le (hφc (i + m)).continuousAt (hφc (i + 1 + m)).continuousAt
      (hg x) (hφi (i + m) x) (hφi (i + 1 + m) x) (hE _ x (hxi i)) (hE _ x (hxi (i + 1)))
    have e1 : (1 / 2 : ℝ) ^ (i + 1 + m) ≤ (1 / 2 : ℝ) ^ (i + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e2 : (2 * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ i = 2 * (1 / 2 : ℝ) ^ (i + m) := by
      rw [pow_add]
      ring
    rw [e2]
    linarith
  have hr : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun i => φ (i + m) x) _ _ hr hd)
  refine ⟨L, (tendsto_add_atTop_iff_nat m).1 hL, fun i => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto (f := fun i => φ (i + m) x) _ _ hr hd hL i
  rw [Real.dist_eq] at h
  calc |φ (i + m) x - L| ≤ 2 * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ i / (1 - 1 / 2) := h
    _ = 4 * (1 / 2 : ℝ) ^ (i + m) := by
      rw [pow_add]
      ring

/-- Off the tail, the ball means of `|g - lim φ_k(x)|` tend to zero. -/
theorem PR3_tendsto_avg {g : (Fin n → ℝ) → ℝ} {φ : ℕ → (Fin n → ℝ) → ℝ}
    {E : ℕ → Set (Fin n → ℝ)} (hφc : ∀ k, Continuous (φ k))
    (hg : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)))
    (hφi : ∀ (k : ℕ) (x : Fin n → ℝ) (r : ℝ),
      IntegrableOn (φ k) (euclidBall x r : Set (Fin n → ℝ)))
    (hE : ∀ (k : ℕ) (x : Fin n → ℝ), x ∉ E k → ∀ r, 0 < r →
      ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |φ k y - g y| ≤ (1 / 2 : ℝ) ^ k)
    {m : ℕ} {x : Fin n → ℝ} (hx : x ∉ ⋃ i, E (i + m)) {L : ℝ}
    (hL : ∀ i, |φ (i + m) x - L| ≤ 4 * (1 / 2 : ℝ) ^ (i + m)) :
    Tendsto (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |g y - L|)
      (𝓝[>] 0) (𝓝 0) := by
  have hxi : ∀ i, x ∉ E (i + m) := fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun r => ?_, fun a ha => ?_⟩
  · exact ha.trans_le (PR3_avg_nonneg _ _)
  · obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < a / 6 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hle : (1 / 2 : ℝ) ^ (i + m) ≤ (1 / 2 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right i m)
    have hpos : 0 < (1 / 2 : ℝ) ^ (i + m) := by positivity
    filter_upwards [PR3_eventually_avg_le (hφc (i + m)).continuousAt (hg x) (hφi _ x)
      (hE _ x (hxi i)) L hpos] with r hr
    have := hL i
    linarith

end PLaplace.Capacity

end PR3Pointwise

section PR3Capacity

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PLaplace.Capacity

variable {n : ℕ}

theorem PR3_tsum_geom (m : ℕ) : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + m + 1) = (2⁻¹ : ℝ≥0∞) ^ m := by
  have h : ∀ i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + m + 1) = 2⁻¹ ^ (m + 1) * 2⁻¹ ^ i := fun i => by
    rw [← pow_add]
    congr 1
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, pow_succ,
    mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), mul_one]

end PLaplace.Capacity

end PR3Capacity

section PR3Sobolev

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

theorem PR3_value_sub {p : ℝ} [Fact (1 ≤ p)]
    (a b : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    (a - b).value = a.value - b.value := rfl

theorem PR3_value_sub_ae {p : ℝ} [Fact (1 ≤ p)]
    (a b : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    (a - b).value =ᵐ[volume] fun y => a.value y - b.value y := by
  have h2 := Lp.coeFn_sub a.value b.value
  rw [← PR3_value_sub] at h2
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h2
  exact h2

theorem PR3_memLp {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    MemLp (⇑a.value) (ENNReal.ofReal p) volume := by
  have h := Lp.memLp a.value
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  exact h

theorem PR3_norm_value_le {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) : ‖a.value‖ ≤ ‖a‖ :=
  WithLp.norm_fst_le (x := (a : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))))

end PLaplace.Capacity

end PR3Sobolev

section PR3Main

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

/-- The construction behind `exists_preciseRep` (same statement). -/
theorem PR3_preciseRep {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ IsQuasiContinuousRep p w f ∧
      QuasiEverywhereOn p Set.univ (fun x => Tendsto
        (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - f x|)
        (𝓝[>] 0) (𝓝 0)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, -, hcap⟩ := capacity_maximal_superlevel_le hn hp
  obtain ⟨ws, fs, hfs, hlim⟩ :=
    exists_smoothOn_approx (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p w
  -- the approximants as continuous functions equal a.e. to their Sobolev classes
  have hφc : ∀ j, Continuous (fs j) := fun j => by
    have h := (hfs j).1
    simp only [TopologicalSpace.Opens.coe_top] at h
    exact (contDiffOn_univ.1 h).continuous
  have hvφ : ∀ j, (ws j).value =ᵐ[volume] fs j := fun j => by
    have h := (hfs j).2
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
    exact h
  -- choice of a fast subsequence
  have hnorm : Tendsto (fun j => ‖ws j - w‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hpick : ∀ k : ℕ, ∃ j,
      ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ k) ^ (-p) * ‖ws j - w‖ ^ p) <
        (2⁻¹ : ENNReal) ^ (k + 1) ∧ ‖ws j - w‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : Tendsto (fun j => ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ k) ^ (-p) * ‖ws j - w‖ ^ p))
        atTop (𝓝 0) := by
      have h := (hnorm.rpow_const (Or.inr hp0.le)).const_mul (C * ((1 / 2 : ℝ) ^ k) ^ (-p))
      rw [Real.zero_rpow hp0.ne', mul_zero] at h
      have h' := ENNReal.tendsto_ofReal h
      rwa [ENNReal.ofReal_zero] at h'
    have h2 := (tendsto_order.1 h1).2 _
      (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2 : ENNReal) ≠ ⊤)) (k + 1))
    have h3 := (tendsto_order.1 hnorm).2 _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
    exact (h2.and h3).exists
  choose j hj1 hj2 using hpick
  -- integrability on balls
  have hg : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn (⇑w.value) (euclidBall x r : Set _) :=
    fun x r => integrableOn_euclidBall hp.le (PR3_memLp w) x r
  have hφi : ∀ (k : ℕ) (x : Fin n → ℝ) (r : ℝ),
      IntegrableOn (fs (j k)) (euclidBall x r : Set (Fin n → ℝ)) := fun k x r =>
    (integrableOn_euclidBall hp.le (PR3_memLp (ws (j k))) x r).congr
      (ae_restrict_of_ae (hvφ (j k)))
  -- the exceptional superlevel sets
  obtain ⟨E, hEcap, hE⟩ : ∃ E : ℕ → Set (Fin n → ℝ),
      (∀ k, capacity p (E k) ≤ (2⁻¹ : ENNReal) ^ (k + 1)) ∧
      ∀ (k : ℕ) (x : Fin n → ℝ), x ∉ E k → ∀ r, 0 < r →
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |fs (j k) y - w.value y| ≤ (1 / 2 : ℝ) ^ k := by
    refine ⟨fun k => {x | ∃ r : ℝ, 0 < r ∧ (1 / 2 : ℝ) ^ k <
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |(ws (j k) - w).value y|},
      fun k => (hcap _ _ (by positivity)).trans (hj1 k).le, fun k x hx r hr => ?_⟩
    have h : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |(ws (j k) - w).value y| ≤
        (1 / 2 : ℝ) ^ k := not_lt.1 fun h => hx ⟨r, hr, h⟩
    have hae : (fun y => |(ws (j k) - w).value y|) =ᵐ[volume]
        fun y => |fs (j k) y - w.value y| := by
      filter_upwards [PR3_value_sub_ae (ws (j k)) w, hvφ (j k)] with y h1 h2
      rw [h1, h2]
    exact (average_congr (ae_restrict_of_ae hae)).symm.le.trans h
  -- the tails and their limsup
  have hUcap : ∀ m, capacity p (⋃ i, E (i + m)) ≤ (2⁻¹ : ENNReal) ^ m := by
    intro m
    calc capacity p (⋃ i, E (i + m)) ≤ ∑' i, capacity p (E (i + m)) := wholeCap_iUnion_le hp _
      _ ≤ ∑' i, (2⁻¹ : ENNReal) ^ (i + m + 1) := tsum_le_tsum fun i => hEcap _
      _ = (2⁻¹ : ENNReal) ^ m := PR3_tsum_geom m
  have hXpolar : IsPolar p (⋂ m, ⋃ i, E (i + m)) := by
    change capacity p _ = 0
    by_contra hne
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt hne
    exact absurd ((wholeCap_mono hp (Set.iInter_subset _ m)).trans (hUcap m)) (not_le.2 hm)
  obtain ⟨H, hXH, hHm, hHpolar⟩ := exists_polar_borel_superset hp hXpolar
  have hxm : ∀ x, x ∉ H → ∃ m, x ∉ ⋃ i, E (i + m) := by
    intro x hx
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx (hXH (Set.mem_iInter.2 h))
  -- the pointwise limit
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℝ) → ℝ,
      ∀ x, F x = limUnder atTop (fun k => fs (j k) x) := ⟨_, fun _ => rfl⟩
  have hconv : ∀ x, x ∉ H → Tendsto (fun k => fs (j k) x) atTop (𝓝 (F x)) := by
    intro x hx
    obtain ⟨m, hm⟩ := hxm x hx
    obtain ⟨L, hL, -⟩ := PR3_conv (φ := fun k => fs (j k)) (fun k => hφc (j k)) hg hφi hE hm
    rw [hF, hL.limUnder_eq]
    exact hL
  -- measurability
  have hmeas : Measurable (Hᶜ.indicator F) := by
    refine measurable_of_tendsto_metrizable (f := fun k => Hᶜ.indicator (fs (j k)))
      (fun k => (hφc (j k)).measurable.indicator hHm.compl) (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ H
    · simp only [Set.indicator_of_notMem (show x ∉ Hᶜ from fun h => h hx)]
      exact tendsto_const_nhds
    · simp only [Set.indicator_of_mem (show x ∈ Hᶜ from hx)]
      exact hconv x hx
  -- quasi continuity
  have hqc : IsQuasiContinuousOn p Set.univ (Hᶜ.indicator F) := by
    intro ε hε
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.ofReal_pos.2 hε).ne'
    have hcapUH : capacity p ((⋃ i, E (i + m)) ∪ H) < ENNReal.ofReal ε :=
      (capacity_union_polar_le hp _ hHpolar).trans_lt ((hUcap m).trans_lt hm)
    rw [wholeCap_eq_iInf_open hp] at hcapUH
    obtain ⟨G, hlt⟩ := iInf_lt_iff.1 hcapUH
    obtain ⟨hGo, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hsub, hlt⟩ := iInf_lt_iff.1 hlt
    refine ⟨G, hGo, hlt, ?_⟩
    have hunif : TendstoUniformlyOn (fun k => fs (j k)) (Hᶜ.indicator F) atTop
        (Set.univ \ G) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      filter_upwards [eventually_ge_atTop (i + m)] with k hk
      intro x hx
      have hxU : x ∉ ⋃ i, E (i + m) := fun h => hx.2 (hsub (Or.inl h))
      have hxH : x ∉ H := fun h => hx.2 (hsub (Or.inr h))
      obtain ⟨L, hL, hLb⟩ :=
        PR3_conv (φ := fun k => fs (j k)) (fun k => hφc (j k)) hg hφi hE hxU
      have hFx : Hᶜ.indicator F x = L := by
        rw [Set.indicator_of_mem (show x ∈ Hᶜ from hxH), hF]
        exact hL.limUnder_eq
      rw [hFx, Real.dist_eq, abs_sub_comm]
      have hb := hLb (k - m)
      rw [Nat.sub_add_cancel (le_trans (Nat.le_add_left m i) hk)] at hb
      have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ i :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (Nat.le_add_right i m) hk)
      linarith
    exact hunif.continuousOn (Frequently.of_forall fun k => (hφc (j k)).continuousOn)
  -- a.e. equality
  have hae : Hᶜ.indicator F =ᵐ[volume] w.value := by
    have hH0 : volume H = 0 :=
      le_antisymm ((volume_le_wholeCap hp H).trans (le_of_eq hHpolar)) zero_le
    have hnotH : ∀ᵐ x ∂volume, x ∉ H := measure_eq_zero_iff_ae_notMem.1 hH0
    have hall : ∀ᵐ x ∂volume, ∀ k, (ws (j k)).value x = fs (j k) x :=
      ae_all_iff.2 fun k => hvφ (j k)
    have hval : Tendsto (fun k => (ws (j k)).value) atTop (𝓝 w.value) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [← PR3_value_sub]
      exact (PR3_norm_value_le _).trans (hj2 k).le
    obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hsub
    filter_upwards [hnotH, hall, hsub] with x hxH hxk hxs
    rw [Set.indicator_of_mem (show x ∈ Hᶜ from hxH)]
    have h1 := (hconv x hxH).comp hns.tendsto_atTop
    have h2 : Tendsto (fun i => fs (j (ns i)) x) atTop (𝓝 (w.value x)) := by
      simpa only [hxk] using hxs
    exact tendsto_nhds_unique h1 h2
  -- the Lebesgue-point clause
  have hqe : QuasiEverywhereOn p Set.univ (fun x => Tendsto
      (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - Hᶜ.indicator F x|)
      (𝓝[>] 0) (𝓝 0)) := by
    change capacity p _ = 0
    refine le_antisymm ((wholeCap_mono hp (show _ ⊆ H from ?_)).trans (le_of_eq hHpolar))
      zero_le
    rintro x ⟨-, hx⟩
    by_contra hxH
    apply hx
    obtain ⟨m, hm⟩ := hxm x hxH
    obtain ⟨L, hL, hLb⟩ := PR3_conv (φ := fun k => fs (j k)) (fun k => hφc (j k)) hg hφi hE hm
    rw [Set.indicator_of_mem (show x ∈ Hᶜ from hxH), hF, hL.limUnder_eq]
    exact PR3_tendsto_avg (φ := fun k => fs (j k)) (fun k => hφc (j k)) hg hφi hE hm hLb
  exact ⟨Hᶜ.indicator F, hmeas, And.intro hqc hae, hqe⟩

end PLaplace.Capacity

end PR3Main

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

/-- Every `w ∈ W^{1,p}(ℝⁿ)` has a Borel quasi continuous representative `f` whose ball means
`⨍_{B(x,r)} |w - f(x)|` tend to zero as `r ↓ 0` for quasi every `x`. -/
theorem exists_preciseRep {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ IsQuasiContinuousRep p w f ∧
      QuasiEverywhereOn p Set.univ (fun x => Tendsto
        (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - f x|)
        (𝓝[>] 0) (𝓝 0)) := by
  exact PR3_preciseRep hn hp w

end PLaplace.Capacity

end

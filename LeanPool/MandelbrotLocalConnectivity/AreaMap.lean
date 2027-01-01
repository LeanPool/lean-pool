/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.MandelbrotLocalConnectivity.Vertex
public import LeanPool.MandelbrotLocalConnectivity.RootCycle
public import LeanPool.MandelbrotLocalConnectivity.Delay
public import LeanPool.MandelbrotLocalConnectivity.MultBound
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-!
# The map `E` of Appendix B.3 and Lemmas 5.1, 5.2 of [Jas26b]

`c = ψ μ`, `|μ| < 1`, runs over a hyperbolic component of period `n` (for the vertices a satellite
component, `n = k n₋`), `μ` the multiplier.

| [Jas26b] | here |
|---|---|
| Lemma 5.1(a) | `lemma_5_1a`, `Bl_eq`, `hasDerivAt_Bl_one` ((5.1)), `Crit`; from `BasinFact` |
| Lemma 5.1(b), only fixed point on `∂D_i` | `fixed_on_frontier`; from `JordanFact` |
| Lemma 5.1(b), joint continuity | open disk only: `NB.continuousAt` (all that is used here) |
| Lemma 5.1(c), repelling, holomorphic motion | `repelling`, `vertices_repel`, `lemma_5_1c` |
| Lemma 5.1(c), a cycle stays on `∂D_i` | only for the vertices: `exists_vertex`, `lemma_5_2a` |
| Lemma 5.2(a), arms and vertices | `lemma_5_2a`; order at the center in `lemma_5_2b` |
| Lemma 5.2(b), arms | `lemma_5_2b` |
| Appendix B.3 | `exists_areaMap`, `exists_areaMap_sat` (`Vertex.AreaMap` as stated there) |
| Appendix B.4 | `vertex_eq`; from `ParabolicFact` |
| Lemma 5.3 without the hypothesis `AreaMap` | `lemma_5_3` |
| the field `touch` of `Delay.Sat` | `touch` |

Not here: Lemma 5.1(b) on the closed disk and for the Böttcher map, the external rays in Lemma
5.2(a),(b) (their number, the alternation, their shift),
the cyclic order of the arms away from the center, Lemma 5.2(c),(d).

Hypotheses, all ACCEPTED: `Vertex.BasinFact`, `ParabolicFact`, `JordanFact` (only for uniqueness
of the vertex on `∂D_i`), `Near.Schottky` (in Lemma 5.3).
The structure `SatCore` in Lemma 5.3 carries the NEW and other fields of `Vertex.SatData`, except
for `area`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.AMap
open MLC.Vertex

/-! ## 1. The Blaschke product of Lemma 5.1(a) -/

/--
The Blaschke product `B(b) = κ b (b - a) / (1 - ā b)` of Lemma 5.1(a) with `|κ| = 1`, `κ a = -μ`,
`B(1) = 1`. These conditions give
`κ = (1 - μ) / (1 - μBar)` and `a = -μ / κ`; the fraction is written without `κ` and `a`. See
`Bl_eq`.
-/
noncomputable def Bl (μ b : ℂ) : ℂ :=
  b * ((1 - μ) * b + μ * (1 - conj μ)) / ((1 - conj μ) + conj μ * (1 - μ) * b)

lemma one_sub_ne {μ : ℂ} (h : ‖μ‖ < 1) : 1 - μ ≠ 0 := norm_pos_iff.1 (ne_one h)

lemma one_sub_conj_ne {μ : ℂ} (h : ‖μ‖ < 1) : 1 - conj μ ≠ 0 :=
  one_sub_ne (by rwa [RCLike.norm_conj])

/-- **Lemma 5.1(a)**: the Blaschke product is unique. -/
lemma Bl_eq {κ a μ : ℂ} (hκ : ‖κ‖ = 1) (hμ : ‖μ‖ < 1) (ha : κ * a = -μ)
    (h1 : κ * 1 * (1 - a) / (1 - conj a * 1) = 1) (b : ℂ) :
    κ * b * (b - a) / (1 - conj a * b) = Bl μ b :=
  by
  have hs := one_sub_conj_ne hμ
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκ]; exact one_pos)
  have hκc : κ * conj κ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hκ]; simp
  have hac : conj a = -(κ * conj μ) :=
    by
    have := congrArg conj ha
    simp only [map_mul, map_neg] at this
    linear_combination κ * this - conj a * hκc
  have hd : 1 - conj a * 1 ≠ 0 := fun h => by rw [h, div_zero] at h1; exact zero_ne_one h1
  have h2 : κ * (1 - conj μ) = 1 - μ :=
    by
    rw [div_eq_one_iff_eq hd] at h1
    rw [hac] at h1; linear_combination h1 + ha
  have e1 : (1 - μ) * b + μ * (1 - conj μ) = (1 - conj μ) * (κ * (b - a)) := by
    linear_combination -b * h2 + (1 - conj μ) * ha
  have e2 : (1 - conj μ) + conj μ * (1 - μ) * b = (1 - conj μ) * (1 - conj a * b) := by
    rw [hac]; linear_combination -(conj μ * b) * h2
  rw [Bl, e1, e2, mul_left_comm b, mul_div_mul_left _ _ hs]
  congr 1; ring

lemma Bl_norm_id (μ b : ℂ) :
    ‖(1 - conj μ) + conj μ * (1 - μ) * b‖ ^ 2 - ‖(1 - μ) * b + μ * (1 - conj μ)‖ ^ 2 =
      ‖1 - μ‖ ^ 2 * (1 - ‖μ‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
  by simp only [Complex.sq_norm, normSq_apply]; simp; ring

lemma Bl_den_ne {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ ≤ 1) :
    (1 - conj μ) + conj μ * (1 - μ) * b ≠ 0 := fun h =>
  by
  have h1 : 1 - conj μ = -(conj μ * (1 - μ) * b) := by linear_combination h
  have h2 := congrArg norm h1
  have h3 : ‖1 - conj μ‖ = ‖1 - μ‖ := by rw [← RCLike.norm_conj (1 - μ)]; simp
  rw [norm_neg, norm_mul, norm_mul, h3, RCLike.norm_conj] at h2
  have h4 := ne_one hμ
  have h5 : ‖μ‖ * ‖1 - μ‖ * ‖b‖ ≤ ‖μ‖ * ‖1 - μ‖ * 1 := by gcongr
  nlinarith

lemma Bl_zero (μ : ℂ) : Bl μ 0 = 0 := by simp [Bl]

lemma Bl_one {μ : ℂ} (hμ : ‖μ‖ < 1) : Bl μ 1 = 1 := by
  rw [Bl, div_eq_one_iff_eq (Bl_den_ne hμ (by simp))]; ring

lemma norm_Bl_eq {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ = 1) : ‖Bl μ b‖ = 1 := by
  have h := Bl_norm_id μ b
  rw [hb, one_pow, sub_self, mul_zero, sub_eq_zero] at h
  have h2 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  rw [Bl, norm_div, norm_mul, hb, one_mul, ← h2, div_self (norm_ne_zero_iff.2 (Bl_den_ne hμ hb.le))]

/-- A uniform contraction on smaller disks. -/
lemma norm_Bl_le {μ b : ℂ} {r : ℝ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ ≤ r) (hr : r < 1) :
    ‖Bl μ b‖ ≤ √(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) * ‖b‖ :=
  by
  have hb0 := norm_nonneg b
  have h := Bl_norm_id μ b
  have hD := norm_pos_iff.2 (Bl_den_ne hμ (hb.trans hr.le))
  have hs := ne_one hμ
  have hμ2 := one_sub_pos hμ
  have h3 : ‖1 - conj μ‖ = ‖1 - μ‖ := by rw [← RCLike.norm_conj (1 - μ)]; simp
  have hD2 : ‖(1 - conj μ) + conj μ * (1 - μ) * b‖ ≤ 2 * ‖1 - μ‖ :=
    by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, h3, RCLike.norm_conj]
    have : ‖μ‖ * ‖1 - μ‖ * ‖b‖ ≤ 1 * ‖1 - μ‖ * 1 := by gcongr; exact hb.trans hr.le
    linarith
  set N := ‖(1 - μ) * b + μ * (1 - conj μ)‖
  set D := ‖(1 - conj μ) + conj μ * (1 - μ) * b‖
  set s := ‖1 - μ‖
  have h60 : 0 ≤ (1 - ‖μ‖ ^ 2) * (1 - ‖b‖ ^ 2) := mul_nonneg hμ2.le (by nlinarith)
  have h4 : N ^ 2 ≤ (1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) * D ^ 2 :=
    by
    have h5 : D ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have h6 : 1 - r ^ 2 ≤ 1 - ‖b‖ ^ 2 := by gcongr
    have h7 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h8 :
      (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) * D ^ 2 ≤ (1 - ‖μ‖ ^ 2) * (1 - ‖b‖ ^ 2) * (4 * s ^ 2) :=
      by gcongr
    linarith
  have h9 : N ≤ √(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) * D :=
    by
    have h10 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq hD.le] at h10
  rw [Bl, norm_div, norm_mul, div_le_iff₀ hD]
  calc
    _ ≤ ‖b‖ * (√(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) * D) := by gcongr
    _ = _ := by ring

lemma sqrt_lt_one {μ : ℂ} {r : ℝ} (hμ : ‖μ‖ < 1) (h0 : 0 ≤ r) (hr : r < 1) :
    √(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  have h1 := one_sub_pos hμ
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have := mul_pos h1 h2
  linarith

lemma norm_Bl_le' {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ < 1) : ‖Bl μ b‖ ≤ ‖b‖ :=
  (norm_Bl_le hμ le_rfl hb).trans
    (mul_le_of_le_one_left (norm_nonneg _) (sqrt_lt_one hμ (norm_nonneg _) hb).le)

lemma Bl_mem {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : b ∈ ball (0 : ℂ) 1) : Bl μ b ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hb ⊢; exact (norm_Bl_le' hμ hb).trans_lt hb

lemma Bl_fix {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ < 1) (h : Bl μ b = b) : b = 0 := by
  by_contra h0
  have h1 := norm_Bl_le hμ le_rfl hb
  rw [h] at h1
  have := sqrt_lt_one hμ (norm_nonneg _) hb
  nlinarith [norm_pos_iff.2 h0]

lemma norm_Bl_iter {μ b : ℂ} {r : ℝ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ ≤ r) (hr : r < 1) (j : ℕ) :
    ‖(Bl μ)^[j] b‖ ≤ √(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4) ^ j * ‖b‖ :=
  by
  have hq := (sqrt_lt_one hμ ((norm_nonneg b).trans hb) hr).le
  have hq0 := Real.sqrt_nonneg (1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4)
  set q := √(1 - (1 - ‖μ‖ ^ 2) * (1 - r ^ 2) / 4)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    have h1 : ‖(Bl μ)^[j] b‖ ≤ r :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq)).trans hb)
    calc
      _ ≤ q * ‖(Bl μ)^[j] b‖ := norm_Bl_le hμ h1 hr
      _ ≤ q * (q ^ j * ‖b‖) := by gcongr
      _ = _ := by ring

lemma Bl_iter_mem {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : b ∈ ball (0 : ℂ) 1) (j : ℕ) :
    (Bl μ)^[j] b ∈ ball (0 : ℂ) 1 := by
  induction j with
  | zero => exact hb
  | succ j ih => rw [iterate_succ_apply']; exact Bl_mem hμ ih

lemma Bl_iter_tendsto {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun j => (Bl μ)^[j] b) atTop (𝓝 0) :=
  by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (norm_Bl_iter hμ le_rfl hb) ?_
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
          (sqrt_lt_one hμ (norm_nonneg _) hb)).mul_const
      ‖b‖

lemma hasDerivAt_Bl {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ ≤ 1) :
    HasDerivAt (Bl μ)
      ((conj μ * (1 - μ) ^ 2 * b ^ 2 + 2 * ((1 - μ) * (1 - conj μ)) * b +
          μ * (1 - conj μ) ^ 2) /
        ((1 - conj μ) + conj μ * (1 - μ) * b) ^ 2)
      b :=
  by
  have h1 :=
    ((hasDerivAt_id' b).fun_mul
          (((hasDerivAt_id' b).const_mul (1 - μ)).add_const (μ * (1 - conj μ)))).fun_div
      (((hasDerivAt_id' b).const_mul (conj μ * (1 - μ))).const_add (1 - conj μ))
      (Bl_den_ne hμ hb)
  refine h1.congr_deriv ?_
  congr 1; ring

lemma hasDerivAt_Bl_zero {μ : ℂ} (hμ : ‖μ‖ < 1) : HasDerivAt (Bl μ) μ 0 := by
  refine (hasDerivAt_Bl hμ (by simp)).congr_deriv ?_
  have := one_sub_conj_ne hμ
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp

/-- the multiplier (5.1) -/
noncomputable def bet (μ : ℂ) : ℝ := 1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2)

/-- (5.1) -/
lemma hasDerivAt_Bl_one {μ : ℂ} (hμ : ‖μ‖ < 1) : HasDerivAt (Bl μ) (bet μ) 1 :=
  by
  refine (hasDerivAt_Bl hμ (by simp)).congr_deriv ?_
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [mul_conj, normSq_eq_norm_sq]
  have hpos : (1 : ℂ) - μ * conj μ ≠ 0 := by
    rw [← hn, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 (one_sub_pos hμ).ne'
  have e : ((bet μ : ℝ) : ℂ) = 1 + (1 - μ) * (1 - conj μ) / (1 - μ * conj μ) := by
    rw [bet, ofReal_add, ofReal_one, ofReal_div, ofReal_sub, ofReal_one, hn, hn]; simp
  have hd : (1 - conj μ) + conj μ * (1 - μ) * 1 ≠ 0 := Bl_den_ne hμ (by simp)
  have hd' : (1 - conj μ) + conj μ * (1 - μ) * 1 = 1 - μ * conj μ := by ring
  rw [e, hd', div_eq_iff (pow_ne_zero 2 hpos)]
  have e2 :
    (1 + (1 - μ) * (1 - conj μ) / (1 - μ * conj μ)) * (1 - μ * conj μ) ^ 2 =
      (1 - μ * conj μ) ^ 2 + (1 - μ) * (1 - conj μ) * (1 - μ * conj μ) :=
    by
    generalize 1 - μ * conj μ = Y at hpos ⊢
    field_simp
  rw [e2]; ring

lemma continuousAt_Bl {μ b : ℂ} (hμ : ‖μ‖ < 1) (hb : ‖b‖ ≤ 1) :
    ContinuousAt (fun p : ℂ × ℂ => Bl p.1 p.2) (μ, b) :=
  by
  have h1 : Continuous fun p : ℂ × ℂ => p.2 * ((1 - p.1) * p.2 + p.1 * (1 - conj p.1)) := by
    fun_prop
  have h2 : Continuous fun p : ℂ × ℂ => (1 - conj p.1) + conj p.1 * (1 - p.1) * p.2 := by
    fun_prop
  exact h1.continuousAt.div h2.continuousAt (Bl_den_ne hμ hb)

/-- The critical points of `B`. -/
def Crit (μ p : ℂ) : Prop :=
  conj μ * (1 - μ) ^ 2 * p ^ 2 + 2 * ((1 - μ) * (1 - conj μ)) * p + μ * (1 - conj μ) ^ 2 = 0

lemma Crit.unique {μ p q : ℂ} (hμ : ‖μ‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (h1 : Crit μ p)
    (h2 : Crit μ q) : p = q := by
  have hs := one_sub_ne hμ
  have hs' := one_sub_conj_ne hμ
  unfold Crit at h1 h2
  have h3 : (1 - μ) * ((p - q) * (conj μ * (1 - μ) * (p + q) + 2 * (1 - conj μ))) = 0 := by
    linear_combination h1 - h2
  have h4 := (mul_eq_zero.1 h3).resolve_left hs
  rcases mul_eq_zero.1 h4 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h5 : 2 * (1 - conj μ) = -(conj μ * (1 - μ) * (p + q)) := by linear_combination h
    have h6 := congrArg norm h5
    have h7 : ‖1 - conj μ‖ = ‖1 - μ‖ := by rw [← RCLike.norm_conj (1 - μ)]; simp
    rw [norm_neg, norm_mul, norm_mul, norm_mul, h7, RCLike.norm_conj,
      Complex.norm_ofNat] at h6
    have h8 : ‖p + q‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have h9 := ne_one hμ
    have : ‖μ‖ * ‖1 - μ‖ * ‖p + q‖ ≤ ‖μ‖ * ‖1 - μ‖ * 2 := by gcongr
    nlinarith

lemma Crit.norm_le {μ p : ℂ} (hμ : ‖μ‖ < 1) (hp : ‖p‖ < 1) (h : Crit μ p) : ‖p‖ ≤ ‖μ‖ :=
  by
  have h7 : ‖1 - conj μ‖ = ‖1 - μ‖ := by rw [← RCLike.norm_conj (1 - μ)]; simp
  have h1 :
    2 * ((1 - μ) * (1 - conj μ)) * p =
      -(conj μ * (1 - μ) ^ 2 * p ^ 2 + μ * (1 - conj μ) ^ 2) :=
    by unfold Crit at h; linear_combination h
  have h2 := congrArg norm h1
  have h3 := norm_add_le (conj μ * (1 - μ) ^ 2 * p ^ 2) (μ * (1 - conj μ) ^ 2)
  rw [norm_neg] at h2
  rw [← h2] at h3
  simp only [norm_mul, norm_pow, h7, RCLike.norm_conj, Complex.norm_ofNat] at h3
  have h9 := ne_one hμ
  have h10 : 2 * ‖p‖ ≤ ‖μ‖ * (1 + ‖p‖ ^ 2) :=
    by
    have : ‖1 - μ‖ ^ 2 * (2 * ‖p‖) ≤ ‖1 - μ‖ ^ 2 * (‖μ‖ * (1 + ‖p‖ ^ 2)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg μ, norm_nonneg p]

/-! ## 2. Normalized coordinates of the basin of the critical point -/

/--
A conformal coordinate `φ = b_i⁻¹` in which the return `F = f^n` of a basin `D_i` is the
normalized Blaschke product: `b_i ∘ F = B ∘ b_i`.
-/
structure CB (c : ℂ) (n : ℕ) (μ : ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  inj : InjOn φ (ball 0 1)
  eqn : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (φ b) = φ (Bl μ b)

/--
The inverse `φ = b_0⁻¹` of the coordinate `b_0` of Lemma 5.1(a), normalized by `B(1) = 1`: this is
`Vertex.Basin` with the
normalized Blaschke product. -/
structure NB (c : ℂ) (n : ℕ) (μ : ℂ) (φ : ℂ → ℂ) : Prop extends CB c n μ φ where
  zero : ∃ p ∈ ball (0 : ℂ) 1, φ p = 0
  disj : ∀ j, 0 < j → j < n → ∀ b ∈ ball (0 : ℂ) 1, (f c)^[j] (φ b) ∉ φ '' ball 0 1

/-- **Lemma 5.1(a)**, existence: a rotation normalizes the coordinate. -/
lemma _root_.MLC.Vertex.Basin.normalize {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ} (h : Basin c n μ φ)
    (hμ : ‖μ‖ < 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ NB c n μ fun b => φ (ω * b) := by
  obtain ⟨κ, a, hκ, ha, hκa, hconj⟩ := h.«conj»
  have hs := one_sub_conj_ne hμ
  have hκc : κ * conj κ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hκ]; simp
  have hac : conj a = -(κ * conj μ) := by
    have := congrArg conj hκa
    simp only [map_mul, map_neg] at this
    linear_combination κ * this - conj a * hκc
  set ω := conj κ * ((1 - μ) / (1 - conj μ)) with hω
  have hn : ‖ω‖ = 1 := by
    have h7 : ‖1 - conj μ‖ = ‖1 - μ‖ := by rw [← RCLike.norm_conj (1 - μ)]; simp
    rw [hω, norm_mul, norm_div, h7, RCLike.norm_conj, hκ, one_mul, div_self (ne_one hμ).ne']
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
  have hm : ∀ b ∈ ball (0 : ℂ) 1, ω * b ∈ ball (0 : ℂ) 1 := fun b hb => by simpa [hn] using hb
  have hk : κ * ω * (1 - conj μ) = 1 - μ := by
    rw [hω]
    have : κ * (conj κ * ((1 - μ) / (1 - conj μ))) * (1 - conj μ) = (κ * conj κ) * (1 - μ) :=
        by field_simp
    rw [this, hκc, one_mul]
  have hm' : ∀ b ∈ ball (0 : ℂ) 1, ω⁻¹ * b ∈ ball (0 : ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hn, inv_one, one_mul]; simpa using hb
  have himg : (fun b => φ (ω * b)) '' ball 0 1 = φ '' ball 0 1 := by
    ext x; constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨_, hm b hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨ω⁻¹ * b, hm' b hb, by simp only; rw [mul_inv_cancel_left₀ hω0]⟩
  refine ⟨ω, hn, ?_⟩
  have hE : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (φ (ω * b)) = φ (ω * Bl μ b) := by
    intro b hb
    have e1 : (1 - μ) * b + μ * (1 - conj μ) = (1 - conj μ) * (κ * (ω * b - a)) := by
      linear_combination -b * hk + (1 - conj μ) * hκa
    have e2 : (1 - conj μ) + conj μ * (1 - μ) * b = (1 - conj μ) * (1 - conj a * (ω * b)) := by
      rw [hac]; linear_combination -(conj μ * b) * hk
    have e3 : κ * (ω * b) * (ω * b - a) / (1 - conj a * (ω * b)) = ω * Bl μ b := by
      rw [Bl, e1, e2, mul_left_comm b, mul_div_mul_left _ _ hs]
      ring
    have e4 := hconj _ (hm b hb)
    rw [e3] at e4
    exact e4
  refine NB.mk (CB.mk ?_ ?_ hE) ?_ ?_
  · exact h.diff.comp (by fun_prop) hm
  · exact fun x hx y hy e => mul_left_cancel₀ hω0 (h.inj (hm x hx) (hm y hy) e)
  · obtain ⟨p, hp, hp0⟩ := h.zero
    exact ⟨ω⁻¹ * p, hm' p hp, by rw [mul_inv_cancel_left₀ hω0, hp0]⟩
  · intro j h1 h2 b hb
    rw [himg]; exact h.disj j h1 h2 _ (hm b hb)

lemma isBounded_of_iter {c z : ℂ} {n : ℕ} (hn : 0 < n) {R : ℝ}
    (h : ∀ j : ℕ, ‖((f c)^[n])^[j] z‖ ≤ R) : ‖z‖ ≤ 2 + ‖c‖ :=
  by
  by_contra! hc
  have key : ∀ j : ℕ, 2 ^ j * ‖z‖ ≤ ‖(f c)^[j] z‖ :=
    by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      set u := (f c)^[j] z
      have h0 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      have hz := norm_nonneg z
      have h1 : 2 + ‖c‖ ≤ ‖u‖ := hc.le.trans ((le_mul_of_one_le_left hz h0).trans ih)
      have h2 : ‖u‖ ^ 2 - ‖c‖ ≤ ‖f c u‖ :=
        by
        rw [← norm_pow]
        have := norm_sub_norm_le (u ^ 2) (-c)
        rwa [norm_neg, sub_neg_eq_add] at this
      have h3 : 2 * ‖u‖ ≤ ‖f c u‖ := by nlinarith [norm_nonneg c, norm_nonneg u]
      calc
        _ = 2 * (2 ^ j * ‖z‖) := by ring
        _ ≤ _ := by linarith
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / ‖z‖) one_lt_two
  rw [div_lt_iff₀ hz] at hj
  have h1 := h j
  rw [← iterate_mul] at h1
  have h2 := key (n * j)
  have h3 : (2 : ℝ) ^ j ≤ 2 ^ (n * j) :=
    pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ hn)
  have : 2 ^ j * ‖z‖ ≤ 2 ^ (n * j) * ‖z‖ := by gcongr
  linarith

namespace CB
variable {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ}

lemma iter (h : CB c n μ φ) (hμ : ‖μ‖ < 1) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (j : ℕ) :
    ((f c)^[n])^[j] (φ b) = φ ((Bl μ)^[j] b) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h.eqn _ (Bl_iter_mem hμ hb j)]

lemma zmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma da (h : CB c n μ φ) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ φ b :=
  h.diff.differentiableAt (isOpen_ball.mem_nhds hb)

lemma deriv_ne (h : CB c n μ φ) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) : deriv φ b ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hb

lemma isOpen_image (h : CB c n μ φ) : IsOpen (φ '' ball 0 1) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b, hb, rfl⟩
  have hs := (h.diff.analyticAt (isOpen_ball.mem_nhds hb)).hasStrictDerivAt
  rw [← hs.map_nhds_eq (h.deriv_ne hb)]
  exact image_mem_map (isOpen_ball.mem_nhds hb)

lemma fix (h : CB c n μ φ) : (f c)^[n] (φ 0) = φ 0 := by rw [h.eqn 0 zmem, Bl_zero]

/-- the multiplier of the cycle -/
lemma mult (h : CB c n μ φ) (hμ : ‖μ‖ < 1) : m n c (φ 0) = μ :=
  by
  have h1 : HasDerivAt (fun b => (f c)^[n] (φ b)) (m n c (φ 0) * deriv φ 0) 0 :=
    (hasDerivAt_iter n c (φ 0)).differentiableAt.hasDerivAt.comp 0 (h.da zmem).hasDerivAt
  have h2 : HasDerivAt (fun b => φ (Bl μ b)) (deriv φ 0 * μ) 0 :=
    HasDerivAt.comp_of_eq 0 (h.da zmem).hasDerivAt (hasDerivAt_Bl_zero hμ) (Bl_zero μ).symm
  have h3 :=
    h1.unique
      (h2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds zmem) h.eqn))
  exact mul_right_cancel₀ (h.deriv_ne zmem) (h3.trans (mul_comm _ _))

lemma tendsto_iter (h : CB c n μ φ) (hμ : ‖μ‖ < 1) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    Tendsto (fun j => ((f c)^[n])^[j] (φ b)) atTop (𝓝 (φ 0)) := by
  simp_rw [h.iter hμ hb]
  exact (h.da zmem).continuousAt.tendsto.comp (Bl_iter_tendsto hμ (by simpa using hb))

lemma norm_le (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) : ‖φ b‖ ≤ 2 + ‖c‖ :=
  by
  obtain ⟨R, hR⟩ := (h.tendsto_iter hμ hb).norm.bddAbove_range
  exact isBounded_of_iter hn fun j => hR ⟨j, rfl⟩

/-- The return maps the boundary of the basin into itself. -/
lemma frontier_map (h : CB c n μ φ) (hμ : ‖μ‖ < 1) {x : ℂ}
    (hx : x ∈ frontier (φ '' ball 0 1)) : (f c)^[n] x ∈ frontier (φ '' ball 0 1) :=
  by
  have hFc : Continuous (f c)^[n] := Continuous.iterate (by unfold f; fun_prop) n
  have ho := h.isOpen_image
  rw [ho.frontier_eq] at hx ⊢
  obtain ⟨𝒱, h𝒱1, h𝒱2⟩ := mem_closure_iff_ultrafilter.1 hx.1
  set g := invFunOn φ (ball 0 1)
  have hg : ∀ y ∈ φ '' ball 0 1, g y ∈ ball (0 : ℂ) 1 ∧ φ (g y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hev : ∀ᶠ y in (𝒱 : Filter ℂ), y ∈ φ '' ball 0 1 := h𝒱1
  obtain ⟨b, hb, hb1⟩ :=
    Ident.exists_lim (𝒰 := 𝒱) (u := g) (B := 1)
      (hev.mono fun y hy => by
        have := (hg y hy).1
        rw [mem_ball_zero_iff] at this
        exact this.le)
  have hbn : ‖b‖ = 1 :=
    by
    refine le_antisymm hb1 (not_lt.1 fun hlt => hx.2 ?_)
    have hbm : b ∈ ball (0 : ℂ) 1 := by simpa using hlt
    have h1 : Tendsto (fun y => φ (g y)) 𝒱 (𝓝 (φ b)) :=
      (h.da hbm).continuousAt.tendsto.comp hb
    have h2 : Tendsto (fun y => φ (g y)) 𝒱 (𝓝 x) :=
      (show Tendsto id 𝒱 (𝓝 x) from h𝒱2).congr' (hev.mono fun y hy => (hg y hy).2.symm)
    exact ⟨b, hbm, tendsto_nhds_unique h1 h2⟩
  have h3 : Tendsto (fun y => φ (Bl μ (g y))) 𝒱 (𝓝 ((f c)^[n] x)) :=
    ((hFc.tendsto x).comp (show Tendsto id 𝒱 (𝓝 x) from h𝒱2)).congr'
      (hev.mono fun y hy => by
        simp only [comp_apply, id]
        rw [← h.eqn _ (hg y hy).1, (hg y hy).2])
  refine
    ⟨mem_closure_of_tendsto h3 (hev.mono fun y hy => ⟨_, Bl_mem hμ (hg y hy).1, rfl⟩), ?_⟩
  rintro ⟨b', hb', hb'e⟩
  rw [← hb'e] at h3
  have h4 : ContinuousAt g (φ b') :=
    (Chart.hasDerivAt_invFunOn isOpen_ball h.diff h.inj hb' (h.deriv_ne hb')).continuousAt
  have h5 : Tendsto (fun y => g (φ (Bl μ (g y)))) 𝒱 (𝓝 (g (φ b'))) := h4.tendsto.comp h3
  have hleft : ∀ z ∈ ball (0 : ℂ) 1, g (φ z) = z := fun z hz => h.inj.leftInvOn_invFunOn hz
  rw [hleft b' hb'] at h5
  have h6 : Tendsto (fun y => Bl μ (g y)) 𝒱 (𝓝 (Bl μ b)) :=
    ((continuousAt_Bl hμ hb1).comp (f := fun y : ℂ => (μ, y)) (by fun_prop)).tendsto.comp hb
  have h7 :=
    tendsto_nhds_unique h6
      (h5.congr' (hev.mono fun y hy => hleft _ (Bl_mem hμ (hg y hy).1)))
  have h8 := norm_Bl_eq hμ hbn
  rw [h7] at h8
  rw [mem_ball_zero_iff] at hb'
  linarith

/--
A fixed point of the return in the closure of the basin that is attracting is the point of the
cycle in the basin.
-/
lemma fix_attr (h : CB c n μ φ) (hμ : ‖μ‖ < 1) {y : ℂ} (hy : y ∈ closure (φ '' ball 0 1))
    (hf : (f c)^[n] y = y) (hm : ‖m n c y‖ < 1) : y = φ 0 :=
  by
  have hd : HasDerivAt (f c)^[n] (m n c y) y :=
    (hasDerivAt_iter n c y).differentiableAt.hasDerivAt
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hm
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ1.le
  have h1 : ∀ᶠ z in 𝓝 y, ‖(f c)^[n] z - y‖ ≤ κ * ‖z - y‖ :=
    by
    filter_upwards [hd.isLittleO.def (sub_pos.2 hκ1)] with z hz
    have e :
      (f c)^[n] z - y =
        ((f c)^[n] z - (f c)^[n] y - (z - y) • m n c y) + (z - y) • m n c y :=
      by rw [hf]; ring
    rw [e]
    exact
      (norm_add_le _ _).trans
        ((add_le_add hz (norm_smul_le _ _)).trans (le_of_eq (by ring)))
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨x, hxb, hx⟩ := mem_closure_iff.1 hy (ball y r) isOpen_ball (mem_ball_self hr)
  have hit : ∀ j, ‖((f c)^[n])^[j] x - y‖ ≤ κ ^ j * ‖x - y‖ :=
    by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      have h2 : ((f c)^[n])^[j] x ∈ ball y r :=
        by
        rw [mem_ball_iff_norm] at hxb ⊢
        exact
          ih.trans_lt
            ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0 hκ2.le)).trans_lt hxb)
      calc
        _ ≤ κ * ‖((f c)^[n])^[j] x - y‖ := hrs _ h2
        _ ≤ κ * (κ ^ j * ‖x - y‖) := by gcongr
        _ = _ := by ring
  have h2 : Tendsto (fun j => ((f c)^[n])^[j] x) atTop (𝓝 y) :=
    by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hit ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ2).mul_const ‖x - y‖
  obtain ⟨b, hb, rfl⟩ := hx
  exact tendsto_nhds_unique h2 (h.tendsto_iter hμ hb)

lemma h_id {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) (ball 0 1)) (h0 : h 0 = 0) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1)
    (hs : dslope h 0 p = 1) : ∀ b ∈ ball (0 : ℂ) 1, h b = b := fun b hb =>
  by
  have :=
    affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := h) (c := 0) (R₁ := 1) (R₂ := 1) hd
      (fun x hx => by rw [h0]; exact ball_subset_closedBall (hm hx)) hp (by rw [hs]; simp)
      hb
  simpa [h0, hs] using this

end CB

namespace NB
variable {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ}

lemma zmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma crit (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1)
    (hp0 : φ p = 0) : Crit μ p :=
  by
  have hp1 : ‖p‖ < 1 := by simpa using hp
  have e1 : HasDerivAt (fun b => (f c)^[n] (φ b)) (0 * deriv φ p) p :=
    by
    have h1 : HasDerivAt (f c)^[n] 0 (φ p) := by rw [hp0]; exact m_zero hn c
    exact h1.comp p (h.da hp).hasDerivAt
  have e2 := (h.da (Bl_mem hμ hp)).hasDerivAt.comp p (hasDerivAt_Bl hμ hp1.le)
  have e3 :=
    e1.unique
      (e2.congr_of_eventuallyEq (f₁ := fun b => (f c)^[n] (φ b))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) h.eqn))
  rw [zero_mul] at e3
  exact
    (div_eq_zero_iff.1
          ((mul_eq_zero.1 e3.symm).resolve_left (h.deriv_ne (Bl_mem hμ hp)))).resolve_right
      (pow_ne_zero 2 (Bl_den_ne hμ hp1.le))

/-- **Uniqueness in Lemma 5.1(a).** -/
theorem unique (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {g : ℂ → ℂ} (hg : NB c n μ g)
    : EqOn g φ (ball 0 1) := by
  obtain ⟨p, hp, hp0⟩ := h.zero
  obtain ⟨q, hq, hq0⟩ := hg.zero
  have hpq : p = q := Crit.unique hμ (by simpa using hp) (by simpa using hq) (h.crit hn hμ hp hp0)
      (hg.crit hn hμ hq hq0)
  subst hpq
  have ho := h.isOpen_image
  -- `g (𝔻)` lies in the basin
  have hsub : g '' ball 0 1 ⊆ φ '' ball 0 1 := by
    have hconn : IsPreconnected (g '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image g
        hg.diff.continuousOn
    by_contra hcon
    have h1 : (g '' ball 0 1 ∩ frontier (φ '' ball 0 1)).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      refine hcon (hconn.subset_of_closure_inter_subset ho ⟨0, ⟨p, hq, hq0⟩, ⟨p, hp, hp0⟩⟩ ?_)
      rintro x ⟨hx1, hx2⟩
      by_contra hx3
      have : x ∈ g '' ball 0 1 ∩ frontier (φ '' ball 0 1) := ⟨hx2, by rw [ho.frontier_eq]; exact
          ⟨hx1, hx3⟩⟩
      rw [he] at this; exact this
    obtain ⟨_, ⟨b, hb, rfl⟩, hbf⟩ := h1
    have h2 : ∀ j, ((f c)^[n])^[j] (g b) ∈ frontier (φ '' ball 0 1) := by
      intro j
      induction j with
      | zero => exact hbf
      | succ j ih => rw [iterate_succ_apply']; exact h.frontier_map hμ ih
    have h3 : g 0 ∈ frontier (φ '' ball 0 1) :=
      isClosed_frontier.mem_of_tendsto (hg.tendsto_iter hμ hb) (Eventually.of_forall h2)
    have h4 := h.fix_attr hμ (frontier_subset_closure h3) hg.fix (by rwa [hg.mult hμ])
    rw [ho.frontier_eq] at h3
    exact h3.2 (h4 ▸ ⟨0, zmem, rfl⟩)
  -- the comparison map
  set χ : ℂ → ℂ := fun b => invFunOn φ (ball 0 1) (g b)
  have hχ : ∀ b ∈ ball (0 : ℂ) 1, χ b ∈ ball (0 : ℂ) 1 ∧ φ (χ b) = g b := fun b hb =>
    ⟨invFunOn_mem (hsub ⟨b, hb, rfl⟩), invFunOn_eq (hsub ⟨b, hb, rfl⟩)⟩
  have hχd : DifferentiableOn ℂ χ (ball 0 1) := fun b hb => by
    have h1 := Chart.hasDerivAt_invFunOn isOpen_ball h.diff h.inj (hχ b hb).1 (h.deriv_ne (hχ b
        hb).1)
    exact (h1.comp_of_eq b (hg.da hb).hasDerivAt (hχ b
        hb).2).differentiableAt.differentiableWithinAt
  have hcomm : ∀ b ∈ ball (0 : ℂ) 1, χ (Bl μ b) = Bl μ (χ b) := fun b hb => by
    refine h.inj (hχ _ (Bl_mem hμ hb)).1 (Bl_mem hμ (hχ b hb).1) ?_
    rw [(hχ _ (Bl_mem hμ hb)).2, ← hg.eqn b hb, ← h.eqn _ (hχ b hb).1, (hχ b hb).2]
  have hχ0 : χ 0 = 0 := by
    refine Bl_fix hμ (by simpa using (hχ 0 zmem).1) ?_
    rw [← hcomm 0 zmem, Bl_zero]
  have hχp : χ p = p := h.inj (hχ p hp).1 hp (by rw [(hχ p hp).2, hp0, hq0])
  have hid : ∀ b ∈ ball (0 : ℂ) 1, χ b = b := by
    by_cases hpz : p = 0
    · -- `μ = 0`
      have hc := h.crit hn hμ hp hp0
      have hμ0 : μ = 0 := by
        rw [Crit, hpz] at hc
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
            at hc
        exact (mul_eq_zero.1 hc).resolve_right (pow_ne_zero 2 (one_sub_conj_ne hμ))
      have hB : ∀ b, Bl μ b = b ^ 2 := fun b => by rw [hμ0, Bl]; simp; ring
      set k := dslope χ 0
      have hk : ∀ b, χ b = b * k b := fun b => by
        have := sub_smul_dslope χ 0 b; simp [hχ0] at this; exact this.symm
      have hkc : ContinuousAt k 0 := continuousAt_dslope_same.2 (hχd.differentiableAt
          (isOpen_ball.mem_nhds zmem))
      have h1 : ∀ᶠ b in 𝓝[≠] (0 : ℂ), k (b ^ 2) = k b ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds zmem)]
            with b hb hb1
        have h2 := hcomm b hb1
        rw [hB, hB, hk, hk b] at h2
        exact mul_left_cancel₀ (pow_ne_zero 2 hb) (by linear_combination h2)
      have h2 : Tendsto (fun b : ℂ => k (b ^ 2)) (𝓝[≠] 0) (𝓝 (k 0)) := by
        have : ContinuousAt (fun b : ℂ => k (b ^ 2)) 0 := ContinuousAt.comp_of_eq hkc (by
            fun_prop) (by simp)
        have h3 := this.tendsto
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h3 := tendsto_nhds_unique (h2.congr' h1) ((hkc.tendsto.mono_left
          nhdsWithin_le_nhds).pow 2)
      have hk0 : k 0 ≠ 0 := by
        simp only [k, dslope_same]
        refine Koebe.deriv_ne_zero_of_injOn isOpen_ball hχd (fun x hx y hy e => ?_) zmem
        exact hg.inj hx hy (by rw [← (hχ x hx).2, ← (hχ y hy).2]; exact congrArg φ e)
      refine CB.h_id hχd (fun b hb => (hχ b hb).1) hχ0 zmem ?_
      exact mul_left_cancel₀ hk0 (by linear_combination -h3)
    · refine CB.h_id hχd (fun b hb => (hχ b hb).1) hχ0 hp ?_
      rw [dslope_of_ne _ hpz, slope_def_field, hχp, hχ0, sub_zero, div_self hpz]
  intro b hb
  rw [← (hχ b hb).2, hid b hb]

end NB

/-! ## 3. The basins depend continuously on the parameter -/

lemma tendsto_eval {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : TendstoLocallyUniformlyOn F g l U) (hg : DifferentiableOn ℂ g U)
    {x : ι → ℂ} {z : ℂ} (hz : z ∈ U) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun i => F i (x i)) l (𝓝 (g z)) :=
  h.tendsto_comp (hg.continuousOn z hz) hz
    (tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually (hU.mem_nhds hz)⟩)

lemma tendsto_iter' {ι : Type*} {l : Filter ι} {c z : ι → ℂ} {c₀ z₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (hz : Tendsto z l (𝓝 z₀)) (n : ℕ) :
    Tendsto (fun i => (f (c i))^[n] (z i)) l (𝓝 ((f c₀)^[n] z₀)) :=
  ((contDiff_J n).continuous.tendsto (c₀, z₀)).comp (hc.prodMk_nhds hz)

lemma tendsto_m {ι : Type*} {l : Filter ι} {c z : ι → ℂ} {c₀ z₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (hz : Tendsto z l (𝓝 z₀)) (n : ℕ) :
    Tendsto (fun i => m n (c i) (z i)) l (𝓝 (m n c₀ z₀)) :=
  Tendsto.comp (g := fun p : ℂ × ℂ => m n p.1 p.2) (f := fun i => (c i, z i))
    ((contDiff_m n).continuous.tendsto (c₀, z₀)) (hc.prodMk_nhds hz)

/-- Second order expansion of the iterates, locally uniform in the parameter and the point.
-/
lemma second_order (n : ℕ) (R : ℝ) :
    ∃ K : ℝ,
      1 ≤ K ∧
        ∀ c w : ℂ,
          ‖c‖ ≤ R →
            ‖w‖ ≤ R →
              ∀ t ∈ ball (0 : ℂ) 1,
                ‖(f c)^[n] (w + t) - ((f c)^[n] w + m n c w * t)‖ ≤ K * ‖t‖ ^ 2 :=
  by
  have hcomp : IsCompact (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) (R + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ :=
    hcomp.exists_bound_of_continuousOn (contDiff_J n).continuous.continuousOn
  obtain ⟨K, hK, H⟩ := taylor one_pos (le_max_right M 0)
  refine ⟨K, hK, fun c w hc hw t ht => ?_⟩
  have hd : ∀ x : ℂ, HasDerivAt (fun t => (f c)^[n] (w + t)) (m n c (w + x)) x := fun x =>
    by
    have := ((hasDerivAt_iter n c (w + x)).differentiableAt.hasDerivAt).comp_const_add w x
    exact this
  obtain ⟨b, -, -, h, -⟩ :=
    H (fun t => (f c)^[n] (w + t))
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx =>
      by
      refine le_trans (hM (c, w + x) ⟨by simpa using hc, ?_⟩) (le_max_left _ _)
      rw [mem_ball_zero_iff] at hx
      rw [mem_closedBall_zero_iff]
      exact (norm_add_le _ _).trans (by linarith)
  have h1 := h t ht
  rw [(hd 0).deriv] at h1
  simpa using h1

/-- **Limits of basins are basins.** A locally uniform limit of normalized coordinates, for
converging parameters `c` and multipliers
`μ → μ₀ ∈ 𝔻`, is a normalized coordinate. In particular the basins do not shrink to a point. -/
theorem NB.limit {ι : Type*} {𝒰 : Ultrafilter ι} {c μ : ι → ℂ} {φ : ι → ℂ → ℂ} {c₀ μ₀ : ℂ}
    {g : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (h : ∀ᶠ i in 𝒰, NB (c i) n (μ i) (φ i)) (hc : Tendsto c 𝒰 (𝓝 c₀)) (hμ : Tendsto μ 𝒰 (𝓝 μ₀))
        (hμ₀ : ‖μ₀‖ < 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hT : TendstoLocallyUniformlyOn φ g 𝒰 (ball 0 1))
        : NB c₀ n μ₀ g := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := NB.zmem
  obtain ⟨r, hr1, hr2⟩ := exists_between hμ₀
  have hμr : ∀ᶠ i in 𝒰, ‖μ i‖ < r := hμ.norm.eventually_lt_const hr1
  have hB : ∀ b : ℂ, ‖b‖ ≤ 1 → Tendsto (fun i => Bl (μ i) b) 𝒰 (𝓝 (Bl μ₀ b)) := fun b hb =>
    ((continuousAt_Bl hμ₀ hb).comp (f := fun y : ℂ => (y, b)) (by fun_prop)).tendsto.comp hμ
  have heqn : ∀ b ∈ ball (0 : ℂ) 1, (f c₀)^[n] (g b) = g (Bl μ₀ b) := fun b hb => by
    have h1 := tendsto_iter' hc (tendsto_eval isOpen_ball hT hg hb (tendsto_const_nhds (x := b))) n
    have hbn : ‖b‖ < 1 := by simpa using hb
    have h2 := tendsto_eval isOpen_ball hT hg (Bl_mem hμ₀ hb) (hB b hbn.le)
    exact tendsto_nhds_unique h1 (h2.congr' (h.mono fun i hi => (hi.eqn b hb).symm))
  -- the critical point
  obtain ⟨p, hp⟩ : ∃ p : ι → ℂ, ∀ᶠ i in 𝒰, p i ∈ ball (0 : ℂ) 1 ∧ φ i (p i) = 0 := by
    have : ∀ i, ∃ q : ℂ, NB (c i) n (μ i) (φ i) → q ∈ ball (0 : ℂ) 1 ∧ φ i q = 0 := fun i => by
      by_cases hi : NB (c i) n (μ i) (φ i)
      · obtain ⟨q, hq⟩ := hi.zero; exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose p hp using this
    exact ⟨p, h.mono fun i hi => hp i hi⟩
  obtain ⟨p₀, hp₀, hp₀r⟩ := Ident.exists_lim (𝒰 := 𝒰) (u := p) (B := r) (by
    filter_upwards [h, hp, hμr] with i h1 h2 h3
    have h4 : ‖μ i‖ < 1 := h3.trans hr2
    exact (Crit.norm_le h4 (by simpa using h2.1) (h1.crit hn h4 h2.1 h2.2)).trans h3.le)
  have hp₀m : p₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hgp : g p₀ = 0 := tendsto_nhds_unique (tendsto_eval isOpen_ball hT hg hp₀m hp₀)
    (tendsto_const_nhds.congr' (hp.mono fun i hi => hi.2.symm))
  have hw : Tendsto (fun i => φ i 0) 𝒰 (𝓝 (g 0)) := tendsto_eval isOpen_ball hT hg z0
      tendsto_const_nhds
  have hda : ∀ᶠ i in 𝒰, DifferentiableOn ℂ (φ i) (ball 0 1) := h.mono fun i hi => hi.diff
  have hder : ∀ b ∈ ball (0 : ℂ) 1, Tendsto (fun i => deriv (φ i) b) 𝒰 (𝓝 (deriv g b)) :=
      fun b hb =>
    (hT.deriv hda isOpen_ball).tendsto_at hb
  have hga := hg.analyticOnNhd isOpen_ball
  -- the limit is not constant
  have hnc : ¬ ∀ b ∈ ball (0 : ℂ) 1, g b = 0 := by
    intro hz
    have h1 := tendsto_m hc hw n
    rw [hz 0 z0, m, (m_zero hn c₀).deriv] at h1
    have hμz : μ₀ = 0 := tendsto_nhds_unique hμ (h1.congr' (by
      filter_upwards [h, hμr] with i h2 h3 using h2.mult (h3.trans hr2)))
    have hd0 : Tendsto (fun i => ‖deriv (φ i) 0‖) 𝒰 (𝓝 0) := by
      have h2 := (hder 0 z0).norm
      have h3 : deriv g 0 = 0 := by
        have : g =ᶠ[𝓝 0] fun _ => 0 := Filter.eventually_of_mem (isOpen_ball.mem_nhds z0) hz
        rw [this.deriv_eq]; simp
      rwa [h3, norm_zero] at h2
    set R := ‖c₀‖ + 3
    obtain ⟨K, hK, H⟩ := second_order n R
    have hhalf : ((1 / 2 : ℂ)) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hBh : Tendsto (fun i => ‖Bl (μ i) (1 / 2)‖) 𝒰 (𝓝 (1 / 4)) := by
      have h2 := (hB (1 / 2) (by norm_num)).norm
      have : ‖Bl μ₀ (1 / 2)‖ = 1 / 4 := by rw [hμz, Bl]; norm_num
      rwa [this] at h2
    have hlim : Tendsto (fun i => 32 * ‖μ i‖ + K * 1024 * ‖deriv (φ i) 0‖) 𝒰 (𝓝 0) := by
      have := (hμ.norm.const_mul 32).add (hd0.const_mul (K * 1024))
      simpa [hμz] using this
    have hc1 : ∀ᶠ i in 𝒰, ‖c i‖ < ‖c₀‖ + 1 := hc.norm.eventually_lt_const (by linarith)
    obtain ⟨i, h2, h3, h4, h5, h6, h7⟩ := (h.and (hμr.and ((hBh.eventually_const_lt (by norm_num :
        (1 : ℝ) / 8 < 1 / 4)).and
      ((hd0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 64)).and ((hlim.eventually_lt_const
        (by norm_num : (0 : ℝ) < 1 / 32)).and hc1))))).exists
    have hμ1 : ‖μ i‖ < 1 := h3.trans hr2
    set d := ‖deriv (φ i) 0‖
    have hd : 0 < d := norm_pos_iff.2 (h2.deriv_ne z0)
    set t := φ i (1 / 2) - φ i 0
    have ht : ‖t‖ ≤ 32 * d := by
      have := koebe_lip h2.diff h2.inj (ρ := 1 / 2) (by norm_num) (x := 0) (y := 1 / 2)
          (by norm_num) (by norm_num)
      calc _ ≤ _ := this
        _ = 32 * d := by norm_num; ring
    have h8 := H (c i) (φ i 0) (by simp only [R]; linarith) (by
      have := h2.norm_le hn hμ1 z0; simp only [R]; linarith) t (by rw [mem_ball_zero_iff]; linarith)
    have e1 : φ i 0 + t = φ i (1 / 2) := by simp [t]
    rw [e1, h2.eqn _ hhalf, h2.fix, h2.mult hμ1] at h8
    -- the lower bound
    set b := Bl (μ i) (1 / 2)
    have hb1 : b ∈ ball (0 : ℂ) 1 := Bl_mem hμ1 hhalf
    have hbn : ‖b‖ < 1 := by simpa using hb1
    have h9 := quarter_dist h2.diff h2.inj (p := 0) (r := ‖b‖) (w := φ i b) (by linarith)
        (by simpa using hbn.le) (by
      rintro ⟨x, hx, hxe⟩
      have hx' : ‖x‖ < ‖b‖ := by simpa using hx
      have := h2.inj (by rw [mem_ball_zero_iff]; linarith) hb1 hxe
      rw [this] at hx'; exact lt_irrefl _ hx')
    have h10 : ‖φ i b - φ i 0‖ ≤ K * ‖t‖ ^ 2 + ‖μ i‖ * ‖t‖ := by
      have : φ i b - φ i 0 = (φ i b - (φ i 0 + μ i * t)) + μ i * t := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]; gcongr
    have h11 : 1 / 8 * d / 4 ≤ ‖b‖ * d / 4 := by gcongr
    have h12 : K * ‖t‖ ^ 2 + ‖μ i‖ * ‖t‖ ≤ K * (32 * d) ^ 2 + ‖μ i‖ * (32 * d) := by gcongr
    have h13 : d * (1 / 32) ≤ d * (32 * ‖μ i‖ + K * 1024 * d) := by
      calc _ = 1 / 8 * d / 4 := by ring
        _ ≤ K * (32 * d) ^ 2 + ‖μ i‖ * (32 * d) := by linarith
        _ = _ := by ring
    have := le_of_mul_le_mul_left h13 hd
    linarith
  -- injectivity
  have hinj : InjOn g (ball 0 1) := by
    intro x hx y hy hxy
    by_contra hne
    have hdist : 0 < dist x y := dist_pos.2 hne
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
    set s := min ρ (dist x y)
    have hs : 0 < s := lt_min hρ hdist
    have hsU : ball y s ⊆ ball 0 1 := (ball_subset_ball (min_le_left _ _)).trans hρU
    have hxs : x ∉ ball y s := fun h => absurd (mem_ball.1 h) (not_lt.2 (min_le_right _ _))
    rcases Ident.hurwitz_ne isOpen_ball (convex_ball y s).isPreconnected (hT.mono hsU) (hg.mono hsU)
      (a := fun i => φ i x) (b := g x) (tendsto_eval isOpen_ball hT hg hx tendsto_const_nhds)
          (fun z hz => by
        obtain ⟨ρ', hρ', hz'⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
        refine ⟨ρ', hρ', h.mono fun i hi => ⟨hi.diff.mono (hz'.trans hsU), fun w hw e => ?_⟩⟩
        exact hxs (hi.inj (hsU (hz' hw)) hx e ▸ hz' hw)) with h1 | h1
    · exact h1 y (mem_ball_self hs) hxy.symm
    · have h2 : ∀ b ∈ ball (0 : ℂ) 1, g b = g x := hga.eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const) (convex_ball _ _).isPreconnected hy
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) h1)
      refine hnc fun b hb => ?_
      rw [h2 b hb, ← h2 p₀ hp₀m, hgp]
  refine ⟨⟨hg, hinj, heqn⟩, ⟨p₀, hp₀m, hgp⟩, ?_⟩
  rintro j hj0 hjn b hb ⟨b', hb', he⟩
  have hb'n : ‖b'‖ < 1 := by simpa using hb'
  have h1 : Tendsto (fun i => ‖(f (c i))^[j] (φ i b) - φ i b'‖) 𝒰 (𝓝 0) := by
    have := ((tendsto_iter' hc (tendsto_eval isOpen_ball hT hg hb (tendsto_const_nhds (x := b)))
        j).sub
      (tendsto_eval isOpen_ball hT hg hb' (tendsto_const_nhds (x := b')))).norm
    rwa [he, sub_self, norm_zero] at this
  have h2 : Tendsto (fun i => (1 - ‖b'‖) * ‖deriv (φ i) b'‖ / 4) 𝒰 (𝓝 ((1 - ‖b'‖)
      * ‖deriv g b'‖ / 4)) :=
    ((hder b' hb').norm.const_mul _).div_const _
  have h3 : 0 < (1 - ‖b'‖) * ‖deriv g b'‖ / 4 := by
    have := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hg hinj hb')
    have h4 : 0 < 1 - ‖b'‖ := by linarith
    positivity
  obtain ⟨i, h4, h5⟩ := ((h1.eventually_lt h2 h3).and h).exists
  have h6 : (f (c i))^[j] (φ i b) ∉ φ i '' ball b' (1 - ‖b'‖) := fun h7 =>
    h5.disj j hj0 hjn b hb (image_mono (ball_sub_unit (by linarith)) h7)
  have := quarter_dist h5.diff h5.inj (by linarith) (by linarith) h6
  linarith

/-- a normal family of basins -/
lemma exists_limit_fun {ι : Type*} {𝒰 : Ultrafilter ι} {c μ : ι → ℂ} {φ : ι → ℂ → ℂ}
    {c₀ : ℂ} {n : ℕ} (hn : 0 < n) (h : ∀ᶠ i in 𝒰, NB (c i) n (μ i) (φ i) ∧ ‖μ i‖ < 1)
    (hc : Tendsto c 𝒰 (𝓝 c₀)) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧ TendstoLocallyUniformlyOn φ g 𝒰 (ball 0 1) :=
  by
  refine Ident.montel isOpen_ball fun x hx => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  refine ⟨r, hr, ‖c₀‖ + 3, ?_⟩
  filter_upwards [h, hc.norm.eventually_lt_const (by linarith : ‖c₀‖ < ‖c₀‖ + 1)] with i h1
    h2
  exact
    ⟨h1.1.diff.mono hrU, fun w hw => (h1.1.norm_le hn h1.2 (hrU hw)).trans (by linarith)⟩

/--
**Lemma 5.1(b)**, joint continuity of `b_0⁻¹` in the parameter `μ ∈ 𝔻` and the point of the OPEN
disk. Proof by normal families and
uniqueness, without holomorphic motions. -/
theorem NB.continuousAt {ψ : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hψ : ContinuousOn ψ (ball 0 1)) (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ))
    {μ₀ b₀ : ℂ} (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) (hb₀ : b₀ ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : ℂ × ℂ => φ p.1 p.2) (μ₀, b₀) :=
  by
  rw [continuousAt_iff_ultrafilter]
  intro 𝒰 h𝒰
  have h1 : Tendsto (fun p : ℂ × ℂ => p.1) 𝒰 (𝓝 μ₀) :=
    (continuous_fst.tendsto (μ₀, b₀)).mono_left h𝒰
  have h2 : Tendsto (fun p : ℂ × ℂ => p.2) 𝒰 (𝓝 b₀) :=
    (continuous_snd.tendsto (μ₀, b₀)).mono_left h𝒰
  have hev : ∀ᶠ p : ℂ × ℂ in 𝒰, p.1 ∈ ball (0 : ℂ) 1 :=
    h1.eventually (isOpen_ball.mem_nhds hμ₀)
  have hc : Tendsto (fun p : ℂ × ℂ => ψ p.1) 𝒰 (𝓝 (ψ μ₀)) :=
    ((hψ.continuousAt (isOpen_ball.mem_nhds hμ₀)).tendsto).comp h1
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  obtain ⟨g, hg, hT⟩ :=
    exists_limit_fun (φ := fun p : ℂ × ℂ => φ p.1) hn
      (hev.mono fun p hp => ⟨h p.1 hp, by simpa using hp⟩) hc
  have hN := NB.limit hn (hev.mono fun p hp => h p.1 hp) hc h1 hμn hg hT
  have h3 := tendsto_eval isOpen_ball hT hg hb₀ h2
  rwa [(h μ₀ hμ₀).unique hn hμn hN hb₀] at h3

/--
**Lemma 5.1(a)** for all parameters of the component, from `BasinFact`. `BasinFact` excludes the
multiplier `0`; the coordinate at the
center is obtained as a limit. -/
theorem exists_NB (hB : BasinFact) {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hψ : ContinuousOn ψ (ball 0 1))
    (hcyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = n ∧ m n (ψ μ) z = μ) :
    ∃ φ : ℂ → ℂ → ℂ, ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ) :=
  by
  have h1 : ∀ μ ∈ ball (0 : ℂ) 1, μ ≠ 0 → ∃ φ, NB (ψ μ) n μ φ := fun μ hμ h0 =>
    by
    have hμn : ‖μ‖ < 1 := by simpa using hμ
    obtain ⟨z, hz, hzm⟩ := hcyc μ hμn
    obtain ⟨φ, hφ⟩ :=
      hB (ψ μ) z n hn hz (by rw [hzm]; exact norm_pos_iff.2 h0) (by rwa [hzm])
    rw [hzm] at hφ
    obtain ⟨ω, -, h⟩ := hφ.normalize hμn
    exact ⟨_, h⟩
  have h2 : ∃ φ, NB (ψ 0) n 0 φ :=
    by
    have : ∀ μ, ∃ φ, μ ∈ ball (0 : ℂ) 1 → μ ≠ 0 → NB (ψ μ) n μ φ := fun μ =>
      by
      by_cases h : μ ∈ ball (0 : ℂ) 1 ∧ μ ≠ 0
      · obtain ⟨φ, hφ⟩ := h1 μ h.1 h.2; exact ⟨φ, fun _ _ => hφ⟩
      · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
    choose φ hφ using this
    set 𝒰 := Ultrafilter.of (𝓝[≠] (0 : ℂ))
    have hU : (𝒰 : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
    have hU0 : Tendsto (fun μ : ℂ => μ) 𝒰 (𝓝 0) := hU.trans nhdsWithin_le_nhds
    have hc := ((hψ.continuousAt (isOpen_ball.mem_nhds NB.zmem)).tendsto).comp hU0
    have hev : ∀ᶠ μ in (𝒰 : Filter ℂ), NB (ψ μ) n μ (φ μ) ∧ ‖μ‖ < 1 :=
      by
      filter_upwards [hU self_mem_nhdsWithin,
        hU0.eventually (isOpen_ball.mem_nhds NB.zmem)] with μ a b
      exact ⟨hφ μ b a, by simpa using b⟩
    obtain ⟨g, hg, hT⟩ := exists_limit_fun hn hev hc
    exact ⟨g, NB.limit hn (hev.mono fun _ h => h.1) hc hU0 (by simp) hg hT⟩
  have h3 : ∀ μ, ∃ φ, μ ∈ ball (0 : ℂ) 1 → NB (ψ μ) n μ φ := fun μ =>
    by
    by_cases h : μ ∈ ball (0 : ℂ) 1
    · by_cases h0 : μ = 0
      · subst h0; obtain ⟨φ, hφ⟩ := h2; exact ⟨φ, fun _ => hφ⟩
      · obtain ⟨φ, hφ⟩ := h1 μ h h0; exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun a => absurd a h⟩
  choose φ hφ using h3
  exact ⟨φ, hφ⟩


/-! ## 4. Every cycle other than the attracting one is repelling: Lemma 5.1(c), first part -/

/-- The multiplier is the same at all points of a cycle. -/
lemma m_step {n : ℕ} {c z : ℂ} (hz : (f c)^[n] z = z) : m n c (f c z) = m n c z :=
  by
  have e : ∀ x, m n c x = ∏ j ∈ Finset.range n, 2 * (f c)^[j] x := fun x =>
    (Near.iter_hasDerivAt c x n).deriv
  rw [e, e]
  have h1 := Finset.prod_range_succ (fun j => 2 * (f c)^[j] z) n
  have h2 := Finset.prod_range_succ' (fun j => 2 * (f c)^[j] z) n
  rw [h1, hz] at h2
  simp only [iterate_succ_apply, iterate_zero, id] at h2
  by_cases h0 : z = 0
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · subst h0
      rw [Finset.prod_eq_zero (i := n - 1) (by simp; omega),
        Finset.prod_eq_zero (i := 0) (by simpa using hn) (by simp)]
      rw [← iterate_succ_apply, show (n - 1).succ = n by omega, hz, mul_zero]
  · exact (mul_right_cancel₀ (mul_ne_zero two_ne_zero h0) h2).symm

lemma iter_fix {n : ℕ} {c z : ℂ} (hz : (f c)^[n] z = z) (i : ℕ) :
    (f c)^[n] ((f c)^[i] z) = (f c)^[i] z := by
  rw [← iterate_add_apply, add_comm, iterate_add_apply, hz]

lemma m_iter {n : ℕ} {c z : ℂ} (hz : (f c)^[n] z = z) (i : ℕ) : m n c ((f c)^[i] z) = m n c z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', m_step (iter_fix hz i), ih]

/-- Inverse branches of the iterates on a convex open set without critical values. -/
lemma inverse_branch' (c : ℂ) {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (j : ℕ) :
    ∀ w : ℂ, (∀ i, 1 ≤ i → i ≤ j → (f c)^[i] 0 ∉ U) → (f c)^[j] w ∈ U →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ z ∈ U, (f c)^[j] (G z) = z) ∧ G ((f c)^[j] w) = w := by
  have hfe : ∀ z, f c z = z ^ 2 + c := fun _ => rfl
  induction j with
  | zero => exact fun w _ _ => ⟨id, differentiableOn_id, fun z _ => rfl, rfl⟩
  | succ j ih =>
    intro w hj hw
    rw [iterate_succ_apply] at hw
    obtain ⟨G, hG, hGr, hGw⟩ := ih (f c w) (fun i h1 h2 => hj i h1 (by omega)) hw
    have h0 : ∀ z ∈ U, G z - c ≠ 0 := fun z hz h => by
      apply hj (j + 1) (by omega) le_rfl
      have e : f c 0 = G z := by rw [hfe]; linear_combination -h
      rw [iterate_succ_apply, e, hGr z hz]; exact hz
    obtain ⟨l, hl, hl2⟩ := Lin.exists_log hU hUc ⟨_, hw⟩ (hG.sub_const c) h0
    set s : ℂ → ℂ := fun z => exp (l z / 2)
    have hs : DifferentiableOn ℂ s U := (hl.div_const 2).cexp
    have hs2 : ∀ z ∈ U, s z ^ 2 = G z - c := fun z hz => by
      simp only [s]; rw [← exp_natCast_mul, ← hl2 z hz]; congr 1; push_cast; ring
    have hsw : s ((f c)^[j] (f c w)) ^ 2 = w ^ 2 := by rw [hs2 _ hw, hGw, hfe]; ring
    have hstep : ∀ z ∈ U, ∀ y, y ^ 2 = s z ^ 2 → (f c)^[j + 1] y = z := fun z hz y hy => by
      rw [iterate_succ_apply, hfe, hy, hs2 z hz, sub_add_cancel, hGr z hz]
    rw [iterate_succ_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsw with h | h
    · exact ⟨s, hs, fun z hz => hstep z hz _ rfl, h⟩
    · exact ⟨fun z => -s z, hs.neg, fun z hz => hstep z hz _ (neg_sq _), by simp only [h, neg_neg]⟩

/-- The closure of the critical orbit, if it converges to a cycle. -/
lemma closure_orbitP {c w : ℂ} {n : ℕ} (hn : 0 < n) (_hw : (f c)^[n] w = w)
    (h : ∃ j, Tendsto (fun s : ℕ => (f c)^[n * s + j] 0) atTop (𝓝 w)) :
    closure (range fun i : ℕ => (f c)^[i] 0) ⊆
      (range fun i : ℕ => (f c)^[i] 0) ∪ range fun i : ℕ => (f c)^[i] w :=
  by
  obtain ⟨j, hj⟩ := h
  have hcont : ∀ r, Continuous (f c)^[r] := fun r =>
    Continuous.iterate (by unfold f; fun_prop) r
  intro x hx
  have hne : (comap (fun i : ℕ => (f c)^[i] 0) (𝓝 x)).NeBot :=
    comap_neBot_iff.2 fun t ht => by
      obtain ⟨_, h1, ⟨i, rfl⟩⟩ := mem_closure_iff_nhds.1 hx t ht; exact ⟨i, h1⟩
  set 𝒱 := Ultrafilter.of (comap (fun i : ℕ => (f c)^[i] 0) (𝓝 x))
  have h𝒱' : Tendsto (fun i : ℕ => (f c)^[i] 0) 𝒱 (𝓝 x) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  rcases 𝒱.le_cofinite_or_eq_pure with h1 | ⟨a, ha⟩
  · right
    rw [Nat.cofinite_eq_atTop] at h1
    have h2 : ∀ᶠ i in (𝒱 : Filter ℕ), ∃ r ∈ (Finset.range n : Set ℕ), (i - j) % n = r :=
      Eventually.of_forall fun i => ⟨_, by simpa using Nat.mod_lt _ hn, rfl⟩
    obtain ⟨r, -, hr⟩ :=
      (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 h2
    refine ⟨r, tendsto_nhds_unique (f := fun i : ℕ => (f c)^[i] 0) (l := 𝒱) ?_ h𝒱'⟩
    have h3 : Tendsto (fun i : ℕ => (i - j) / n) 𝒱 atTop :=
      ((Nat.tendsto_div_const_atTop hn.ne').comp (tendsto_sub_atTop_nat j)).mono_left h1
    refine (((hcont r).tendsto w).comp (hj.comp h3)).congr' ?_
    filter_upwards [hr, h1 (eventually_ge_atTop j)] with i h4 h5
    simp only [comp_apply]
    rw [← iterate_add_apply]
    congr 1
    have := Nat.div_add_mod (i - j) n
    omega
  · left
    have h2 : Tendsto (fun i : ℕ => (f c)^[i] 0) 𝒱 (𝓝 ((f c)^[a] 0)) := by
      rw [ha]; exact tendsto_pure_nhds _ _
    exact ⟨a, tendsto_nhds_unique h2 h𝒱'⟩

/-- **[Fatou]**: if the critical orbit converges to a cycle, every other cycle is repelling.
Proved here: inverse
branches on a neighborhood of a segment that joins the periodic point to the basin of `∞` form a
normal family. -/
theorem repellingP {c w z : ℂ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hw : (f c)^[n] w = w)
    (h : ∃ j, Tendsto (fun s : ℕ => (f c)^[n * s + j] 0) atTop (𝓝 w))
    (hz : (f c)^[p] z = z) (hne : ∀ i : ℕ, (f c)^[i] w ≠ z) : 1 < ‖m p c z‖ := by
  by_contra! hle
  set P := closure (range fun i : ℕ => (f c)^[i] 0)
  have hPs := closure_orbitP hn hw h
  have hcont : ∀ r, Continuous (f c)^[r] := fun r => Continuous.iterate (by unfold f; fun_prop) r
  -- `z` is not in `P`
  have hzP : z ∉ P := by
    intro hz1
    rcases hPs hz1 with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp only at hi
      obtain ⟨j, hj⟩ := h
      have h1 : Tendsto (fun s : ℕ => (f c)^[n * (p * s) + j] 0) atTop (𝓝 w) := hj.comp
          (tendsto_id.const_mul_atTop' hp)
      have h2 := ((hcont i).tendsto w).comp h1
      have h3 : ∀ s : ℕ, (f c)^[i] ((f c)^[n * (p * s) + j] 0) = (f c)^[j] z := fun s => by
        rw [← iterate_add_apply, show i + (n * (p * s) + j) = j + (p * (n * s) + i) by ring,
            iterate_add_apply, iterate_add_apply,
          hi, iterate_mul, iterate_fixed hz]
      have h4 : (f c)^[i] w = (f c)^[j] z := tendsto_nhds_unique (h2.congr h3) tendsto_const_nhds
      apply hne (p * j - j + i)
      rw [iterate_add_apply, h4, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _
          hp), iterate_mul,
        iterate_fixed hz]
    · exact hne i hi
  -- a direction in which the ray from `z` avoids `P`
  have hPc : P.Countable := ((countable_range _).union (countable_range _)).mono hPs
  obtain ⟨θ, hθ, hθP⟩ : ∃ θ ∈ Ioo (-π) π, θ ∉ (fun q => arg (q - z)) '' P := by
    have h1 : ¬ (Ioo (-π) π).Countable := fun h => by
      have := Cardinal.mk_Ioo_real (neg_lt_self Real.pi_pos)
      have h2 := (Cardinal.le_aleph0_iff_set_countable.2 h)
      rw [this] at h2
      exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
    by_contra! hcon
    exact h1 ((hPc.image _).mono hcon)
  set u : ℂ := exp (θ * I)
  have hun : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  set T : ℝ := 3 + ‖c‖ + ‖z‖
  have hT : 0 < T := by positivity
  set S := segment ℝ z (z + T * u)
  have hSP : Disjoint S P := by
    rw [Set.disjoint_left]
    rintro x hx hxP
    simp only [S, segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [zero_smul, add_zero] at hxP
      exact hzP hxP
    · refine hθP ⟨_, hxP, ?_⟩
      have : z + t • (z + ↑T * u - z) - z = ((t * T : ℝ) : ℂ) * u := by simp; ring
      simp only
      rw [this, arg_ofReal_mul (by positivity) _]
      simp only [u]
      rw [arg_exp_mul_I, toIocMod_eq_self]
      constructor
      · exact hθ.1
      · have := hθ.2; linarith
  have hScomp : IsCompact S := by
    simp only [S]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδP⟩ := hScomp.exists_thickening_subset_open (isClosed_closure (s :=
      range fun i : ℕ => (f c)^[i] 0)).isOpen_compl
    (disjoint_left.1 hSP)
  set U := thickening δ S
  have hUo : IsOpen U := isOpen_thickening
  have hUc : Convex ℝ U := (convex_segment _ _).thickening δ
  have hUS : S ⊆ U := self_subset_thickening hδ S
  have hzU : z ∈ U := hUS (left_mem_segment _ _ _)
  set q := z + T * u
  have hqU : q ∈ U := hUS (right_mem_segment _ _ _)
  have hqn : 2 + ‖c‖ < ‖q‖ := by
    have h1 := norm_sub_norm_le (T * u) (-z)
    rw [norm_neg, sub_neg_eq_add, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg
        hT.le, add_comm] at h1
    have : ‖q‖ = ‖z + T * u‖ := rfl
    rw [this]; simp only [T] at h1 ⊢; linarith
  obtain ⟨R, hR⟩ := (hScomp.isBounded.thickening (δ := δ)).exists_norm_le
  set R' := max R (2 + ‖c‖)
  -- the inverse branches
  have hbr : ∀ j : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ x ∈ U, (f c)^[p * j] (G x) = x)
      ∧ G z = z := fun j => by
    have e : (f c)^[p * j] z = z := by rw [iterate_mul, iterate_fixed hz]
    obtain ⟨G, g1, g2, g3⟩ := inverse_branch' c hUo hUc (p * j) z
      (fun i _ _ hi => hδP hi (subset_closure ⟨i, rfl⟩)) (by rw [e]; exact hzU)
    rw [e] at g3
    exact ⟨G, g1, g2, g3⟩
  choose G g1 g2 g3 using hbr
  have hback : ∀ (N : ℕ) (y : ℂ), ‖(f c)^[N] y‖ ≤ R' → ‖y‖ ≤ R' := fun N y hy => by
    by_contra! hc
    exact absurd (hy.trans_lt hc) (not_lt.2 (Vertex.escape ((le_max_right _ _).trans hc.le) N))
  have horb : ∀ j N : ℕ, N ≤ p * j → ∀ x ∈ U, ‖(f c)^[N] (G j x)‖ ≤ R' := fun j N hN x hx => by
    refine hback (p * j - N) _ ?_
    rw [← iterate_add_apply, Nat.sub_add_cancel hN, g2 j x hx]
    exact (hR x hx).trans (le_max_left _ _)
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, hg, hgT⟩ := Ident.montel (𝒰 := 𝒰) hUo (F := G) fun x hx => by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo x hx
    exact ⟨r, hr, R', Eventually.of_forall fun j => ⟨(g1 j).mono hrU, fun w hw => horb j 0
        (Nat.zero_le _) w (hrU hw)⟩⟩
  -- the orbits of the points of `g(U)` are bounded
  have hgorb : ∀ x ∈ U, ∀ N, ‖(f c)^[N] (g x)‖ ≤ R' := fun x hx N => by
    refine le_of_tendsto (((hcont N).tendsto _).comp (hgT.tendsto_at hx)).norm (hU ?_)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact horb j N (hj.trans (Nat.le_mul_of_pos_left _ hp)) x hx
  -- `g` is open
  have hdG : ∀ j, 1 ≤ ‖deriv (G j) z‖ := fun j => by
    have d1 := ((g1 j).differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
    have hF : HasDerivAt (f c)^[p] (m p c z) z := (hasDerivAt_iter p c
        z).differentiableAt.hasDerivAt
    have d2 : HasDerivAt (f c)^[p * j] (m p c z ^ j) (G j z) := by
      rw [g3, iterate_mul]; exact HasDerivAt.iterate z hF hz j
    have d3 : HasDerivAt (fun x => (f c)^[p * j] (G j x)) (m p c z ^ j * deriv (G j) z) z :=
      HasDerivAt.comp (h₂ := (f c)^[p * j]) (h := G j) z d2 d1
    have e := d3.unique ((hasDerivAt_id' z).congr_of_eventuallyEq (by
      filter_upwards [hUo.mem_nhds hzU] with x hx using g2 j x hx))
    have e' := congrArg norm e
    rw [norm_mul, norm_pow, norm_one] at e'
    have h1 : ‖m p c z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    calc 1 = ‖m p c z‖ ^ j * ‖deriv (G j) z‖ := e'.symm
      _ ≤ 1 * ‖deriv (G j) z‖ := by gcongr
      _ = _ := one_mul _
  have hdg : 1 ≤ ‖deriv g z‖ :=
    ge_of_tendsto ((hgT.deriv (Eventually.of_forall g1) hUo).tendsto_at hzU).norm
        (Eventually.of_forall hdG)
  have hopen : IsOpen (g '' U) := by
    rcases (hg.analyticOnNhd hUo).is_constant_or_isOpen hUc.isPreconnected with ⟨a, ha⟩ | h1
    · exfalso
      have : g =ᶠ[𝓝 z] fun _ => a := Filter.eventually_of_mem (hUo.mem_nhds hzU) ha
      rw [this.deriv_eq] at hdg
      simp at hdg; linarith
    · exact h1 U subset_rfl hUo
  have h1 := (hgT.tendsto_at hqU).eventually (hopen.mem_nhds ⟨q, hqU, rfl⟩)
  obtain ⟨j, ⟨x, hx, hxe⟩⟩ := h1.exists
  have h2 : ‖q‖ ≤ 2 + ‖c‖ := isBounded_of_iter (n := 1) one_pos (R := R') fun N => by
    rw [iterate_one, ← g2 j q hqU, ← iterate_add_apply, ← hxe]
    exact hgorb x hx _
  linarith

/--
**Lemma 5.1(c), first part** (Fatou): if `z² + c` has an attracting cycle, every other cycle is
repelling.
-/
theorem repelling {c w z : ℂ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hw : (f c)^[n] w = w)
    (h : ‖m n c w‖ < 1) (hz : (f c)^[p] z = z) (hne : ∀ i : ℕ, (f c)^[i] w ≠ z) :
    1 < ‖m p c z‖ :=
  repellingP hn hp hw (attracts hw h) hz hne

/-! ## 5. The landing point -/

lemma finite_fix {n : ℕ} (hn : 0 < n) (c : ℂ) : {z | (f c)^[n] z = z}.Finite :=
  by
  set P := Near.Q c 0 n - Polynomial.X
  have hP : P ≠ 0 := fun h =>
    by
    have h1 : ∀ z, (f c)^[n] z = z := fun z =>
      by
      have := congrArg (Polynomial.eval z) h
      simp only [P, Polynomial.eval_sub, Near.Q_eval, zero_add, Polynomial.eval_X,
        Polynomial.eval_zero] at this
      exact sub_eq_zero.1 this
    have h2 :=
      periodic_le hn (h1 ((‖c‖ + 4 : ℝ) : ℂ)) (B := ‖c‖ + 3) (by linarith [norm_nonneg c])
        (by linarith)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith
  refine (P.roots.toFinset.finite_toSet).subset fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
    Polynomial.IsRoot, P, Polynomial.eval_sub, Near.Q_eval, zero_add, Polynomial.eval_X]
  exact sub_eq_zero.2 hz

namespace CB
variable {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ}

/-- If the argument tends to the circle, the value tends to the boundary of the basin. -/
lemma lim_frontier (h : CB c n μ φ) {ι : Type*} {l : Filter ι} [l.NeBot] {b : ι → ℂ}
    {b₀ x : ℂ} (hb : Tendsto b l (𝓝 b₀)) (hbm : ∀ᶠ i in l, b i ∈ ball (0 : ℂ) 1)
    (hb₀ : 1 ≤ ‖b₀‖) (hx : Tendsto (fun i => φ (b i)) l (𝓝 x)) :
    x ∈ frontier (φ '' ball 0 1) :=
  by
  rw [h.isOpen_image.frontier_eq]
  refine ⟨mem_closure_of_tendsto hx (hbm.mono fun i hi => ⟨_, hi, rfl⟩), ?_⟩
  rintro ⟨b', hb', rfl⟩
  have h4 : ContinuousAt (invFunOn φ (ball 0 1)) (φ b') :=
    (Chart.hasDerivAt_invFunOn isOpen_ball h.diff h.inj hb' (h.deriv_ne hb')).continuousAt
  have hleft : ∀ z ∈ ball (0 : ℂ) 1, invFunOn φ (ball 0 1) (φ z) = z := fun z hz =>
    h.inj.leftInvOn_invFunOn hz
  have h5 := h4.tendsto.comp hx
  rw [hleft b' hb'] at h5
  have h6 := tendsto_nhds_unique hb (h5.congr' (hbm.mono fun i hi => hleft _ hi))
  rw [mem_ball_zero_iff, ← h6] at hb'
  linarith

/-- the point `1 + i ε w` of the disk -/
noncomputable def pt (ε : ℝ) (w : ℂ) : ℂ := 1 + I * ε * w

lemma pt_mem {ε : ℝ} {w : ℂ} (hε : 0 < ε) (h : ε * ‖w‖ ^ 2 < 2 * w.im) :
    pt ε w ∈ ball (0 : ℂ) 1 :=
  by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply]
  rw [Complex.sq_norm, normSq_apply] at h
  simp only [pt, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_zero, mul_im, one_mul, zero_add, add_im, one_im, zero_sub]
  nlinarith

lemma pt_ev {w₀ : ℂ} (h : 0 < w₀.im) :
    ∃ r > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w ∈ ball w₀ r, pt ε w ∈ ball (0 : ℂ) 1 :=
  by
  refine ⟨w₀.im / 2, by positivity, ?_⟩
  set M := ‖w₀‖ + w₀.im
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < w₀.im / M ^ 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3 w hw
  rw [mem_ball_iff_norm] at hw
  refine pt_mem h3 ?_
  have h4 : ‖w‖ ≤ M := by
    have := norm_add_le (w - w₀) w₀
    rw [sub_add_cancel] at this; simp only [M]; linarith
  have h5 := (abs_le.1 ((abs_im_le_norm _).trans hw.le)).1
  rw [sub_im] at h5
  have h6 : ε * ‖w‖ ^ 2 ≤ ε * M ^ 2 := by have : (0 : ℝ) < ε := h3; gcongr
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

/-- Limits at the boundary point `1` along an ultrafilter. -/
lemma land_ultra (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {ι : Type*}
    {𝒰 : Ultrafilter ι} {ε : ι → ℝ} (hε : Tendsto ε 𝒰 (𝓝[>] 0)) :
    ∃ y,
      (f c)^[n] y = y ∧
        y ∈ frontier (φ '' ball 0 1) ∧
          ∀ (w : ι → ℂ) (w₀ : ℂ),
            0 < w₀.im →
              Tendsto w 𝒰 (𝓝 w₀) → Tendsto (fun i => φ (pt (ε i) (w i))) 𝒰 (𝓝 y) :=
  by
  have hε0 : Tendsto ε 𝒰 (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have hεp : ∀ᶠ i in 𝒰, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hUo := Lin.isOpen_uhp
  have hUc : IsPreconnected Lin.uhp := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨g, hg, hT⟩ :=
    Ident.montel (𝒰 := 𝒰) hUo (F := fun i w => φ (pt (ε i) w)) fun x hx =>
      by
      obtain ⟨r, hr, hr'⟩ := pt_ev hx
      refine
        ⟨r, hr, 2 + ‖c‖,
          (hε.eventually hr').mono fun i hi => ⟨?_, fun w hw => h.norm_le hn hμ (hi w hw)⟩⟩
      exact h.diff.comp (by unfold pt; fun_prop) hi
  have hpt :
    ∀ (w : ι → ℂ) (w₀ : ℂ),
      Tendsto w 𝒰 (𝓝 w₀) → Tendsto (fun i => pt (ε i) (w i)) 𝒰 (𝓝 1) :=
    fun w w₀ hw =>
    by
    have h1 : Tendsto (fun i => ((ε i : ℝ) : ℂ)) 𝒰 (𝓝 0) := by
      have := (continuous_ofReal.tendsto (0 : ℝ)).comp hε0; rwa [ofReal_zero] at this
    have := ((h1.const_mul I).mul hw).const_add 1
    simpa [pt] using this
  have hmem :
    ∀ (w : ι → ℂ) (w₀ : ℂ),
      0 < w₀.im → Tendsto w 𝒰 (𝓝 w₀) → ∀ᶠ i in 𝒰, pt (ε i) (w i) ∈ ball (0 : ℂ) 1 :=
    fun w w₀ h0 hw => by
    obtain ⟨r, hr, hr'⟩ := pt_ev h0
    filter_upwards [hε.eventually hr', hw.eventually (ball_mem_nhds _ hr)] with i h1
      h2 using h1 _ h2
  have hfr : ∀ w ∈ Lin.uhp, g w ∈ frontier (φ '' ball 0 1) := fun w hw =>
    h.lim_frontier (hpt _ w tendsto_const_nhds) (hmem _ w hw tendsto_const_nhds) (by simp)
      (tendsto_eval hUo hT hg hw tendsto_const_nhds)
  have hIm : I ∈ Lin.uhp := by change 0 < I.im; simp
  obtain ⟨y, hy⟩ : ∃ y, ∀ w ∈ Lin.uhp, g w = y :=
    by
    rcases (hg.analyticOnNhd hUo).is_constant_or_isOpen hUc with h1 | h1
    · exact h1
    · exfalso
      have h2 : g '' Lin.uhp ⊆ interior (frontier (φ '' ball 0 1)) :=
        interior_maximal (by rintro _ ⟨w, hw, rfl⟩; exact hfr w hw) (h1 _ subset_rfl hUo)
      rw [← frontier_compl, interior_frontier h.isOpen_image.isClosed_compl] at h2
      exact h2 ⟨I, hIm, rfl⟩
  have hlim :
    ∀ (w : ι → ℂ) (w₀ : ℂ),
      0 < w₀.im → Tendsto w 𝒰 (𝓝 w₀) → Tendsto (fun i => φ (pt (ε i) (w i))) 𝒰 (𝓝 y) :=
    fun w w₀ h0 hw => by
    have := tendsto_eval hUo hT hg h0 hw
    rwa [hy w₀ h0] at this
  refine
    ⟨y, ?_, hy I hIm ▸ hfr I hIm, hlim⟩
      -- the limit is fixed
  have hβ : 0 < bet μ := one_pos.trans (beta_gt hμ)
  set w' : ι → ℂ := fun i => (Bl μ (pt (ε i) I) - 1) / (I * ε i)
  have h1 : Tendsto w' 𝒰 (𝓝 (bet μ * I)) :=
    by
    have h2 := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_Bl_one hμ)
    have h3 : Tendsto (fun i => pt (ε i) I) 𝒰 (𝓝[≠] 1) :=
      by
      refine
        tendsto_nhdsWithin_iff.2 ⟨hpt _ I tendsto_const_nhds, hεp.mono fun i hi h4 => ?_⟩
      have : I * ε i * I = 0 := by
        have h5 : pt (ε i) I = 1 := h4
        unfold pt at h5
        linear_combination h5
      simp [hi.ne'] at this
    refine ((h2.comp h3).mul_const I).congr' (hεp.mono fun i hi => ?_)
    have hi0 : ((ε i : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hi.ne'
    simp only [comp_apply, slope_def_field, Bl_one hμ, w', pt]
    have : (1 : ℂ) + I * ε i * I - 1 = I * ε i * I := by ring
    rw [this]; field_simp
  have h2 := hlim w' _ (by simpa using hβ) h1
  have hFc : Continuous (f c)^[n] := Continuous.iterate (by unfold f; fun_prop) n
  have h3 := (hFc.tendsto y).comp (hlim (fun _ => I) I hIm tendsto_const_nhds)
  refine tendsto_nhds_unique h3 (h2.congr' ?_)
  filter_upwards [hεp, hmem (fun _ => I) I hIm tendsto_const_nhds] with i hi h5
  have hi0 : ((ε i : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hi.ne'
  simp only [comp_apply]
  rw [h.eqn _ h5]
  congr 1
  simp only [w', pt]
  rw [mul_div_cancel₀ _ (mul_ne_zero I_ne_zero hi0)]; ring

/--
**The internal ray of angle `0` lands**, at a fixed point of the return on the boundary of the
basin: `b_0⁻¹(b) → y` as `b → 1` in
sectors. No extension of `b_0⁻¹` to the closed disk is assumed. -/
theorem exists_land (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) :
    ∃ y,
      (f c)^[n] y = y ∧
        y ∈ frontier (φ '' ball 0 1) ∧
          ∀ w₀ : ℂ,
            0 < w₀.im → Tendsto (fun p : ℝ × ℂ => φ (pt p.1 p.2)) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 y) :=
  by
  have hexp : Tendsto (fun s : ℂ => Real.exp s.re) Near.left (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_exp_atBot.comp tendsto_comap,
        Eventually.of_forall fun s => Real.exp_pos _⟩
  have hptI : ∀ ε : ℝ, pt ε I = ((1 - ε : ℝ) : ℂ) := fun ε => by
    simp only [pt]
    push_cast
    linear_combination (ε : ℂ) * I_mul_I
  obtain ⟨y, hyf, hy⟩ :=
    Near.exists_limit (g := fun s => φ (pt (Real.exp s.re) I)) (Λ := 0) (R := 2 + ‖c‖)
      (fun s hs =>
        by
        have h1 : pt (Real.exp s.re) I ∈ ball (0 : ℂ) 1 :=
          by
          have h2 := Real.exp_lt_one_iff.2 hs
          have h3 := Real.exp_pos s.re
          rw [hptI, mem_ball_zero_iff, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)];
          linarith
        exact ContinuousAt.comp (g := φ) (h.da h1).continuousAt (by unfold pt; fun_prop))
      (by
        filter_upwards [Near.left_lt 0] with s hs
        refine h.norm_le hn hμ ?_
        have h2 := Real.exp_lt_one_iff.2 hs
        have h3 := Real.exp_pos s.re
        rw [hptI, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)];
        linarith)
      (finite_fix hn c)
      (fun U z hU hz =>
        by
        obtain ⟨y, h1, -, h3⟩ := h.land_ultra hn hμ (hexp.mono_left hU)
        have := h3 (fun _ => I) I (by simp) tendsto_const_nhds
        rw [tendsto_nhds_unique hz this]; exact h1)
        -- along the radius
  have hrad : Tendsto (fun ε : ℝ => φ (pt ε I)) (𝓝[>] 0) (𝓝 y) :=
    by
    have h1 : Tendsto (fun ε : ℝ => ((Real.log ε : ℝ) : ℂ)) (𝓝[>] 0) Near.left :=
      by
      rw [Near.left, tendsto_comap_iff]
      refine Real.tendsto_log_nhdsGT_zero.congr fun x => by simp
    refine (hy.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [Real.exp_log hε]
  have key :
    ∀ w₀ : ℂ,
      0 < w₀.im → Tendsto (fun p : ℝ × ℂ => φ (pt p.1 p.2)) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 y) :=
    fun w₀ hw₀ => by
    rw [tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    have h1 : Tendsto (fun p : ℝ × ℂ => p.1) 𝒰 (𝓝[>] 0) := tendsto_fst.mono_left h𝒰
    have h2 : Tendsto (fun p : ℝ × ℂ => p.2) 𝒰 (𝓝 w₀) := tendsto_snd.mono_left h𝒰
    obtain ⟨y', -, -, h5⟩ := h.land_ultra hn hμ h1
    have h6 := h5 (fun _ => I) I (by simp) tendsto_const_nhds
    rw [tendsto_nhds_unique (hrad.comp h1) h6]
    exact h5 _ w₀ hw₀ h2
  refine ⟨y, hyf, ?_, key⟩
  set 𝒰 := Ultrafilter.of (𝓝[>] (0 : ℝ))
  obtain ⟨y', -, h4, h5⟩ :=
    h.land_ultra hn hμ (𝒰 := 𝒰) (ε := fun x => x) (Ultrafilter.of_le _)
  have h6 := h5 (fun _ => I) I (by simp) tendsto_const_nhds
  rwa [tendsto_nhds_unique (hrad.mono_left (Ultrafilter.of_le _)) h6]

/-- The landing point is repelling. -/
theorem land_rep (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {y : ℂ} (hy : (f c)^[n] y = y)
    (hyf : y ∈ frontier (φ '' ball 0 1)) : 1 < ‖m n c y‖ := by
  by_contra! hle
  have hmu := h.mult hμ
  have h1 : ∃ i : ℕ, (f c)^[i] (φ 0) = y := by
    by_contra! hcon
    exact absurd (repelling hn hn h.fix (by rwa [hmu]) hy hcon) (not_lt.2 hle)
  obtain ⟨i, hi⟩ := h1
  have h2 : m n c y = μ := by rw [← hi, m_iter h.fix, hmu]
  have h3 := h.fix_attr hμ (frontier_subset_closure hyf) hy (by rwa [h2])
  rw [h.isOpen_image.frontier_eq] at hyf
  exact hyf.2 (h3 ▸ ⟨0, zmem, rfl⟩)

end CB

/-! ## 6. Koenigs' theorem with a parameter -/

/-- the approximations of the inverse of the linearizing coordinate -/
noncomputable def ku (G : ℂ → ℂ → ℂ) (D : ℂ → ℂ) (t : ℂ) : ℕ → ℂ → ℂ
  | 0, w => w
  | j + 1, w => G t (ku G D t j ((D t)⁻¹ * w))

private lemma lipschitz_bound_of_holomorphic_sup
    (e : ℂ → ℂ) {σ B : ℝ}
    (he : DifferentiableOn ℂ e (ball 0 (3 * σ)))
    (hB : ∀ z ∈ ball (0 : ℂ) (3 * σ), ‖e z‖ ≤ B)
    {x y : ℂ} (hx : x ∈ ball (0 : ℂ) σ) (hy : y ∈ ball (0 : ℂ) σ) :
    ‖e x - e y‖ ≤ B / σ * ‖x - y‖ := by
  rw [mem_ball_zero_iff] at hx hy
  have hsub : ball y (2 * σ) ⊆ ball 0 (3 * σ) := fun z hz => by
    rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
    have := norm_add_le (z - y) y
    rw [sub_add_cancel] at this; linarith
  have := Near.osc (he.mono hsub) (fun z hz => hB z (hsub hz)) (z := x) (by
    rw [mem_ball_iff_norm]; exact (norm_sub_le _ _).trans_lt (by linarith))
  calc _ ≤ 2 * B / (2 * σ) * ‖x - y‖ := this
    _ = _ := by rw [mul_div_mul_left _ _ two_ne_zero]

private lemma norm_koenigs_iterate_sub {G : ℂ → ℂ → ℂ} {D : ℂ → ℂ}
    {t : ℂ} {a C K ρ r : ℝ} (ha0 : 0 < a) (hat : a < ‖D t‖) (hai : a⁻¹ < 1)
    (hC : 0 < C) (hK : 0 < K) (hKρ : K * ρ ≤ 1 / 8)
    (hρr : 2 * ρ ≤ r) (hK_definition : K = 4 * C / (1 - a⁻¹))
    (hG2 : ∀ z ∈ ball (0 : ℂ) r, ‖G t z - D t * z‖ ≤ C * ‖z‖ ^ 2)
    (hdiv : ∀ w ∈ ball (0 : ℂ) ρ, ‖(D t)⁻¹ * w‖ ≤ a⁻¹ * ‖w‖ ∧ (D t)⁻¹ * w ∈ ball 0 ρ)
    (j : ℕ) {w : ℂ} (hw : w ∈ ball 0 ρ) :
    ‖ku G D t j w - w‖ ≤ K * ‖w‖ ^ 2 := by
  revert w
  set u := ku G D
  induction j with
  | zero => intro w _; simp only [u, ku, sub_self, norm_zero]; positivity
  | succ j ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := hdiv w hw
    have hDt : D t ≠ 0 := norm_pos_iff.1 (ha0.trans hat)
    set v := (D t)⁻¹ * w
    have hvw : D t * v = w := by simp only [v]; rw [mul_inv_cancel_left₀ hDt]
    have h3 := ih h2
    have hv8 : K * ‖v‖ ^ 2 ≤ 1 / 8 * ‖v‖ := by
      have : ‖v‖ < ρ := by simpa using h2
      have : K * ‖v‖ ≤ K * ρ := by gcongr
      nlinarith [norm_nonneg v]
    have h4 : ‖u t j v‖ ≤ 2 * ‖v‖ := by
      have := norm_add_le (u t j v - v) v
      rw [sub_add_cancel] at this; linarith [norm_nonneg v]
    have h5 : u t j v ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at h2 ⊢; linarith
    have e : u t (j + 1) w - w = (G t (u t j v) - D t * u t j v) + D t * (u t j v - v) := by
      have : u t (j + 1) w = G t (u t j v) := rfl
      rw [this]; linear_combination hvw
    have hDv : ‖D t‖ * ‖v‖ = ‖w‖ := by rw [← norm_mul, hvw]
    rw [e]
    calc _ ≤ C * ‖u t j v‖ ^ 2 + ‖D t‖ * (K * ‖v‖ ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add (hG2 _ h5) ?_)
          rw [norm_mul]; gcongr
      _ ≤ C * (2 * ‖v‖) ^ 2 + ‖D t‖ * (K * ‖v‖ ^ 2) := by gcongr
      _ = 4 * C * ‖v‖ ^ 2 + K * ‖w‖ * ‖v‖ := by rw [← hDv]; ring
      _ ≤ 4 * C * (1 * ‖w‖) ^ 2 + K * ‖w‖ * (a⁻¹ * ‖w‖) := by gcongr; exact h1.trans (by gcongr)
      _ = (4 * C + K * a⁻¹) * ‖w‖ ^ 2 := by ring
      _ = K * ‖w‖ ^ 2 := by
          congr 1
          have : K * (1 - a⁻¹) = 4 * C := by
            rw [hK_definition]
            exact div_mul_cancel₀ _ (sub_pos.mpr hai).ne'
          linarith

private lemma norm_le_double_of_quadratic_error {p w : ℂ} {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ : ‖w‖ ≤ ρ) (hKρ : K * ρ ≤ 1 / 8)
    (h : ‖p - w‖ ≤ K * ‖w‖ ^ 2) : ‖p‖ ≤ 2 * ‖w‖ := by
  have h1 := (mul_le_mul_of_nonneg_left hρ hK).trans hKρ
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have h3 := norm_le_norm_add_norm_sub' p w
  nlinarith only [h, h2, h3, norm_nonneg w]

/-- a map with a quadratic error from the identity near `0` has the derivative `1` at `0` -/
private lemma hasDerivAt_one_of_quadratic_error {g : ℂ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (h0 : g 0 = 0) (h : ∀ w ∈ ball (0 : ℂ) ρ, ‖g w - w‖ ≤ K * ‖w‖ ^ 2) : HasDerivAt g 1 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℂ => ‖h‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
    rw [zero_add, h0, sub_zero, smul_eq_mul, mul_one, Real.norm_of_nonneg (by positivity)]
    exact h w hw
  · exact Asymptotics.isLittleO_norm_pow_id one_lt_two

/-- **Koenigs' theorem with a parameter.** `G t` has the repelling fixed point `0` with multiplier
`D t`. Near `t₀` there are parametrizations
`χ t` with `G t (χ t w) = χ t (D t w)` on one disk, jointly continuous, and as close to the
identity as a contraction factor `1/4` says. -/
theorem koenigs_param {G : ℂ → ℂ → ℂ} {D : ℂ → ℂ} {t₀ : ℂ} {r s₀ M : ℝ} (hr : 0 < r) (hs₀ : 0 <
    s₀) (hd : ∀ t ∈ ball t₀ s₀, DifferentiableOn ℂ (G t) (ball 0 r)) (hM : ∀ t ∈ ball t₀ s₀, ∀ z ∈
    ball (0 : ℂ) r, ‖G t z‖ ≤ M) (hc : ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2) (ball t₀ s₀ ×ˢ
    ball 0 r)) (h0 : ∀ t ∈ ball t₀ s₀, G t 0 = 0) (hD : ∀ t ∈ ball t₀ s₀, HasDerivAt (G t) (D t)
    0) (hDc : ContinuousOn D (ball t₀ s₀)) (hD1 : 1 < ‖D t₀‖) : ∃ (s ρ : ℝ) (χ : ℂ → ℂ → ℂ), 0 < s
    ∧ s ≤ s₀ ∧ 0 < ρ ∧ ContinuousOn (fun p : ℂ × ℂ => χ p.1 p.2) (ball t₀ s ×ˢ ball 0 ρ) ∧ ∀ t ∈
    ball t₀ s, 1 < ‖D t‖ ∧ DifferentiableOn ℂ (χ t) (ball 0 ρ) ∧ χ t 0 = 0 ∧ HasDerivAt (χ t) 1 0
    ∧ (∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ, ‖χ t x - χ t y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖) ∧
    (∀ w ∈ ball (0 : ℂ) ρ, χ t w ∈ ball (0 : ℂ) r) ∧ ∀ w ∈ ball (0 : ℂ) ρ, D t * w ∈ ball (0 : ℂ)
    ρ → G t (χ t w) = χ t (D t * w) := by
  have ht₀ : t₀ ∈ ball t₀ s₀ := mem_ball_self hs₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀ 0 (mem_ball_self hr))
  obtain ⟨C, hC, HC⟩ := taylor hr hM0
  obtain ⟨a, ha1, ha2⟩ := exists_between hD1
  have ha0 : 0 < a := by linarith
  have hai : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
  have hai0 : 0 < a⁻¹ := inv_pos.2 ha0
  obtain ⟨s, hs, hss, hsa⟩ : ∃ s > 0, s ≤ s₀ ∧ ∀ t ∈ ball t₀ s, a < ‖D t‖ := by
    have h1 := ((hDc.continuousAt (isOpen_ball.mem_nhds ht₀)).norm).eventually (lt_mem_nhds ha2)
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨min s s₀, lt_min hs hs₀, min_le_right _ _, fun t ht => h2 t (ball_subset_ball
        (min_le_left _ _) ht)⟩
  set K := 4 * C / (1 - a⁻¹)
  have h1a : 0 < 1 - a⁻¹ := by linarith
  have hK : 0 < K := by positivity
  set σ := min (r / 3) ((1 - a⁻¹) / (18 * C))
  have hσ : 0 < σ := by positivity
  set ρ := min (σ / 2) (1 / (12 * K))
  have hρ : 0 < ρ := by positivity
  have hρσ : 2 * ρ ≤ σ := by have := min_le_left (σ / 2) (1 / (12 * K)); simp only [ρ]; linarith
  have hKρ' : K * ρ ≤ 1 / 12 := by
    calc _ ≤ K * (1 / (12 * K)) := by gcongr; exact min_le_right _ _
      _ = 1 / 12 := by field_simp
  have hKρ : K * ρ ≤ 1 / 8 := by linarith
  have hσr : 3 * σ ≤ r := by linarith only [show σ ≤ r / 3 from min_le_left _ _]
  have hσC : 9 * C * σ ≤ (1 - a⁻¹) / 2 := by
    calc _ ≤ 9 * C * ((1 - a⁻¹) / (18 * C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  set q := (1 + a⁻¹) / 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by simp only [q]; linarith
  have hG2 : ∀ t ∈ ball t₀ s, ∀ z ∈ ball (0 : ℂ) r, ‖G t z - D t * z‖ ≤ C * ‖z‖ ^ 2 :=
      fun t ht z hz => by
    have ht' := ball_subset_ball hss ht
    obtain ⟨b, -, -, h, -⟩ := HC (G t) (hd t ht') (hM t ht')
    have := h z hz
    rwa [h0 t ht', (hD t ht').deriv, zero_add] at this
  have hG3 : ∀ t ∈ ball t₀ s, ∀ x ∈ ball (0 : ℂ) σ, ∀ y ∈ ball (0 : ℂ) σ,
      ‖(G t x - D t * x) - (G t y - D t * y)‖ ≤ (1 - a⁻¹) / 2 * ‖x - y‖ := fun t ht x hx y hy => by
    have hsub : ball (0 : ℂ) (3 * σ) ⊆ ball 0 r := ball_subset_ball hσr
    refine (lipschitz_bound_of_holomorphic_sup (fun z => G t z - D t * z) (B := C * (3 * σ) ^ 2)
      (((hd t (ball_subset_ball hss ht)).mono hsub).sub (by fun_prop)) (fun z hz => ?_)
          hx hy).trans ?_
    · refine (hG2 t ht z (hsub hz)).trans ?_
      gcongr; exact (mem_ball_zero_iff.1 hz).le
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc C * (3 * σ) ^ 2 / σ = 9 * C * σ := by field_simp; ring
        _ ≤ _ := hσC
  have hdiv : ∀ t ∈ ball t₀ s, ∀ w ∈ ball (0 : ℂ) ρ, ‖(D t)⁻¹ * w‖ ≤ a⁻¹ * ‖w‖ ∧ (D t)⁻¹ * w ∈
      ball (0 : ℂ) ρ := fun t ht w hw => by
    have h1 : ‖(D t)⁻¹ * w‖ ≤ a⁻¹ * ‖w‖ := by rw [norm_mul, norm_inv]; gcongr; exact (hsa t ht).le
    refine ⟨h1, ?_⟩
    rw [mem_ball_zero_iff] at hw ⊢
    exact (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hai.le)).trans_lt hw
  set u := ku G D
  have ua : ∀ t ∈ ball t₀ s, ∀ j, ∀ w ∈ ball (0 : ℂ) ρ, ‖u t j w - w‖ ≤ K * ‖w‖ ^ 2 :=
    fun t ht j w hw => norm_koenigs_iterate_sub ha0 (hsa t ht) hai (zero_lt_one.trans_le hC) hK hKρ
      (hρσ.trans (by linarith)) rfl (hG2 t ht) (hdiv t ht) j hw
  have ub : ∀ t ∈ ball t₀ s, ∀ j, ∀ w ∈ ball (0 : ℂ) ρ, ‖u t j w‖ ≤ 2 * ‖w‖ ∧ u t j w ∈ ball (0 :
      ℂ) σ := fun t ht j w hw => by
    rw [mem_ball_zero_iff] at hw
    have h4 := norm_le_double_of_quadratic_error hK.le hw.le hKρ
      (ua t ht j w (mem_ball_zero_iff.2 hw))
    exact ⟨h4, mem_ball_zero_iff.2 (by linarith only [h4, hw, hρσ])⟩
  -- (b)
  have uc : ∀ t ∈ ball t₀ s, ∀ j, ∀ w ∈ ball (0 : ℂ) ρ, ‖u t (j + 1) w - u t j w‖ ≤ K * q ^ j *
      ‖w‖ ^ 2 := by
    intro t ht j
    induction j with
    | zero => intro w hw; simpa [u, ku] using ua t ht 1 w hw
    | succ j ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := hdiv t ht w hw
      have hDt : D t ≠ 0 := norm_pos_iff.1 (ha0.trans (hsa t ht))
      set v := (D t)⁻¹ * w
      have hvw : D t * v = w := by simp only [v]; rw [mul_inv_cancel_left₀ hDt]
      have hDv : ‖D t‖ * ‖v‖ = ‖w‖ := by rw [← norm_mul, hvw]
      have h3 := ih v h2
      set x := u t (j + 1) v
      set y := u t j v
      have h4 := hG3 t ht x (ub t ht _ v h2).2 y (ub t ht _ v h2).2
      have e : u t (j + 1 + 1) w - u t (j + 1) w = ((G t x - D t * x) - (G t y - D t * y))
          + D t * (x - y) := by
        have e1 : u t (j + 1 + 1) w = G t x := rfl
        have e2 : u t (j + 1) w = G t y := rfl
        rw [e1, e2]; ring
      have h5 : ‖v‖ ≤ ‖w‖ := h1.trans (mul_le_of_le_one_left (norm_nonneg _) hai.le)
      rw [e]
      calc _ ≤ (1 - a⁻¹) / 2 * ‖x - y‖ + ‖D t‖ * ‖x - y‖ := (norm_add_le _ _).trans (add_le_add h4
          (norm_mul _ _).le)
        _ ≤ (1 - a⁻¹) / 2 * (K * q ^ j * ‖v‖ ^ 2) + ‖D t‖ * (K * q ^ j * ‖v‖ ^ 2) := by gcongr
        _ = K * q ^ j * ((1 - a⁻¹) / 2 * ‖v‖ ^ 2 + ‖w‖ * ‖v‖) := by rw [← hDv]; ring
        _ ≤ K * q ^ j * ((1 - a⁻¹) / 2 * ‖w‖ ^ 2 + ‖w‖ * (a⁻¹ * ‖w‖)) := by gcongr
        _ = _ := by simp only [q]; ring
  have uct : ∀ j, ContinuousOn (fun p : ℂ × ℂ => u p.1 j p.2) (ball t₀ s ×ˢ ball 0 ρ) := by
    intro j
    induction j with
    | zero => exact continuousOn_snd
    | succ j ih =>
      have h1 : ContinuousOn (fun p : ℂ × ℂ => (p.1, (D p.1)⁻¹ * p.2)) (ball t₀ s ×ˢ ball 0 ρ) := by
        refine continuousOn_fst.prodMk (ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun p hp => ?_)
            continuousOn_snd)
        · exact (hDc.mono (ball_subset_ball hss)).comp continuousOn_fst fun p hp => hp.1
        · exact norm_pos_iff.1 (ha0.trans (hsa _ hp.1))
      have h2 := ih.comp h1 fun p hp => ⟨hp.1, (hdiv p.1 hp.1 p.2 hp.2).2⟩
      exact hc.comp (continuousOn_fst.prodMk h2) fun p hp =>
        ⟨ball_subset_ball hss hp.1, ball_subset_ball (by linarith) (ub p.1 hp.1 j _ (hdiv p.1 hp.1
            p.2 hp.2).2).2⟩
  have ud : ∀ t ∈ ball t₀ s, ∀ j, DifferentiableOn ℂ (u t j) (ball 0 ρ) := by
    intro t ht j
    induction j with
    | zero => exact differentiableOn_id
    | succ j ih =>
      have h2 : DifferentiableOn ℂ (fun w => u t j ((D t)⁻¹ * w)) (ball 0 ρ) :=
        ih.comp (by fun_prop) fun w hw => (hdiv t ht w hw).2
      exact (hd t (ball_subset_ball hss ht)).comp h2 fun w hw =>
        ball_subset_ball (by linarith) (ub t ht j _ (hdiv t ht w hw).2).2
  -- the limit
  have hlim : ∀ p : ℂ × ℂ, ∃ x, p ∈ ball t₀ s ×ˢ ball (0 : ℂ) ρ → Tendsto (fun j => u p.1 j p.2)
      atTop (𝓝 x) := fun p => by
    by_cases hp : p ∈ ball t₀ s ×ˢ ball (0 : ℂ) ρ
    · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f :=
        fun j => u p.1 j p.2) q (K * ‖p.2‖ ^ 2) hq1
        fun j => by rw [dist_comm, dist_eq_norm]; exact (uc p.1 hp.1 j p.2 hp.2).trans (by
            apply le_of_eq; ring))
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose X hX using hlim
  have hunif : TendstoUniformlyOn (fun j (p : ℂ × ℂ) => u p.1 j p.2) X atTop (ball t₀ s ×ˢ ball (0
      : ℂ) ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun j : ℕ => K * ρ ^ 2 * q ^ j / (1 - q)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (K * ρ ^ 2)).div_const
          (1 - q)
      simpa using this
    filter_upwards [h1.eventually_lt_const hε] with j hj p hp
    rw [dist_comm]
    refine lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (f := fun j => u p.1 j p.2) q (K * ρ
      ^ 2) hq1 (fun j => ?_) (hX p hp) j) hj
    rw [dist_comm, dist_eq_norm]
    refine (uc p.1 hp.1 j p.2 hp.2).trans ?_
    have : ‖p.2‖ ≤ ρ := by have := hp.2; rw [mem_ball_zero_iff] at this; exact this.le
    calc _ ≤ K * q ^ j * ρ ^ 2 := by gcongr
      _ = _ := by ring
  set χ : ℂ → ℂ → ℂ := fun t w => X (t, w)
  have hχ : ∀ t ∈ ball t₀ s, ∀ w ∈ ball (0 : ℂ) ρ, Tendsto (fun j => u t j w) atTop (𝓝 (χ t w)) :=
      fun t ht w hw => hX (t, w) ⟨ht, hw⟩
  have χa : ∀ t ∈ ball t₀ s, ∀ w ∈ ball (0 : ℂ) ρ, ‖χ t w - w‖ ≤ K * ‖w‖ ^ 2 := fun t ht w hw =>
    le_of_tendsto ((hχ t ht w hw).sub_const w).norm (Eventually.of_forall fun j => ua t ht j w hw)
  have χd : ∀ t ∈ ball t₀ s, DifferentiableOn ℂ (χ t) (ball 0 ρ) := fun t ht => by
    have h1 : TendstoUniformlyOn (fun j w => u t j w) (χ t) atTop (ball (0 : ℂ) ρ) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      exact fun ε hε => (hunif ε hε).mono fun j hj w hw => hj (t, w) ⟨ht, hw⟩
    exact h1.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall (ud t ht)) isOpen_ball
  have χr : ∀ t ∈ ball t₀ s, ∀ w ∈ ball (0 : ℂ) ρ, χ t w ∈ ball (0 : ℂ) r := fun t ht w hw => by
    have hw' := mem_ball_zero_iff.1 hw
    have h4 := norm_le_double_of_quadratic_error hK.le hw'.le hKρ (χa t ht w hw)
    exact mem_ball_zero_iff.2 (by linarith only [h4, hw', hρσ, hσr, hσ])
  have χe : ∀ t ∈ ball t₀ s, ∀ w ∈ ball (0 : ℂ) ρ, D t * w ∈ ball (0 : ℂ) ρ → G t (χ t w) =
      χ t (D t * w) := fun t ht w hw hw' => by
    have hDt : D t ≠ 0 := norm_pos_iff.1 (ha0.trans (hsa t ht))
    have h1 := (hχ t ht _ hw').comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun j => G t (u t j w)) atTop (𝓝 (G t (χ t w))) := ((hd t (ball_subset_ball
      hss ht)).differentiableAt (isOpen_ball.mem_nhds (χr t ht w hw))).continuousAt.tendsto.comp
      (hχ t ht w hw)
    refine tendsto_nhds_unique h2 (h1.congr fun j => ?_)
    change G t (ku G D t j ((D t)⁻¹ * (D t * w))) = _
    rw [inv_mul_cancel_left₀ hDt]
  -- smaller disk
  have hρ3 : ball (0 : ℂ) (ρ / 3) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  refine ⟨s, ρ / 3, χ, hs, hss, by positivity, (hunif.continuousOn (Frequently.of_forall
    uct)).mono (prod_mono subset_rfl hρ3), fun t ht => ⟨ha1.trans (hsa t ht), (χd t ht).mono hρ3,
    ?_, ?_, ?_, fun w hw => χr t ht w (hρ3 hw), fun w hw hw' => χe t ht w (hρ3 hw) (hρ3 hw')⟩⟩
  · have := χa t ht 0 (mem_ball_self hρ); simpa using this
  · have h1 : χ t 0 = 0 := by have := χa t ht 0 (mem_ball_self hρ); simpa using this
    exact hasDerivAt_one_of_quadratic_error hρ h1 (χa t ht)
  · intro x hx y hy
    have := lipschitz_bound_of_holomorphic_sup (fun w => χ t w - w) (B := K * ρ ^ 2) (((χd t
      ht).sub differentiableOn_id).mono (ball_subset_ball (by linarith))) (fun z hz => ?_) hx hy
    · have e : χ t x - χ t y - (x - y) = χ t x - x - (χ t y - y) := by ring
      rw [e]
      refine this.trans ?_
      have h1 : K * ρ ^ 2 / (ρ / 3) = 3 * (K * ρ) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · have hz' : z ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) hz
      refine (χa t ht z hz').trans ?_
      gcongr; exact (mem_ball_zero_iff.1 hz').le


/-- `koenigs_param` with hypotheses near one point. -/
theorem koenigs_param' {G : ℂ → ℂ → ℂ} {D : ℂ → ℂ} {t₀ : ℂ}
    (hc :
      ∀ᶠ p : ℂ × ℂ in 𝓝 (t₀, 0),
        ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) p ∧ DifferentiableAt ℂ (G p.1) p.2)
    (hD : ∀ᶠ t in 𝓝 t₀, G t 0 = 0 ∧ HasDerivAt (G t) (D t) 0 ∧ ContinuousAt D t)
    (hD1 : 1 < ‖D t₀‖) {V : Set ℂ} (hV : V ∈ 𝓝 t₀) :
    ∃ (s ρ : ℝ) (χ : ℂ → ℂ → ℂ),
      0 < s ∧
        ball t₀ s ⊆ V ∧
          0 < ρ ∧
            ContinuousOn (fun p : ℂ × ℂ => χ p.1 p.2) (ball t₀ s ×ˢ ball 0 ρ) ∧
              ∀ t ∈ ball t₀ s,
                1 < ‖D t‖ ∧
                  DifferentiableOn ℂ (χ t) (ball 0 ρ) ∧
                    χ t 0 = 0 ∧
                      HasDerivAt (χ t) 1 0 ∧
                        (∀ x ∈ ball (0 : ℂ) ρ,
                            ∀ y ∈ ball (0 : ℂ) ρ,
                              ‖χ t x - χ t y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖) ∧
                          ∀ w ∈ ball (0 : ℂ) ρ,
                            D t * w ∈ ball (0 : ℂ) ρ → G t (χ t w) = χ t (D t * w) :=
  by
  have hb := hc.self_of_nhds.1.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, H⟩ :=
    Metric.eventually_nhds_iff_ball.1
      ((hc.and hb).and ((continuous_fst.tendsto (t₀, (0 : ℂ))).eventually (hD.and hV)))
  have hmem : ∀ t ∈ ball t₀ r, ∀ z ∈ ball (0 : ℂ) r, (t, z) ∈ ball (t₀, (0 : ℂ)) r :=
    fun t ht z hz => by rw [← ball_prod_same]; exact ⟨ht, hz⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  obtain ⟨s, ρ, χ, hs, hsr, hρ, h1, h2⟩ :=
    koenigs_param (G := G) (D := D) (t₀ := t₀) (r := r) (s₀ := r) (M := ‖G t₀ 0‖ + 1) hr hr
      (fun t ht z hz => (H _ (hmem t ht z hz)).1.1.2.differentiableWithinAt)
      (fun t ht z hz => (H _ (hmem t ht z hz)).1.2.le)
      (fun p hp => (H _ (hmem p.1 hp.1 p.2 hp.2)).1.1.1.continuousWithinAt)
      (fun t ht => (H _ (hmem t ht 0 h0)).2.1.1)
      (fun t ht => (H _ (hmem t ht 0 h0)).2.1.2.1)
      (fun t ht => (H _ (hmem t ht 0 h0)).2.1.2.2.continuousWithinAt) hD1
  refine
    ⟨s, ρ, χ, hs, fun t ht => (H _ (hmem t (ball_subset_ball hsr ht) 0 h0)).2.2, hρ, h1,
      fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := h2 t ht
  exact ⟨a1, a2, a3, a4, a5, a7⟩

lemma inj_of_close {χ : ℂ → ℂ} {ρ : ℝ}
    (h :
      ∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ, ‖χ x - χ y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖)
    {x y : ℂ} (hx : x ∈ ball (0 : ℂ) ρ) (hy : y ∈ ball (0 : ℂ) ρ) :
    ‖x - y‖ ≤ 2 * ‖χ x - χ y‖ := by
  have h1 := h x hx y hy
  have h2 := norm_sub_norm_le (x - y) (χ x - χ y)
  rw [norm_sub_rev (x - y)] at h2
  linarith [norm_nonneg (x - y)]

/-! ## 7. The boundary coordinate of the Blaschke product -/

lemma bet_gt {μ : ℂ} (hμ : ‖μ‖ < 1) : 1 < bet μ := beta_gt hμ

lemma continuousAt_bet {μ : ℂ} (hμ : ‖μ‖ < 1) : ContinuousAt bet μ := by
  have h1 : ContinuousAt (fun μ : ℂ => ‖1 - μ‖ ^ 2) μ := by fun_prop
  have h2 : ContinuousAt (fun μ : ℂ => 1 - ‖μ‖ ^ 2) μ := by fun_prop
  exact continuousAt_const.add (h1.div h2 (one_sub_pos hμ).ne')

/--
`Φ` is the inverse of a linearizing coordinate of `B` at its fixed point `1` that takes the inside
of the circle to the upper
half-plane: `Φ(β u) = B(Φ(u))`, normalized by `Φ'(0) = i`. -/
structure PhiG (μ : ℂ) (ρ : ℝ) (Φ : ℂ → ℂ) : Prop where
  pos : 0 < ρ
  diff : DifferentiableOn ℂ Φ (ball 0 ρ)
  inj : InjOn Φ (ball 0 ρ)
  zero : Φ 0 = 1
  der : HasDerivAt Φ I 0
  maps : ∀ u ∈ ball (0 : ℂ) ρ, 0 < u.im → Φ u ∈ ball (0 : ℂ) 1
  eqn : ∀ u ∈ ball (0 : ℂ) ρ, bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (Φ u) = Φ (bet μ * u)

lemma tendsto_quot {χ : ℂ → ℂ} {d : ℂ} (h : HasDerivAt χ d 0) (h0 : χ 0 = 0) {ι : Type*}
    {l : Filter ι} {t : ι → ℂ} (ht : Tendsto t l (𝓝 0)) (htn : ∀ᶠ i in l, t i ≠ 0) (w : ℂ) :
    Tendsto (fun i => χ (t i * w) / t i) l (𝓝 (d * w)) :=
  by
  have h1 : HasDerivAt (fun x => χ (x * w)) (d * w) 0 :=
    by
    have h2 : HasDerivAt (fun x : ℂ => x * w) w 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).mul_const w
    exact h.comp_of_eq 0 h2 (by simp)
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).comp (tendsto_nhdsWithin_iff.2 ⟨ht, htn⟩)
  refine h2.congr fun i => ?_
  simp [slope_def_field, h0]

/-- `B` in the coordinate `u`, `b = 1 + i u` -/
noncomputable def BG (μ u : ℂ) : ℂ := (Bl μ (1 + I * u) - 1) / I

lemma BG_eq (μ u : ℂ) : Bl μ (1 + I * u) = 1 + I * BG μ u := by
  simp only [BG]; rw [mul_div_cancel₀ _ I_ne_zero]; ring

lemma BG_reg {μ₀ : ℂ} (hμ₀ : ‖μ₀‖ < 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, 0),
      ContinuousAt (fun p : ℂ × ℂ => BG p.1 p.2) p ∧ DifferentiableAt ℂ (BG p.1) p.2 :=
  by
  have hden :
    Continuous fun p : ℂ × ℂ => (1 - conj p.1) + conj p.1 * (1 - p.1) * (1 + I * p.2) := by
    fun_prop
  have hnum :
    Continuous fun p : ℂ × ℂ =>
      (1 + I * p.2) * ((1 - p.1) * (1 + I * p.2) + p.1 * (1 - conj p.1)) :=
    by fun_prop
  have hden0 : (1 - conj μ₀) + conj μ₀ * (1 - μ₀) * (1 + I * 0) ≠ 0 :=
    by
    have := Bl_den_ne hμ₀ (b := 1) (by simp)
    simpa using this
  filter_upwards [hden.continuousAt.eventually_ne hden0] with p hp
  have hd1 :
    DifferentiableAt ℂ
      (fun u : ℂ => (1 + I * u) * ((1 - p.1) * (1 + I * u) + p.1 * (1 - conj p.1))) p.2 :=
    by fun_prop
  have hd2 :
    DifferentiableAt ℂ (fun u : ℂ => (1 - conj p.1) + conj p.1 * (1 - p.1) * (1 + I * u))
      p.2 :=
    by fun_prop
  exact
    ⟨((hnum.continuousAt.div hden.continuousAt hp).sub continuousAt_const).div_const _,
      ((hd1.fun_div hd2 hp).sub_const _).div_const _⟩

lemma BG_deriv {μ : ℂ} (hμ : ‖μ‖ < 1) : BG μ 0 = 0 ∧ HasDerivAt (BG μ) (bet μ) 0 := by
  refine ⟨by simp [BG, Bl_one hμ], ?_⟩
  have h3 : HasDerivAt (fun u : ℂ => 1 + I * u) I 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul I).const_add 1
  have h4 := (((hasDerivAt_Bl_one hμ).comp_of_eq 0 h3 (by simp)).sub_const 1).div_const I
  exact h4.congr_deriv (mul_div_cancel_right₀ _ I_ne_zero)

/-- the upper half-disk goes into the disk -/
lemma maps_aux {μ : ℂ} (hμ' : ‖μ‖ < 1) {χ : ℂ → ℂ} {ρ : ℝ} (a3 : χ 0 = 0)
    (a4 : HasDerivAt χ 1 0)
    (heq :
      ∀ u ∈ ball (0 : ℂ) ρ,
        bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (1 + I * χ u) = 1 + I * χ (bet μ * u))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) ρ) (hui : 0 < u.im) : 1 + I * χ u ∈ ball (0 : ℂ) 1 :=
  by
  have hβ := bet_gt hμ'
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  have hle : ∀ j : ℕ, (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u ∈ ball (0 : ℂ) ρ := fun j =>
    by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact
      (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ.le))).trans_lt
        hu
  have ht : Tendsto (fun j : ℕ => (bet μ)⁻¹ ^ j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hβ),
        Eventually.of_forall fun j => by change 0 < (bet μ)⁻¹ ^ j; positivity⟩
  have htc : Tendsto (fun j : ℕ => (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto (0 : ℝ)).comp (ht.mono_right nhdsWithin_le_nhds);
    rwa [ofReal_zero] at this
  have h3 :=
    tendsto_quot a4 a3 htc
      (Eventually.of_forall fun j => by refine ofReal_ne_zero.2 ?_; positivity) u
  rw [one_mul] at h3
  obtain ⟨r, hr, hr'⟩ := CB.pt_ev hui
  obtain ⟨j, hj, hj'⟩ :=
    ((ht.eventually hr').and (h3.eventually (ball_mem_nhds _ hr))).exists
  have h4 := hj _ hj'
  have h5 :
    CB.pt ((bet μ)⁻¹ ^ j) (χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) / (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) =
      1 + I * χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) :=
    by
    have : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by refine ofReal_ne_zero.2 ?_; positivity
    rw [CB.pt, mul_assoc, mul_div_cancel₀ _ this]
  rw [h5] at h4
  have h6 : ∀ i ≤ j, 1 + I * χ ((((bet μ)⁻¹ ^ (j - i) : ℝ) : ℂ) * u) ∈ ball (0 : ℂ) 1 :=
    by
    intro i
    induction i with
    | zero => intro _; simpa using h4
    | succ i ih =>
      intro hi
      have h7 := Bl_mem hμ' (ih (by omega))
      have h8 :
        (bet μ : ℂ) * ((((bet μ)⁻¹ ^ (j - i) : ℝ) : ℂ) * u) =
          (((bet μ)⁻¹ ^ (j - (i + 1)) : ℝ) : ℂ) * u :=
        by
        rw [← mul_assoc, ← ofReal_mul, show j - i = (j - (i + 1)) + 1 by omega, pow_succ']
        congr 2; field_simp
      rw [heq _ (hle _) (by rw [h8]; exact hle _), h8] at h7
      exact h7
  have := h6 j le_rfl
  simpa using this

lemma PhiG_of {μ : ℂ} (hμ' : ‖μ‖ < 1) {χ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (a2 : DifferentiableOn ℂ χ (ball 0 ρ)) (a3 : χ 0 = 0) (a4 : HasDerivAt χ 1 0)
    (a5 :
      ∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ, ‖χ x - χ y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖)
    (a7 : ∀ w ∈ ball (0 : ℂ) ρ, bet μ * w ∈ ball (0 : ℂ) ρ → BG μ (χ w) = χ (bet μ * w)) :
    PhiG μ ρ (fun u => 1 + I * χ u) :=
  by
  have heq :
    ∀ u ∈ ball (0 : ℂ) ρ,
      bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (1 + I * χ u) = 1 + I * χ (bet μ * u) :=
    fun u hu hu' => by rw [BG_eq, a7 u hu hu']
  constructor
  · exact hρ
  · exact (a2.const_mul I).const_add 1
  · intro x hx y hy e
    have e' : χ x = χ y := mul_left_cancel₀ I_ne_zero (add_left_cancel e)
    have := inj_of_close a5 hx hy
    rw [e', sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · simp [a3]
  · have := (a4.const_mul I).const_add 1
    rwa [mul_one] at this
  · exact fun u hu hui => maps_aux hμ' a3 a4 heq hu hui
  · exact heq

lemma exists_PhiG {μ₀ : ℂ} (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) {V : Set ℂ} (hV : V ∈ 𝓝 μ₀) :
    ∃ (s ρ : ℝ) (Φ : ℂ → ℂ → ℂ),
      0 < s ∧
        ball μ₀ s ⊆ V ∩ ball 0 1 ∧
          0 < ρ ∧
            ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ) ∧
              ∀ μ ∈ ball μ₀ s, PhiG μ ρ (Φ μ) :=
  by
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hD :
    ∀ᶠ t in 𝓝 μ₀,
      BG t 0 = 0 ∧
        HasDerivAt (BG t) ((fun μ => (bet μ : ℂ)) t) 0 ∧
          ContinuousAt (fun μ => (bet μ : ℂ)) t :=
    by
    filter_upwards [isOpen_ball.mem_nhds hμ₀] with μ hμ
    have hμ' : ‖μ‖ < 1 := by simpa using hμ
    exact
      ⟨(BG_deriv hμ').1, (BG_deriv hμ').2,
        continuous_ofReal.continuousAt.comp (continuousAt_bet hμ')⟩
  have hD1 : 1 < ‖(fun μ => (bet μ : ℂ)) μ₀‖ :=
    by
    have h1 := bet_gt hμn
    have h2 : ‖(bet μ₀ : ℂ)‖ = bet μ₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [h2]; exact h1
  obtain ⟨s, ρ, χ, hs, hsV, hρ, h1, h2⟩ :=
    koenigs_param' (BG_reg hμn) hD hD1 (inter_mem hV (isOpen_ball.mem_nhds hμ₀))
  have hc : ContinuousOn (fun p : ℂ × ℂ => 1 + I * χ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ) :=
    continuousOn_const.add (continuousOn_const.mul h1)
  refine ⟨s, ρ, fun μ u => 1 + I * χ μ u, hs, hsV, hρ, hc, fun μ hμ => ?_⟩
  obtain ⟨-, a2, a3, a4, a5, a7⟩ := h2 μ hμ
  have hμ' : ‖μ‖ < 1 := by simpa using (hsV hμ).2
  exact PhiG_of hμ' hρ a2 a3 a4 a5 a7

/-- The coordinate is unique. -/
lemma PhiG.unique {μ : ℂ} (hμ : ‖μ‖ < 1) {ρ ρ' : ℝ} {Φ Φ' : ℂ → ℂ} (h : PhiG μ ρ Φ)
    (h' : PhiG μ ρ' Φ') : ∀ᶠ u in 𝓝 (0 : ℂ), Φ u = Φ' u :=
  by
  have hβ := bet_gt hμ
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  obtain ⟨g, g1, g2, g3, g4, g5⟩ :=
    Lin.exists_local_inverse (h'.diff.analyticAt (ball_mem_nhds _ h'.pos)) h'.zero h'.der
      I_ne_zero
  have hΦ : Tendsto Φ (𝓝 0) (𝓝 1) := by have := h.der.continuousAt.tendsto; rwa [h.zero] at this
  set χ : ℂ → ℂ := fun u => g (Φ u)
  have hχd : HasDerivAt χ 1 0 :=
    by
    have := g3.comp_of_eq 0 h.der h.zero.symm
    exact this.congr_deriv (inv_mul_cancel₀ I_ne_zero)
  have hχ0 : χ 0 = 0 := by simp only [χ]; rw [h.zero, g2]
  have hχt : Tendsto χ (𝓝 0) (𝓝 0) := by have := hχd.continuousAt.tendsto; rwa [hχ0] at this
  have hbt :
    ∀ {q : ℂ → ℂ},
      Tendsto q (𝓝 0) (𝓝 0) → Tendsto (fun u => (bet μ : ℂ) * q u) (𝓝 0) (𝓝 0) :=
    fun {q} hq => by simpa using hq.const_mul (bet μ : ℂ)
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), χ (bet μ * u) = bet μ * χ u ∧ Φ' (χ u) = Φ u :=
    by
    filter_upwards [ball_mem_nhds _ h.pos,
      (hbt tendsto_id).eventually (ball_mem_nhds _ h.pos), hΦ.eventually g5,
      hχt.eventually (ball_mem_nhds _ h'.pos),
      (hbt hχt).eventually (ball_mem_nhds _ h'.pos), (hbt hχt).eventually g4] with u a1 a2
      a3 a4 a5 a6
    refine ⟨?_, a3⟩
    have b1 : Φ (bet μ * u) = Φ' (bet μ * χ u) := by
      rw [← h.eqn u a1 a2, ← a3, h'.eqn _ a4 a5]
    change g (Φ (bet μ * u)) = _
    rw [b1, a6]
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [ball_mem_nhds _ hr] with u hu
  have hle : ∀ j : ℕ, (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u ∈ ball (0 : ℂ) r := fun j =>
    by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact
      (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ.le))).trans_lt
        hu
  have hq : ∀ j : ℕ, χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) / (((bet μ)⁻¹ ^ j : ℝ) : ℂ) = χ u :=
    by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      have h8 :
        (bet μ : ℂ) * ((((bet μ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * u) =
          (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u :=
        by
        rw [← mul_assoc, ← ofReal_mul, pow_succ']
        congr 2; field_simp
      have h9 := (H _ (hle (j + 1))).1
      rw [h8] at h9
      rw [h9, pow_succ', ofReal_mul]
      have : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by refine ofReal_ne_zero.2 ?_; positivity
      have h10 : ((bet μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ0.ne'
      push_cast at this ⊢
      field_simp
  have ht : Tendsto (fun j : ℕ => (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) atTop (𝓝 0) :=
    by
    have :=
      (continuous_ofReal.tendsto (0 : ℝ)).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (bet μ)⁻¹) (by positivity)
          (inv_lt_one_of_one_lt₀ hβ))
    rwa [ofReal_zero] at this
  have h3 :=
    tendsto_quot hχd hχ0 ht
      (Eventually.of_forall fun j => by refine ofReal_ne_zero.2 ?_; positivity) u
  rw [one_mul] at h3
  have h4 : χ u = u :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun j => (hq j).symm) h3
  have h5 := (H u hu).2
  rw [h4] at h5
  exact h5.symm

/-- `b_0⁻¹` has the sectorial limit `y` at `1`: "the arm of `D_0` lands at `y`". -/
def Land (φ : ℂ → ℂ) (y : ℂ) : Prop :=
  ∀ w₀ : ℂ, 0 < w₀.im → Tendsto (fun p : ℝ × ℂ => φ (CB.pt p.1 p.2)) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 y)

lemma tendsto_ofReal_zero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0));
  rwa [ofReal_zero] at this

lemma PhiG.land {μ : ℂ} {ρ : ℝ} {Φ φ : ℂ → ℂ} {y : ℂ} (h : PhiG μ ρ Φ) (hy : Land φ y)
    {w : ℂ} (hw : 0 < w.im) : Tendsto (fun t : ℝ => φ (Φ (t * w))) (𝓝[>] 0) (𝓝 y) :=
  by
  have h1 : HasDerivAt (fun u => (Φ u - 1) / I) 1 0 := by
    have := (h.der.sub_const 1).div_const I; rwa [div_self I_ne_zero] at this
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.2 (ne_of_gt ht)
  have h2 := tendsto_quot h1 (by simp [h.zero]) tendsto_ofReal_zero hne w
  rw [one_mul] at h2
  refine ((hy w hw).comp (tendsto_id.prodMk h2)).congr' ?_
  filter_upwards [hne] with t ht
  simp only [comp_apply, id, CB.pt]
  congr 1; field_simp; ring

/-- **The trap.** Let the arm of the basin at `μ₀` land at the repelling point `y₀`. Then for all
parameters near `μ₀` and all `w` near `w₀`,
the curves `t ↦ φ_μ(Φ_μ(t w))`, `0 < t ≤ ε₀`, stay near `y₀`. -/
theorem trap {ψ : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hψ : ContinuousOn ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ)) {μ₀ y₀ : ℂ} (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1)
        (hf : (f (ψ μ₀))^[n] y₀ = y₀)
    (hland : Land (φ μ₀) y₀) (hrep : 1 < ‖m n (ψ μ₀) y₀‖) {s ρ : ℝ} {Φ : ℂ → ℂ → ℂ} (hs : 0 < s)
        (hsb : ball μ₀ s ⊆ ball 0 1)
    (hΦc : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ)) (hΦ : ∀ μ ∈ ball μ₀
        s, PhiG μ ρ (Φ μ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ 0 < p.2.im ∧ ∀ t ∈ Ioc (0 : ℝ) ε₀,
        (t : ℂ) * p.2 ∈ ball (0 : ℂ) ρ ∧
      ‖φ p.1 (Φ p.1 (t * p.2)) - y₀‖ < r := by
  have hμs : μ₀ ∈ ball μ₀ s := mem_ball_self hs
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hρ := (hΦ μ₀ hμs).pos
  have hψc : ContinuousAt ψ μ₀ := hψ.continuousAt (isOpen_ball.mem_nhds hμ₀)
  -- expansion
  obtain ⟨q, hq1, hq2⟩ := exists_between hrep
  have hF : HasDerivAt (f (ψ μ₀))^[n] (m n (ψ μ₀) y₀) y₀ := (hasDerivAt_iter n _
      y₀).differentiableAt.hasDerivAt
  have hexp : ∀ᶠ z in 𝓝 y₀, q * ‖z - y₀‖ ≤ ‖(f (ψ μ₀))^[n] z - y₀‖ := by
    filter_upwards [hF.isLittleO.def (sub_pos.2 hq2)] with z hz
    rw [hf, smul_eq_mul] at hz
    have h1 := norm_sub_norm_le ((z - y₀) * m n (ψ μ₀) y₀) ((z - y₀) * m n (ψ μ₀)
        y₀ - ((f (ψ μ₀))^[n] z - y₀))
    rw [sub_sub_cancel, norm_sub_rev _ ((f (ψ μ₀))^[n] z - y₀), norm_mul] at h1
    linarith
  obtain ⟨r₂, hr₂, H⟩ := Metric.eventually_nhds_iff_ball.1 hexp
  set r₁ := min r (r₂ / 2)
  have hr₁ : 0 < r₁ := by positivity
  have hr₁2 : r₁ < r₂ := by have := min_le_right r (r₂ / 2); simp only [r₁]; linarith
  have hnear : ∀ᶠ μ in 𝓝 μ₀, ∀ z ∈ closedBall y₀ r₁, ‖(f (ψ μ))^[n] z - (f (ψ μ₀))^[n]
      z‖ < (q - 1) * r₁ := by
    refine (isCompact_closedBall y₀ r₁).eventually_forall_of_forall_eventually fun z _ => ?_
    have c1 : ContinuousAt (fun p : ℂ × ℂ => (f (ψ p.1))^[n] p.2) (μ₀, z) :=
      tendsto_iter' (hψc.tendsto.comp (continuous_fst.tendsto (μ₀, z))) (continuous_snd.tendsto
          (μ₀, z)) n
    have c2 : ContinuousAt (fun p : ℂ × ℂ => (f (ψ μ₀))^[n] p.2) (μ₀, z) :=
      tendsto_iter' tendsto_const_nhds (continuous_snd.tendsto (μ₀, z)) n
    have c3 : ContinuousAt (fun p : ℂ × ℂ => ‖(f (ψ p.1))^[n] p.2 - (f (ψ μ₀))^[n] p.2‖) (μ₀, z)
        := (c1.sub c2).norm
    refine c3.eventually (gt_mem_nhds ?_)
    simp only [sub_self, norm_zero]
    exact mul_pos (by linarith) hr₁
  -- the scale
  have hL := (hΦ μ₀ hμs).land hland hw₀
  have hL2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖φ μ₀ (Φ μ₀ (t * w₀)) - y₀‖ < r₁ := by
    have := (hL.sub_const y₀).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const hr₁
  have hL3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (‖w₀‖ + 1) < ρ := by
    have : Tendsto (fun t : ℝ => t * (‖w₀‖ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (‖w₀‖ + 1)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact this.eventually_lt_const hρ
  obtain ⟨ε₀, hε₀, Hε⟩ : ∃ ε₀ > 0, ∀ t ∈ Ioc (0 : ℝ) ε₀, ‖φ μ₀ (Φ μ₀ (t * w₀)) - y₀‖ < r₁ ∧ t *
      (‖w₀‖ + 1) < ρ := by
    obtain ⟨e, he, he'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (hL2.and hL3)
    exact ⟨e, he, fun t ht => he' ht⟩
  set b := bet μ₀ + 1
  have hb : 1 < b := by have := bet_gt hμn; simp only [b]; linarith
  have hb0 : 0 < b := by linarith
  have hT : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), ∀ t ∈ Icc (ε₀ / b) ε₀, ‖φ p.1 (Φ p.1 (t * p.2))
      - y₀‖ < r₁ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    obtain ⟨h1, h2⟩ := Hε t ⟨ht0, ht.2⟩
    have hmem : (t : ℂ) * w₀ ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; nlinarith
    have hmem' : Φ μ₀ (t * w₀) ∈ ball (0 : ℂ) 1 := (hΦ μ₀ hμs).maps _ hmem (by
        rw [im_ofReal_mul]; positivity)
    have c1 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ => Φ q.1.1 (q.2 * q.1.2)) ((μ₀, w₀), t) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => Φ p.1 p.2) (f := fun q : (ℂ × ℂ) × ℝ => (q.1.1,
          (q.2 : ℂ) * q.1.2))
        (hΦc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hμs, hmem⟩)) (by fun_prop)
    have c2 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ => φ q.1.1 (Φ q.1.1 (q.2 * q.1.2))) ((μ₀, w₀), t) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun q : (ℂ × ℂ) × ℝ => (q.1.1,
          Φ q.1.1 (q.2 * q.1.2)))
        (NB.continuousAt hn hψ h hμ₀ hmem') (ContinuousAt.prodMk (by fun_prop) c1)
    exact (c2.sub continuousAt_const).norm.eventually (gt_mem_nhds h1)
  refine ⟨ε₀, hε₀, ?_⟩
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ (∀ z ∈ closedBall y₀ r₁,
      ‖(f (ψ p.1))^[n] z - (f (ψ μ₀))^[n] z‖ < (q - 1) * r₁) ∧
      bet p.1 < b := (continuous_fst.tendsto (μ₀, w₀)).eventually ((isOpen_ball.eventually_mem
          hμs).and
        (hnear.and ((continuousAt_bet hμn).eventually (gt_mem_nhds (lt_add_one _)))))
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), 0 < p.2.im ∧ ‖p.2‖ < ‖w₀‖ + 1 := (continuous_snd.tendsto
      (μ₀, w₀)).eventually
    ((continuous_im.continuousAt.eventually (lt_mem_nhds hw₀)).and
        (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))))
  filter_upwards [hT, e1, e2] with p hp1 ⟨hp2, hp3, hp4⟩ ⟨hp5, hp6⟩
  have hmem : ∀ t ∈ Ioc (0 : ℝ) ε₀, (t : ℂ) * p.2 ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left hp6.le ht.1.le).trans_lt (Hε t ht).2
  refine ⟨hp2, hp5, fun t ht => ⟨hmem t ht, lt_of_lt_of_le ?_ (min_le_left r (r₂ / 2))⟩⟩
  have hpn : ‖p.1‖ < 1 := by simpa using hsb hp2
  have hP := hΦ p.1 hp2
  have hN := h p.1 (hsb hp2)
  have hβ := bet_gt hpn
  set γ : ℝ → ℂ := fun t => φ p.1 (Φ p.1 (t * p.2)) - y₀
  have hin : ∀ t ∈ Ioc (0 : ℝ) ε₀, Φ p.1 (t * p.2) ∈ ball (0 : ℂ) 1 := fun t ht =>
    hP.maps _ (hmem t ht) (by rw [im_ofReal_mul]; exact mul_pos ht.1 hp5)
  have hγc : ∀ t ∈ Ioc (0 : ℝ) ε₀, ContinuousAt γ t := fun t ht => by
    have c1 : ContinuousAt (fun t : ℝ => Φ p.1 (t * p.2)) t :=
      ContinuousAt.comp (g := Φ p.1) (f := fun t : ℝ => (t : ℂ) * p.2) (hP.diff.differentiableAt
          (isOpen_ball.mem_nhds (hmem t ht))).continuousAt (by fun_prop)
    exact (ContinuousAt.comp (g := φ p.1) (f := fun t : ℝ => Φ p.1 (t * p.2)) (hN.da (hin t
        ht)).continuousAt c1).sub continuousAt_const
  by_contra! hcon
  -- the largest bad parameter
  have htb : t < ε₀ / b := by
    by_contra! h1
    exact absurd (hp1 t ⟨h1, ht.2⟩) (not_lt.2 hcon)
  set A := Icc t ε₀ ∩ {x | r₁ ≤ ‖γ x‖}
  have hsubI : Icc t ε₀ ⊆ Ioc 0 ε₀ := fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have hAc : IsCompact A := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed (f := fun x => ‖γ x‖)
      (fun x hx => (hγc x (hsubI hx)).norm.continuousWithinAt) isClosed_Icc isClosed_Ici
  obtain ⟨x, hxA, hxm⟩ := hAc.exists_isGreatest ⟨t, ⟨le_rfl, ht.2⟩, hcon⟩
  have hx0 := (hsubI hxA.1).1
  have hxb : x < ε₀ / b := by
    by_contra! h1
    exact absurd (hp1 x ⟨h1, hxA.1.2⟩) (not_lt.2 hxA.2)
  have hxε : bet p.1 * x ≤ ε₀ := by
    rw [lt_div_iff₀ hb0] at hxb
    nlinarith
  have hxlt : x < bet p.1 * x := by nlinarith
  have hbig : ∀ x', x < x' → x' ≤ ε₀ → ‖γ x'‖ < r₁ := fun x' h1 h2 => by
    by_contra! h3
    exact absurd (hxm ⟨⟨hxA.1.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  have hxle : ‖γ x‖ ≤ r₁ := by
    have h1 : Tendsto (fun x => ‖γ x‖) (𝓝[>] x) (𝓝 ‖γ x‖) := (hγc x (hsubI
        hxA.1)).norm.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hxlt] with x' hx'
    exact (hbig x' hx'.1 (hx'.2.le.trans hxε)).le
  have hstep : (f (ψ p.1))^[n] (φ p.1 (Φ p.1 (x * p.2))) = φ p.1 (Φ p.1 ((bet p.1 * x : ℝ) * p.2))
      := by
    have e : (bet p.1 : ℂ) * (x * p.2) = ((bet p.1 * x : ℝ) : ℂ) * p.2 := by push_cast; ring
    rw [hN.eqn _ (hin x (hsubI hxA.1)), hP.eqn _ (hmem x (hsubI hxA.1))
        (by rw [e]; exact hmem _ ⟨hx0.trans hxlt, hxε⟩), e]
  set z := φ p.1 (Φ p.1 (x * p.2))
  have hz : z ∈ closedBall y₀ r₁ := by rw [mem_closedBall_iff_norm]; exact hxle
  have h1 := hbig _ hxlt hxε
  have h1' : ‖(f (ψ p.1))^[n] z - y₀‖ < r₁ := by rw [hstep]; exact h1
  have h2 := hp3 z hz
  have h3 := H z (closedBall_subset_ball hr₁2 hz)
  have h4 : ‖(f (ψ μ₀))^[n] z - y₀‖ ≤ ‖(f (ψ p.1))^[n] z - y₀‖ + ‖(f (ψ p.1))^[n]
      z - (f (ψ μ₀))^[n] z‖ := by
    have : (f (ψ μ₀))^[n] z - y₀ = ((f (ψ p.1))^[n] z - y₀) - ((f (ψ p.1))^[n] z - (f (ψ μ₀))^[n]
        z) := by ring
    rw [this]; exact norm_sub_le _ _
  have h5 : r₁ ≤ ‖z - y₀‖ := hxA.2
  nlinarith

/--
**The landing point moves holomorphically** (Lemma 5.1(c), second part, for the point `b_0 = 1`):
near `μ₀` it is the branch of fixed points
given by the implicit function theorem. -/
theorem land_analytic {ψ : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ))
    {y : ℂ → ℂ} (hf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[n] (y μ) = y μ)
    (hland : ∀ μ ∈ ball (0 : ℂ) 1, Land (φ μ) (y μ))
    (hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m n (ψ μ) (y μ)‖) :
    DifferentiableOn ℂ y (ball 0 1) := by
  intro μ₀ hμ₀
  have hne : m n (ψ μ₀) (y μ₀) ≠ 1 := fun e => by
    have := hrep μ₀ hμ₀
    rw [e, norm_one] at this
    exact lt_irrefl _ this
  obtain ⟨η, h1, h2, -, h4⟩ :=
    simple_root (hψ.analyticAt (isOpen_ball.mem_nhds hμ₀)) (hf μ₀ hμ₀) hne
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h4
  obtain ⟨s, ρ, Φ, hs, hsb, hρ, hΦc, hΦ⟩ := exists_PhiG hμ₀ univ_mem
  rw [univ_inter] at hsb
  obtain ⟨ε₀, hε₀, h5⟩ :=
    trap hn hψ.continuousOn h hμ₀ (hf μ₀ hμ₀) (hland μ₀ hμ₀) (hrep μ₀ hμ₀) hs hsb hΦc hΦ
      (w₀ := I) (by simp) (half_pos hr)
  have h6 :
    ∀ᶠ μ in 𝓝 μ₀,
      μ ∈ ball μ₀ s ∧ ∀ t ∈ Ioc (0 : ℝ) ε₀, ‖φ μ (Φ μ (t * I)) - y μ₀‖ < r / 2 :=
    by
    have : Tendsto (fun μ : ℂ => (μ, I)) (𝓝 μ₀) (𝓝 (μ₀, I)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (this.eventually h5).mono fun μ hμ => ⟨hμ.1, fun t ht => (hμ.2.2 t ht).2⟩
  have h7 : y =ᶠ[𝓝 μ₀] η :=
    by
    filter_upwards [h6, ball_mem_nhds _ hr] with μ ⟨a1, a2⟩ a3
    have a4 := (hΦ μ a1).land (hland μ (hsb a1)) (w := I) (by simp)
    have a5 : ‖y μ - y μ₀‖ ≤ r / 2 :=
      by
      refine le_of_tendsto (a4.sub_const (y μ₀)).norm ?_
      filter_upwards [Ioc_mem_nhdsGT hε₀] with t ht using (a2 t ht).le
    refine (H (μ, y μ) ?_ (hf μ (hsb a1))).symm
    rw [← ball_prod_same]
    exact ⟨a3, by rw [mem_ball_iff_norm]; linarith⟩
  exact (h1.differentiableAt.congr_of_eventuallyEq h7).differentiableWithinAt


/-! ## 8. The map `E` of Appendix B.3 -/

lemma m_mul {q : ℕ} {c z : ℂ} (hz : (f c)^[q] z = z) (r : ℕ) : m (q * r) c z = m q c z ^ r := by
  have hF : HasDerivAt (f c)^[q] (m q c z) z := (hasDerivAt_iter q c z).differentiableAt.hasDerivAt
  have := HasDerivAt.iterate z hF hz r
  rw [← iterate_mul] at this
  exact this.deriv

/--
Linearizing coordinates near one parameter: `Φ` for the Blaschke product at `1`, `χ` for `f^q` at
the landing point `y`
(`χ` is the inverse of the coordinate `ψ` of the paper, translated by `y`). -/
structure Loc (ψ y : ℂ → ℂ) (q : ℕ) (μ₀ : ℂ) (s ρ ρ' : ℝ) (Φ χ : ℂ → ℂ → ℂ) : Prop where
  s_pos : 0 < s
  sub : ball μ₀ s ⊆ ball 0 1
  ρ'_pos : 0 < ρ'
  Φc : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ)
  hΦ : ∀ μ ∈ ball μ₀ s, PhiG μ ρ (Φ μ)
  χc : ContinuousOn (fun p : ℂ × ℂ => χ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ')
  rep : ∀ μ ∈ ball μ₀ s, 1 < ‖m q (ψ μ) (y μ)‖
  χd : ∀ μ ∈ ball μ₀ s, DifferentiableOn ℂ (χ μ) (ball 0 ρ')
  χ0 : ∀ μ ∈ ball μ₀ s, χ μ 0 = 0
  χ1 : ∀ μ ∈ ball μ₀ s, HasDerivAt (χ μ) 1 0
  χi :
    ∀ μ ∈ ball μ₀ s,
      ∀ u ∈ ball (0 : ℂ) ρ',
        ∀ v ∈ ball (0 : ℂ) ρ', ‖χ μ u - χ μ v - (u - v)‖ ≤ 1 / 4 * ‖u - v‖
  χe :
    ∀ μ ∈ ball μ₀ s,
      ∀ v ∈ ball (0 : ℂ) ρ',
        m q (ψ μ) (y μ) * v ∈ ball (0 : ℂ) ρ' →
          (f (ψ μ))^[q] (y μ + χ μ v) = y μ + χ μ (m q (ψ μ) (y μ) * v)

lemma exists_loc {ψ y : ℂ → ℂ} {q : ℕ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[q] (y μ) = y μ)
    (hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m q (ψ μ) (y μ)‖) {μ₀ : ℂ}
    (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) : ∃ s ρ ρ' Φ χ, Loc ψ y q μ₀ s ρ ρ' Φ χ :=
  by
  have hψc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt ψ μ := fun μ hμ =>
    (hψ.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hyc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt y μ := fun μ hμ =>
    (hy.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hev : ∀ᶠ μ in 𝓝 μ₀, μ ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hμ₀
  obtain ⟨s₁, ρ', χ, hs₁, hsub, hρ', h1, h2⟩ :=
    koenigs_param' (G := fun μ z => (f (ψ μ))^[q] (y μ + z) - y μ) (D := fun μ =>
      m q (ψ μ) (y μ)) (t₀ := μ₀)
      (by
        have : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, 0), p.1 ∈ ball (0 : ℂ) 1 :=
          (continuous_fst.tendsto (μ₀, (0 : ℂ))).eventually hev
        filter_upwards [this] with p hp
        have c1 : Tendsto (fun p : ℂ × ℂ => ψ p.1) (𝓝 p) (𝓝 (ψ p.1)) :=
          (hψc _ hp).tendsto.comp (continuous_fst.tendsto p)
        have c2 : Tendsto (fun p : ℂ × ℂ => y p.1) (𝓝 p) (𝓝 (y p.1)) :=
          (hyc _ hp).tendsto.comp (continuous_fst.tendsto p)
        refine ⟨(tendsto_iter' c1 (c2.add (continuous_snd.tendsto p)) q).sub c2, ?_⟩
        have d1 :=
          ((hasDerivAt_iter q (ψ p.1) (y p.1 + p.2)).comp_const_add (y p.1) p.2).sub_const
            (y p.1)
        exact d1.differentiableAt)
      (by
        filter_upwards [hev] with μ hμ
        refine
          ⟨by rw [add_zero, hf μ hμ, sub_self], ?_,
            tendsto_m (hψc μ hμ).tendsto (hyc μ hμ).tendsto q⟩
        have d1 :=
          (((hasDerivAt_iter q (ψ μ) (y μ + 0)).comp_const_add (y μ) 0).sub_const (y μ))
        rw [add_zero, ← m_eq] at d1
        exact d1)
      (hrep μ₀ hμ₀) hev
  obtain ⟨s, ρ, Φ, hs, hsb, hρ, hΦc, hΦ⟩ := exists_PhiG hμ₀ (ball_mem_nhds μ₀ hs₁)
  have hsb1 : ball μ₀ s ⊆ ball μ₀ s₁ := fun μ hμ => (hsb hμ).1
  refine
    ⟨s, ρ, ρ', Φ, χ,
      ⟨hs, fun μ hμ => (hsb hμ).2, hρ', hΦc, hΦ, h1.mono (prod_mono hsb1 subset_rfl), ?_,
        ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.2.2.1
  · intro μ hμ v hv hv'
    have := (h2 μ (hsb1 hμ)).2.2.2.2.2 v hv hv'
    linear_combination this

namespace Loc
variable {ψ y : ℂ → ℂ} {q : ℕ} {μ₀ : ℂ} {s ρ ρ' : ℝ} {Φ χ : ℂ → ℂ → ℂ}

lemma injχ (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ : ℂ} (hμ : μ ∈ ball μ₀ s) :
    InjOn (χ μ) (ball 0 ρ') := fun u hu v hv e =>
  by
  have := inj_of_close (L.χi μ hμ) hu hv
  rw [e, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- the inverse of `χ` -/
noncomputable def X (χ : ℂ → ℂ → ℂ) (ρ' : ℝ) (μ x : ℂ) : ℂ := invFunOn (χ μ) (ball 0 ρ') x

lemma X_spec (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s) (hx : ‖x‖ < ρ' / 4) :
    X χ ρ' μ x ∈ ball (0 : ℂ) ρ' ∧ χ μ (X χ ρ' μ x) = x ∧ ‖X χ ρ' μ x‖ ≤ 2 * ‖x‖ := by
  have himg : x ∈ χ μ '' ball 0 ρ' := by
    refine koebe.quarter L.ρ'_pos (L.χd μ hμ) (L.injχ hμ) ?_
    rw [L.χ0 μ hμ, (L.χ1 μ hμ).deriv, mem_ball_zero_iff]; simpa using hx
  have h1 : X χ ρ' μ x ∈ ball (0 : ℂ) ρ' := invFunOn_mem himg
  have h2 : χ μ (X χ ρ' μ x) = x := invFunOn_eq himg
  refine ⟨h1, h2, ?_⟩
  have := inj_of_close (L.χi μ hμ) h1 (mem_ball_self L.ρ'_pos)
  rwa [L.χ0 μ hμ, h2, sub_zero, sub_zero] at this

lemma X_cont_aux (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ x v : ℂ} (hμ : μ ∈ ball μ₀ s)
    (h1 : v ∈ ball (0 : ℂ) ρ') (h2 : χ μ v = x) :
    Tendsto (fun p : ℂ × ℂ => 2 * ‖p.2 - χ p.1 v‖) (𝓝 (μ, x)) (𝓝 0) :=
  by
  have c0 : Tendsto (fun p : ℂ × ℂ => χ p.1 p.2) (𝓝 (μ, v)) (𝓝 x) :=
    by
    have :=
      (L.χc.continuousAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds (mk_mem_prod hμ h1))).tendsto
    rwa [h2] at this
  have c00 : Tendsto (fun p : ℂ × ℂ => (p.1, v)) (𝓝 (μ, x)) (𝓝 (μ, v)) :=
    (continuous_fst.tendsto (μ, x)).prodMk_nhds tendsto_const_nhds
  have c1 : Tendsto (fun p : ℂ × ℂ => χ p.1 v) (𝓝 (μ, x)) (𝓝 x) := c0.comp c00
  have c3 : Tendsto (fun p : ℂ × ℂ => p.2 - χ p.1 v) (𝓝 (μ, x)) (𝓝 (x - x)) :=
    (continuous_snd.tendsto (μ, x)).sub c1
  rw [sub_self] at c3
  have c4 := c3.norm.const_mul 2
  rwa [norm_zero, mul_zero] at c4

lemma X_cont (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s)
    (hx : ‖x‖ < ρ' / 4) : ContinuousAt (fun p : ℂ × ℂ => X χ ρ' p.1 p.2) (μ, x) :=
  by
  obtain ⟨h1, h2, -⟩ := L.X_spec hμ hx
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine
    squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ (L.X_cont_aux hμ h1 h2)
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ, x), p.1 ∈ ball μ₀ s :=
    (continuous_fst.tendsto (μ, x)).eventually (isOpen_ball.mem_nhds hμ)
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ, x), ‖p.2‖ < ρ' / 4 :=
    (continuous_snd.tendsto (μ, x)).norm.eventually (gt_mem_nhds hx)
  filter_upwards [e1, e2] with p hp hp'
  obtain ⟨h3, h4, -⟩ := L.X_spec hp hp'
  have := inj_of_close (L.χi p.1 hp) h3 h1
  rwa [h4] at this

lemma X_diff (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s) (hx : ‖x‖ < ρ' / 4) :
    DifferentiableAt ℂ (X χ ρ' μ) x := by
  obtain ⟨h1, h2, -⟩ := L.X_spec hμ hx
  have := Chart.hasDerivAt_invFunOn isOpen_ball (L.χd μ hμ) (L.injχ hμ) h1
    (Koebe.deriv_ne_zero_of_injOn isOpen_ball (L.χd μ hμ) (L.injχ hμ) h1)
  rw [h2] at this
  exact this.differentiableAt

lemma χ_iter (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {μ : ℂ} (hμ : μ ∈ ball μ₀ s) (i : ℕ) {v : ℂ}
    (hv : m q (ψ μ) (y μ) ^ i * v ∈ ball (0 : ℂ) ρ') :
    (f (ψ μ))^[q * i] (y μ + χ μ v) = y μ + χ μ (m q (ψ μ) (y μ) ^ i * v) :=
  by
  have hl := L.rep μ hμ
  set l := m q (ψ μ) (y μ)
  induction i with
  | zero => simp
  | succ i ih =>
    have e : l ^ (i + 1) * v = l * (l ^ i * v) := by ring
    have h1 : l ^ i * v ∈ ball (0 : ℂ) ρ' :=
      by
      rw [e, mem_ball_zero_iff, norm_mul] at hv
      rw [mem_ball_zero_iff]
      exact (le_mul_of_one_le_left (norm_nonneg _) hl.le).trans_lt hv
    rw [mul_add, mul_one, add_comm, iterate_add_apply, ih h1,
      L.χe μ hμ _ h1 (by rw [← e]; exact hv), ← e]

end Loc

lemma PhiG.iter {μ : ℂ} (hμ : ‖μ‖ < 1) {ρ : ℝ} {Φ : ℂ → ℂ} (h : PhiG μ ρ Φ) (i : ℕ) {u : ℂ}
    (hu : (bet μ : ℂ) ^ i * u ∈ ball (0 : ℂ) ρ) :
    (Bl μ)^[i] (Φ u) = Φ ((bet μ : ℂ) ^ i * u) :=
  by
  have hβ := bet_gt hμ
  induction i with
  | zero => simp
  | succ i
    ih =>
    have e : (bet μ : ℂ) ^ (i + 1) * u = bet μ * ((bet μ : ℂ) ^ i * u) := by ring
    have h1 : (bet μ : ℂ) ^ i * u ∈ ball (0 : ℂ) ρ :=
      by
      rw [e, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hu
      rw [mem_ball_zero_iff]
      exact (le_mul_of_one_le_left (norm_nonneg _) hβ.le).trans_lt hu
    rw [iterate_succ_apply', ih h1, h.eqn _ h1 (by rw [← e]; exact hu), ← e]

/-- the scaled point `β^{-j} w` -/
noncomputable def sc (μ : ℂ) (j : ℕ) (w : ℂ) : ℂ := (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * w

lemma sc_succ {μ : ℂ} (hμ : ‖μ‖ < 1) (j : ℕ) (w : ℂ) : (bet μ : ℂ) * sc μ (j + 1) w = sc μ j w := by
  have : (0 : ℝ) < bet μ := one_pos.trans (bet_gt hμ)
  rw [sc, sc, ← mul_assoc, ← ofReal_mul, pow_succ']
  congr 2; field_simp

lemma sc_im {μ : ℂ} (hμ : ‖μ‖ < 1) (j : ℕ) {w : ℂ} (hw : 0 < w.im) : 0 < (sc μ j w).im := by
  have : (0 : ℝ) < bet μ := one_pos.trans (bet_gt hμ)
  rw [sc, im_ofReal_mul]; positivity

lemma sc_tendsto {μ : ℂ} (hμ : ‖μ‖ < 1) (w : ℂ) : Tendsto (fun j => sc μ j w) atTop (𝓝 0) :=
  by
  have hβ := bet_gt hμ
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  have :=
    ((continuous_ofReal.tendsto (0 : ℝ)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (bet μ)⁻¹) (by positivity)
            (inv_lt_one_of_one_lt₀ hβ))).mul_const
      w
  rw [ofReal_zero, zero_mul] at this
  exact this

section
variable {ψ y : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n q r : ℕ}

/-- **The local form of `E`**: near `(μ₀, w₀)` there is a continuous function `e`, holomorphic in
`w`, with
`y + χ (λ^{-rj} e) = φ (Φ (β^{-j} w))` for all `j ≥ j₀`. -/
theorem local_E (hn : 0 < n) (hqr : q * r = n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ)) (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[q] (y μ) = y μ) (hland : ∀ μ ∈ ball (0 : ℂ) 1,
        Land (φ μ) (y μ))
    {μ₀ : ℂ} {s ρ ρ' : ℝ} {Φ χ : ℂ → ℂ → ℂ} (L : Loc ψ y q μ₀ s ρ ρ' Φ χ) {w₀ : ℂ}
        (hw₀ : 0 < w₀.im) :
    ∃ (e : ℂ × ℂ → ℂ) (j₀ : ℕ), ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀), p.1 ∈ ball μ₀ s ∧ ContinuousAt e p ∧
      DifferentiableAt ℂ (fun w => e (p.1, w)) p.2 ∧ ∀ j ≥ j₀, sc p.1 j p.2 ∈ ball (0 : ℂ) ρ ∧
        ((m q (ψ p.1) (y p.1) ^ r)⁻¹) ^ j * e p ∈ ball (0 : ℂ) ρ' ∧
        y p.1 + χ p.1 (((m q (ψ p.1) (y p.1) ^ r)⁻¹) ^ j * e p) = φ p.1 (Φ p.1 (sc p.1 j p.2)) := by
  have hμs : μ₀ ∈ ball μ₀ s := mem_ball_self L.s_pos
  have hμ₀ : μ₀ ∈ ball (0 : ℂ) 1 := L.sub hμs
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hψc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt ψ μ := fun μ hμ => (hψ.differentiableAt
      (isOpen_ball.mem_nhds hμ)).continuousAt
  have hyc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt y μ := fun μ hμ => (hy.differentiableAt
      (isOpen_ball.mem_nhds hμ)).continuousAt
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hFn : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[n] (y μ) = y μ := fun μ hμ => by
    rw [← hqr, iterate_mul, iterate_fixed (hf μ hμ)]
  have hmn : ∀ μ ∈ ball (0 : ℂ) 1, m n (ψ μ) (y μ) = m q (ψ μ) (y μ) ^ r := fun μ hμ => by rw [←
      hqr, m_mul (hf μ hμ)]
  set Λ : ℂ → ℂ := fun μ => m q (ψ μ) (y μ) ^ r
  have hΛ1 : ∀ μ ∈ ball μ₀ s, 1 < ‖Λ μ‖ := fun μ hμ => by
    simp only [Λ]; rw [norm_pow]; exact one_lt_pow₀ (L.rep μ hμ) hr0
  have hΛc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt Λ μ := fun μ hμ =>
    ContinuousAt.pow (f := fun μ => m q (ψ μ) (y μ)) (tendsto_m (hψc μ hμ).tendsto (hyc μ
        hμ).tendsto q) r
  set B := ‖Λ μ₀‖ + 1
  have hB : 2 < B := by have := hΛ1 μ₀ hμs; simp only [B]; linarith
  have hρ' := L.ρ'_pos
  set r₀ := ρ' / (8 * B)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀B : 4 * r₀ * B = ρ' / 2 := by simp only [r₀]; field_simp; ring
  have hr₀2 : 2 * r₀ < ρ' / 4 := by nlinarith
  obtain ⟨ε₀, hε₀, hT⟩ := trap hn hψ.continuousOn h hμ₀ (hFn μ₀ hμ₀) (hland μ₀ hμ₀)
      (by rw [hmn μ₀ hμ₀]; exact hΛ1 μ₀ hμs)
    L.s_pos L.sub L.Φc L.hΦ hw₀ hr₀
  obtain ⟨b, hb1, hb2⟩ := exists_between (bet_gt hμn)
  have hb0 : 0 < b := by linarith
  obtain ⟨j₀, hj₀⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := b⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hb1)).eventually_le_const
    hε₀)).exists
  set x : ℕ → ℂ × ℂ → ℂ := fun j p => φ p.1 (Φ p.1 (sc p.1 j p.2)) - y p.1
  set ej : ℕ → ℂ × ℂ → ℂ := fun j p => Loc.X χ ρ' p.1 (x j p)
  refine ⟨fun p => Λ p.1 ^ j₀ * ej j₀ p, j₀, ?_⟩
  have e1 : ∀ᶠ μ in 𝓝 μ₀, ‖y μ - y μ₀‖ < r₀ ∧ ‖Λ μ‖ < B ∧ b < bet μ := by
    have h1 : ∀ᶠ μ in 𝓝 μ₀, ‖y μ - y μ₀‖ < r₀ := by
      have := ((hyc μ₀ hμ₀).sub continuousAt_const).norm (f := fun μ => y μ - y μ₀)
      exact this.eventually (gt_mem_nhds (by simpa using hr₀))
    exact h1.and (((hΛc μ₀ hμ₀).norm.eventually (gt_mem_nhds (lt_add_one _))).and
      ((continuousAt_bet hμn).eventually (lt_mem_nhds hb2)))
  filter_upwards [hT, (continuous_fst.tendsto (μ₀, w₀)).eventually e1] with p ⟨hp1, hp2, hp3⟩
      ⟨hp4, hp5, hp6⟩
  have hp0 := L.sub hp1
  have hpn : ‖p.1‖ < 1 := by simpa using hp0
  have hΛ0 : Λ p.1 ≠ 0 := norm_pos_iff.1 (one_pos.trans (hΛ1 _ hp1))
  have hbp : 0 < bet p.1 := hb0.trans hp6
  -- the scaled points
  have hscale : ∀ j ≥ j₀, (bet p.1)⁻¹ ^ j ∈ Ioc (0 : ℝ) ε₀ := fun j hj => by
    refine ⟨by positivity, ?_⟩
    calc (bet p.1)⁻¹ ^ j ≤ b⁻¹ ^ j := by gcongr
      _ ≤ b⁻¹ ^ j₀ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb1.le) hj
      _ ≤ ε₀ := hj₀
  have hsc : ∀ j ≥ j₀, sc p.1 j p.2 ∈ ball (0 : ℂ) ρ := fun j hj => (hp3 _ (hscale j hj)).1
  have hin : ∀ j ≥ j₀, Φ p.1 (sc p.1 j p.2) ∈ ball (0 : ℂ) 1 := fun j hj => (L.hΦ _ hp1).maps _
      (hsc j hj) (sc_im hpn j hp2)
  have hx : ∀ j ≥ j₀, ‖x j p‖ < 2 * r₀ := fun j hj => by
    have h1 := (hp3 _ (hscale j hj)).2
    have e : x j p = (φ p.1 (Φ p.1 (sc p.1 j p.2)) - y μ₀) - (y p.1 - y μ₀) :=
        by simp only [x]; ring
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    have h1' : ‖φ p.1 (Φ p.1 (sc p.1 j p.2)) - y μ₀‖ < r₀ := h1
    linarith
  have hX : ∀ j ≥ j₀, ej j p ∈ ball (0 : ℂ) ρ' ∧ χ p.1 (ej j p) = x j p ∧ ‖ej j p‖ ≤ 2 * ‖x j p‖
      := fun j hj =>
    L.X_spec hp1 ((hx j hj).trans hr₀2)
  have hstep : ∀ j ≥ j₀, Λ p.1 * ej (j + 1) p = ej j p := fun j hj => by
    have hj1 : j₀ ≤ j + 1 := by omega
    obtain ⟨a1, a2, a3⟩ := hX (j + 1) hj1
    have h1 : Λ p.1 * ej (j + 1) p ∈ ball (0 : ℂ) ρ' := by
      rw [mem_ball_zero_iff, norm_mul]
      have h2 := hx (j + 1) hj1
      calc _ ≤ B * (4 * r₀) := by gcongr; linarith
        _ < ρ' := by linarith
    refine L.injχ hp1 h1 (hX j hj).1 ?_
    have h2 := L.χ_iter hp1 r h1
    rw [hqr, a2, (show y p.1 + x (j + 1) p = φ p.1 (Φ p.1 (sc p.1 (j + 1) p.2))
        by simp only [x]; ring),
      (h _ hp0).eqn _ (hin _ hj1), (L.hΦ _ hp1).eqn _ (hsc _ hj1)
          (by rw [sc_succ hpn]; exact hsc j hj), sc_succ hpn] at h2
    rw [(hX j hj).2.1]
    simp only [x]; rw [h2]; ring
  have hall : ∀ i, Λ p.1 ^ i * ej (j₀ + i) p = ej j₀ p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, ← add_assoc, hstep _ (by omega), ih]
  -- regularity
  have hsc_c : ContinuousAt (fun p : ℂ × ℂ => (p.1, sc p.1 j₀ p.2)) p := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (((bet p.1)⁻¹ ^ j₀ : ℝ) : ℂ)) p := by
      have h2 : ContinuousAt (fun p : ℂ × ℂ => bet p.1) p := ContinuousAt.comp (g := bet)
          (continuousAt_bet hpn) continuousAt_fst
      exact continuous_ofReal.continuousAt.comp ((h2.inv₀ hbp.ne').pow j₀)
    exact continuousAt_fst.prodMk (h1.mul continuousAt_snd)
  have hx_c : ContinuousAt (x j₀) p := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => (p.1, Φ p.1 (sc p.1 j₀ p.2))) p :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := fun p : ℂ × ℂ => Φ p.1 p.2) (f :=
          fun p : ℂ × ℂ => (p.1, sc p.1 j₀ p.2))
        (L.Φc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp1, hsc j₀ le_rfl⟩)) hsc_c)
    have h2 := ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun p : ℂ × ℂ => (p.1,
        Φ p.1 (sc p.1 j₀ p.2))) (x := p)
      (NB.continuousAt hn hψ.continuousOn h hp0 (hin j₀ le_rfl)) h1
    exact h2.sub (ContinuousAt.comp (g := y) (hyc _ hp0) continuousAt_fst)
  have hx4 := (hx j₀ le_rfl).trans hr₀2
  refine ⟨hp1, ?_, ?_, fun j hj => ⟨hsc j hj, ?_⟩⟩
  · refine ContinuousAt.mul (ContinuousAt.pow (ContinuousAt.comp (g := Λ) (hΛc _ hp0)
      continuousAt_fst) _) ?_
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ => Loc.X χ ρ' p.1 p.2) (f := fun p => (p.1,
        x j₀ p)) (L.X_cont hp1 hx4)
      (continuousAt_fst.prodMk hx_c)
  · have d1 : DifferentiableAt ℂ (fun w => Φ p.1 (sc p.1 j₀ w)) p.2 := DifferentiableAt.comp (g :=
      Φ p.1) (f := fun w => sc p.1 j₀ w) p.2
      ((L.hΦ _ hp1).diff.differentiableAt (isOpen_ball.mem_nhds (hsc j₀ le_rfl)))
          (by unfold sc; fun_prop)
    have d2 : DifferentiableAt ℂ (fun w => φ p.1 (Φ p.1 (sc p.1 j₀ w))) p.2 :=
      DifferentiableAt.comp (g := φ p.1) (f := fun w => Φ p.1 (sc p.1 j₀ w)) p.2 ((h _ hp0).da
          (hin j₀ le_rfl)) d1
    have d3 : DifferentiableAt ℂ (fun w => x j₀ (p.1, w)) p.2 := d2.sub_const (y p.1)
    have d4 : DifferentiableAt ℂ (fun w => ej j₀ (p.1, w)) p.2 :=
      DifferentiableAt.comp (g := Loc.X χ ρ' p.1) (f := fun w => x j₀ (p.1, w)) p.2 (L.X_diff hp1
          hx4) d3
    exact d4.const_mul (Λ p.1 ^ j₀)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e : (Λ p.1)⁻¹ ^ (j₀ + i) * (Λ p.1 ^ j₀ * ej j₀ p) = ej (j₀ + i) p := by
      rw [← hall i, inv_pow, pow_add]; field_simp
    change (Λ p.1)⁻¹ ^ (j₀ + i) * (Λ p.1 ^ j₀ * ej j₀ p) ∈ _ ∧ y p.1 + χ p.1 ((Λ p.1)⁻¹ ^ (j₀ + i)
        * (Λ p.1 ^ j₀ * ej j₀ p)) = _
    rw [e]
    refine ⟨(hX _ hj).1, ?_⟩
    rw [(hX _ hj).2.1]; simp only [x]; ring

/--
How `E μ` is made of the coordinates `Φ` of `B` at `1` and `χ` of `f^q` at `y`: `y + χ(κ^{-j}
E(w)) = φ(Φ(β^{-j} w))` for large `j`,
`κ = λ^r`. -/
def ELink (c : ℂ) (φ : ℂ → ℂ) (q : ℕ) (μ y lam κ : ℂ) (E : ℂ → ℂ) : Prop :=
  ∃ (ρ ρ' : ℝ) (Φ χ : ℂ → ℂ),
    PhiG μ ρ Φ ∧
      0 < ρ' ∧
        DifferentiableOn ℂ χ (ball 0 ρ') ∧
          χ 0 = 0 ∧
            HasDerivAt χ 1 0 ∧
              (∀ v ∈ ball (0 : ℂ) ρ',
                  lam * v ∈ ball (0 : ℂ) ρ' → (f c)^[q] (y + χ v) = y + χ (lam * v)) ∧
                ∀ w : ℂ,
                  0 < w.im →
                    ∀ᶠ j in atTop,
                      sc μ j w ∈ ball (0 : ℂ) ρ ∧
                        (κ⁻¹) ^ j * E w ∈ ball (0 : ℂ) ρ' ∧
                          y + χ ((κ⁻¹) ^ j * E w) = φ (Φ (sc μ j w))

/-- **[Jas26b, Appendix B.3]**, with joint continuity: the map `E`. Here `f^q` fixes the landing
point `y(μ)` of the arm of `D_0`, with multiplier
`λ(μ)`, and `n = q r`. -/
theorem exists_areaMap (hn : 0 < n) (hqr : q * r = n) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ)) (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[q] (y μ) = y μ) (hland : ∀ μ ∈ ball (0 : ℂ) 1,
        Land (φ μ) (y μ))
    (hyf : ∀ μ ∈ ball (0 : ℂ) 1, y μ ∈ frontier (φ μ '' ball 0 1)) (hrep : ∀ μ ∈ ball (0 : ℂ) 1,
        1 < ‖m q (ψ μ) (y μ)‖) :
    ∃ E : ℂ → ℂ → ℂ, AreaMap r (fun μ => m q (ψ μ) (y μ)) E ∧
      ∀ μ ∈ ball (0 : ℂ) 1, ELink (ψ μ) (φ μ) q μ (y μ) (m q (ψ μ) (y μ)) (m q (ψ μ) (y μ) ^ r)
          (E μ) := by
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hdat : ∀ μ, ∃ (s ρ ρ' : ℝ) (Φ χ : ℂ → ℂ → ℂ), μ ∈ ball (0 : ℂ) 1 → Loc ψ y q μ s ρ ρ' Φ χ
      := fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨s, ρ, ρ', Φ, χ, L⟩ := exists_loc hψ hy hf hrep hμ
      exact ⟨s, ρ, ρ', Φ, χ, fun _ => L⟩
    · exact ⟨0, 0, 0, 0, 0, fun a => absurd a hμ⟩
  choose s ρ ρ' Φ χ hL using hdat
  set l : ℂ → ℂ := fun μ => m q (ψ μ) (y μ)
  set E : ℂ → ℂ → ℂ := fun μ w => limUnder atTop fun j : ℕ => (φ μ (Φ μ μ (sc μ j w)) - y μ)
      / ((l μ ^ r)⁻¹) ^ j
  have hl1 : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖l μ ^ r‖ :=
    fun μ hμ => by rw [norm_pow]; exact one_lt_pow₀ (hrep μ hμ) hr0
  -- `E` has the local form
  have key : ∀ μ₀ ∈ ball (0 : ℂ) 1, ∀ w₀ : ℂ, 0 < w₀.im → ∃ (e : ℂ × ℂ → ℂ) (j₀ : ℕ),
      ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, w₀),
      p.1 ∈ ball μ₀ (s μ₀) ∧ ContinuousAt e p ∧ DifferentiableAt ℂ (fun w => e (p.1, w))
          p.2 ∧ E p.1 p.2 = e p ∧ ∀ j ≥ j₀,
        sc p.1 j p.2 ∈ ball (0 : ℂ) (ρ μ₀) ∧ ((l p.1 ^ r)⁻¹) ^ j * e p ∈ ball (0 : ℂ) (ρ' μ₀) ∧
        y p.1 + χ μ₀ p.1 (((l p.1 ^ r)⁻¹) ^ j * e p) = φ p.1 (Φ μ₀ p.1 (sc p.1 j p.2)) := by
    intro μ₀ hμ₀ w₀ hw₀
    have L := hL μ₀ hμ₀
    obtain ⟨e, j₀, H⟩ := local_E hn hqr hψ h hy hf hland L hw₀
    refine ⟨e, j₀, H.mono fun p ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, ?_, a4⟩⟩
    have hp0 := L.sub a1
    have hpn : ‖p.1‖ < 1 := by simpa using hp0
    have hΛ := hl1 p.1 hp0
    have hΛ0 : l p.1 ^ r ≠ 0 := norm_pos_iff.1 (one_pos.trans hΛ)
    have h1 : Tendsto (fun j : ℕ => ((l p.1 ^ r)⁻¹) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hΛ)
    have h2 := tendsto_quot (L.χ1 _ a1) (L.χ0 _ a1) h1 (Eventually.of_forall fun j => pow_ne_zero
        _ (inv_ne_zero hΛ0)) (e p)
    rw [one_mul] at h2
    refine Tendsto.limUnder_eq (h2.congr' ?_)
    have hU := (sc_tendsto hpn p.2).eventually (((hL p.1 hp0).hΦ p.1 (mem_ball_self (hL p.1
        hp0).s_pos)).unique hpn (L.hΦ _ a1))
    filter_upwards [hU, eventually_ge_atTop j₀] with j hj hj'
    rw [hj, ← (a4 j hj').2.2, add_sub_cancel_left]
  -- at one parameter
  have key1 : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → ∀ᶠ j in atTop, sc μ j w ∈ ball (0 : ℂ)
      (ρ μ) ∧
      ((l μ ^ r)⁻¹) ^ j * E μ w ∈ ball (0 : ℂ) (ρ' μ) ∧ y μ + χ μ μ (((l μ ^ r)⁻¹) ^ j * E μ w) =
          φ μ (Φ μ μ (sc μ j w)) := by
    intro μ hμ w hw
    obtain ⟨e, j₀, H⟩ := key μ hμ w hw
    obtain ⟨-, -, -, a3, a4⟩ := H.self_of_nhds
    simp only at a3 a4
    rw [a3]
    exact (eventually_ge_atTop j₀).mono a4
  have hLμ : ∀ μ ∈ ball (0 : ℂ) 1, μ ∈ ball μ (s μ) := fun μ hμ => mem_ball_self (hL μ hμ).s_pos
  have hΦm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → ∀ j, sc μ j w ∈ ball (0 : ℂ) (ρ μ)
      → Φ μ μ (sc μ j w) ∈ ball (0 : ℂ) 1 :=
    fun μ hμ w hw j hj => ((hL μ hμ).hΦ μ (hLμ μ hμ)).maps _ hj (sc_im (by simpa using hμ) j hw)
  -- the injectivity relation with exponent `i ≥ 0`
  have hinj : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w w' : ℂ, 0 < w.im → 0 < w'.im → ∀ i : ℕ, E μ w =
      l μ ^ i * E μ w' →
      ∃ a : ℕ, w / w' = (bet μ : ℂ) ^ a := by
    intro μ hμ w w' hw hw' i he
    have hμn : ‖μ‖ < 1 := by simpa using hμ
    have L := hL μ hμ
    have hP := L.hΦ μ (hLμ μ hμ)
    have hN := h μ hμ
    set a := q * i / n
    have hsm : ∀ᶠ j in atTop, (bet μ : ℂ) ^ a * sc μ j w' ∈ ball (0 : ℂ) (ρ μ) := by
      have := (sc_tendsto hμn w').const_mul ((bet μ : ℂ) ^ a)
      rw [mul_zero] at this
      exact this.eventually (ball_mem_nhds _ hP.pos)
    obtain ⟨j, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1⟩ := ((key1 μ hμ w hw).and ((key1 μ hμ w' hw').and
        hsm)).exists
    have e1 : ((l μ ^ r)⁻¹) ^ j * E μ w = l μ ^ i * (((l μ ^ r)⁻¹) ^ j * E μ w') := by rw [he]; ring
    have h1 := L.χ_iter (hLμ μ hμ) i (v := ((l μ ^ r)⁻¹) ^ j * E μ w') (by
      change l μ ^ i * _ ∈ _
      rw [← e1]; exact a2)
    change _ = y μ + χ μ μ (l μ ^ i * _) at h1
    rw [← e1, a3, b3] at h1
    have hb' := hΦm μ hμ w' hw' j b1
    have hb := hΦm μ hμ w hw j a1
    have h2 : q * i = q * i % n + n * a := (Nat.mod_add_div _ _).symm
    rw [h2, iterate_add_apply, iterate_mul, hN.iter hμn hb'] at h1
    have hb'' := Bl_iter_mem hμn hb' a
    rcases Nat.eq_zero_or_pos (q * i % n) with h3 | h3
    · rw [h3, iterate_zero, id] at h1
      have h4 := hN.inj hb'' hb h1
      rw [hP.iter hμn a c1] at h4
      have h5 := hP.inj c1 a1 h4
      refine ⟨a, ?_⟩
      have hw0 : w' ≠ 0 := fun e => by rw [e] at hw'; simp at hw'
      have hs0 : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < bet μ := one_pos.trans (bet_gt hμn)
        refine ofReal_ne_zero.2 ?_; positivity
      rw [div_eq_iff hw0]
      simp only [sc] at h5
      exact mul_left_cancel₀ hs0 (by linear_combination -h5)
    · exact absurd ⟨_, hb, h1.symm⟩ (hN.disj _ h3 (Nat.mod_lt _ hn) _ hb'')
  have hE0 : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w : ℂ, 0 < w.im → E μ w ≠ 0 := fun μ hμ w hw h0 => by
    obtain ⟨j, a1, -, a3⟩ := (key1 μ hμ w hw).exists
    rw [h0, mul_zero, (hL μ hμ).χ0 μ (hLμ μ hμ), add_zero] at a3
    have := hyf μ hμ
    rw [(h μ hμ).isOpen_image.frontier_eq] at this
    exact this.2 (a3 ▸ ⟨_, hΦm μ hμ w hw j a1, rfl⟩)
  refine ⟨E, ⟨fun μ hμ w hw => ?_, fun μ hμ w hw => hE0 μ hμ w hw, fun μ hμ w hw => ?_,
      fun μ hμ w hw w' hw' j he => ?_, fun p hp => ?_⟩,
    fun μ hμ => ⟨ρ μ, ρ' μ, Φ μ μ, χ μ μ, (hL μ hμ).hΦ μ (hLμ μ hμ), (hL μ hμ).ρ'_pos,
        (hL μ hμ).χd μ (hLμ μ hμ), (hL μ hμ).χ0 μ (hLμ μ hμ),
      (hL μ hμ).χ1 μ (hLμ μ hμ), (hL μ hμ).χe μ (hLμ μ hμ), key1 μ hμ⟩⟩
  · obtain ⟨e, j₀, H⟩ := key μ hμ w hw
    have h1 : (fun w' => E μ w') =ᶠ[𝓝 w] fun w' => e (μ, w') := by
      have : Tendsto (fun w' : ℂ => (μ, w')) (𝓝 w) (𝓝 (μ, w)) := tendsto_const_nhds.prodMk_nhds
          tendsto_id
      exact (this.eventually H).mono fun w' hw' => hw'.2.2.2.1
    exact (H.self_of_nhds.2.2.1.congr_of_eventuallyEq h1).differentiableWithinAt
  · -- scaling
    have hμn : ‖μ‖ < 1 := by simpa using hμ
    have hβ : 0 < bet μ := one_pos.trans (bet_gt hμn)
    have hβw : 0 < ((bet μ : ℂ) * w).im := by rw [im_ofReal_mul]; exact mul_pos hβ hw
    have hΛ0 : l μ ^ r ≠ 0 := norm_pos_iff.1 (one_pos.trans (hl1 μ hμ))
    obtain ⟨j, ⟨a1, a2, a3⟩, b1⟩ := ((key1 μ hμ w hw).and
      ((tendsto_add_atTop_nat 1).eventually (key1 μ hμ _ hβw))).exists
    obtain ⟨b1, b2, b3⟩ := b1
    have e : sc μ (j + 1) ((bet μ : ℂ) * w) = sc μ j w :=
      by rw [← sc_succ hμn j w]; simp only [sc]; ring
    rw [e, ← a3] at b3
    have h1 := (hL μ hμ).injχ (hLμ μ hμ) b2 a2 (add_left_cancel b3)
    change E μ ((bet μ : ℂ) * w) = l μ ^ r * E μ w
    rw [pow_succ, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (pow_ne_zero j (inv_ne_zero hΛ0)) h1
    rw [← h2, mul_inv_cancel_left₀ hΛ0]
  · change ∃ i : ℤ, w / w' = (bet μ : ℂ) ^ i
    change _ = l μ ^ j at he
    have hl0 : l μ ≠ 0 := norm_pos_iff.1 (one_pos.trans (hrep μ hμ))
    obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [zpow_natCast, div_eq_iff (hE0 μ hμ w' hw')] at he
      obtain ⟨a, ha⟩ := hinj μ hμ w w' hw hw' i he
      exact ⟨a, by rw [ha, zpow_natCast]⟩
    · have he' : E μ w' = l μ ^ i * E μ w := by
        rw [zpow_neg, zpow_natCast, div_eq_iff (hE0 μ hμ w' hw')] at he
        rw [he, mul_inv_cancel_left₀ (pow_ne_zero _ hl0)]
      obtain ⟨a, ha⟩ := hinj μ hμ w' w hw' hw i he'
      exact ⟨-a, by rw [zpow_neg, zpow_natCast, ← ha, inv_div]⟩
  · obtain ⟨e, j₀, H⟩ := key p.1 hp.1 p.2 hp.2
    have h1 : (fun p : ℂ × ℂ => E p.1 p.2) =ᶠ[𝓝 p] e := H.mono fun p' hp' => hp'.2.2.2.1
    exact (H.self_of_nhds.2.1.congr_of_eventuallyEq h1).continuousWithinAt

end

/-! ## 9. Appendix B.4: the vertices are on the boundaries of the basins -/

/-- Zeros of a holomorphic function can be divided out. -/
lemma divide {ι : Type*} {U : Set ℂ} (hU : IsOpen U) (s : Finset ι)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ∈ U) (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (h0 : ∀ i ∈ s, g (z i) = 0) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q U ∧ ∀ w, g w = (∏ i ∈ s, (w - z i)) * Q w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, fun w => by simp⟩
  | insert a s ha
    ih =>
    obtain ⟨Q, hQ, hQe⟩ :=
      ih (fun i hi' => hz i (Finset.mem_insert_of_mem hi'))
        (fun i hi' j hj =>
          hi i (Finset.mem_insert_of_mem hi') j (Finset.mem_insert_of_mem hj))
        (fun i hi' => h0 i (Finset.mem_insert_of_mem hi'))
    have ha' := Finset.mem_insert_self a s
    have hQa : Q (z a) = 0 := by
      have h1 := hQe (z a)
      rw [h0 a ha'] at h1
      refine
        (mul_eq_zero.1 h1.symm).resolve_left
          (Finset.prod_ne_zero_iff.2 fun i hi' h2 => ha ?_)
      rw [hi a ha' i (Finset.mem_insert_of_mem hi') (sub_eq_zero.1 h2)]; exact hi'
    refine
      ⟨dslope Q (z a), (Complex.differentiableOn_dslope (hU.mem_nhds (hz a ha'))).2 hQ,
        fun w => ?_⟩
    have h2 := sub_smul_dslope Q (z a) w
    rw [hQa, sub_zero, smul_eq_mul] at h2
    rw [Finset.prod_insert ha, hQe w, ← h2]; ring

/-- the bound that follows from the maximum principle -/
lemma prod_bound {ι : Type*} {α : ℂ} {r M : ℝ} (hr : 0 < r) (s : Finset ι)
    (z : ι → ℂ) (hz : ∀ i ∈ s, z i ∈ ball α (r / 2))
    (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h0 : ∀ i ∈ s, g (z i) = 0) (hM : ∀ w ∈ closedBall α r, ‖g w‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall α r) : ‖g w‖ ≤ M / (r / 2) ^ s.card * ∏ i ∈ s, ‖w - z i‖ :=
  by
  obtain ⟨Q, hQ, hQe⟩ :=
    divide isOpen_univ s z (fun _ _ => mem_univ _) hi hg.differentiableOn h0
  have hQd : Differentiable ℂ Q := differentiableOn_univ.1 hQ
  have h1 : ‖Q w‖ ≤ M / (r / 2) ^ s.card :=
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQd.diffContOnCl
        (fun x hx => ?_) (by rwa [closure_ball _ hr.ne'])
    rw [frontier_ball _ hr.ne', mem_sphere_iff_norm] at hx
    have h2 : (r / 2) ^ s.card ≤ ‖∏ i ∈ s, (x - z i)‖ :=
      by
      rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi' => ?_
      have h3 := mem_ball_iff_norm.1 (hz i hi')
      have h4 := norm_sub_le_norm_sub_add_norm_sub x (z i) α
      linarith
    have h3 := hM x (by rw [mem_closedBall_iff_norm]; exact hx.le)
    rw [hQe x, norm_mul] at h3
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h3
  rw [hQe w, norm_mul, norm_prod, mul_comm]
  gcongr

/--
**Counting zeros** (the part of Hurwitz' theorem that is used): if `N` distinct zeros of `H_x`
tend to `α`, the limit has a zero of
order at least `N` at `α`. -/
lemma order_ge {ι X : Type*} {l : Filter X} [l.NeBot] {H : X → ℂ → ℂ}
    {H₀ : ℂ → ℂ} {α : ℂ} (hd : ∀ x, Differentiable ℂ (H x)) (hH₀ : AnalyticAt ℂ H₀ α)
    (hlim : ∀ w, Tendsto (fun x => H x w) l (𝓝 (H₀ w))) {M : ℝ}
    (hM : ∀ᶠ x in l, ∀ w ∈ closedBall α 1, ‖H x w‖ ≤ M) (s : Finset ι) {z : ι → X → ℂ}
    (hz : ∀ i ∈ s, Tendsto (z i) l (𝓝 α))
    (hi : ∀ᶠ x in l, ∀ i ∈ s, ∀ j ∈ s, z i x = z j x → i = j)
    (h0 : ∀ᶠ x in l, ∀ i ∈ s, H x (z i x) = 0) : (s.card : ℕ∞) ≤ analyticOrderAt H₀ α :=
  by
  have hb : ∀ w ∈ closedBall α 1, ‖H₀ w‖ ≤ M / (1 / 2) ^ s.card * ‖w - α‖ ^ s.card :=
    fun w hw =>
    by
    have h1 :
      Tendsto (fun x => M / (1 / 2) ^ s.card * ∏ i ∈ s, ‖w - z i x‖) l
        (𝓝 (M / (1 / 2) ^ s.card * ∏ i ∈ s, ‖w - α‖)) :=
      (tendsto_finsetProd s fun i hi' => (tendsto_const_nhds.sub (hz i hi')).norm).const_mul
        _
    rw [Finset.prod_const] at h1
    refine le_of_tendsto_of_tendsto (hlim w).norm h1 ?_
    have h2 : ∀ᶠ x in l, ∀ i ∈ s, z i x ∈ ball α (1 / 2) :=
      (Finset.eventually_all s).2 fun i hi' =>
        (hz i hi').eventually (ball_mem_nhds _ (half_pos one_pos))
    filter_upwards [hM, hi, h0, h2] with x a1 a2 a3 a4
    exact prod_bound one_pos s (fun i => z i x) a4 a2 (hd x) a3 a1 hw
  by_contra! hlt
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hp] at hlt
  have hlt' : p < s.card := by exact_mod_cast hlt
  obtain ⟨g, hg, hg0, hge⟩ := hH₀.analyticOrderAt_eq_natCast.1 hp.symm
  refine hg0 (norm_le_zero_iff.1 ?_)
  have h1 :
    Tendsto (fun w => M / (1 / 2) ^ s.card * ‖w - α‖ ^ (s.card - p)) (𝓝[≠] α) (𝓝 0) :=
    by
    have :
      Tendsto (fun w => M / (1 / 2) ^ s.card * ‖w - α‖ ^ (s.card - p)) (𝓝 α)
        (𝓝 (M / (1 / 2) ^ s.card * ‖α - α‖ ^ (s.card - p))) :=
      (by fun_prop :
            Continuous fun w => M / (1 / 2) ^ s.card * ‖w - α‖ ^ (s.card - p)).tendsto
        α
    rw [sub_self, norm_zero, zero_pow (by omega), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine
    le_of_tendsto_of_tendsto (hg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) h1
      ?_
  filter_upwards [nhdsWithin_le_nhds hge,
    nhdsWithin_le_nhds (closedBall_mem_nhds α one_pos), self_mem_nhdsWithin] with w a1 a2 a3
  have h2 := hb w a2
  have h3 : 0 < ‖w - α‖ := norm_pos_iff.2 (sub_ne_zero.2 a3)
  rw [a1, norm_smul, norm_pow, ← Nat.sub_add_cancel hlt'.le, pow_add _ (s.card - p),
    pow_add ‖w - α‖] at h2
  rw [← Nat.sub_add_cancel hlt'.le, pow_add _ (s.card - p), Nat.add_sub_cancel]
  have h4 :
    ‖w - α‖ ^ p * ‖g w‖ ≤
      ‖w - α‖ ^ p * (M / ((1 / 2) ^ (s.card - p) * (1 / 2) ^ p) * ‖w - α‖ ^ (s.card - p)) :=
    by refine h2.trans (le_of_eq ?_); ring
  exact le_of_mul_le_mul_left h4 (by positivity)

/--
PROVED (`PlaneRest.parabolicFact`; Fatou, Leau): the parabolic cycle of `z² + c`. If a point `α`
of exact period `q` has a primitive `k`-th root of unity as its
multiplier, then every fixed point of `f^{kq}` with multiplier `1` is on the cycle of `α` ("at the
root every cycle other than the parabolic one is
repelling"), and `f^{kq} - id` vanishes at `α` to the order `k + 1`: there is one cycle of petals,
since every such cycle attracts the critical
orbit. [Milnor, Dynamics in one complex variable (1990), Theorems 7.6 and 7.10]; the same facts
are fields of `RootData` in RootCycle.lean.
-/
def ParabolicFact : Prop :=
  ∀ (c α : ℂ) (q k : ℕ),
    0 < q →
      0 < k →
        minimalPeriod (f c) α = q →
          IsPrimitiveRoot (m q c α) k →
            (∀ z, (f c)^[k * q] z = z → m (k * q) c z = 1 → ∃ i : ℕ, (f c)^[i] α = z) ∧
              analyticOrderAt (fun z => (f c)^[k * q] z - z) α = (k + 1 : ℕ)

lemma differentiableOn_iter {ψ y : ℂ → ℂ} {U : Set ℂ} (hψ : DifferentiableOn ℂ ψ U)
    (hy : DifferentiableOn ℂ y U) (l : ℕ) :
    DifferentiableOn ℂ (fun μ => (f (ψ μ))^[l] (y μ)) U := fun μ hμ =>
  (differentiable_J l (ψ μ, y μ)).comp_differentiableWithinAt (f := fun μ => (ψ μ, y μ))
    (s := U) μ ((hψ μ hμ).prodMk (hy μ hμ))

/-- the period of the attracting cycle is exactly `n` -/
lemma NB.period {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ} (h : NB c n μ φ) (hn : 0 < n) :
    minimalPeriod (f c) (φ 0) = n :=
  by
  have hp : IsPeriodicPt (f c) n (φ 0) := h.fix
  refine le_antisymm (hp.minimalPeriod_le hn) ?_
  by_contra! hlt
  exact
    h.disj _ (hp.minimalPeriod_pos hn) hlt 0 NB.zmem
      ⟨0, NB.zmem, iterate_minimalPeriod.symm⟩

/-- The landing points of the arms of `D_0`, as a holomorphic function on the component. -/
theorem exists_vertex {ψ : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ)) :
    ∃ y : ℂ → ℂ,
      DifferentiableOn ℂ y (ball 0 1) ∧
        ∀ μ ∈ ball (0 : ℂ) 1,
          (f (ψ μ))^[n] (y μ) = y μ ∧
            Land (φ μ) (y μ) ∧ y μ ∈ frontier (φ μ '' ball 0 1) ∧ 1 < ‖m n (ψ μ) (y μ)‖ :=
  by
  have hex :
    ∀ μ,
      ∃ y,
        μ ∈ ball (0 : ℂ) 1 →
          (f (ψ μ))^[n] y = y ∧
            Land (φ μ) y ∧ y ∈ frontier (φ μ '' ball 0 1) ∧ 1 < ‖m n (ψ μ) y‖ :=
    fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · have hμn : ‖μ‖ < 1 := by simpa using hμ
      obtain ⟨y, h1, h2, h3⟩ := (h μ hμ).exists_land hn hμn
      exact ⟨y, fun _ => ⟨h1, h3, h2, (h μ hμ).land_rep hn hμn h1 h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose y hy using hex
  exact
    ⟨y,
      land_analytic hn hψ h (fun μ hμ => (hy μ hμ).1) (fun μ hμ => (hy μ hμ).2.1)
        (fun μ hμ => (hy μ hμ).2.2.2),
      hy⟩

/--
`|ν| ≤ 2 log β`, so the multiplier of the landing point tends to `1` as `μ → 1` along the radius.
-/
lemma mult_to_one {ψ y : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ))
    (hyd : DifferentiableOn ℂ y (ball 0 1))
    (hy :
      ∀ μ ∈ ball (0 : ℂ) 1,
        (f (ψ μ))^[n] (y μ) = y μ ∧
          Land (φ μ) (y μ) ∧ y μ ∈ frontier (φ μ '' ball 0 1) ∧ 1 < ‖m n (ψ μ) (y μ)‖) :
    Tendsto (fun x : ℝ => m n (ψ x) (y x)) (𝓝[<] 1) (𝓝 1) :=
  by
  obtain ⟨E, hE, -⟩ :=
    exists_areaMap hn (mul_one n) hψ h hyd (fun μ hμ => (hy μ hμ).1)
      (fun μ hμ => (hy μ hμ).2.1) (fun μ hμ => (hy μ hμ).2.2.1)
      (fun μ hμ => (hy μ hμ).2.2.2)
  obtain ⟨ν, -, hν⟩ := hE.exists_nu (fun μ hμ => (hy μ hμ).2.2.2)
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hb : ∀ x ∈ Ico (0 : ℝ) 1, (x : ℂ) ∈ ball (0 : ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have h1 : Tendsto (fun x : ℝ => ν x) (𝓝[<] 1) (𝓝 0) :=
    by
    have h2 : Tendsto (fun x : ℝ => 2 * (1 - x)) (𝓝[<] 1) (𝓝 0) :=
      by
      have : Tendsto (fun x : ℝ => 2 * (1 - x)) (𝓝 1) (𝓝 (2 * (1 - 1))) :=
        (by fun_prop : Continuous fun x : ℝ => 2 * (1 - x)).tendsto 1
      rw [sub_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hev] with x hx
    obtain ⟨h3, h4⟩ := hν x (hb x hx)
    rw [pow_one] at h3
    have h5 : Real.log ‖m n (ψ x) (y x)‖ ≤ ‖ν x‖ := by
      rw [← h3, Complex.norm_exp, Real.log_exp];
      exact (le_abs_self _).trans (abs_re_le_norm _)
    have h6 := lb_real hx.1 hx.2
    have h7 := (lb_pos (μ := (x : ℂ)) (by simpa using hb x hx)).le
    have h8 : ‖ν x‖ ^ 2 ≤ 2 * ‖ν x‖ * (1 - x) := h4.trans (by gcongr)
    by_contra! h9
    nlinarith [hx.2]
  have h2 := (Complex.continuous_exp.tendsto 0).comp h1
  rw [exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hev] with x hx
  simp only [comp_apply]
  rw [(hν x (hb x hx)).1, pow_one]

lemma ultra_lim {X : Type*} (𝒰 : Ultrafilter X) {g : X → ℂ} {R : ℝ}
    (h : ∀ᶠ x in 𝒰, ‖g x‖ ≤ R) : ∃ a, Tendsto g 𝒰 (𝓝 a) :=
  by
  obtain ⟨a, -, ha⟩ :=
    (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' (𝒰.map g)
      (by
        change ∀ᶠ x in 𝒰, g x ∈ closedBall 0 R
        exact h.mono fun x hx => by rwa [mem_closedBall_zero_iff])
  exact ⟨a, ha⟩

private lemma iterate_undo_shift {α : Type*} {F : α → α} {z : α} {n : ℕ}
    (hn : 0 < n) (hz : F^[n] z = z) (i j : ℕ) :
    F^[(n - 1) * i] (F^[i + j] z) = F^[j] z := by
  rw [← iterate_add_apply]
  have hindex : (n - 1) * i + (i + j) = j + n * i := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hp]
    simp
    ring
  rw [hindex, iterate_add_apply, iterate_mul, iterate_fixed hz]

/--
**[Jas26b, Appendix B.4]**: the landing point of the arm of `D_0` is a vertex: `y = f^j ∘ V` on `𝔻`.
-/
theorem vertex_eq (hP : ParabolicFact) {ψ V y : ℂ → ℂ} {φ : ℂ → ℂ → ℂ} {nm k : ℕ} {ξ : ℂ}
    (hnm : 0 < nm) (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ1 : AnalyticAt ℂ ψ 1)
    (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) (k * nm) μ (φ μ)) (hV : Branch ψ nm (ball 0 1) V)
    (hVl : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ))
    (hyd : DifferentiableOn ℂ y (ball 0 1))
    (hy : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[k * nm] (y μ) = y μ ∧ Land (φ μ) (y μ) ∧
            y μ ∈ frontier (φ μ '' ball 0 1) ∧ 1 < ‖m (k * nm) (ψ μ) (y μ)‖) :
    ∃ j : ℕ, ∀ μ ∈ ball (0 : ℂ) 1, y μ = (f (ψ μ))^[j] (V μ) :=
  by
  set n := k * nm
  have hn : 0 < n := by positivity
  have hnmn : nm < n := by simp only [n]; nlinarith
  have hVn : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[n] (V μ) = V μ := fun μ hμ => by
    simp only [n]; rw [mul_comm, iterate_mul, iterate_fixed (fix_of_period (hV.per μ hμ))]
  have hξ1 : ξ ≠ 1 := hξ.ne_one (by omega)
        -- limits along an ultrafilter
  set 𝒰 := Ultrafilter.of (𝓝[<] (1 : ℝ))
  have h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[<] 1 := Ultrafilter.of_le _
  have hrad : Tendsto (fun x : ℝ => (x : ℂ)) 𝒰 (𝓝[ball 0 1] 1) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (h𝒰.trans nhdsWithin_le_nhds)
      simpa using this
    · refine h𝒰 ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have hev : ∀ᶠ x : ℝ in 𝒰, (x : ℂ) ∈ ball (0 : ℂ) 1 := (tendsto_nhdsWithin_iff.1 hrad).2
  have hψl : Tendsto (fun x : ℝ => ψ x) 𝒰 (𝓝 (ψ 1)) :=
    hψ1.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.1 hrad).1
  have hbd :
    ∀ {g : ℝ → ℂ}, (∀ᶠ x : ℝ in 𝒰, (f (ψ x))^[n] (g x) = g x) → ∃ a, Tendsto g 𝒰 (𝓝 a) :=
    fun {g} hg => by
    refine ultra_lim 𝒰 (R := max 3 (‖ψ 1‖ + 1)) ?_
    filter_upwards [hg, hψl.norm.eventually (gt_mem_nhds (lt_add_one _))] with x h1 h2
    exact periodic_le hn h1 (le_max_left _ _) (h2.le.trans (le_max_right _ _))
  obtain ⟨α, hα⟩ := hbd (g := fun x : ℝ => V x) (hev.mono fun x hx => hVn x hx)
  obtain ⟨w, hw⟩ := hbd (g := fun x : ℝ => φ x 0) (hev.mono fun x hx => (h x hx).fix)
  obtain ⟨y₁, hy₁⟩ := hbd (g := fun x : ℝ => y x) (hev.mono fun x hx => (hy x hx).1)
  have hfixl : ∀ {g : ℝ → ℂ} {a : ℂ} {p : ℕ}, Tendsto g 𝒰 (𝓝 a) →
        (∀ᶠ x : ℝ in 𝒰, (f (ψ x))^[p] (g x) = g x) → (f (ψ 1))^[p] a = a :=
    fun {g a p} h1 h2 =>
    tendsto_nhds_unique (tendsto_iter' hψl h1 p) (h1.congr' (h2.mono fun x hx => hx.symm))
  have hαm : m nm (ψ 1) α = ξ := tendsto_nhds_unique (tendsto_m hψl hα nm) (hVl.comp hrad)
  have hαf : (f (ψ 1))^[nm] α = α :=
    hfixl hα (hev.mono fun x hx => fix_of_period (hV.per x hx))
  have hαp : minimalPeriod (f (ψ 1)) α = nm :=
    by
    refine
      period_of_closure hnm (E := {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 = V p.1}) ?_ ?_
        hψ1 hαf (by rw [hαm]; exact hξ1)
    · rintro ⟨μ, z⟩ ⟨h1, h2⟩
      simp only at h1 h2 ⊢
      rw [h2]; exact hV.per μ h1
    · exact
        mem_closure_of_tendsto ((tendsto_nhdsWithin_iff.1 hrad).1.prodMk_nhds hα)
          (hev.mono fun x hx => ⟨hx, rfl⟩)
  obtain ⟨hP1, hP2⟩ := hP (ψ 1) α nm k hnm (by omega) hαp (by rw [hαm]; exact hξ)
  have hαn : (f (ψ 1))^[n] α = α := hfixl hα (hev.mono fun x hx => hVn x hx)
        -- the limits of the attracting cycle and of `y` are on the parabolic cycle
  have hback : ∀ {z : ℂ}, (∃ i : ℕ, (f (ψ 1))^[i] α = z) → ∃ i : ℕ, (f (ψ 1))^[i] z = α :=
    by
    rintro z ⟨i, rfl⟩
    refine ⟨(n - 1) * i, ?_⟩
    simpa only [add_zero, iterate_zero_apply] using iterate_undo_shift hn hαn i 0
  have hwm : m n (ψ 1) w = 1 :=
    tendsto_nhds_unique (tendsto_m hψl hw n)
      ((tendsto_nhdsWithin_iff.1 hrad).1.congr'
        (hev.mono fun x hx => ((h x hx).mult (by simpa using hx)).symm))
  obtain ⟨i₀, hi₀⟩ := hback (hP1 w (hfixl hw (hev.mono fun x hx => (h x hx).fix)) hwm)
  have hym : m n (ψ 1) y₁ = 1 :=
    tendsto_nhds_unique (tendsto_m hψl hy₁ n) ((mult_to_one hn hψ h hyd hy).mono_left h𝒰)
  obtain ⟨j₀, hj₀⟩ := hback (hP1 y₁ (hfixl hy₁ (hev.mono fun x hx => (hy x hx).1)) hym)
        -- at one parameter `f^{j₀} y = V`
  have hone : ∃ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 ∧ (f (ψ x))^[j₀] (y x) = V x :=
    by
    by_contra! hcon
    set z : ℕ → ℝ → ℂ := fun i x =>
      if i < k then (f (ψ x))^[i₀ + i * nm] (φ x 0)
      else if i = k then V x else (f (ψ x))^[j₀] (y x)
    have hz1 : ∀ i < k, z i = fun x : ℝ => (f (ψ x))^[i₀ + i * nm] (φ x 0) := fun i hi => by
      funext x; exact ite_eq_left hi
    have hz2 : z k = fun x : ℝ => V x := by funext x; simp [z]
    have hz3 : z (k + 1) = fun x : ℝ => (f (ψ x))^[j₀] (y x) := by funext x; simp [z]
    have hcases : ∀ i ∈ Finset.range (k + 2), i < k ∨ i = k ∨ i = k + 1 := fun i hi => by
      rw [Finset.mem_range] at hi; omega
    have hfixz : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 →
          ∀ i ∈ Finset.range (k + 2), (f (ψ x))^[n] (z i x) = z i x :=
      fun x hx i hi => by
      rcases hcases i hi with h1 | rfl | rfl
      · rw [hz1 i h1]; exact iter_fix (h x hx).fix _
      · rw [hz2]; exact hVn x hx
      · rw [hz3]; exact iter_fix (hy x hx).1 _
    have hmain :=
      order_ge (l := (𝒰 : Filter ℝ)) (H := fun x w => (f (ψ x))^[n] w - w) (H₀ := fun w =>
        (f (ψ 1))^[n] w - w) (α := α) (M :=
        sSup
          ((fun p : ℂ × ℂ => ‖(f p.1)^[n] p.2 - p.2‖) ''
            (closedBall (ψ 1) 1 ×ˢ closedBall α 1)))
        (z := z)
        (fun x w => ((hasDerivAt_iter n (ψ x) w).differentiableAt.sub differentiableAt_id))
        (by
          have : Differentiable ℂ fun w => (f (ψ 1))^[n] w - w := fun w =>
            (hasDerivAt_iter n (ψ 1) w).differentiableAt.sub differentiableAt_id
          exact this.analyticAt α)
        (fun w => (tendsto_iter' hψl tendsto_const_nhds n).sub tendsto_const_nhds)
        (by
          have hc : Continuous fun p : ℂ × ℂ => ‖(f p.1)^[n] p.2 - p.2‖ :=
            ((contDiff_J n).continuous.sub continuous_snd).norm
          have hK : IsCompact (closedBall (ψ 1) 1 ×ˢ closedBall α 1) :=
            (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
          filter_upwards [hψl.eventually (closedBall_mem_nhds _ one_pos)] with x hx w hw
          exact le_csSup (hK.image hc).bddAbove ⟨(ψ x, w), ⟨hx, hw⟩, rfl⟩)
        (Finset.range (k + 2))
        (fun i hi => by
          rcases hcases i hi with h1 | rfl | rfl
          · rw [hz1 i h1]
            have h2 := tendsto_iter' hψl hw (i₀ + i * nm)
            rwa [add_comm i₀, iterate_add_apply, hi₀, mul_comm i, iterate_mul,
              iterate_fixed hαf, add_comm, mul_comm nm] at h2
          · rw [hz2]; exact hα
          · rw [hz3]
            have h2 := tendsto_iter' hψl hy₁ j₀
            rwa [hj₀] at h2)
        (by
          filter_upwards [hev] with x hx
          have hx1 : ‖(x : ℂ)‖ < 1 := by simpa using hx
          have hN := h x hx
          have hNp := hN.period hn
          have hNper : φ x 0 ∈ periodicPts (f (ψ x)) := mk_mem_periodicPts hn hN.fix
          have a1 : ∀ i < k, ∀ j < k, z i x = z j x → i = j := fun i hi j hj e =>
            by
            rw [hz1 i hi, hz1 j hj] at e
            have e1 := congrArg (f (ψ x))^[(n - 1) * i₀] e
            simp only [iterate_undo_shift hn hN.fix] at e1
            have e2 :=
              iterate_injOn_Iio_minimalPeriod (f := f (ψ x)) (x := φ x 0)
                (by rw [mem_Iio, hNp]; exact Nat.mul_lt_mul_of_pos_right hi hnm)
                (by rw [mem_Iio, hNp]; exact Nat.mul_lt_mul_of_pos_right hj hnm) e1
            exact Nat.eq_of_mul_eq_mul_right hnm e2
          have b1 : ∀ i < k, m n (ψ x) (z i x) = x := fun i hi => by
            rw [hz1 i hi]
            exact (m_iter hN.fix _).trans (hN.mult hx1)
          have hrepV : 1 < ‖m n (ψ x) (V x)‖ :=
            by
            refine
              repelling hn hn hN.fix (by rw [hN.mult hx1]; exact hx1) (hVn x hx) fun i e =>
                ?_
            have := hV.per x hx
            rw [← e, minimalPeriod_apply_iterate hNper, hNp] at this
            omega
          have hrepy : 1 < ‖m n (ψ x) ((f (ψ x))^[j₀] (y x))‖ := by rw [m_iter (hy x hx).1]; exact
              (hy x hx).2.2.2
          have a2 : ∀ i < k, z i x ≠ z k x := fun i hi e =>
            by
            have := b1 i hi
            rw [e, hz2] at this
            simp only at this
            rw [this] at hrepV; linarith
          have a3 : ∀ i < k, z i x ≠ z (k + 1) x := fun i hi e =>
            by
            have := b1 i hi
            rw [e, hz3] at this
            simp only at this
            rw [this] at hrepy; linarith
          have a4 : z k x ≠ z (k + 1) x := fun e => by
            rw [hz2, hz3] at e
            exact hcon x hx e.symm
          intro i hi j hj e
          rcases hcases i hi with h1 | rfl | rfl <;> rcases hcases j hj with h2 | rfl | rfl
          · exact a1 i h1 j h2 e
          · exact absurd e (a2 i h1)
          · exact absurd e (a3 i h1)
          · exact absurd e.symm (a2 j h2)
          · rfl
          · exact absurd e a4
          · exact absurd e.symm (a3 j h2)
          · exact absurd e.symm a4
          · rfl)
        (by
          filter_upwards [hev] with x hx i hi
          rw [hfixz x hx i hi, sub_self])
    rw [hP2, Finset.card_range] at hmain
    have : k + 2 ≤ k + 1 := by exact_mod_cast hmain
    omega
  obtain ⟨x, hx, hxe⟩ := hone
  have hψa := hψ.analyticOnNhd isOpen_ball
  have hR1 : Root ψ n (ball 0 1) fun μ => (f (ψ μ))^[j₀] (y μ) :=
    ⟨differentiableOn_iter hψ hyd j₀, fun μ hμ => iter_fix (hy μ hμ).1 _⟩
  have hR2 : Root ψ n (ball 0 1) V := ⟨hV.diff, hVn⟩
  have heq := Root.unique isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hψ hR1 hR2 hx hxe (by
        rw [m_iter (hy x hx).1]
        intro e; have := (hy x hx).2.2.2; rw [e, norm_one] at this; exact lt_irrefl _ this)
  refine ⟨(n - 1) * j₀, fun μ hμ => ?_⟩
  have e1 := heq hμ
  rw [← e1, ← iterate_add_apply,
    show (n - 1) * j₀ + j₀ = n * j₀ by
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [hp]; simp; ring,
    iterate_mul, iterate_fixed (hy μ hμ).1]


/-! ## 10. Lemma 5.3 without the hypothesis `AreaMap` -/

/-- **`AreaMap` for a satellite component**: Appendices B.3 and B.4 together. -/
theorem exists_areaMap_sat (hB : BasinFact) (hP : ParabolicFact) {ψ V : ℂ → ℂ} {nm k : ℕ}
    {ξ : ℂ} (hnm : 0 < nm) (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ1 : AnalyticAt ℂ ψ 1)
    (hcyc :
      ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = k * nm ∧ m (k * nm) (ψ μ) z = μ)
    (hV : Branch ψ nm (ball 0 1) V)
    (hVl : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)) :
    ∃ E, AreaMap k (fun μ => m nm (ψ μ) (V μ)) E :=
  by
  have hn : 0 < k * nm := by positivity
  obtain ⟨φ, h⟩ := exists_NB hB hn hψ.continuousOn hcyc
  obtain ⟨y, hyd, hy⟩ := exists_vertex hn hψ h
  obtain ⟨j, hj⟩ := vertex_eq hP hnm hk hξ hψ hψ1 h hV hVl hyd hy
  have hVf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[nm] (V μ) = V μ := fun μ hμ =>
    fix_of_period (hV.per μ hμ)
  have hyf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[nm] (y μ) = y μ := fun μ hμ => by
    rw [hj μ hμ]; exact iter_fix (hVf μ hμ) j
  have hym : ∀ μ ∈ ball (0 : ℂ) 1, m nm (ψ μ) (y μ) = m nm (ψ μ) (V μ) := fun μ hμ => by
    rw [hj μ hμ]; exact m_iter (hVf μ hμ) j
  have hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m nm (ψ μ) (y μ)‖ := fun μ hμ =>
    by
    have h1 := (hy μ hμ).2.2.2
    rw [mul_comm, m_mul (hyf μ hμ), norm_pow] at h1
    by_contra! h2
    exact absurd h1 (not_lt.2 (pow_le_one₀ (norm_nonneg _) h2))
  obtain ⟨E, hE, -⟩ :=
    exists_areaMap hn (mul_comm nm k) hψ h hyd hyf (fun μ hμ => (hy μ hμ).2.1)
      (fun μ hμ => (hy μ hμ).2.2.1) hrep
  refine
    ⟨E, hE.diff, hE.ne, fun μ hμ w hw => ?_, fun μ hμ w hw w' hw' i hi =>
      hE.inj μ hμ w hw w' hw' i ?_, hE.cont⟩
  · rw [hE.scale μ hμ w hw, hym μ hμ]
  · rw [hi, hym μ hμ]

/-- `SatData` without the field `area`. The labels are those of `SatData`. -/
structure SatCore (κ εF : ℝ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ) : Prop where
  /-- [Jas26b, Theorem 2.1] for the parent, or the parent is the main cardioid. NEW -/
  parent : Chart.IsChart' κ ψp
  /-- [Jas26b, Theorem 2.1] for `H`. NEW -/
  chart : Chart.IsChart κ ψ
  nm_pos : 0 < nm
  two_le : 2 ≤ k
  prim : IsPrimitiveRoot ξ k
  /-- definition of "attached" -/
  root : ψ 1 = ψp ξ
  /--
  (2.1), [Jas26b, Proposition A.9]. NEW there, classical (Guckenheimer, McGehee; [Mil00b])
  -/
  der : deriv ψ 1 = -(ξ * deriv ψp ξ) / k ^ 2
  /--
  `ψ` is the inverse of the multiplier of the attracting cycle of `H`. ACCEPTED (Douady-Hubbard)
  -/
  cyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = k * nm ∧ m (k * nm) (ψ μ) z = μ
  /-- [Jas26b, Lemma 4.1(b)] with `j = 2`. NEW -/
  dist :
    ∀ μ : ℂ,
      ‖μ‖ < 1 + εF →
        μ ≠ 0 → ∀ i j : ℕ, i < j → j ≤ 2 * (k * nm) → (f (ψ μ))^[i] 0 ≠ (f (ψ μ))^[j] 0
  /--
  the vertices move holomorphically over `H`, Lemma 5.1(c). ACCEPTED (implicit function theorem)
  -/
  V_branch : Branch ψ nm (ball 0 1) V
  /--
  at the root of `H` the vertices become the parabolic cycle, of multiplier `ξ`. ACCEPTED [Mil00b]
  -/
  V_lim : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)
  /--
  near the root the extended chart of the parent is the inverse of the multiplier of the vertices.
  ACCEPTED
  -/
  V_chart : ∀ᶠ μ in 𝓝[ball 0 1] 1, ψp (m nm (ψ μ) (V μ)) = ψ μ
  /--
  at every root of unity `η ≠ 1` a component is attached to `H`; it has a chart (Theorem 2.1),
  (2.1) holds for it, and its
    chart is the inverse of the multiplier of its attracting cycle. NEW / ACCEPTED as for `H`
  -/
  sat :
    ∀ (r : ℕ) (η : ℂ),
      2 ≤ r →
        IsPrimitiveRoot η r →
          ∃ ψ' : ℂ → ℂ,
            Chart.IsChart κ ψ' ∧
              ψ' 1 = ψ η ∧
                deriv ψ' 1 = -(η * deriv ψ η) / r ^ 2 ∧
                  ∀ μ : ℂ,
                    ‖μ‖ < 1 →
                      ∃ z,
                        minimalPeriod (f (ψ' μ)) z = r * (k * nm) ∧
                          m (r * (k * nm)) (ψ' μ) z = μ

/-- The hypothesis `area` of `SatData` follows from its other fields and accepted facts. -/
theorem SatCore.satData (hB : BasinFact) (hP : ParabolicFact) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ}
    (D : SatCore κ εF ψp ψ nm k ξ V) : ∃ E, SatData κ εF ψp ψ nm k ξ V E :=
  by
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (1 + κ) := by rw [mem_ball_zero_iff, norm_one]; linarith [hκ.1]
  obtain ⟨E, hE⟩ :=
    exists_areaMap_sat hB hP D.nm_pos D.two_le D.prim
      (D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1])))
      (D.chart.diff.analyticAt (isOpen_ball.mem_nhds h1)) D.cyc D.V_branch D.V_lim
  exact
    ⟨E, D.parent, D.chart, D.nm_pos, D.two_le, D.prim, D.root, D.der, D.cyc, D.dist,
      D.V_branch, D.V_lim, D.V_chart, hE, D.sat⟩

/--
**[Jas26b, Lemma 5.3]**, with the map `E` of Appendix B.3 constructed. The statement is that of
`Vertex.lemma_5_3`.
-/
theorem lemma_5_3 (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ cV C : ℝ,
      0 < cV ∧
        cV < 1 / 2 ∧
          1 ≤ C ∧
            ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
              SatCore κ εF ψp ψ nm k ξ V →
                ∃ G Z : ℂ → ℂ,
                  -- (a)
                  (Branch ψ nm (ball 0 (1 + cV)) G ∧
                      EqOn G V (ball 0 1) ∧
                        (∀ μ ∈ ball (0 : ℂ) (1 + cV),
                            m nm (ψ μ) (G μ) ≠ 0 ∧ m nm (ψ μ) (G μ) ≠ 1) ∧
                          DifferentiableOn ℂ Z (ball 0 (1 + cV)) ∧
                            (∀ μ ∈ ball (0 : ℂ) (1 + cV),
                                m nm (ψ μ) (G μ) = ξ * exp (Z μ / k ^ 2)) ∧
                              (∀ μ ∈ ball (0 : ℂ) (1 + cV), ‖Z μ‖ ≤ C) ∧
                                Z 1 = 0 ∧
                                  deriv Z 1 = -1 ∧
                                    ∀ μ : ℂ, ‖μ‖ ≤ 1 → cV * (1 - μ.re) ≤ (Z μ).re) ∧
                    -- (b)
                    (∀ μ : ℂ, ‖μ - 1‖ < cV → ‖Z μ - (1 - μ)‖ ≤ C * ‖1 - μ‖ ^ 2) ∧
                      -- (c)
                      (‖(m nm (ψ 0) (G 0))⁻¹ - starRingEnd ℂ ξ‖ ≤ C / k ^ 2 ∧
                        1 / (C * k) ≤ 1 - (‖m nm (ψ 0) (G 0)‖ ^ k)⁻¹ ∧
                          1 - (‖m nm (ψ 0) (G 0)‖ ^ k)⁻¹ ≤ C / k) :=
  by
  obtain ⟨cV, C, h1, h2, h3, H⟩ := Vertex.lemma_5_3 hS hB hκ hεF hFκ
  refine ⟨cV, C, h1, h2, h3, fun ψp ψ nm k ξ V D => ?_⟩
  obtain ⟨E, hE⟩ := D.satData hB hP hκ
  exact H ψp ψ nm k ξ V E hE

/-- `Vertex.attached_fields` without the hypothesis `area`. -/
theorem attached_fields (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C₁ : ℝ,
      1 ≤ C₁ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
          SatCore κ εF ψp ψ nm k ξ V →
            ∃ Z : ℂ → ℂ,
              DifferentiableOn ℂ Z (ball 0 (1 + 1 / C₁)) ∧
                Z 1 = 0 ∧
                  (∀ μ : ℂ, ‖μ - 1‖ < 1 / C₁ → ‖Z μ - (1 - μ)‖ ≤ C₁ * ‖1 - μ‖ ^ 2) ∧
                    (∀ μ : ℂ, ‖μ‖ < 1 + 1 / C₁ → ‖Z μ‖ ≤ C₁) ∧
                      ∀ mm : ℂ → ℂ,
                        AnalyticAt ℂ mm (ψ 1) →
                          (∀ᶠ μ in 𝓝[ball 0 1] 1, mm (ψ μ) = m nm (ψ μ) (V μ)) →
                            ∀ᶠ μ in 𝓝 (1 : ℂ), mm (ψ μ) = ξ * exp (Z μ / k ^ 2) :=
  by
  obtain ⟨C₁, h1, H⟩ := Vertex.attached_fields hS hB hκ hεF hFκ
  refine ⟨C₁, h1, fun ψp ψ nm k ξ V D => ?_⟩
  obtain ⟨E, hE⟩ := D.satData hB hP hκ
  exact H ψp ψ nm k ξ V E hE

/-! ## 11. Lemma 5.1(a): the coordinates of all the basins -/

lemma Bl_surj {μ u : ℂ} (hμ : ‖μ‖ < 1) (hu : u ∈ ball (0 : ℂ) 1) :
    ∃ b ∈ ball (0 : ℂ) 1, Bl μ b = u :=
  by
  have hs := one_sub_ne hμ
  obtain ⟨w, hw⟩ :=
    IsAlgClosed.exists_pow_nat_eq
      ((μ * (1 - conj μ) - u * (conj μ * (1 - μ))) ^ 2 + 4 * (1 - μ) * (u * (1 - conj μ)))
      two_pos
  set b := (-(μ * (1 - conj μ) - u * (conj μ * (1 - μ))) + w) / (2 * (1 - μ)) with hb
  have h1 :
    (1 - μ) * b ^ 2 + (μ * (1 - conj μ) - u * (conj μ * (1 - μ))) * b - u * (1 - conj μ) =
      0 :=
    by rw [hb]; field_simp; linear_combination hw
  have hN :
    b * ((1 - μ) * b + μ * (1 - conj μ)) = u * ((1 - conj μ) + conj μ * (1 - μ) * b) := by
    linear_combination h1
  have hun : ‖u‖ < 1 := by simpa using hu
  have hb1 : ‖b‖ < 1 := by
    by_contra! hge
    have h2 := Bl_norm_id μ b
    have h3 : ‖(1 - conj μ) + conj μ * (1 - μ) * b‖ ≤ ‖(1 - μ) * b + μ * (1 - conj μ)‖ :=
      by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have := one_sub_pos hμ
      have h4 : ‖1 - μ‖ ^ 2 * (1 - ‖μ‖ ^ 2) * (1 - ‖b‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
      linarith
    have h5 := congrArg norm hN
    rw [norm_mul, norm_mul] at h5
    by_cases h0 : ‖(1 - μ) * b + μ * (1 - conj μ)‖ = 0
    · have h6 := norm_eq_zero.1 h0
      have h7 : ‖(1 - conj μ) + conj μ * (1 - μ) * b‖ = 0 :=
        le_antisymm (h3.trans h0.le) (norm_nonneg _)
      have h8 := norm_eq_zero.1 h7
      have h9 : (1 - conj μ) * (1 - μ * conj μ) = 0 := by
        linear_combination h8 - conj μ * h6
      rcases mul_eq_zero.1 h9 with h | h
      · exact one_sub_conj_ne hμ h
      · rw [mul_conj, normSq_eq_norm_sq, ← ofReal_one, ← ofReal_sub] at h
        exact (one_sub_pos hμ).ne' (ofReal_eq_zero.1 h)
    · have h6 : 0 < ‖(1 - μ) * b + μ * (1 - conj μ)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith [norm_nonneg u, norm_nonneg ((1 - conj μ) + conj μ * (1 - μ) * b)]
  exact
    ⟨b, by simpa using hb1, by rw [Bl, hN, mul_div_cancel_right₀ _ (Bl_den_ne hμ hb1.le)]⟩

/-- `B` has degree two. -/
lemma Bl_two {μ b b' b'' : ℂ} (hμ : ‖μ‖ < 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hb' : b' ∈ ball (0 : ℂ) 1) (hb'' : b'' ∈ ball (0 : ℂ) 1) (h1 : Bl μ b' = Bl μ b)
    (h2 : Bl μ b'' = Bl μ b) (h3 : b = b'' → Crit μ b) : b' = b ∨ b' = b'' :=
  by
  rw [mem_ball_zero_iff] at hb hb' hb''
  have hs := one_sub_ne hμ
  have d := Bl_den_ne hμ hb.le
  have d' := Bl_den_ne hμ hb'.le
  have d'' := Bl_den_ne hμ hb''.le
  set u := Bl μ b
  have e :
    b * ((1 - μ) * b + μ * (1 - conj μ)) = u * ((1 - conj μ) + conj μ * (1 - μ) * b) :=
    (div_eq_iff d).1 rfl
  have e' :
    b' * ((1 - μ) * b' + μ * (1 - conj μ)) = u * ((1 - conj μ) + conj μ * (1 - μ) * b') :=
    (div_eq_iff d').1 h1
  have e'' :
    b'' * ((1 - μ) * b'' + μ * (1 - conj μ)) =
      u * ((1 - conj μ) + conj μ * (1 - μ) * b'') :=
    (div_eq_iff d'').1 h2
  by_contra! hcon
  have a1 : (1 - μ) * (b' + b) + (μ * (1 - conj μ) - u * (conj μ * (1 - μ))) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hcon.1) (by linear_combination e' - e)
  by_cases hbb : b = b''
  · have hc := h3 hbb
    unfold Crit at hc
    have a2 :
      (2 * (1 - μ) * b + (μ * (1 - conj μ) - u * (conj μ * (1 - μ)))) *
          ((1 - conj μ) + conj μ * (1 - μ) * b) =
        0 :=
      by linear_combination hc + (conj μ * (1 - μ)) * e
    have a3 := (mul_eq_zero.1 a2).resolve_right d
    have a4 : (1 - μ) * (b' - b) = 0 := by linear_combination a1 - a3
    exact hcon.1 (sub_eq_zero.1 ((mul_eq_zero.1 a4).resolve_left hs))
  · have a2 : (1 - μ) * (b'' + b) + (μ * (1 - conj μ) - u * (conj μ * (1 - μ))) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hbb)) (by linear_combination e'' - e)
    have a4 : (1 - μ) * (b' - b'') = 0 := by linear_combination a1 - a2
    exact hcon.2 (sub_eq_zero.1 ((mul_eq_zero.1 a4).resolve_left hs))

lemma continuous_iter (c : ℂ) (n : ℕ) : Continuous (f c)^[n] :=
  Continuous.iterate (by unfold f; fun_prop) n

lemma f_neg (c z : ℂ) : f c (-z) = f c z := by simp [f]

lemma iter_neg {n : ℕ} (hn : 0 < n) (c z : ℂ) : (f c)^[n] (-z) = (f c)^[n] z := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply, iterate_succ_apply, f_neg]

/--
An open set that a connected set meets, but whose boundary it does not meet, contains it. -/
lemma sub_of_frontier {C U : Set ℂ} (hC : IsPreconnected C) (hU : IsOpen U)
    (h : (C ∩ U).Nonempty) (hf : ∀ x ∈ C, x ∉ frontier U) : C ⊆ U :=
  by
  refine hC.subset_of_closure_inter_subset hU h ?_
  rintro x ⟨hx1, hx2⟩
  by_contra hx3
  exact hf x hx2 (by rw [hU.frontier_eq]; exact ⟨hx1, hx3⟩)

namespace NB
variable {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ}

/-- The basin of the critical point is symmetric. -/
lemma symm (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {z : ℂ} (hz : z ∈ φ '' ball 0 1) :
    -z ∈ φ '' ball 0 1 := by
  have ho := h.isOpen_image
  have h1 : (fun z => -z) '' (φ '' ball 0 1) ⊆ φ '' ball 0 1 :=
    by
    refine
      sub_of_frontier
        (((convex_ball (0 : ℂ) 1).isPreconnected.image φ h.diff.continuousOn).image _
          (by fun_prop))
        ho ?_ ?_
    · obtain ⟨p, hp, hp0⟩ := h.zero
      exact ⟨0, ⟨0, ⟨p, hp, hp0⟩, by simp⟩, ⟨p, hp, hp0⟩⟩
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ hf
      have h2 := h.frontier_map hμ hf
      simp only at h2
      rw [iter_neg hn, h.eqn b hb, ho.frontier_eq] at h2
      exact h2.2 ⟨_, Bl_mem hμ hb, rfl⟩
  exact h1 ⟨z, hz, rfl⟩

/-- `B(b) = B(b')` only if `f` identifies the points `b`, `b'` of `D_0`. -/
lemma f_eq_of_Bl (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {b b' : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) (hb' : b' ∈ ball (0 : ℂ) 1) (he : Bl μ b' = Bl μ b) :
    f c (φ b') = f c (φ b) :=
  by
  obtain ⟨b'', hb'', h1⟩ := h.symm hn hμ ⟨b, hb, rfl⟩
  have h2 : Bl μ b'' = Bl μ b :=
    h.inj (Bl_mem hμ hb'') (Bl_mem hμ hb)
      (by rw [← h.eqn _ hb'', h1, iter_neg hn, h.eqn _ hb])
  rcases
    Bl_two hμ hb hb' hb'' he h2
      (fun e =>
        h.crit hn hμ hb (by rw [← e] at h1; exact CharZero.eq_neg_self_iff.1 h1)) with
    e | e
  · rw [e]
  · rw [e, h1, f_neg]

/-- `f^{n-1}` is injective on `D_1 = f(D_0)`. -/
lemma injOn_D1 (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) :
    InjOn (f c)^[n - 1] (f c '' (φ '' ball 0 1)) :=
  by
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ _ ⟨_, ⟨b', hb', rfl⟩, rfl⟩ e
  rw [← iterate_succ_apply, ← iterate_succ_apply, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hn, h.eqn _ hb, h.eqn _ hb'] at e
  exact h.f_eq_of_Bl hn hμ hb' hb (h.inj (Bl_mem hμ hb) (Bl_mem hμ hb') e)

lemma isOpen_D1 (h : NB c n μ φ) : IsOpen (f c '' (φ '' ball 0 1)) :=
  by
  have hd : AnalyticOnNhd ℂ (f c) univ := fun z _ =>
    (by unfold f; fun_prop : Differentiable ℂ (f c)).analyticAt z
  rcases hd.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h1
  · have h2 := hw 0 (mem_univ _)
    have h3 := hw 1 (mem_univ _)
    rw [← h2] at h3; simp [f] at h3
  · exact h1 _ (subset_univ _) h.isOpen_image

/-- the coordinate of `D_1`, `b_1 ∘ f = B ∘ b_0` -/
noncomputable def coord1 (c : ℂ) (n : ℕ) (φ : ℂ → ℂ) (u : ℂ) : ℂ :=
  invFunOn (f c)^[n - 1] (f c '' (φ '' ball 0 1)) (φ u)

lemma coord1_eq (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    coord1 c n φ (Bl μ b) = f c (φ b) := by
  have h1 : f c (φ b) ∈ f c '' (φ '' ball 0 1) := ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  have h2 : (f c)^[n - 1] (f c (φ b)) = φ (Bl μ b) := by
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, h.eqn _ hb]
  rw [coord1, ← h2]
  exact (h.injOn_D1 hn hμ).leftInvOn_invFunOn h1

lemma coord1_iter (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) : (f c)^[n - 1] (coord1 c n φ u) = φ u :=
  by
  obtain ⟨b, hb, rfl⟩ := Bl_surj hμ hu
  rw [h.coord1_eq hn hμ hb, ← iterate_succ_apply, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hn, h.eqn _ hb]

lemma coord1_diff (h : NB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) :
    DifferentiableOn ℂ (coord1 c n φ) (ball 0 1) := fun u hu =>
  by
  have hd : DifferentiableOn ℂ (f c)^[n - 1] (f c '' (φ '' ball 0 1)) := fun z _ =>
    (hasDerivAt_iter (n - 1) c z).differentiableAt.differentiableWithinAt
  obtain ⟨b, hb, rfl⟩ := Bl_surj hμ hu
  have h1 : f c (φ b) ∈ f c '' (φ '' ball 0 1) := ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  have h2 : (f c)^[n - 1] (f c (φ b)) = φ (Bl μ b) := by
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, h.eqn _ hb]
  have h3 :=
    Chart.hasDerivAt_invFunOn h.isOpen_D1 hd (h.injOn_D1 hn hμ) h1
      (Koebe.deriv_ne_zero_of_injOn h.isOpen_D1 hd (h.injOn_D1 hn hμ) h1)
  rw [h2] at h3
  exact (h3.comp _ (h.da hu).hasDerivAt).differentiableAt.differentiableWithinAt

end NB

/--
**The conclusion of Lemma 5.1(a)** of [Jas26b], with `Φ i = b_i⁻¹`, `0 ≤ i < n`, and `B = Bl μ`:
`b_{i+1} ∘ f = b_i` for `i ≠ 0` and
`b_1 ∘ f = B ∘ b_0`, the indices modulo `n`; the images `D_i` are disjoint and `0 ∈ D_0`. -/
structure Coords (c : ℂ) (n : ℕ) (μ : ℂ) (Φ : ℕ → ℂ → ℂ) : Prop where
  diff : ∀ i < n, DifferentiableOn ℂ (Φ i) (ball 0 1)
  inj : ∀ i < n, InjOn (Φ i) (ball 0 1)
  zero : ∃ p ∈ ball (0 : ℂ) 1, Φ 0 p = 0
  step0 : ∀ b ∈ ball (0 : ℂ) 1, f c (Φ 0 b) = Φ (1 % n) (Bl μ b)
  step : ∀ i, 0 < i → i < n → ∀ b ∈ ball (0 : ℂ) 1, f c (Φ i b) = Φ ((i + 1) % n) b
  disj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (Φ i '' ball 0 1) (Φ j '' ball 0 1)

/-- **Lemma 5.1(a)**, existence for all basins, from the coordinate of `D_0`. -/
theorem NB.coords {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ} (h : NB c n μ φ) (hn : 0 < n)
    (hμ : ‖μ‖ < 1) : ∃ Φ, Coords c n μ Φ ∧ Φ 0 = φ :=
  by
  set Φ : ℕ → ℂ → ℂ := fun i =>
    if i = 0 then φ else fun u => (f c)^[i - 1] (NB.coord1 c n φ u)
  have h0 : Φ 0 = φ := by simp [Φ]
  have hi : ∀ i, 0 < i → ∀ u, Φ i u = (f c)^[i - 1] (NB.coord1 c n φ u) := fun i hi u => by
    simp [Φ, hi.ne']
      -- `Φ i ∘ B = f^i ∘ φ`
  have key : ∀ i, 0 < i → ∀ b ∈ ball (0 : ℂ) 1, Φ i (Bl μ b) = (f c)^[i] (φ b) :=
    fun i hi0 b hb => by
    rw [hi i hi0, h.coord1_eq hn hμ hb, ← iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hi0]
  have hlast : ∀ i, 0 < i → i ≤ n → ∀ u ∈ ball (0 : ℂ) 1, (f c)^[n - i] (Φ i u) = φ u :=
    fun i hi0 hin u hu => by
    rw [hi i hi0, ← iterate_add_apply, show n - i + (i - 1) = n - 1 by omega,
      h.coord1_iter hn hμ hu]
  have hdis :
    ∀ i j, i < j → j < n → ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, Φ i u ≠ Φ j v :=
    fun i j hij hj u hu v hv e =>
    by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨b, hb, rfl⟩ := Bl_surj hμ hv
      rw [h0, key j hij b hb] at e
      exact h.disj j hij hj b hb (e ▸ ⟨u, hu, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := Bl_surj hμ hu
      have e1 := congrArg (f c)^[n - j] e
      rw [hlast j (by omega) hj.le v hv, key i hi0 b hb, ← iterate_add_apply] at e1
      exact h.disj (n - j + i) (by omega) (by omega) b hb (e1 ▸ ⟨v, hv, rfl⟩)
  refine
    ⟨Φ,
      ⟨fun i hin => ?_, fun i hin => ?_, by rw [h0]; exact h.zero, fun b hb => ?_,
        fun i hi0 hin b hb => ?_, fun i hin j hjn hij => ?_⟩,
      h0⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]; exact h.diff
    · refine
        DifferentiableOn.congr (f := fun u => (f c)^[i - 1] (NB.coord1 c n φ u))
          (fun u hu => ?_) fun u _ => hi i hi0 u
      exact
        (hasDerivAt_iter (i - 1) c _).differentiableAt.comp_differentiableWithinAt u
          (h.coord1_diff hn hμ u hu)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]; exact h.inj
    · intro u hu v hv e
      have := congrArg (f c)^[n - i] e
      rw [hlast i hi0 hin.le u hu, hlast i hi0 hin.le v hv] at this
      exact h.inj hu hv this
  · rcases Nat.lt_or_ge 1 n with h1 | h1
    · rw [h0, Nat.mod_eq_of_lt h1, key 1 one_pos b hb]; rfl
    · obtain rfl : n = 1 := by omega
      rw [Nat.mod_self, h0, ← h.eqn b hb]; rfl
  · rw [hi i hi0, ← iterate_succ_apply' (f c), Nat.succ_eq_add_one, Nat.sub_add_cancel hi0]
    rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, hi (i + 1) (by omega), Nat.add_sub_cancel]
    · obtain rfl : n = i + 1 := by omega
      rw [Nat.mod_self, h0, ← h.coord1_iter hn hμ hb, Nat.add_sub_cancel]
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact hdis i j h1 hjn u hu v hv e.symm
    · exact hdis j i h1 hin v hv u hu e

namespace Coords
variable {c μ : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ}

/-- `Φ i ∘ B = f^i ∘ Φ 0` -/
lemma iter0 (h : Coords c n μ Φ) (hμ : ‖μ‖ < 1) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) : (f c)^[i] (Φ 0 b) = Φ (i % n) (Bl μ b) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact h.step0 b hb
    · rw [iterate_succ_apply', ih h0 (by omega), Nat.mod_eq_of_lt (by omega : i < n),
        h.step i h0 (by omega) _ (Bl_mem hμ hb)]

/-- `Φ i` for `i ≠ 0` is an inverse branch of `f^{n-i}` -/
lemma iter_up (h : Coords c n μ Φ) {i j : ℕ} (hi : 0 < i) (hin : i + j ≤ n) (hin' : i < n)
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) : (f c)^[j] (Φ i b) = Φ ((i + j) % n) b := by
  induction j with
  | zero => rw [add_zero, Nat.mod_eq_of_lt hin']; rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega), Nat.mod_eq_of_lt (by omega : i + j < n),
      h.step _ (by omega) (by omega) _ hb];
    rfl

/-- `b_i ∘ F = B ∘ b_i` for all `i`. -/
lemma cb (h : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {i : ℕ} (hi : i < n) :
    CB c n μ (Φ i) :=
  by
  refine ⟨h.diff i hi, h.inj i hi, fun b hb => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [h.iter0 hμ hn le_rfl hb, Nat.mod_self]
  · have e : (f c)^[n] (Φ i b) = (f c)^[i] ((f c)^[n - i] (Φ i b)) := by
      rw [← iterate_add_apply]; congr 2; omega
    rw [e, h.iter_up h0 (by omega) hi hb, show i + (n - i) = n by omega, Nat.mod_self,
      h.iter0 hμ h0 hi.le hb, Nat.mod_eq_of_lt hi]

lemma nb (h : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) : NB c n μ (Φ 0) := by
  refine ⟨h.cb hn hμ hn, h.zero, fun j hj hjn b hb hm => ?_⟩
  rw [h.iter0 hμ hj hjn.le hb, Nat.mod_eq_of_lt hjn] at hm
  exact Set.disjoint_left.1 (h.disj j hjn 0 hn hj.ne') ⟨_, Bl_mem hμ hb, rfl⟩ hm

/-- **Lemma 5.1(a)**, uniqueness for all basins. -/
theorem unique (h : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {Φ' : ℕ → ℂ → ℂ}
    (h' : Coords c n μ Φ') : ∀ i < n, EqOn (Φ' i) (Φ i) (ball 0 1) := fun i hi u hu =>
  by
  have h0 := (h.nb hn hμ).unique hn hμ (h'.nb hn hμ)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h0 hu
  · obtain ⟨b, hb, rfl⟩ := Bl_surj hμ hu
    have h1 := h.iter0 hμ hi0 hi.le hb
    have h2 := h'.iter0 hμ hi0 hi.le hb
    rw [Nat.mod_eq_of_lt hi] at h1 h2
    rw [← h1, ← h2, h0 hb]

/-- the centers: `Φ i 0 = w_i = f^i(w_0)` -/
lemma center (h : Coords c n μ Φ) (hμ : ‖μ‖ < 1) {i : ℕ} (hi : i < n) :
    Φ i 0 = (f c)^[i] (Φ 0 0) :=
  by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rfl
  · rw [h.iter0 hμ hi0 hi.le NB.zmem, Bl_zero, Nat.mod_eq_of_lt hi]

end Coords

/-- The filled Julia set. -/
def Kc (c : ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun j : ℕ => (f c)^[j] z)}

lemma Kc_norm_le {c z : ℂ} (h : z ∈ Kc c) : ‖z‖ ≤ 2 + ‖c‖ :=
  by
  obtain ⟨R, hR⟩ :=
    Bornology.IsBounded.exists_norm_le
      (show Bornology.IsBounded (range fun j : ℕ => (f c)^[j] z) from h)
  exact isBounded_of_iter one_pos (R := R) fun j => hR _ ⟨j, by simp⟩

lemma Kc_iter {c z : ℂ} (h : z ∈ Kc c) (j : ℕ) : (f c)^[j] z ∈ Kc c :=
  by
  refine
    Bornology.IsBounded.subset
      (show Bornology.IsBounded (range fun j : ℕ => (f c)^[j] z) from h) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i + j, by simp only; rw [iterate_add_apply]⟩

namespace CB
variable {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ}

lemma sub_Kc (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) :
    φ '' ball 0 1 ⊆ interior (Kc c) :=
  by
  refine interior_maximal ?_ h.isOpen_image
  rintro _
    ⟨b, hb, rfl⟩
        -- the orbit is bounded: split it modulo `n`
  have h1 : ∀ i, ∃ R, ∀ q, ‖(f c)^[i + n * q] (φ b)‖ ≤ R := fun i =>
    by
    have := ((continuous_iter c i).tendsto _).comp (h.tendsto_iter hμ hb)
    obtain ⟨R, hR⟩ := this.norm.bddAbove_range
    exact ⟨R, fun q => by rw [iterate_add_apply, iterate_mul]; exact hR ⟨q, rfl⟩⟩
  choose R hR using h1
  change Bornology.IsBounded (range fun j : ℕ => (f c)^[j] (φ b))
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i ∈ Finset.range n, |R i|, ?_⟩
  rintro _ ⟨j, rfl⟩
  have h2 := hR (j % n) (j / n)
  rw [Nat.mod_add_div] at h2
  exact
    (h2.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.mod_lt _ hn)))

/-- The boundary of a basin does not meet the interior of `K_c`. -/
lemma frontier_not (h : CB c n μ φ) (hμ : ‖μ‖ < 1) {p : ℂ}
    (hp : p ∈ frontier (φ '' ball 0 1)) : p ∉ interior (Kc c) :=
  by
  intro hpi
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_interior p hpi
  have hB :=
    Lin.equiLipschitz_at (f := fun j => ((f c)^[n])^[j]) (x := p) (B := 2 + ‖c‖) hr
      (Eventually.of_forall fun j =>
        ⟨fun z _ => by
          rw [← iterate_mul]
          exact (hasDerivAt_iter _ c z).differentiableAt.differentiableWithinAt, fun z hz =>
          by rw [← iterate_mul]; exact Kc_norm_le (Kc_iter (interior_subset (hrs hz)) _)⟩)
  have h2 : ∀ j, ((f c)^[n])^[j] p ∈ frontier (φ '' ball 0 1) :=
    by
    intro j
    induction j with
    | zero => exact hp
    | succ j ih => rw [iterate_succ_apply']; exact h.frontier_map hμ ih
  have hcl : φ 0 ∈ closure (frontier (φ '' ball 0 1)) :=
    by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set L := (2 * (2 + ‖c‖) + 1) / r
    have hL : 0 < L := by positivity
    have hε' : 0 < min r (ε / (2 * L)) := by positivity
    obtain ⟨x, hx1, hx2⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp) _ hε'
    obtain ⟨b, hb, rfl⟩ := hx1
    have h3 := (Metric.tendsto_nhds.1 (h.tendsto_iter hμ hb)) (ε / 2) (by positivity)
    obtain ⟨j, h4, h5⟩ := (hB.and h3).exists
    refine ⟨_, h2 j, ?_⟩
    have h6 := h4 (φ b) (by rw [mem_ball, dist_comm]; exact hx2.trans_le (min_le_left _ _))
    have h7 : L * dist (φ b) p ≤ ε / 2 :=
      by
      rw [dist_comm (φ b)]
      have := hx2.le.trans (min_le_right _ _)
      calc
        _ ≤ L * (ε / (2 * L)) := by gcongr
        _ = ε / 2 := by field_simp
    have h8 := dist_triangle (φ 0) (((f c)^[n])^[j] (φ b)) (((f c)^[n])^[j] p)
    rw [dist_comm (φ 0) (((f c)^[n])^[j] (φ b))] at h8
    linarith
  rw [isClosed_frontier.closure_eq, h.isOpen_image.frontier_eq] at hcl
  exact hcl.2 ⟨0, NB.zmem, rfl⟩

/--
**The image of the coordinate is the immediate basin**: the component of the interior of `K_c`.
-/
theorem image_eq (h : CB c n μ φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) :
    φ '' ball 0 1 = connectedComponentIn (interior (Kc c)) (φ 0) :=
  by
  have h0 : φ 0 ∈ φ '' ball 0 1 := ⟨0, NB.zmem, rfl⟩
  refine
    Subset.antisymm
      (((convex_ball (0 : ℂ) 1).isPreconnected.image φ
            h.diff.continuousOn).subset_connectedComponentIn
        h0 (h.sub_Kc hn hμ))
      ?_
  refine
    sub_of_frontier isPreconnected_connectedComponentIn h.isOpen_image
      ⟨φ 0, mem_connectedComponentIn (h.sub_Kc hn hμ h0), h0⟩ fun x hx hf =>
      h.frontier_not hμ hf (connectedComponentIn_subset _ _ hx)

end CB

/-- **[Jas26b, Lemma 5.1(a)]** for all parameters of a component `H = ψ(𝔻)` with attracting cycle
of period `n` and multiplier `μ`:
the coordinates exist, they are unique, and the images are the immediate basins of the points of
the cycle. (The Blaschke product is unique by
`Bl_eq`, its derivative (5.1) at `1` is `hasDerivAt_Bl_one`, and the critical point is
`Vertex.Basin.crit`.) -/
theorem lemma_5_1a (hB : BasinFact) {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hψ : ContinuousOn ψ (ball 0
    1))
    (hcyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = n ∧ m n (ψ μ) z = μ) :
    ∃ Φ : ℂ → ℕ → ℂ → ℂ, ∀ μ ∈ ball (0 : ℂ) 1, Coords (ψ μ) n μ (Φ μ) ∧ minimalPeriod (f (ψ μ))
        (Φ μ 0 0) = n ∧ m n (ψ μ) (Φ μ 0 0) = μ ∧
      (∀ i < n, Φ μ i 0 = (f (ψ μ))^[i] (Φ μ 0 0) ∧
        Φ μ i '' ball 0 1 = connectedComponentIn (interior (Kc (ψ μ))) (Φ μ i 0)) ∧
      ∀ Φ', Coords (ψ μ) n μ Φ' → ∀ i < n, EqOn (Φ' i) (Φ μ i) (ball 0 1) := by
  obtain ⟨φ, h⟩ := exists_NB hB hn hψ hcyc
  have h1 : ∀ μ, ∃ Φ, μ ∈ ball (0 : ℂ) 1 → Coords (ψ μ) n μ Φ := fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨Φ, h2, -⟩ := (h μ hμ).coords hn (by simpa using hμ)
      exact ⟨Φ, fun _ => h2⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose Φ hΦ using h1
  refine ⟨Φ, fun μ hμ => ?_⟩
  have hμn : ‖μ‖ < 1 := by simpa using hμ
  have H := hΦ μ hμ
  exact ⟨H, (H.nb hn hμn).period hn, (H.nb hn hμn).mult hμn, fun i hi => ⟨H.center hμn hi,
      (H.cb hn hμn hi).image_eq hn hμn⟩,
    fun Φ' h' => H.unique hn hμn h'⟩

/-! ## 12. Lemma 5.1(c) -/

/-- In `H` every periodic point is on the attracting cycle or repelling. -/
lemma dich {c w z : ℂ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hw : minimalPeriod (f c) w = n)
    (h : ‖m n c w‖ < 1) (hz : (f c)^[p] z = z) :
    (∃ i : ℕ, (f c)^[i] w = z) ∧ ‖m p c z‖ < 1 ∨ 1 < ‖m p c z‖ :=
  by
  by_cases hi : ∃ i : ℕ, (f c)^[i] w = z
  · refine Or.inl ⟨hi, ?_⟩
    obtain ⟨i, rfl⟩ := hi
    have hwn := fix_of_period hw
    have h1 : minimalPeriod (f c) ((f c)^[i] w) = n := by
      rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hn hwn), hw]
    obtain ⟨q, rfl⟩ : n ∣ p := by rw [← h1]; exact IsPeriodicPt.minimalPeriod_dvd hz
    have hq : q ≠ 0 := by rintro rfl; omega
    rw [m_mul (iter_fix hwn i), norm_pow, m_iter hwn]
    exact pow_lt_one₀ (norm_nonneg _) h hq
  · push Not at hi
    exact Or.inr (repelling hn hp hwn' h hz hi)
where hwn' := fix_of_period hw

/--
**The vertices repel** in `H` ([Jas26b, Lemma 5.1(c)] for the parent cycle): no hypothesis besides
the existence of the attracting cycle.
-/
theorem vertices_repel {c w v : ℂ} {n nm : ℕ} (hn : 0 < n) (hnm : 0 < nm) (hne : nm ≠ n)
    (hw : minimalPeriod (f c) w = n) (h : ‖m n c w‖ < 1) (hv : minimalPeriod (f c) v = nm) :
    1 < ‖m nm c v‖ :=
  by
  rcases dich hn hnm hw h (fix_of_period hv) with ⟨⟨i, rfl⟩, -⟩ | h1
  · rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hn (fix_of_period hw)), hw] at hv
    exact absurd hv.symm hne
  · exact h1


/--
If no point of period `p` over a compact disk is neutral, the multipliers of the repelling ones
stay away from `1`.
-/
lemma away_one {ψ : ℂ → ℂ} {p : ℕ} (hp : 0 < p) {s : ℝ}
    (hψ : ContinuousOn ψ (closedBall 0 s))
    (hd : ∀ μ ∈ closedBall (0 : ℂ) s, ∀ z, (f (ψ μ))^[p] z = z → ‖m p (ψ μ) z‖ ≠ 1) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ μ ∈ closedBall (0 : ℂ) s,
          ∀ z, (f (ψ μ))^[p] z = z → 1 ≤ ‖m p (ψ μ) z‖ → δ ≤ ‖m p (ψ μ) z - 1‖ :=
  by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn hψ
  set R := max 3 B
  set X : Set (ℂ × ℂ) := closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℂ) R
  have hX : IsCompact X := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hψ1 : ContinuousOn (fun q : ℂ × ℂ => ψ q.1) X :=
    hψ.comp continuousOn_fst fun q (hq : q ∈ X) => hq.1
  have hψ2 : ContinuousOn (fun q : ℂ × ℂ => (ψ q.1, q.2)) X := hψ1.prodMk continuousOn_snd
  have hmc : ContinuousOn (fun q : ℂ × ℂ => m p (ψ q.1) q.2) X :=
    Continuous.comp_continuousOn (g := fun q : ℂ × ℂ => m p q.1 q.2) (f := fun q : ℂ × ℂ =>
      (ψ q.1, q.2)) (contDiff_m p).continuous hψ2
  have hJc : ContinuousOn (fun q : ℂ × ℂ => (f (ψ q.1))^[p] q.2 - q.2) X :=
    (Continuous.comp_continuousOn (g := J p) (f := fun q : ℂ × ℂ => (ψ q.1, q.2))
          (contDiff_J p).continuous hψ2).sub
      continuousOn_snd
  set K : Set (ℂ × ℂ) :=
    (X ∩ (fun q : ℂ × ℂ => (f (ψ q.1))^[p] q.2 - q.2) ⁻¹' {0}) ∩
      (X ∩ (fun q : ℂ × ℂ => ‖m p (ψ q.1) q.2‖) ⁻¹' Ici 1)
  have hK : IsCompact K :=
    (hX.of_isClosed_subset
          (hJc.preimage_isClosed_of_isClosed hX.isClosed isClosed_singleton)
          inter_subset_left).inter_right
      (hmc.norm.preimage_isClosed_of_isClosed hX.isClosed isClosed_Ici)
  have hKm :
    ∀ μ ∈ closedBall (0 : ℂ) s, ∀ z, (f (ψ μ))^[p] z = z → 1 ≤ ‖m p (ψ μ) z‖ → (μ, z) ∈ K :=
    fun μ hμ z h2 h3 =>
    by
    have h4 : (μ, z) ∈ X := mk_mem_prod hμ (by
      rw [mem_closedBall_zero_iff];
          exact periodic_le hp h2 (le_max_left _ _) ((hB μ hμ).trans (le_max_right _ _)))
    exact ⟨⟨h4, sub_eq_zero.2 h2⟩, h4, h3⟩
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact
      ⟨1, one_pos, fun μ hμ z h2 h3 => by
        have := hKm μ hμ z h2 h3; rw [h0] at this
        exact absurd this (notMem_empty _)⟩
  · have hc : ContinuousOn (fun q : ℂ × ℂ => ‖m p (ψ q.1) q.2 - 1‖) K :=
      ((hmc.mono fun q (hq : q ∈ K) => hq.1.1).sub continuousOn_const).norm
    obtain ⟨q, hq, hqm⟩ := hK.exists_isMinOn h0 hc
    have h5 := hd q.1 hq.1.1.1 q.2 (sub_eq_zero.1 hq.1.2)
    have h6 : ∀ x ∈ K, ‖m p (ψ q.1) q.2 - 1‖ ≤ ‖m p (ψ x.1) x.2 - 1‖ := fun x hx => hqm hx
    generalize m p (ψ q.1) q.2 = v at h5 h6
    have h7 : v ≠ 1 := fun e => h5 (by rw [e, norm_one])
    exact
      ⟨‖v - 1‖, norm_pos_iff.2 (sub_ne_zero.2 h7), fun μ hμ z h2 h3 =>
        h6 (μ, z) (hKm μ hμ z h2 h3)⟩

/-- Continuation from the center of the disk. -/
lemma motion_zero {ψ : ℂ → ℂ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hψ : DifferentiableOn ℂ ψ (ball
    0 1))
    (hcyc : ∀ μ ∈ ball (0 : ℂ) 1, ∃ w, minimalPeriod (f (ψ μ)) w = n ∧ ‖m n (ψ μ) w‖ < 1) {z₀ : ℂ}
    (hz : minimalPeriod (f (ψ 0)) z₀ = p) (h1 : 1 < ‖m p (ψ 0) z₀‖) :
    ∃ ζ, Branch ψ p (ball 0 1) ζ ∧ ζ 0 = z₀ ∧ ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m p (ψ μ) (ζ μ)‖ := by
  have hd : ∀ μ ∈ ball (0 : ℂ) 1, ∀ z, (f (ψ μ))^[p] z = z → ‖m p (ψ μ) z‖ ≠ 1 :=
      fun μ hμ z hz' e => by
    obtain ⟨w, h2, h3⟩ := hcyc μ hμ
    rcases dich hn hp h2 h3 hz' with ⟨-, h⟩ | h <;> linarith
  -- along a branch the point stays repelling
  have hrep : ∀ r, 0 < r → r ≤ 1 → ∀ φ, Branch ψ p (ball 0 r) φ → φ 0 = z₀ → ∀ μ ∈ ball (0 : ℂ) r,
      1 < ‖m p (ψ μ) (φ μ)‖ := by
    intro r hr hr1 φ hφ h0 μ hμ
    have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
    by_contra! hle
    have hc : ContinuousOn (fun μ => ‖m p (ψ μ) (φ μ)‖) (ball 0 r) :=
      (analyticAt_mult isOpen_ball (hψ.mono hsub) hφ.diff).continuousOn.norm
    obtain ⟨ν, hν, hν1⟩ := (convex_ball (0 : ℂ) r).isPreconnected.intermediate_value hμ
        (mem_ball_self hr) hc
      (show (1 : ℝ) ∈ Icc ‖m p (ψ μ) (φ μ)‖ ‖m p (ψ 0) (φ 0)‖ from ⟨hle, by rw [h0]; exact h1.le⟩)
    exact hd ν (hsub hν) _ (fix_of_period (hφ.per ν hν)) hν1
  -- branches on smaller disks
  have hex : ∀ s, 0 < s → s < 1 → ∃ φ, Branch ψ p (ball 0 s) φ ∧ φ 0 = z₀ := by
    intro s hs hs1
    have hcs : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
    obtain ⟨δ, hδ, hδ'⟩ := away_one hp (hψ.continuousOn.mono hcs) fun μ hμ => hd μ (hcs hμ)
    refine continuation hp hs hs1 hδ hψ hz (hδ' 0 (mem_closedBall_self hs.le) z₀ (fix_of_period
        hz) h1.le) ?_
    intro r' hr' hr's φ hφ h0 μ hμ
    exact hδ' μ (ball_subset_closedBall (ball_subset_ball hr's hμ)) _ (fix_of_period (hφ.per μ hμ))
      (hrep r' hr' (hr's.trans hs1.le) φ hφ h0 μ hμ).le
  choose! φ hφ hφ0 using hex
  have hagree : ∀ s, 0 < s → s < 1 → ∀ s', 0 < s' → s' < 1 → ∀ μ ∈ ball (0 : ℂ) s,
      μ ∈ ball (0 : ℂ) s' → φ s μ = φ s' μ := by
    have : ∀ s, 0 < s → s < 1 → ∀ s', s ≤ s' → s' < 1 → ∀ μ ∈ ball (0 : ℂ) s, φ s μ = φ s' μ := by
      intro s hs hs1 s' hss hs1' μ hμ
      have hs' := hs.trans_le hss
      refine Root.unique isOpen_ball (convex_ball (0 : ℂ) s).isPreconnected (hψ.mono
          (ball_subset_ball hs1.le)) (hφ s hs hs1).root
        ((hφ s' hs' hs1').root.mono (ball_subset_ball hss)) (mem_ball_self hs) (by rw [hφ0 s hs
            hs1, hφ0 s' hs' hs1']) ?_ hμ
      rw [hφ0 s hs hs1]; intro e; rw [e, norm_one] at h1; exact lt_irrefl _ h1
    intro s hs hs1 s' hs' hs1' μ hμ hμ'
    rcases le_total s s' with h | h
    · exact this s hs hs1 s' h hs1' μ hμ
    · exact (this s' hs' hs1' s h hs1 μ hμ').symm
  set ζ : ℂ → ℂ := fun μ => φ ((1 + ‖μ‖) / 2) μ
  have hζ : ∀ s, 0 < s → s < 1 → ∀ μ ∈ ball (0 : ℂ) s, ζ μ = φ s μ := fun s hs hs1 μ hμ => by
    rw [mem_ball_zero_iff] at hμ
    have h2 : ‖μ‖ < 1 := hμ.trans hs1
    have h3 := norm_nonneg μ
    exact hagree _ (by positivity) (by linarith) s hs hs1 μ (by rw [mem_ball_zero_iff]; linarith)
        (by rwa [mem_ball_zero_iff])
  have hcov : ∀ μ ∈ ball (0 : ℂ) 1, ∃ s, 0 < s ∧ s < 1 ∧ μ ∈ ball (0 : ℂ) s := fun μ hμ => by
    rw [mem_ball_zero_iff] at hμ
    have h3 := norm_nonneg μ
    exact ⟨(1 + ‖μ‖) / 2, by positivity, by linarith, by rw [mem_ball_zero_iff]; linarith⟩
  refine ⟨ζ, ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩, ?_, fun μ hμ => ?_⟩
  · obtain ⟨s, hs, hs1, hμs⟩ := hcov μ hμ
    exact (((hφ s hs hs1).diff.differentiableAt (isOpen_ball.mem_nhds hμs)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hμs) (hζ s hs hs1))).differentiableWithinAt
  · obtain ⟨s, hs, hs1, hμs⟩ := hcov μ hμ
    rw [hζ s hs hs1 μ hμs]; exact (hφ s hs hs1).per μ hμs
  · rw [hζ (1 / 2) (by norm_num) (by norm_num) 0 (mem_ball_self (by norm_num)), hφ0 _ (by
      norm_num) (by norm_num)]
  · obtain ⟨s, hs, hs1, hμs⟩ := hcov μ hμ
    rw [hζ s hs hs1 μ hμs]; exact hrep s hs hs1.le _ (hφ s hs hs1) (hφ0 s hs hs1) μ hμs

/-- the automorphism of the disk that takes `0` to `a` -/
noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := fun h => by
  have h1 : ‖conj a * z‖ = 1 := by rw [show conj a * z = -1 by linear_combination h]; simp
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_mem {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have h1 : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply]; simp; ring
  have h2 := mul_pos (one_sub_pos ha) (one_sub_pos hz)
  have h3 := norm_pos_iff.2 (mob_den ha hz)
  rw [mob, norm_div, div_lt_one h3]
  exact lt_of_pow_lt_pow_left₀ 2 h3.le (by linarith)

lemma mob_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a (mob (-a) z) = z := by
  have h1 := mob_den (a := -a) (by simpa using ha) hz
  have h2 := mob_den ha (mob_mem (a := -a) (by simpa using ha) hz)
  have h3 : mob (-a) z * (1 + conj (-a) * z) = z + -a := div_mul_cancel₀ _ h1
  rw [mob, div_eq_iff h2]
  simp only [map_neg] at h3
  linear_combination h3

/--
**[Jas26b, Lemma 5.1(c)]**, first two statements: every cycle of `f_c` other than the attracting
one is repelling, and it moves holomorphically
with `c ∈ H = ψ(𝔻)`, over all of `H` and with its exact period. (The third statement, on `∂D_i`,
is proved for the vertices, see `lemma_5_2a`.)
-/
theorem lemma_5_1c {ψ : ℂ → ℂ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hcyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = n ∧ m n (ψ μ) z = μ)
    {μ₀ z₀ : ℂ} (hμ₀ : ‖μ₀‖ < 1) (hz : minimalPeriod (f (ψ μ₀)) z₀ = p)
    (hne :
      ∀ w,
        minimalPeriod (f (ψ μ₀)) w = n →
          m n (ψ μ₀) w = μ₀ → ∀ i : ℕ, (f (ψ μ₀))^[i] w ≠ z₀) :
    1 < ‖m p (ψ μ₀) z₀‖ ∧
      ∃ ζ,
        Branch ψ p (ball 0 1) ζ ∧ ζ μ₀ = z₀ ∧ ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m p (ψ μ) (ζ μ)‖ :=
  by
  have h1 : 1 < ‖m p (ψ μ₀) z₀‖ :=
    by
    obtain ⟨w, h2, h3⟩ := hcyc μ₀ hμ₀
    exact repelling hn hp (fix_of_period h2) (by rwa [h3]) (fix_of_period hz) (hne w h2 h3)
  have hmd : ∀ a : ℂ, ‖a‖ < 1 → DifferentiableOn ℂ (mob a) (ball 0 1) := fun a ha z hz =>
    by
    have hd := mob_den ha (by simpa using hz)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z + a) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 + conj a * z) z := by fun_prop
    exact (h1.fun_div h2 hd).differentiableWithinAt
  have hmm : ∀ a : ℂ, ‖a‖ < 1 → MapsTo (mob a) (ball 0 1) (ball 0 1) := fun a ha z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; exact mob_mem ha hz
  have h0 : mob μ₀ 0 = μ₀ := by simp [mob]
  obtain ⟨ζ, h2, h3, h4⟩ :=
    motion_zero (ψ := fun z => ψ (mob μ₀ z)) hn hp (hψ.comp (hmd μ₀ hμ₀) (hmm μ₀ hμ₀))
      (fun μ hμ => by
        have h5 := mob_mem hμ₀ (z := μ) (by simpa using hμ)
        obtain ⟨w, a, b⟩ := hcyc _ h5
        exact ⟨w, a, by rw [b]; exact h5⟩)
      (by simp only [h0]; exact hz) (by simp only [h0]; exact h1)
  have hneg : ‖-μ₀‖ < 1 := by rwa [norm_neg]
  refine
    ⟨h1, fun μ => ζ (mob (-μ₀) μ), ⟨h2.diff.comp (hmd _ hneg) (hmm _ hneg), fun μ hμ => ?_⟩,
      ?_, fun μ hμ => ?_⟩
  · have := h2.per _ (hmm _ hneg hμ)
    simp only [mob_inv hμ₀ (show ‖μ‖ < 1 by simpa using hμ)] at this
    exact this
  · have : mob (-μ₀) μ₀ = 0 := by simp [mob]
    simp only [this, h3]
  · have := h4 _ (hmm _ hneg hμ)
    simp only [mob_inv hμ₀ (show ‖μ‖ < 1 by simpa using hμ)] at this
    exact this

/-! ## 13. Lemma 5.2(a) -/

lemma Land.radial {φ : ℂ → ℂ} {y : ℂ} (h : Land φ y) :
    Tendsto (fun t : ℝ => φ t) (𝓝[<] 1) (𝓝 y) :=
  by
  have h1 : Tendsto (fun t : ℝ => (1 - t, I)) (𝓝[<] 1) (𝓝[>] 0 ×ˢ 𝓝 I) :=
    by
    refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) tendsto_const_nhds
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (by fun_prop : Continuous fun t : ℝ => 1 - t).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  refine ((h I (by simp)).comp h1).congr fun t => ?_
  simp only [comp_apply, CB.pt]
  congr 1; push_cast; linear_combination (1 - (t : ℂ)) * I_mul_I

lemma Land.unique {φ : ℂ → ℂ} {y y' : ℂ} (h : Land φ y) (h' : Land φ y') : y = y' :=
  tendsto_nhds_unique h.radial h'.radial


/-- The arm of `D_i` lands at `f^i(y)`, if the arm of `D_0` lands at `y`. -/
lemma Coords.land {c μ y : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ} (h : Coords c n μ Φ) (hn : 0 < n)
    (hμ : ‖μ‖ < 1) (hy : Land (Φ 0) y) {i : ℕ} (hi : i < n) :
    Land (Φ i) ((f c)^[i] y) ∧ (f c)^[i] y ∈ frontier (Φ i '' ball 0 1) :=
  by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨y', -, h2, h3⟩ := (h.cb hn hμ hi).exists_land hn hμ
    have : y = y' := hy.unique h3
    exact ⟨hy, by rw [this]; exact h2⟩
  · obtain ⟨y', -, h2, h3⟩ := (h.cb hn hμ hi).exists_land hn hμ
    have hβ : 0 < bet μ := one_pos.trans (bet_gt hμ)
    have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.2 (ne_of_gt ht)
    have h4 := tendsto_quot (BG_deriv hμ).2 (BG_deriv hμ).1 tendsto_ofReal_zero hne I
    have h5 : Tendsto (fun t : ℝ => Φ i (Bl μ (CB.pt t I))) (𝓝[>] 0) (𝓝 y') :=
      by
      have h8 : 0 < ((bet μ : ℂ) * I).im := by rw [im_ofReal_mul, I_im, mul_one]; exact hβ
      have h9 :
        Tendsto (fun t : ℝ => (t, BG μ (t * I) / t)) (𝓝[>] 0)
          (𝓝[>] 0 ×ˢ 𝓝 ((bet μ : ℂ) * I)) :=
        tendsto_id.prodMk h4
      refine
        (Tendsto.comp (g := fun p : ℝ × ℂ => Φ i (CB.pt p.1 p.2)) (f := fun t : ℝ =>
              (t, BG μ (t * I) / t)) (h3 _ h8) h9).congr'
          ?_
      filter_upwards [hne] with t ht
      simp only [comp_apply, CB.pt]
      rw [mul_assoc I (t : ℂ) I, BG_eq, mul_assoc I (t : ℂ), mul_div_cancel₀ _ ht]
    have h6 :
      Tendsto (fun t : ℝ => (f c)^[i] (Φ 0 (CB.pt t I))) (𝓝[>] 0) (𝓝 ((f c)^[i] y)) :=
      by
      have a1 : Tendsto (fun t : ℝ => (t, I)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 I) :=
        Tendsto.prodMk tendsto_id tendsto_const_nhds
      have a2 : 0 < I.im := by rw [I_im]; exact one_pos
      have a3 : Tendsto (fun t : ℝ => Φ 0 (CB.pt t I)) (𝓝[>] 0) (𝓝 y) :=
        Tendsto.comp (g := fun p : ℝ × ℂ => Φ 0 (CB.pt p.1 p.2)) (f := fun t : ℝ => (t, I))
          (hy I a2) a1
      exact ((continuous_iter c i).tendsto y).comp a3
    have h7 : (f c)^[i] y = y' :=
      by
      refine tendsto_nhds_unique h6 (h5.congr' ?_)
      obtain ⟨r, hr, hr'⟩ := CB.pt_ev (w₀ := I) (by simp)
      filter_upwards [hr'] with t ht
      rw [h.iter0 hμ hi0 hi.le (ht I (mem_ball_self hr)), Nat.mod_eq_of_lt hi]
    rw [h7]; exact ⟨h3, h2⟩

/--
PROVED (`CoverFacts.jordanFact`): the closed basins are Jordan disks, so the coordinate extends to
a homeomorphism of the closed disk (Carathéodory);
[Milnor 2000, Periodic orbits, external rays and the Mandelbrot set, Lemma 4.6]. It is the first
statement of [Jas26b, Lemma 5.1(b)].
-/
def JordanFact : Prop :=
  ∀ (c μ : ℂ) (n : ℕ) (φ : ℂ → ℂ),
    0 < n →
      ‖μ‖ < 1 →
        CB c n μ φ →
          ∃ g : ℂ → ℂ,
            ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1)

/--
**Lemma 5.1(b)**, "the point with `b_i = 1` is the only fixed point of `F` on `∂D_i`": it is the
landing point of the arm.
-/
theorem fixed_on_frontier (hJ : JordanFact) {c μ y p : ℂ} {n : ℕ} {φ : ℂ → ℂ} (hn : 0 < n)
    (hμ : ‖μ‖ < 1) (h : CB c n μ φ) (hy : Land φ y) (hp : p ∈ frontier (φ '' ball 0 1))
    (hf : (f c)^[n] p = p) : p = y :=
  by
  obtain ⟨g, g1, g2, g3⟩ := hJ c μ n φ hn hμ h
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have h1 : p ∈ g '' closedBall 0 1 :=
    by
    have h2 : φ '' ball 0 1 ⊆ g '' closedBall 0 1 := by
      rintro _ ⟨b, hb, rfl⟩; exact ⟨b, ball_subset_closedBall hb, g3 hb⟩
    exact
      closure_minimal h2 ((isCompact_closedBall _ _).image_of_continuousOn g1).isClosed
        (frontier_subset_closure hp)
  obtain ⟨b, hb, rfl⟩ := h1
  have hbB : ∀ b ∈ closedBall (0 : ℂ) 1, Bl μ b ∈ closedBall (0 : ℂ) 1 := fun b hb =>
    by
    rw [mem_closedBall_zero_iff] at hb ⊢
    rcases hb.lt_or_eq with h | h
    · have := Bl_mem hμ (b := b) (by simpa using h); rw [mem_ball_zero_iff] at this;
      exact this.le
    · exact (norm_Bl_eq hμ h).le
  have hBc : ContinuousOn (Bl μ) (closedBall 0 1) := fun b hb =>
    (hasDerivAt_Bl hμ (by simpa using hb)).continuousAt.continuousWithinAt
  have hconj : EqOn (fun b => (f c)^[n] (g b)) (fun b => g (Bl μ b)) (closedBall 0 1) :=
    by
    rw [← hcl]
    refine
      EqOn.of_subset_closure (s := ball 0 1) (fun b hb => ?_)
        (by rw [hcl]; exact (continuous_iter c n).comp_continuousOn g1)
        (by rw [hcl]; exact g1.comp hBc hbB) subset_closure Subset.rfl
    rw [g3 hb, g3 (Bl_mem hμ hb), h.eqn b hb]
  have h3 := g2 (hbB b hb) hb ((hconj hb).symm.trans hf)
  have hb1 : ‖b‖ = 1 :=
    by
    refine le_antisymm (by simpa using hb) (not_lt.1 fun hlt => ?_)
    have hbm : b ∈ ball (0 : ℂ) 1 := by simpa using hlt
    rw [h.isOpen_image.frontier_eq, g3 hbm] at hp
    exact hp.2 ⟨b, hbm, rfl⟩
  have hb0 : b ≠ 0 := norm_pos_iff.1 (by rw [hb1]; exact one_pos)
  have hb' : b = 1 := by
    rw [Bl, div_eq_iff (Bl_den_ne hμ hb1.le)] at h3
    have h4 := mul_left_cancel₀ hb0 h3
    have h5 : ((1 - μ) * (1 - conj μ)) * (b - 1) = 0 := by linear_combination h4
    exact
      sub_eq_zero.1
        ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero (one_sub_ne hμ) (one_sub_conj_ne hμ)))
  subst hb'
  refine tendsto_nhds_unique ?_ hy.radial
  have h4 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝[closedBall 0 1] 1) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have :=
        (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Iio 1));
      simpa using this
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1];
      exact hx.2.le
  refine ((g1 1 hb).tendsto.comp h4).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact
    g3 (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)

lemma iterate_eq_iff {α : Type*} {g : α → α} {x : α} {q : ℕ} (hq : 0 < q)
    (h : minimalPeriod g x = q) (i j : ℕ) : g^[i] x = g^[j] x ↔ i ≡ j [MOD q] :=
  by
  have h1 : ∀ i, g^[i] x = g^[i % q] x := fun i => by rw [← h, iterate_mod_minimalPeriod_eq]
  rw [h1 i, h1 j]
  exact
    iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h]; exact Nat.mod_lt _ hq)
      (by rw [h]; exact Nat.mod_lt _ hq)

/--
**[Jas26b, Lemma 5.2(a)]**, the statements on arms and vertices (with Appendix B.4), for every `c
= ψ μ` in the satellite component `H`: the arm of
`D_i` lands at the vertex `f^i(y(μ))`, a point of `∂D_i`, where `y(μ) = f^j(V μ)` with `j`
independent of `μ`; the arms of `D_i` and `D_{i'}`
land at the same vertex exactly if `i ≡ i'` modulo `n₋`, so exactly `k` arms land at each vertex,
those of `D_i, D_{i+n₋}, …, D_{i+(k-1)n₋}`; and
the vertex is the only one on `∂D_i`. The last statement alone uses `JordanFact`. Not included:
the external rays and the alternation.
-/
theorem lemma_5_2a (hP : ParabolicFact) {ψ V : ℂ → ℂ} {Φ : ℂ → ℕ → ℂ → ℂ} {nm k : ℕ} {ξ : ℂ}
    (hnm : 0 < nm) (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ1 : AnalyticAt ℂ ψ 1)
    (hΦ : ∀ μ ∈ ball (0 : ℂ) 1, Coords (ψ μ) (k * nm) μ (Φ μ))
    (hV : Branch ψ nm (ball 0 1) V)
    (hVl : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)) :
    ∃ (y : ℂ → ℂ) (j : ℕ),
      Branch ψ nm (ball 0 1) y ∧
        ∀ μ ∈ ball (0 : ℂ) 1,
          y μ = (f (ψ μ))^[j] (V μ) ∧
            (∀ i < k * nm,
                Land (Φ μ i) ((f (ψ μ))^[i] (y μ)) ∧
                  (f (ψ μ))^[i] (y μ) ∈ frontier (Φ μ i '' ball 0 1)) ∧
              (∀ i i' : ℕ, (f (ψ μ))^[i] (y μ) = (f (ψ μ))^[i'] (y μ) ↔ i ≡ i' [MOD nm]) ∧
                (JordanFact →
                  ∀ i < k * nm,
                    ∀ l : ℕ,
                      (f (ψ μ))^[l] (V μ) ∈ frontier (Φ μ i '' ball 0 1) →
                        (f (ψ μ))^[l] (V μ) = (f (ψ μ))^[i] (y μ)) :=
  by
  have hn : 0 < k * nm := by positivity
  have h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) (k * nm) μ (Φ μ 0) := fun μ hμ =>
    (hΦ μ hμ).nb hn (by simpa using hμ)
  obtain ⟨y, hyd, hy⟩ := exists_vertex (φ := fun μ => Φ μ 0) hn hψ h
  obtain ⟨j, hj⟩ := vertex_eq hP hnm hk hξ hψ hψ1 h hV hVl hyd hy
  have hper : ∀ μ ∈ ball (0 : ℂ) 1, minimalPeriod (f (ψ μ)) (y μ) = nm := fun μ hμ => by
    rw [hj μ hμ,
      minimalPeriod_apply_iterate (mk_mem_periodicPts hnm (fix_of_period (hV.per μ hμ))),
      hV.per μ hμ]
  refine ⟨y, j, ⟨hyd, hper⟩, fun μ hμ => ?_⟩
  have hμn : ‖μ‖ < 1 := by simpa using hμ
  have hl := fun i (hi : i < k * nm) => (hΦ μ hμ).land hn hμn (hy μ hμ).2.1 hi
  refine
    ⟨hj μ hμ, hl, fun i i' => iterate_eq_iff hnm (hper μ hμ) i i', fun hJ i hi l hm => ?_⟩
  refine fixed_on_frontier hJ hn hμn ((hΦ μ hμ).cb hn hμn hi) (hl i hi).1 hm (iter_fix ?_ l)
  rw [mul_comm, iterate_mul, iterate_fixed (fix_of_period (hV.per μ hμ))]

/-! ### The field `touch` of `Delay.Sat` -/

lemma Gr_of_mem {c z : ℂ} (h : z ∈ Kc c) : FinOrb.Gr c z = 0 :=
  by
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 + ‖c‖)).exists_bound_of_continuousOn
      (Delay.Gr_continuous c).continuousOn
  have h1 : ∀ j : ℕ, ‖FinOrb.Gr c z‖ ≤ B * (1 / 2) ^ j := fun j =>
    by
    have h2 :=
      hB ((f c)^[j] z) (by rw [mem_closedBall_zero_iff]; exact Kc_norm_le (Kc_iter h j))
    rw [FinOrb.Gr_iter, norm_mul, norm_pow, Real.norm_ofNat] at h2
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h2
  have h3 : Tendsto (fun j : ℕ => B * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).const_mul
        B
  exact norm_le_zero_iff.1 (ge_of_tendsto' h3 h1)

/-- **The field `touch` of `Delay.Sat`** (NEW there), from accepted facts: at the center the
closed basins `D_0` and `D_{n₋}` meet, at the vertex. -/
theorem touch (hB : BasinFact) (hP : ParabolicFact) {ψ V : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ}
    (hnm : 0 < nm) (hk : 2 ≤ k)
    (hξ : IsPrimitiveRoot ξ k) (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ1 : AnalyticAt ℂ ψ 1)
    (hcyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = k * nm ∧ m (k * nm) (ψ μ) z = μ)
        (hV : Branch ψ nm (ball 0 1) V)
    (hVl : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)) :
    ∃ i, 0 < i ∧ i < k * nm ∧ (closure (Delay.basin (ψ 0) 0) ∩ closure (Delay.basin (ψ 0)
        i)).Nonempty := by
  have hn : 0 < k * nm := by positivity
  have hnk : nm < k * nm := by nlinarith
  obtain ⟨Φ, hΦ⟩ := lemma_5_1a hB hn hψ.continuousOn hcyc
  obtain ⟨y, j, -, hy⟩ := lemma_5_2a hP hnm hk hξ hψ hψ1 (fun μ hμ => (hΦ μ hμ).1) hV hVl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := NB.zmem
  obtain ⟨C, -, -, hC, -⟩ := hΦ 0 h0
  obtain ⟨-, hl, he, -⟩ := hy 0 h0
  -- the critical point is the center of `D_0`
  have hc0 : Φ 0 0 0 = 0 := by
    obtain ⟨p, hp, hp0⟩ := C.zero
    have h1 := (C.nb hn (by simp)).crit hn (by simp) hp hp0
    have h2 : p = 0 := by unfold Crit at h1; simpa using h1
    rw [h2] at hp0; exact hp0
  have hsub : ∀ i < k * nm, Φ 0 i '' ball 0 1 ⊆ Delay.basin (ψ 0) i := fun i hi => by
    have h1 := (C.cb hn (by simp) hi).sub_Kc hn (by simp)
    refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (C.diff i
        hi).continuousOn).subset_connectedComponentIn ⟨0, h0, ?_⟩
      (h1.trans (interior_mono fun z hz => Gr_of_mem hz))
    rw [(hC i hi).1, hc0]
  refine ⟨nm, hnm, hnk, y 0, closure_mono (hsub 0 hn) ?_, closure_mono (hsub nm hnk) ?_⟩
  · exact frontier_subset_closure (hl 0 hn).2
  · have h1 := frontier_subset_closure (hl nm hnk).2
    rwa [(he nm 0).2 (by simp [Nat.ModEq])] at h1

/-! ## 14. Lemma 5.2(b): the cyclic order of the arms -/

/--
**`ν = k log(μ₋/ξ)`** for the branch of the logarithm that vanishes at the root, at every
parameter of `H`: here only `exp(ν/k) = μ₋/ξ`. The
argument is that of `Vertex.area_bound`. -/
lemma nu_eq {k : ℕ} (hk : 0 < k) {mm : ℂ → ℂ} {ξ : ℂ} (hξ : ξ ^ k = 1)
    (hm : DifferentiableOn ℂ mm (ball 0 1)) (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖)
    (hl : Tendsto mm (𝓝[ball 0 1] 1) (𝓝 ξ)) {ν : ℂ → ℂ} (hνc : ContinuousOn ν (ball 0 1))
    (hν :
      ∀ μ ∈ ball (0 : ℂ) 1, exp (ν μ) = mm μ ^ k ∧ ‖ν μ‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb μ) :
    ∀ μ ∈ ball (0 : ℂ) 1, mm μ = ξ * exp (ν μ / k) :=
  by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hξn : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one hξ hk.ne'
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξn]; exact one_pos)
  have hm0 : ∀ μ ∈ ball (0 : ℂ) 1, mm μ ≠ 0 := fun μ hμ =>
    norm_pos_iff.1
      (one_pos.trans (hmm μ hμ))
        -- the radius
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hb : ∀ x ∈ Ico (0 : ℝ) 1, (x : ℂ) ∈ ball (0 : ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have hrad : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝[ball 0 1] 1) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono hb⟩
    have :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have hmr : Tendsto (fun x : ℝ => mm x) (𝓝[<] 1) (𝓝 ξ) := hl.comp hrad
  have hνr : Tendsto (fun x : ℝ => ν x) (𝓝[<] 1) (𝓝 0) :=
    by
    have h1 : Tendsto (fun x : ℝ => Real.log ‖mm x‖) (𝓝[<] 1) (𝓝 0) :=
      by
      have := (hmr.norm).log (by rw [hξn]; exact one_ne_zero)
      rwa [hξn, Real.log_one] at this
    have h2 : Tendsto (fun x : ℝ => 2 * Real.log ‖mm x‖ * (1 - x)) (𝓝[<] 1) (𝓝 0) :=
      by
      have h3 : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      have := (h1.const_mul 2).mul h3
      simpa using this
    have h4 : Tendsto (fun x : ℝ => ‖ν x‖ ^ 2) (𝓝[<] 1) (𝓝 0) :=
      by
      refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ h2
      filter_upwards [hev] with x hx
      refine (hν x (hb x hx)).2.trans ?_
      have h5 : 0 ≤ Real.log ‖mm x‖ := (Real.log_pos (hmm x (hb x hx))).le
      have h6 := lb_real hx.1 hx.2
      gcongr
    have h7 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h7
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h7.congr fun x => ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]
      -- `u = μ₋ exp(-ν/k)` is a continuous function with values in the `k`-th roots of unity
  set u : ℂ → ℂ := fun μ => mm μ * exp (-(ν μ / k))
  have huc : ContinuousOn u (ball 0 1) := hm.continuousOn.mul (hνc.div_const _).neg.cexp
  have huk : ∀ μ ∈ ball (0 : ℂ) 1, u μ ^ k = 1 := fun μ hμ =>
    by
    simp only [u]
    rw [mul_pow, ← exp_natCast_mul, show (k : ℂ) * -(ν μ / k) = -ν μ by field_simp, exp_neg,
      (hν μ hμ).1, mul_inv_cancel₀ (pow_ne_zero _ (hm0 μ hμ))]
  have hur : Tendsto (fun x : ℝ => u x) (𝓝[<] 1) (𝓝 ξ) :=
    by
    have := hmr.mul ((hνr.div_const (k : ℂ)).neg.cexp)
    simpa using this
  have hfin : ({z : ℂ | z ^ k = 1}).Finite :=
    by
    have := (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet
    refine this.subset fun z hz => ?_
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hk]; exact hz
  have hconst : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, u x = u y := fun x hx y hy =>
    hfin.countable.isTotallyDisconnected (u '' ball 0 1)
      (by rintro _ ⟨z, hz, rfl⟩; exact huk z hz)
      ((convex_ball (0 : ℂ) 1).isPreconnected.image u huc) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  intro μ hμ
  have h1 : u μ = ξ := by
    refine tendsto_nhds_unique ?_ hur
    exact tendsto_const_nhds.congr' (hev.mono fun x hx => hconst μ hμ x (hb x hx))
  have h2 : mm μ * exp (-(ν μ / k)) = ξ := h1
  rw [← h2, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- the arm of the basin with the coordinate `φ⁻¹`: `{b ∈ [0, 1)}` -/
def arm (φ : ℂ → ℂ) : Set ℂ := (fun t : ℝ => φ t) '' Ico 0 1

lemma ofReal_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2

/-- Near its landing point the arm consists of points with `b` near `1`. -/
lemma arm_germ {φ : ℂ → ℂ} {y : ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hy : y ∉ φ '' ball 0 1) {T : ℝ} (hT : T < 1) :
    ∀ᶠ u in 𝓝 y, ∀ t ∈ Ico (0 : ℝ) 1, u = φ t → T < t :=
  by
  have h1 : IsCompact ((fun t : ℝ => φ t) '' Icc 0 T) :=
    by
    refine isCompact_Icc.image_of_continuousOn fun t ht => ?_
    have h2 : (t : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem ⟨ht.1, ht.2.trans_lt hT⟩
    exact
      (ContinuousAt.comp (g := φ) (f := fun t : ℝ => (t : ℂ))
          (hd.differentiableAt (isOpen_ball.mem_nhds h2)).continuousAt
          continuous_ofReal.continuousAt).continuousWithinAt
  have h2 : y ∉ (fun t : ℝ => φ t) '' Icc 0 T :=
    by
    rintro ⟨t, ht, rfl⟩
    exact hy ⟨t, ofReal_mem ⟨ht.1, ht.2.trans_lt hT⟩, rfl⟩
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with u hu t ht e
  by_contra! h3
  exact hu ⟨t, ⟨ht.1, h3⟩, e.symm⟩

lemma Bl_center (b : ℂ) : Bl 0 b = b ^ 2 := by rw [Bl]; simp; ring

lemma bet_center : bet 0 = 2 := by simp [bet]; norm_num

/-- the coordinate `Φ(u) = e^{iu}` at the center -/
lemma PhiG_center : PhiG 0 1 fun u => exp (I * u) :=
  by
  have hd : ∀ u, HasDerivAt (fun u : ℂ => exp (I * u)) (exp (I * u) * I) u := fun u => by
    simpa using ((hasDerivAt_id' u).const_mul I).cexp
  refine
    ⟨one_pos, fun u _ => (hd u).differentiableAt.differentiableWithinAt, fun u hu v hv e =>
      ?_, by simp, by simpa using hd 0, fun u _ hu => ?_, fun u _ _ => ?_⟩
  · obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 e
    have h1 : u - v = q * (2 * π) := mul_left_cancel₀ I_ne_zero (by linear_combination hq)
    have h2 : ‖u - v‖ < 2 := by
      rw [mem_ball_zero_iff] at hu hv
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h3 : ‖u - v‖ = |(q : ℝ)| * (2 * π) := by
      rw [h1, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    have h4 : q = 0 := by
      by_contra h5
      have h6 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs h5
      nlinarith [Real.pi_gt_three]
    rw [h4] at h1
    simpa [sub_eq_zero] using h1
  · rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hu
  · rw [Bl_center, bet_center, ← exp_natCast_mul]; congr 1; push_cast; ring

open MLC.Lin MLC.Bound in
/-- **The rotation number of the arms** at a repelling point `y` of period `n₋` at a center, in
abstract form. `A j`, `j` modulo `k`, are the arms at `y`,
`f^{n₋}` takes `A j` to `A (j+1)`, and `ν` is the increment of a branch of `log E`. -/
theorem arms_ccw {c y : ℂ} {nm k : ℕ} (hk : 0 < k) {Φ₀ : ℂ → ℂ} (h0 : CB c (k * nm) 0 Φ₀)
    (hy : (f c)^[nm] y = y)
    (hrep : 1 < ‖m nm c y‖) (hland : Tendsto (fun t : ℝ => Φ₀ t) (𝓝[<] 1) (𝓝 y)) (hyn : y ∉ Φ₀ ''
        ball 0 1) {A : ℤ → Set ℂ} (hA0 : A 0 = arm Φ₀)
    (hAd : ∀ i j, ¬ (k : ℤ) ∣ i - j → Disjoint (A i) (A j)) (hAp : ∀ j, ∀ᶠ u in 𝓝 y,
        (u ∈ A j ↔ (f c)^[nm] u ∈ A (j + 1)))
    {E : ℂ → ℂ} (hE : ELink c Φ₀ nm 0 y (m nm c y) (m nm c y ^ k) E) {l : ℂ → ℂ} {ν : ℂ}
        (hld : DifferentiableOn ℂ l Cyl.strip)
    (hle : ∀ s ∈ Cyl.strip, exp (l s) = E (exp s)) (hlν : ∀ s ∈ Cyl.strip, l (s + lb 0) = l s + ν)
        (hν : exp ν = m nm c y ^ k) :
    ∃ a' u : ℤ, IsCoprime a' (k : ℤ) ∧ IsCoprime u (k : ℤ) ∧ (k : ℤ) ∣ u * a' - 1 ∧
      RaysCcw (f c) nm k y (m nm c y) (fun j => A (u * j)) ∧ exp (ν / k) = m nm c y * exp (-(2 * π
          * I * (a' / k))) := by
  obtain ⟨ρ, ρ', Φ, χ, hΦ, hρ', x1, x2, x3, x4, x5⟩ := hE
  set lam := m nm c y
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hl0 : lam ≠ 0 := norm_pos_iff.1 (one_pos.trans hrep)
  have hκ1 : 1 < ‖lam ^ k‖ := by rw [norm_pow]; exact one_lt_pow₀ hrep hk.ne'
  have hκ : ‖(lam ^ k)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ1
  set X : ℂ → ℂ := fun v => y + χ v
  have hX : IsKoenigs (f c) nm y lam X := by
    refine ⟨analyticAt_const.add (x1.analyticAt (ball_mem_nhds _ hρ')), by simp [X, x2],
        x3.const_add y, ?_⟩
    have h1 : Tendsto (fun v : ℂ => lam * v) (𝓝 0) (𝓝 0) :=
      by simpa using (continuous_const_mul lam).tendsto 0
    filter_upwards [ball_mem_nhds _ hρ', h1.eventually (ball_mem_nhds _ hρ')] with v hv hv' using
        x4 v hv hv'
  obtain ⟨h1, h2, h3, h4⟩ := id hX
  -- the curves in the linearizing plane
  have d1 : ∀ i j, ¬ (k : ℤ) ∣ i - j → Disjoint (linRay X (lam ^ k) (A i)) (linRay X (lam ^ k)
      (A j)) := fun i j hij => by
    rw [Set.disjoint_left]
    intro v h5 h6
    obtain ⟨q, h7, h8⟩ := (Filter.Eventually.and h5 h6).exists
    exact Set.disjoint_left.1 (hAd i j hij) h7 h8
  have d2 : ∀ j v, v ∈ linRay X (lam ^ k) (A j) ↔ lam * v ∈ linRay X (lam ^ k) (A (j + 1)) :=
      fun j v => by
    have t0 : Tendsto (fun q : ℕ => ((lam ^ k)⁻¹) ^ q * v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκ).mul_const v
    refine eventually_congr ?_
    filter_upwards [t0.eventually h4, ((h1.tendsto h2).comp t0).eventually (hAp j)] with q a1 a2
    simp only [Function.comp] at a2
    rw [a2, a1]; congr! 2; ring
  -- the arm as a parametrized arc
  set τ : ℝ → ℝ := fun t => Real.exp (-(2 : ℝ) ^ (-t))
  have hτ : ∀ t, τ t ∈ Ico (0 : ℝ) 1 := fun t => ⟨(Real.exp_pos _).le, by
    simp only [τ]; rw [Real.exp_lt_one_iff]; have := Real.rpow_pos_of_pos two_pos (-t); linarith⟩
  have hτc : Continuous τ := by
    have : Continuous fun t : ℝ => (2 : ℝ) ^ (-t) := Real.continuous_const_rpow (by norm_num)
        |>.comp continuous_neg
    exact Real.continuous_exp.comp this.neg
  have hτi : Injective τ := fun a b e => by
    have e1 := neg_injective (Real.exp_injective e)
    have e2 := (Real.rpow_right_inj two_pos (by norm_num)).1 e1
    linarith
  have hτs : ∀ t, τ (t + 1) ^ 2 = τ t := fun t => by
    simp only [τ]
    rw [← Real.exp_natCast_mul]; congr 1
    rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; push_cast; ring
  have hτl : Tendsto τ atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (hτ t).2⟩
    have h5 : Tendsto (fun t : ℝ => (2 : ℝ) ^ (-t)) atTop (𝓝 0) := by
      have := (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).inv_tendsto_atTop
      refine this.congr fun t => ?_
      simp [Real.rpow_neg]
    have := (Real.continuous_exp.tendsto (-0)).comp h5.neg
    rw [neg_zero, Real.exp_zero] at this
    exact this
  have hτsurj : ∀ T r : ℝ, τ T < r → r < 1 → ∃ t ≥ T, τ t = r := fun T r hr hr1 => by
    have h5 := (hτl.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hr1)
    obtain ⟨T', h6, h7⟩ := (h5.and (eventually_ge_atTop T)).exists
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h7 hτc.continuousOn ⟨hr.le, h6.le⟩
    exact ⟨t, ht.1, hte⟩
  obtain ⟨ψ, p1, p2, -, p4, p5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
  have tψ := p1.tendsto p2
  have hLin : LinCoord (f c) nm y lam ψ X := by
    refine ⟨p1, p2, h1, h2, p5, ?_⟩
    have tl : Tendsto (fun u => lam * ψ u) (𝓝 y) (𝓝 0) := by simpa using tψ.const_mul lam
    filter_upwards [p5, tψ.eventually h4, tl.eventually p4] with u a1 a2 a3
    rw [a1] at a2
    rw [a2, a3]
  have hmem : ∀ t, (τ t : ℂ) ∈ ball (0 : ℂ) 1 := fun t => ofReal_mem (hτ t)
  obtain ⟨s, νp, l3, l4, l5, l6⟩ := exists_per (G := (f c)^[nm * k]) hκ1 p1 h2 p5 p4 (h1.tendsto h2)
    (hLin.iterate (by unfold f; fun_prop) hy k) (ρ := fun t => Φ₀ (τ t)) (R := A 0)
    (fun t _ => (ContinuousAt.comp (g := Φ₀) (f := fun t : ℝ => (τ t : ℂ)) (h0.da (hmem
        t)).continuousAt
      (continuous_ofReal.comp hτc).continuousAt).continuousWithinAt)
    (fun a _ b _ e => hτi (ofReal_injective (h0.inj (hmem a) (hmem b) e)))
    (fun t _ e => hyn (e ▸ ⟨_, hmem t, rfl⟩))
    (fun t _ => by
      rw [mul_comm nm k, h0.eqn _ (hmem _), Bl_center, ← hτs t]; push_cast; rfl)
    (hland.comp hτl) (fun t _ => by rw [hA0]; exact ⟨τ t, hτ t, rfl⟩)
    (fun T => by
      filter_upwards [arm_germ h0.diff hyn (hτ T).2] with u hu hu'
      rw [hA0] at hu'
      obtain ⟨r, hr, rfl⟩ := hu'
      obtain ⟨t, ht, hte⟩ := hτsurj T r (hu r hr rfl) hr.2
      exact ⟨t, ht, by simp only; rw [hte]⟩)
  obtain ⟨a', u, q, c1, c2, c3, c4, c5⟩ := exists_ccw hk (a := 1) isCoprime_one_left (S :=
      fun j => linRay X (lam ^ k) (A j)) d1 hl0 d2 l3 l4 l5 l6
  refine ⟨a', u, c1, c2, c3, ⟨X, hX, c4⟩, ?_⟩
  -- the image of the imaginary half-line under `E` lies on the curve
  have hon : ∀ r : ℝ, 0 < r → E (r * I) ∈ range fun t => exp (s t) := fun r hr => by
    rw [← l5]
    have hw : 0 < ((r : ℂ) * I).im := by rw [im_ofReal_mul, I_im, mul_one]; exact hr
    have h7 := (sc_tendsto (μ := 0) (by simp) ((r : ℂ) * I)).eventually (hΦ.unique (by simp)
        PhiG_center)
    refine ((x5 _ hw).and h7).mono fun j ⟨⟨a1, a2, a3⟩, a4⟩ => ?_
    have a5 : X (((lam ^ k)⁻¹) ^ j * E (r * I)) = Φ₀ (exp (I * sc 0 j (r * I))) :=
        by rw [← a4]; exact a3
    have a6 : I * sc 0 j ((r : ℂ) * I) = ((-((bet 0)⁻¹ ^ j * r) : ℝ) : ℂ) := by
      simp only [sc]; push_cast; linear_combination (((bet 0 : ℂ))⁻¹ ^ j * r) * I_mul_I
    rw [a5, a6, ← ofReal_exp, hA0]
    refine ⟨_, ⟨(Real.exp_pos _).le, ?_⟩, rfl⟩
    have : 0 < (bet 0)⁻¹ ^ j * r := by rw [bet_center]; positivity
    rw [Real.exp_lt_one_iff]; linarith
  have hs0 : ∀ x : ℝ, (((π / 2 : ℝ) : ℂ) * I + x) ∈ Cyl.strip := fun x => by
    have := Real.pi_pos; constructor <;> simp <;> linarith
  set L : ℝ → ℂ := fun x => l (((π / 2 : ℝ) : ℂ) * I + x)
  have hLc : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ContinuousAt.comp (g := l) (f := fun x : ℝ => ((π / 2 : ℝ) : ℂ) * I + x)
        (hld.continuousOn.continuousAt (Cyl.isOpen_strip.mem_nhds (hs0 x)))
      (by fun_prop)
  have hLe : ∀ x : ℝ, exp (L x) ∈ range fun t => exp (s t) := fun x => by
    simp only [L]
    rw [hle _ (hs0 x), exp_add, show ((π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring,
        exp_pi_div_two_mul_I, mul_comm, ← ofReal_exp]
    exact hon _ (Real.exp_pos x)
  have hLper : ∀ j : ℕ, L (j * lb 0) = L 0 + j * ν := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have := hlν _ (hs0 (j * lb 0))
      have e : L ((j + 1 : ℕ) * lb 0) = l (((π / 2 : ℝ) : ℂ) * I + ((j * lb 0 : ℝ) : ℂ) + lb 0) :=
          by
        simp only [L]; congr 1; push_cast; ring
      rw [e, this]
      have ih' : l (((π / 2 : ℝ) : ℂ) * I + ((j * lb 0 : ℝ) : ℂ)) = L 0 + j * ν := ih
      rw [ih']; push_cast; ring
  obtain ⟨t₀, ht₀⟩ := hLe 0
  obtain ⟨g, hg⟩ := exp_eq_exp_iff_exists_int.1 ht₀.symm
  set s' : ℝ → ℂ := fun t => s t + g * (2 * π * I)
  have hs' : Per s' νp := l3.translate _
  have hse : ∀ t, exp (s' t) = exp (s t) := fun t => exp_periodic.int_mul g (s t)
  have hcomp := hs'.component (by simp only [hse]; exact l4) t₀
  simp only [hse] at hcomp
  have hLr : ∀ x, L x ∈ range s' := fun x => by
    rw [← hcomp]
    have h7 : s' t₀ = L 0 := hg.symm
    rw [h7]
    refine (isPreconnected_range hLc).subset_connectedComponentIn ⟨0, rfl⟩ ?_ ⟨x, rfl⟩
    rintro _ ⟨x, rfl⟩; exact hLe x
  -- the periods agree
  have hht : ht νp ν = 0 := by
    obtain ⟨t1, ht1⟩ := hs'.exists_max
    obtain ⟨t2, ht2⟩ := hs'.exists_min
    have h7 : ∀ j : ℕ, ht νp (s' t2) ≤ ht νp (L 0) + j * ht νp ν ∧ ht νp (L 0) + j * ht νp ν ≤ ht
        νp (s' t1) := fun j => by
      obtain ⟨t, ht'⟩ := hLr (j * lb 0)
      rw [hLper] at ht'
      have h8 : ht νp (s' t) = ht νp (L 0) + j * ht νp ν := by
        rw [ht', ht_add, show ((j : ℕ) : ℂ) * ν = ((j : ℝ) : ℂ) * ν by push_cast; rfl, ht_real_mul]
      rw [← h8]; exact ⟨ht2 t, ht1 t⟩
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_gt ((ht νp (s' t1) - ht νp (s' t2)) / |ht νp ν|)
    have h8 : 0 < |ht νp ν| := abs_pos.2 hne
    rw [div_lt_iff₀ h8] at hj
    have h9 := h7 j
    have h10 := h7 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h10
    rcases abs_cases (ht νp ν) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hj <;> nlinarith
  have hνν : ν = νp := by
    obtain ⟨g', hg'⟩ := exp_eq_exp_iff_exists_int.1 (hν.trans l6.symm)
    have h7 := hht
    rw [hg', ht_add, ht_self l3.pos, zero_add, show (g' : ℂ) * (2 * π * I) = ((g' * (2 * π) : ℝ)
        : ℂ) * I by push_cast; ring, ht_mul_I] at h7
    have h8 : (g' : ℝ) = 0 := (mul_eq_zero.1 h7).resolve_right (by have := Real.pi_pos; positivity)
    have h9 : g' = 0 := by exact_mod_cast h8
    rw [hg', h9]; simp
  rw [hνν, c5]
  have e : ((k : ℂ) * (log lam + 2 * π * I * q) - 2 * π * I * a') / k = log lam + q * (2 * π * I)
      + -(2 * π * I * (a' / k)) := by
    field_simp; ring
  rw [e, exp_add, exp_periodic.int_mul q (log lam), exp_log hl0]

/--
A map that carries the arm of `φ` to that of `φ'` by `b ↦ b^e` does so near the landing point, if
it is injective there.
-/
lemma arm_iff {φ φ' G : ℂ → ℂ} {y y' : ℂ} {e : ℕ} (he : 0 < e)
    (hG : ∀ b ∈ ball (0 : ℂ) 1, G (φ b) = φ' (b ^ e))
    (hl : Tendsto (fun t : ℝ => φ t) (𝓝[<] 1) (𝓝 y)) (hd : DifferentiableOn ℂ φ' (ball 0 1))
    (hy' : y' ∉ φ' '' ball 0 1) (hGc : ContinuousAt G y) (hGy : G y = y') {U : Set ℂ}
    (hU : U ∈ 𝓝 y) (hinj : InjOn G U) : ∀ᶠ u in 𝓝 y, (u ∈ arm φ ↔ G u ∈ arm φ') :=
  by
  have hpow : ∀ t ∈ Ico (0 : ℝ) 1, t ^ e ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨pow_nonneg ht.1 _, pow_lt_one₀ ht.1 ht.2 he.ne'⟩
  obtain ⟨T, hT, hTU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hl hU)
  have hT' : max T 0 < 1 := max_lt hT one_pos
  have hT0 : (max T 0) ^ e < 1 := pow_lt_one₀ (le_max_right _ _) hT' he.ne'
  have h1 : Tendsto G (𝓝 y) (𝓝 y') := by rw [← hGy]; exact hGc
  filter_upwards [hU, h1.eventually (arm_germ hd hy' hT0)] with u hu hu'
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t ^ e, hpow t ht, ?_⟩
    simp only
    rw [hG _ (ofReal_mem ht)]; push_cast; rfl
  · rintro ⟨t, ht, hte⟩
    have h2 := hu' t ht hte.symm
    set r : ℝ := t ^ ((e : ℝ)⁻¹)
    have hr : r ^ e = t := Real.rpow_inv_natCast_pow ht.1 he.ne'
    have hr0 : 0 ≤ r := Real.rpow_nonneg ht.1 _
    have hr1 : r < 1 := by
      by_contra! h; exact absurd (one_le_pow₀ h (n := e)) (not_le.2 (by rw [hr]; exact ht.2))
    have hrT : max T 0 < r := by
      by_contra! h; exact absurd (pow_le_pow_left₀ hr0 h e) (not_le.2 (by rw [hr]; exact h2))
    have h3 : φ r ∈ U := hTU ⟨(le_max_left _ _).trans_lt hrT, hr1⟩
    refine ⟨r, ⟨hr0, hr1⟩, hinj h3 hu ?_⟩
    rw [hG _ (ofReal_mem ⟨hr0, hr1⟩), ← hte, ← hr]; push_cast; rfl

/-- `b ↦ b^e` maps the arm onto the arm. -/
lemma arm_bij {φ φ' G : ℂ → ℂ} {e : ℕ} (he : 0 < e)
    (hG : ∀ b ∈ ball (0 : ℂ) 1, G (φ b) = φ' (b ^ e)) (hi : InjOn φ' (ball 0 1)) :
    BijOn G (arm φ) (arm φ') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨t ^ e, ⟨pow_nonneg ht.1 _, pow_lt_one₀ ht.1 ht.2 he.ne'⟩, ?_⟩
    simp only
    rw [hG _ (ofReal_mem ht)]; push_cast; rfl
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    simp only at h
    rw [hG _ (ofReal_mem ht), hG _ (ofReal_mem ht')] at h
    have h1 : ∀ t ∈ Ico (0 : ℝ) 1, (t : ℂ) ^ e ∈ ball (0 : ℂ) 1 := fun t ht => by
      rw [← ofReal_pow]; exact ofReal_mem ⟨pow_nonneg ht.1 _, pow_lt_one₀ ht.1 ht.2 he.ne'⟩
    have h2 := hi (h1 t ht) (h1 t' ht') h
    have h3 : t ^ e = t' ^ e := by exact_mod_cast h2
    simp only [(pow_left_inj₀ ht.1 ht'.1 he.ne').1 h3]
  · rintro _ ⟨t, ht, rfl⟩
    set r : ℝ := t ^ ((e : ℝ)⁻¹)
    have hr : r ^ e = t := Real.rpow_inv_natCast_pow ht.1 he.ne'
    have hr0 : 0 ≤ r := Real.rpow_nonneg ht.1 _
    have hr1 : r < 1 := by
      by_contra! h; exact absurd (one_le_pow₀ h (n := e)) (not_le.2 (by rw [hr]; exact ht.2))
    refine ⟨φ r, ⟨r, ⟨hr0, hr1⟩, rfl⟩, ?_⟩
    rw [hG _ (ofReal_mem ⟨hr0, hr1⟩), ← hr]; push_cast; rfl

/-- At the center `f^t` takes `D_i` to `D_{i+t}` by `b ↦ b` or `b ↦ b²`. -/
lemma Coords.pow {c : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ} (h : Coords c n 0 Φ) {i t : ℕ} (hi : i < n)
    (ht : t ≤ n) :
    ∃ e,
      0 < e ∧ e ≤ 2 ∧ ∀ b ∈ ball (0 : ℂ) 1, (f c)^[t] (Φ i b) = Φ ((i + t) % n) (b ^ e) :=
  by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact
      ⟨1, one_pos, one_le_two, fun b _ => by
        rw [add_zero, Nat.mod_eq_of_lt hi, pow_one]
        rfl⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact
      ⟨2, two_pos, le_rfl, fun b hb => by rw [h.iter0 h0 ht0 ht hb, Bl_center, zero_add]⟩
  rcases le_or_gt (i + t) n with h1 | h1
  · exact ⟨1, one_pos, one_le_two, fun b hb => by rw [h.iter_up hi0 h1 hi hb, pow_one]⟩
  · refine ⟨2, two_pos, le_rfl, fun b hb => ?_⟩
    have e : (f c)^[t] (Φ i b) = (f c)^[i + t - n] ((f c)^[n - i] (Φ i b)) := by
      rw [← iterate_add_apply]; congr 2; omega
    rw [e, h.iter_up hi0 (by omega) hi hb, show i + (n - i) = n by omega, Nat.mod_self,
      h.iter0 h0 (by omega) (by omega) hb, Bl_center]
    congr 1
    conv_rhs => rw [show i + t = (i + t - n) + n by omega, Nat.add_mod_right]

open MLC.Lin MLC.Bound in
/-- Rotation and scaling of the plane preserve the cyclic order around `0`. -/
lemma ccw_scale {p : ℕ} {S S' : ℤ → Set ℂ} (h : CcwOrder p S) {g : ℂ} (hg : g ≠ 0)
    (hS : ∀ j v, v ∈ S j ↔ g * v ∈ S' j) : CcwOrder p S' :=
  by
  obtain ⟨β, b1, b2, b3, b4⟩ := h
  set τ := log g
  have hτ : ∀ x, exp (x + τ) = g * exp x := fun x => by rw [exp_add, exp_log hg, mul_comm]
  have hmem : ∀ j x, x ∈ exp ⁻¹' S j ↔ x + τ ∈ exp ⁻¹' S' j := fun j x => by
    rw [mem_preimage, mem_preimage, hτ]; exact hS j _
  refine
    ⟨fun j => (fun x => x + τ) '' β j, fun j => ?_, fun j x hx => ?_, fun j => ?_,
      fun i j => ?_⟩
  · obtain ⟨x, hx, hβ⟩ := b1 j
    refine ⟨x + τ, (hmem j x).1 hx, ?_⟩
    simp only
    rw [hβ]; exact component_translate (hmem j) hx
  · obtain ⟨n, hn⟩ := b2 j (x - τ) ((hmem j _).2 (by rw [sub_add_cancel]; exact hx))
    exact ⟨n, x - τ, hn, sub_add_cancel _ _⟩
  · simp only
    rw [b3, image_add_add, image_add_add, add_comm]
  · rw [below_translate_iff]; exact b4 i j

open MLC.Lin MLC.Bound in
/-- The cyclic order of curves at a fixed point is preserved by local conformal conjugacies.
-/
lemma ccw_push {F G : ℂ → ℂ} {q p : ℕ} {y lam g : ℂ} {R R' : ℤ → Set ℂ}
    (h : RaysCcw F q p y lam R) (hκ : 1 < ‖lam ^ p‖) (hG : AnalyticAt ℂ G y)
    (hg : HasDerivAt G g y) (hg0 : g ≠ 0) (hc : ∀ z, F^[q] (G z) = G (F^[q] z))
    (hR : ∀ j, ∀ᶠ u in 𝓝 y, (u ∈ R j ↔ G u ∈ R' j)) : RaysCcw F q p (G y) lam R' :=
  by
  obtain ⟨X, ⟨h1, h2, h3, h4⟩, h5⟩ := h
  have t1 : Tendsto (fun v : ℂ => g⁻¹ * v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul g⁻¹).tendsto 0
  have a1 : HasDerivAt (fun v : ℂ => g⁻¹ * v) g⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul g⁻¹
  have hX0 : X (g⁻¹ * 0) = y := by rw [mul_zero, h2]
  refine
    ⟨fun v => G (X (g⁻¹ * v)), ⟨?_, by simp only; rw [hX0], ?_, ?_⟩,
      ccw_scale h5 hg0 fun j v => ?_⟩
  · have b1 : AnalyticAt ℂ (fun v : ℂ => g⁻¹ * v) 0 := by fun_prop
    have b2 : AnalyticAt ℂ (fun v : ℂ => X (g⁻¹ * v)) 0 :=
      AnalyticAt.comp_of_eq (g := X) (f := fun v : ℂ => g⁻¹ * v) h1 b1 (mul_zero _)
    exact AnalyticAt.comp_of_eq (g := G) (f := fun v : ℂ => X (g⁻¹ * v)) hG b2 hX0
  · have b2 : HasDerivAt (fun v : ℂ => X (g⁻¹ * v)) (1 * g⁻¹) 0 :=
      HasDerivAt.comp (h₂ := X) (h := fun v : ℂ => g⁻¹ * v) 0 (by rw [mul_zero]; exact h3)
        a1
    have b3 :=
      HasDerivAt.comp (h₂ := G) (h := fun v : ℂ => X (g⁻¹ * v)) 0 (by rw [hX0]; exact hg) b2
    rwa [one_mul, mul_inv_cancel₀ hg0] at b3
  · filter_upwards [t1.eventually h4] with v hv
    rw [hc, hv]; congr 2; ring
  · have hκ' : ‖(lam ^ p)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ
    have t0 : Tendsto (fun q : ℕ => ((lam ^ p)⁻¹) ^ q * v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκ').mul_const v
    refine eventually_congr ?_
    have t2 : Tendsto X (𝓝 0) (𝓝 y) := h1.continuousAt.tendsto.trans (by rw [h2])
    filter_upwards [(t2.comp t0).eventually (hR j)] with r hr
    change X _ ∈ R j ↔ G (X _) ∈ R' j at hr
    rw [hr, show g⁻¹ * (((lam ^ p)⁻¹) ^ r * (g * v)) = ((lam ^ p)⁻¹) ^ r * v by field_simp]

/-- the basin with number `s + j n₋`, `j` modulo `k` -/
def idx (nm k s : ℕ) (j : ℤ) : ℕ := s + (j % k).toNat * nm

lemma idx_lt {nm k s : ℕ} (hk : 0 < k) (hs : s < nm) (j : ℤ) : idx nm k s j < k * nm := by
  have h1 := Int.emod_lt_of_pos j (by exact_mod_cast hk : (0 : ℤ) < k)
  have h2 := Int.emod_nonneg j (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
  have h3 : (j % k).toNat + 1 ≤ k := by omega
  have := Nat.mul_le_mul_right nm h3
  unfold idx; rw [add_mul] at this; omega

lemma idx_inj {nm k s : ℕ} (hk : 0 < k) (hnm : 0 < nm) {i j : ℤ} :
    idx nm k s i = idx nm k s j ↔ (k : ℤ) ∣ i - j :=
  by
  have h2 := Int.emod_nonneg j (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
  have h3 := Int.emod_nonneg i (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
  unfold idx
  rw [add_right_inj, Nat.mul_left_inj hnm.ne', Int.dvd_iff_emod_eq_zero, ←
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  omega

lemma idx_succ {nm k s : ℕ} (hk : 0 < k) (hs : s < nm) (j : ℤ) :
    (idx nm k s j + nm) % (k * nm) = idx nm k s (j + 1) :=
  by
  have h2 := Int.emod_nonneg j (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
  have h1 := idx_lt hk hs (j + 1)
  rw [← Nat.mod_eq_of_lt h1]
  have h3 : ((j + 1) % k).toNat ≡ (j % k).toNat + 1 [MOD k] :=
    by
    rw [← Int.natCast_modEq_iff]
    push_cast [Int.toNat_of_nonneg h2,
      Int.toNat_of_nonneg
          (Int.emod_nonneg (j + 1) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0))]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq j k).symm.add_right 1)
  have h4 := (h3.mul_right' nm).add_left s
  unfold idx
  refine (h4.trans ?_).symm
  rw [add_mul, one_mul, add_assoc]

/-- **[Jas26b, Lemma 5.2(b)]**, for the arms (with the order of the arms in (a) at the center).
Let `c = ψ 0` be the center of `H`, `ξ = e^{2πiν/k}`
the multiplier of the parent cycle at the root of `H`. For each vertex `v = f^s(y)`, `0 ≤ s < n₋`,
the `k` arms at `v` are those of the basins `D_i`, `i ≡ s`
modulo `n₋`; they can be numbered `P 0, …, P (k-1)` in counterclockwise order around `v`, and
`f^{n₋}` maps the arm in place `j` homeomorphically
(by `b ↦ b` or `b ↦ b²`) onto the arm in place `j + ν`. Hypotheses: `ParabolicFact` (ACCEPTED) and
the setting; no external rays are used, so the statement
on the rays is not included. -/
theorem lemma_5_2b (hP : ParabolicFact) {ψ V : ℂ → ℂ} {Φ : ℂ → ℕ → ℂ → ℂ} {nm k : ℕ} {ξ : ℂ}
    (hnm : 0 < nm) (hk : 2 ≤ k)
    (hξ : IsPrimitiveRoot ξ k) (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ1 : AnalyticAt ℂ ψ 1)
    (hΦ : ∀ μ ∈ ball (0 : ℂ) 1, Coords (ψ μ) (k * nm) μ (Φ μ)) (hV : Branch ψ nm (ball 0 1) V)
    (hVl : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)) {ν : ℤ} (hν : ξ =
        exp (2 * π * I * (ν / k))) :
    ∃ y : ℂ, minimalPeriod (f (ψ 0)) y = nm ∧ (∃ j : ℕ, y = (f (ψ 0))^[j] (V 0)) ∧ ∀ s < nm,
        ∃ P : ℤ → ℕ,
      (∀ i j, P i = P j ↔ (k : ℤ) ∣ i - j) ∧ (∀ i, (∃ j, P j = i) ↔ i < k * nm ∧ i ≡ s [MOD nm]) ∧
      (∀ j, Tendsto (fun t : ℝ => Φ 0 (P j) t) (𝓝[<] 1) (𝓝 ((f (ψ 0))^[s] y))) ∧
      Bound.RaysCcw (f (ψ 0)) nm k ((f (ψ 0))^[s] y) (m nm (ψ 0) ((f (ψ 0))^[s] y))
          (fun j => arm (Φ 0 (P j))) ∧
      ∀ j, P (j + ν) = (P j + nm) % (k * nm) ∧ BijOn (f (ψ 0))^[nm] (arm (Φ 0 (P j)))
          (arm (Φ 0 (P (j + ν)))) ∧
        ∃ e, 0 < e ∧ e ≤ 2 ∧ ∀ b ∈ ball (0 : ℂ) 1, (f (ψ 0))^[nm] (Φ 0 (P j) b) = Φ 0 (P (j + ν))
            (b ^ e) := by
  have hk0 : 0 < k := by omega
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hn : 0 < k * nm := by positivity
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := NB.zmem
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) (k * nm) μ (Φ μ 0) := fun μ hμ => (hΦ μ hμ).nb hn (by
      simpa using hμ)
  obtain ⟨y, hyd, hy⟩ := exists_vertex (φ := fun μ => Φ μ 0) hn hψ h
  obtain ⟨j₀, hj⟩ := vertex_eq hP hnm hk hξ hψ hψ1 h hV hVl hyd hy
  have hVf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[nm] (V μ) = V μ := fun μ hμ => fix_of_period (hV.per
      μ hμ)
  have hyf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[nm] (y μ) = y μ :=
      fun μ hμ => by rw [hj μ hμ]; exact iter_fix (hVf μ hμ) j₀
  have hym : ∀ μ ∈ ball (0 : ℂ) 1, m nm (ψ μ) (y μ) = m nm (ψ μ) (V μ) :=
      fun μ hμ => by rw [hj μ hμ]; exact m_iter (hVf μ hμ) j₀
  have hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m nm (ψ μ) (y μ)‖ := fun μ hμ => by
    have h1 := (hy μ hμ).2.2.2
    rw [mul_comm, m_mul (hyf μ hμ), norm_pow] at h1
    by_contra! h2
    exact absurd h1 (not_lt.2 (pow_le_one₀ (norm_nonneg _) h2))
  obtain ⟨E, hE, hEl⟩ := exists_areaMap (φ := fun μ => Φ μ 0) hn (mul_comm nm k) hψ h hyd hyf (fun
      μ hμ => (hy μ hμ).2.1)
    (fun μ hμ => (hy μ hμ).2.2.1) hrep
  obtain ⟨N, hNc, hN⟩ := hE.exists_nu' hrep
  have hyl : Tendsto (fun μ => m nm (ψ μ) (y μ)) (𝓝[ball 0 1] 1) (𝓝 ξ) :=
    hVl.congr' (eventually_mem_nhdsWithin.mono fun μ hμ => (hym μ hμ).symm)
  have hmd : DifferentiableOn ℂ (fun μ => m nm (ψ μ) (y μ)) (ball 0 1) := fun μ hμ =>
    (analyticAt_mult isOpen_ball hψ hyd μ hμ).differentiableAt.differentiableWithinAt
  have hN1 := nu_eq hk0 hξ.pow_eq_one hmd hrep hyl hNc (fun μ hμ => (hN μ hμ).1) 0 h0
  obtain ⟨⟨hN2, -⟩, l, l1, l2, l3⟩ := hN 0 h0
  have C := hΦ 0 h0
  set c := ψ 0
  set v := y 0
  have hvf : (f c)^[nm] v = v := hyf 0 h0
  have hvr : 1 < ‖m nm c v‖ := hrep 0 h0
  have hper : minimalPeriod (f c) v = nm := by
    rw [show v = (f c)^[j₀] (V 0) from hj 0 h0, minimalPeriod_apply_iterate (mk_mem_periodicPts
        hnm (hVf 0 h0)), hV.per 0 h0]
  have hland := fun i (hi : i < k * nm) => C.land hn h00 (hy 0 h0).2.1 hi
  have hnot : ∀ i < k * nm, (f c)^[i] v ∉ Φ 0 i '' ball 0 1 := fun i hi hm => by
    have h1 := (hland i hi).2
    rw [((C.cb hn h00 hi).isOpen_image).frontier_eq] at h1
    exact h1.2 hm
  have hvs : ∀ s i : ℕ, i ≡ s [MOD nm] → (f c)^[i] v = (f c)^[s] v := fun s i hi =>
      (iterate_eq_iff hnm hper i s).2 hi
  have hidx : ∀ s j, idx nm k s j ≡ s [MOD nm] := fun s j => by
    unfold idx Nat.ModEq; rw [Nat.add_mul_mod_self_right]
  -- local injectivity
  have hm0 : ∀ t ≤ nm, m t c v ≠ 0 := fun t ht h1 => by
    have h2 : m nm c v = m (nm - t) c ((f c)^[t] v) * m t c v := by
      have e1 := (hasDerivAt_iter (nm - t) c ((f c)^[t] v)).differentiableAt.hasDerivAt
      have e2 := (hasDerivAt_iter t c v).differentiableAt.hasDerivAt
      have e3 := (HasDerivAt.comp v e1 e2).deriv
      rwa [← iterate_add, Nat.sub_add_cancel ht] at e3
    rw [h2, h1, mul_zero, norm_zero] at hvr; linarith
  have hGa : ∀ t, AnalyticAt ℂ (f c)^[t] v := fun t => ((by unfold f; fun_prop : Differentiable ℂ
      (f c)).iterate t).analyticAt v
  have hGd : ∀ t, HasDerivAt (f c)^[t] (m t c v) v := fun t => (hGa t).differentiableAt.hasDerivAt
  have hinj : ∀ t ≤ nm, ∃ U ∈ 𝓝 v, InjOn (f c)^[t] U := fun t ht => by
    obtain ⟨g, -, -, -, g1, -⟩ := Lin.exists_local_inverse (hGa t) rfl (hGd t) (hm0 t ht)
    exact ⟨_, g1, fun a ha b hb e => by rw [← show g _ = a from ha, ← show g _ = b from hb, e]⟩
  -- the arms at `v`
  set A : ℤ → Set ℂ := fun j => arm (Φ 0 (idx nm k 0 j))
  have hloc : ∀ t ≤ nm, ∀ j i', (idx nm k 0 j + t) % (k * nm) = i' → ∀ᶠ u in 𝓝 v,
      (u ∈ A j ↔ (f c)^[t] u ∈ arm (Φ 0 i')) := by
    rintro t ht j _ rfl
    have hi := idx_lt hk0 hnm j
    have hi' : (idx nm k 0 j + t) % (k * nm) < k * nm := Nat.mod_lt _ hn
    obtain ⟨e, he, -, h1⟩ := C.pow hi (ht.trans (Nat.le_mul_of_pos_left nm hk0))
    obtain ⟨U, hU, hUi⟩ := hinj t ht
    have h2 : (f c)^[(idx nm k 0 j + t) % (k * nm)] v = (f c)^[t] v := hvs _ _ (by
      have h3 : (idx nm k 0 j + t) % (k * nm) ≡ idx nm k 0 j + t [MOD nm] := (Nat.mod_modEq _
          _).of_dvd (dvd_mul_left _ _)
      exact h3.trans (by simpa using (hidx 0 j).add_right t))
    have h3 := (hland _ hi).1.radial
    rw [hvs 0 _ (hidx 0 j)] at h3
    exact arm_iff he h1 h3 (C.diff _ hi') (by rw [← h2]; exact hnot _ hi') (hGa t).continuousAt
        rfl hU hUi
  have hvn : v ∉ Φ 0 0 '' ball 0 1 := hnot 0 hn
  have hsub : ∀ i, arm (Φ 0 i) ⊆ Φ 0 i '' ball 0 1 := fun i => by rintro _ ⟨t, ht, rfl⟩; exact ⟨t,
      ofReal_mem ht, rfl⟩
  obtain ⟨a', u, c1, c2, c3, c4, c5⟩ := arms_ccw hk0 (C.cb hn h00 hn) hvf hvr (hland 0
      hn).1.radial hvn (A := A) (by simp [A, idx])
    (fun i j hij => (C.disj _ (idx_lt hk0 hnm i) _ (idx_lt hk0 hnm j) fun e => hij ((idx_inj hk0
        hnm).1 e)).mono (hsub _) (hsub _))
    (fun j => hloc nm le_rfl j _ (idx_succ hk0 hnm j)) (hEl 0 h0) l1 l2 l3 hN2
  -- the rotation number
  have hξ' : ξ = exp (2 * π * I * (a' / k)) := by
    have h1 : m nm c v = ξ * (m nm c v * exp (-(2 * π * I * (a' / k)))) := by rw [← c5]; exact hN1
    have h2 : m nm c v ≠ 0 := hm0 nm le_rfl
    have h3 : ξ * exp (-(2 * π * I * (a' / k))) = 1 := mul_left_cancel₀ h2 (by
        linear_combination -h1)
    rw [exp_neg] at h3
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).1 h3
  have haν : (k : ℤ) ∣ ν - a' := by
    obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 (hν.symm.trans hξ')
    have h1 : (ν : ℂ) = a' + q * k := by
      have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      field_simp at hq
      exact mul_left_cancel₀ h2 (by linear_combination (2 * π * I) * hq)
    exact ⟨q, by have h3 : ν = a' + q * k := by exact_mod_cast h1
                 rw [h3]; ring⟩
  have huν : (k : ℤ) ∣ u * ν - 1 := by
    have := (haν.mul_left u).add c3
    convert this using 1; ring
  refine ⟨v, hper, ⟨j₀, hj 0 h0⟩, fun s hs => ⟨fun j => idx nm k s (u * j), fun i j => ?_,
      fun i => ⟨?_, ?_⟩, fun j => ?_, ?_, fun j => ?_⟩⟩
  · rw [idx_inj hk0 hnm, ← mul_sub]
    exact ⟨fun h1 => c2.symm.dvd_of_dvd_mul_left h1, fun h1 => h1.mul_left u⟩
  · rintro ⟨j, rfl⟩; exact ⟨idx_lt hk0 hs _, hidx s _⟩
  · rintro ⟨h1, h2⟩
    have h3 : s ≤ i := by
      have := Nat.mod_le i nm
      rw [h2, Nat.mod_eq_of_lt hs] at this; exact this
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' h3).1 h2.symm
    have hqk : q < k := by
      by_contra! h4; have := Nat.mul_le_mul_right nm h4; rw [mul_comm q] at this; omega
    refine ⟨ν * q, ?_⟩
    have h4 : idx nm k s (u * (ν * q)) = idx nm k s q := (idx_inj hk0 hnm).2 (by
      have := huν.mul_right (q : ℤ); convert this using 1; ring)
    simp only
    rw [h4]
    unfold idx
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hqk), Int.toNat_natCast,
        mul_comm q]; omega
  · have h1 := (hland _ (idx_lt hk0 hs (u * j))).1.radial
    rwa [hvs s _ (hidx s _)] at h1
  · have h1 : m nm c ((f c)^[s] v) = m nm c v := m_iter hvf s
    rw [h1]
    refine ccw_push c4 (by rw [norm_pow]; exact one_lt_pow₀ hvr hk0.ne') (hGa s) (hGd s)
        (hm0 s hs.le)
      (fun z => by rw [← iterate_add_apply, ← iterate_add_apply, add_comm]) fun j => hloc s hs.le
          _ _ ?_
    have h2 := idx_lt hk0 hs (u * j)
    rw [show idx nm k 0 (u * j) + s = idx nm k s (u * j) by unfold idx; ring, Nat.mod_eq_of_lt h2]
  · have h1 : idx nm k s (u * (j + ν)) = (idx nm k s (u * j) + nm) % (k * nm) := by
      rw [idx_succ hk0 hs]
      exact (idx_inj hk0 hnm).2 (by convert huν using 1; ring)
    obtain ⟨e, he, he2, h2⟩ := C.pow (idx_lt hk0 hs (u * j)) (Nat.le_mul_of_pos_left nm hk0)
    simp only
    rw [h1]
    exact ⟨rfl, arm_bij he h2 (C.inj _ (Nat.mod_lt _ hn)), e, he, he2, h2⟩

end MLC.AMap

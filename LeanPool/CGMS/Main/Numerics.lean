/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.CloserToDiagonal.Lemma
public import LeanPool.CGMS.Main.SizeConditions
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# Numerical lemmas for Paulson's `From_11_1` and its later use

This file contains the numerical and real-analytic ingredients of Paulson's `From_11_1`,
his variant of Theorem 11.1. It first shows that the `o(k)` error terms combine to give
the hypothesis `hok111_le` of `ramseyNumber_diag_le_of_sizeConditions` for all large `k`, and
proves Paulson's size conditions for `Closer_10_1`, expressed as `BigCloser101`, uniformly in
the parameter `γ`. These give the remaining hypothesis `hxsmall`. It then proves the inequalities
`FF k x y ≤ f1 x y`, `f1 x y ≤ 1.9` for `x ∈ [0.99, 1]`, and `bigF k x y ≤ f2 x y + ...` for
`x ∈ [3/4, 1]`. The last inequality uses Paulson's `Closer_10_1_unconditional` and its correction
function. The file assembles these inequalities with the bounds of the previous
file into the core inequality `log₂ (n + 1) / k ≤ ffGGSup μ η` of `From_11_1_Body`.

This file translates part of the Isabelle theory `The_Proof.thy` (lines 136–496) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.eventually_hok111`: `okFun111 basisHalf (2/5) k / k ≤ 2⁻¹⁹` for all large `k`.
* `CGMS.eventually_main11_all_but_hxsmall`: every hypothesis of
  `ramseyNumber_diag_le_of_sizeConditions` except `hxsmall` holds
  for all large `k`.
* `CGMS.eventually_uniform_big`: the `Big...` thresholds hold uniformly for `μ` in a compact
  subinterval of `(0, 1)`.
* `CGMS.eventually_bigFar93Numeric`: `BigFar93Numeric γ k` holds uniformly for `γ ∈ [μ0, 1/5]`.
* `CGMS.ffGGSup`: the double supremum `⨆ x ∈ [0, 1], ⨆ y ∈ [0, 3/4], ffGG μ x y + η`.
* `CGMS.f1_le_19`: `f1 x y ≤ 1.9` for `x ∈ [0.99, 1]`.
* `CGMS.bigF_le_f1`, `CGMS.bigF_le_f2`: the bounds on `FF` by `f1` and `f2`.
* `CGMS.from_11_1_case_split`, `CGMS.from_11_1_body_core`: the case split on `x < 0.99` and the
  resulting core inequality of `From_11_1_Body`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section


section Main11Hok111

/-!
### Eventual validity of `hok111_le`

For `basis = basisHalf` and `μ = 2/5`, `okFun111 basisHalf (2/5) k / k ≤ 2⁻¹⁹` for all large `k`.
This follows by showing that every `o(k)` term (`okFun61`, `okFun71 = okFun72 + okFun73 + okFun74 +
okFun76`, `g112`, `okFun112b`, `okFun112c`) is `o(k)`.
-/


open Filter Topology Asymptotics
namespace CGMS



/-- `tt k = k ^ (-(1/16))`. -/
private theorem tt_eq_rpow (k : ℕ) : tt k = (k : ℝ) ^ (-((1 : ℝ) / 16)) := by
  unfold tt; congr 1; ring

/-- `log k * tt k` tends to `0`. -/
private theorem tendsto_log_mul_tt : Tendsto (fun k : ℕ => Real.log k * tt k) atTop (𝓝 0) := by
  have := tendsto_log_mul_rpow_neg (a := (1 : ℝ) / 16) (by norm_num)
  refine this.congr (fun k => ?_)
  rw [tt_eq_rpow]

/-- `okFun73 k / k` tends to `0`. -/
private theorem tendsto_ok73 : Tendsto (fun k : ℕ => okFun73 k / k) atTop (𝓝 0) := by
  have h := (tendsto_nat_rpow_neg (a := (1 : ℝ) / 4) (by norm_num)).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun73
  rw [neg_div, neg_inj, Real.rpow_neg hx.le, show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num,
    Real.rpow_sub hx, Real.rpow_one]
  field_simp

/-- `okFun74 k / k` tends to `0`. -/
private theorem tendsto_ok74 : Tendsto (fun k : ℕ => okFun74 k / k) atTop (𝓝 0) := by
  have h := (tendsto_log_mul_tt.const_mul (-6 / Real.log 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun74
  rw [eps_quarter_eq hk]
  field_simp

/-- `okFun72 (2/5) k / k` tends to `0`. -/
private theorem tendsto_ok72 : Tendsto (fun k : ℕ => Book.okFun72 (2 / 5) k / k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) * (1 - 2 / 5))) atTop (𝓝 1) := by
    have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / (1 - (2 : ℝ) /
        5))).const_sub 1
    simp only [zero_mul, sub_zero] at this
    refine this.congr (fun k => ?_)
    ring
  have h2 := ((Real.continuousAt_log (one_ne_zero)).tendsto.comp h1).div_const (Real.log 2)
  rw [Real.log_one, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Book.okFun72
  simp only [Function.comp]
  field_simp

/-- `k ^ (3/4) = k ^ (-1/4) * k` for `k > 0`. -/
private theorem rpow34_eq {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ ((3 : ℝ) / 4) = (k : ℝ) ^ (-((1 : ℝ) / 4)) * k := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have := (Real.rpow_add hx (-((1 : ℝ) / 4)) 1).symm
  rw [Real.rpow_one] at this
  rw [this]; congr 1; norm_num

/-- `okFun76 k / k` tends to `0`. -/
private theorem tendsto_ok76 : Tendsto (fun k : ℕ => okFun76 k / k) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℕ => Real.log (1 - 2 * tt k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 - 2 * tt k) atTop (𝓝 1) := by
      have := (tendsto_tt.const_mul 2).const_sub 1
      simpa using this
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp h1
    rw [Real.log_one] at this
    exact this
  have hA := tendsto_log_mul_rpow_neg (a := (1 : ℝ) / 4) (by norm_num)
  have hB := tendsto_log_mul_tt
  have hC := tendsto_log_div_nat
  have h := (((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const 2).mul hlog).sub
    ((hA.add (hB.const_mul 7)).add hC |>.const_mul 2)).const_mul (1 / Real.log 2))
  simp only [zero_add, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun76 dc76
  rw [eps_quarter_eq hk, rpow34_eq hk]
  field_simp

/-- `g112 k / k` tends to `0`. -/
private theorem tendsto_g112 : Tendsto (fun k : ℕ => g112 k / k) atTop (𝓝 0) := by
  have hA := tendsto_log_mul_rpow_neg (a := (1 : ℝ) / 4) (by norm_num)
  have hC := tendsto_log_div_nat
  have hup := ((hA.add hC).div_const (Real.log 2))
  rw [zero_add, zero_div] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    unfold g112
    have : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hx : (0 : ℝ) < k := by exact_mod_cast hk
    unfold g112
    have hceil : (⌈(k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hl : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    rw [div_le_iff₀ hx]
    have e : (Real.log k * (k:ℝ) ^ (-((1 : ℝ) / 4)) + Real.log k / k) / Real.log 2 * k
        = ((k:ℝ) ^ ((3 : ℝ) / 4) + 1) * Real.logb 2 k := by
      rw [rpow34_eq hk, Real.logb]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hceil hl

/-- `k ^ (39/40) / k = k ^ (-1/40)` for `k > 0`. -/
private theorem rpow3940_div {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ ((39 : ℝ) / 40) / k = (k : ℝ) ^ (-((1 : ℝ) / 40)) := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_neg hx.le, show (39 : ℝ) / 40 = 1 - 1 / 40 by norm_num, Real.rpow_sub hx,
      Real.rpow_one]
  field_simp

/-- `okFun112b (2/5) k / k` tends to `0`. -/
private theorem tendsto_ok112b : Tendsto (fun k : ℕ => okFun112b (2 / 5) k / k) atTop (𝓝 0) := by
  have hA := tendsto_log_mul_rpow_neg (a := (1 : ℝ) / 40) (by norm_num)
  have hB := tendsto_nat_rpow_neg (a := (1 : ℝ) / 40) (by norm_num)
  have h := (hB.mul_const (Real.logb 2 (2 / 5))).add (hA.const_mul (3 / Real.log 2))
  simp only [zero_mul, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun112b
  rw [← rpow3940_div hk, Real.logb, Real.logb]
  field_simp

/-- `okFun112c (2/5) k / k` tends to `0`. -/
private theorem tendsto_ok112c : Tendsto (fun k : ℕ => okFun112c (2 / 5) k / k) atTop (𝓝 0) := by
  have hB := tendsto_nat_rpow_neg (a := (1 : ℝ) / 40) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => 1 - (2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ (-((1 : ℝ) / 40)))
      atTop (𝓝 1) := by
    have := (hB.const_mul (2 / (1 - (2 / 5 : ℝ)))).const_sub 1
    simpa using this
  have h2 := ((Real.continuousAt_log (one_ne_zero)).tendsto.comp h1).div_const (Real.log 2)
  rw [Real.log_one, zero_div] at h2
  have h3 := h2.neg
  rw [neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun112c
  simp only [Function.comp, Real.logb]
  rw [Real.rpow_neg hx.le, show (-1:ℝ) / 40 = -(1 / 40) by ring, Real.rpow_neg hx.le]
  field_simp

/-- `okFun61 basisHalf.p0Min k / k` tends to `0`. -/
private theorem tendsto_ok61 : Tendsto (fun k : ℕ => okFun61 basisHalf.p0Min k / k) atTop (𝓝 0) :=
    by
  have h1 : Tendsto (fun k : ℕ => 1 - 2 * tt k ^ 2 / (1 / 2 : ℝ)) atTop (𝓝 1) := by
    have := ((tendsto_tt.pow 2).const_mul (2 / (1 / 2 : ℝ))).const_sub 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
    refine this.congr (fun k => ?_)
    ring
  have h2 := ((Real.continuousAt_log (one_ne_zero)).tendsto.comp h1).div_const (Real.log 2)
  rw [Real.log_one, zero_div] at h2
  have h3 := h2.const_mul 2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun61
  rw [basisHalf_p0Min, eps_half_eq hk]
  simp only [Function.comp, Real.logb]
  field_simp

/-- The hypothesis `hok111_le` of `ramseyNumber_diag_le_of_sizeConditions`: eventually `okFun111
basisHalf (2/5) k / k ≤ 2⁻¹⁹`. -/
private theorem eventually_hok111 :
    ∀ᶠ k : ℕ in atTop, okFun111 basisHalf (2 / 5) k / k ≤ (1 / 2 ^ 19 : ℝ) := by
  have hδ : (0 : ℝ) < 1 / 2 ^ 19 := by norm_num
  have h71 : Tendsto (fun k : ℕ => okFun71 (2 / 5) k / k) atTop (𝓝 0) := by
    have := ((tendsto_ok72.add tendsto_ok73).add tendsto_ok74).add tendsto_ok76
    simp only [add_zero] at this
    refine this.congr (fun k => ?_)
    unfold okFun71
    ring
  have hmax : Tendsto (fun k : ℕ => max (okFun112b (2 / 5) k / k) (okFun112c (2 / 5) k / k))
      atTop (𝓝 0) := by
    have := tendsto_ok112b.max tendsto_ok112c
    simpa using this
  have h2k : Tendsto (fun k : ℕ => (2 : ℝ) / k) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    exact this.congr (fun k => by ring)
  have h112 : Tendsto (fun k : ℕ => okFun112 (2 / 5) k / k) atTop (𝓝 0) := by
    have := ((h2k.sub h71).add tendsto_g112).add hmax
    simp only [sub_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hx : (0 : ℝ) < k := by exact_mod_cast hk
    unfold okFun112
    rw [max_div_div_right hx.le]
    ring
  have h61 : Tendsto (fun k : ℕ => (2 - okFun61 basisHalf.p0Min k) / k) atTop (𝓝 0) := by
    have := h2k.sub tendsto_ok61
    simp only [sub_zero] at this
    refine this.congr (fun k => ?_)
    ring
  filter_upwards [h112.eventually (Iic_mem_nhds hδ), h61.eventually (Iic_mem_nhds hδ),
    eventually_gt_atTop 0] with k a b hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun111
  rw [← max_div_div_right hx.le]
  exact max_le a b

/-- Every `ramseyNumber_diag_le_of_sizeConditions` hypothesis except `hxsmall` (at `μ = 2/5`,
`basis = basisHalf`) holds
for all large `k`. -/
theorem eventually_main11_all_but_hxsmall : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    basisHalf.p0Min ≤ 1 / 2 ∧ 2 * eps k ^ ((1 : ℝ) / 2) < basisHalf.p0Min ∧
    BigX71 (2 / 5) k ∧ BigRed53 (2 / 5) k ∧ BigBlue41 (2 / 5) k ∧ BigY65Bblue k ∧
    16 ≤ k ∧ ((1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1) ∧
    ((1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2) ∧ (eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3) ∧
    (1 / (k : ℝ) < 1 / 2 - 3 * eps k) ∧ (1 ≤ (2 / 5 : ℝ) ^ 2 * (k : ℝ)) ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1) ∧
    BigX75 (2 / 5) k ∧ Inequality85 k ∧ BigZZ81 (2 / 5) k ∧ BigHeightUpperBound k ∧
    Big39 k ∧ Big42a k ∧ Big42b k ∧ Inequality86 (2 / 5) k ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ (1 / 2 ^ 19 : ℝ)) ∧
    okFun111 basisHalf (2 / 5) k / k ≤ (1 / 2 ^ 19 : ℝ) ∧
    (3 / ((k : ℝ) * Real.log 2) ≤ (1 / 2 ^ 19 : ℝ)) := by
  obtain ⟨N1, h1⟩ := eventually_main11_all_but_two
  obtain ⟨N2, h2⟩ := eventually_atTop.mp eventually_hok111
  refine ⟨max N1 N2, fun k hk => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23⟩ := h1 k ((le_max_left _ _).trans hk)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, h2 k ((le_max_right _ _).trans hk), a23⟩

end CGMS

end Main11Hok111


section Main11HxsmallNumerics

/-!
### The easy numerical hypotheses of `BigCloser101`

This section proves the easy numerical propositions assumed by `BigCloser101`
(`NumericExpOneTwentieth`, `NumericLog10`, `Book.NumericLogBound`) and the clause that holds for
every book (`PhiIneq` from the positivity of `bigbeta`, and `1/k < p0 - 3ε`).
-/


open Filter Topology
namespace CGMS

/-- `exp (1/20) ≤ 1 + 1/15`. -/
theorem numericExpOneTwentieth : NumericExpOneTwentieth := by
  unfold NumericExpOneTwentieth
  have h := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 20:ℝ)) (by norm_num) (by norm_num)
  refine h.le.trans ?_
  norm_num

/-- `2 ≤ log 10`. -/
theorem numericLog10 : NumericLog10 := by
  unfold NumericLog10
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- The numerical bound `Book.NumericLogBound`. -/
theorem numericLogBound : Book.NumericLogBound := by
  unfold Book.NumericLogBound
  apply Real.exp_le_exp.mpr
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 134 / 150 by norm_num)
  norm_num at h ⊢
  linarith

/-- `PhiIneq γ β` holds for `0 < γ < 1` and `β > 0`. -/
private theorem phiIneq_of_pos {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 0 < β) : PhiIneq γ β :=
    by
  unfold PhiIneq
  have h1 : 0 < 1 - γ := by linarith
  have hx : 0 < γ / β := div_pos hγ0 hβ
  have hlog : Real.log (γ / β) ≤ (γ / β) / Real.exp 1 := by
    have e : Real.log ((γ / β) / Real.exp 1) = Real.log (γ / β) - 1 := by
      rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show 0 < (γ / β) / Real.exp 1 from div_pos hx (Real.exp_pos
        1))
    linarith
  have hmul : β * Real.log (γ / β) ≤ γ / Real.exp 1 := by
    calc β * Real.log (γ / β) ≤ β * ((γ / β) / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hlog hβ.le
      _ = γ / Real.exp 1 := by field_simp
  calc β / (1 - γ) * Real.log (γ / β) = (β * Real.log (γ / β)) / (1 - γ) := by ring
    _ ≤ (γ / Real.exp 1) / (1 - γ) := div_le_div_of_nonneg_right hmul h1.le
    _ = γ / (Real.exp 1 * (1 - γ)) := by field_simp

/-- The Book-universal clause of `BigCloser101`, given the size facts at the book's parameters. -/
theorem book_clause (basis : BookBasis) (B : Book) (hb : B.basis = basis)
    (hred : BigRed53 B.μ B.l) (hp : 1 / (B.k : ℝ) < basis.p0Min - 3 * eps B.k) :
    PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k) := by
  refine ⟨?_, ?_⟩
  · have hsq := B.bigbeta_ge_square hred
    have hk : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
    exact phiIneq_of_pos B.mu_pos B.mu_lt_one (lt_of_lt_of_le (by positivity) hsq)
  · have := B.p0_ge
    rw [hb] at this
    linarith

end CGMS

end Main11HxsmallNumerics


section Main11HxsmallUniform

/-!
### Uniform eventual validity of the `Big...` thresholds

This section proves `μ`-uniform eventual versions of `BigRed51`, `BigRed53`, `BigX72`, `BigX75`,
`BigX71` and `BigZZ81` on a compact interval `[μ0, μ1] ⊂ (0, 1)`.
-/


open Filter Topology
namespace CGMS

/-- `BigRed51` is monotone in `μ`: it transfers from `μ'` to any smaller `μ`. -/
private theorem bigRed51_mono {μ μ' : ℝ} {l : ℕ} (h : BigRed51 μ' l) (hμ : μ ≤ μ') (hμ1 : μ' < 1) :
    BigRed51 μ l := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, ?_, c, d, e⟩
  · have : (1 - μ') * (l : ℝ) ≤ (1 - μ) * l := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith
    linarith
  · have h1 : 3 / (1 - μ) ≤ 3 / (1 - μ') :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith

/-- `BigRed53 μ l` follows from `BigRed53 μ0 l`, `BigRed51 μ l` and `μ0 ≤ μ`. -/
private theorem bigRed53_of {μ μ0 : ℝ} {l : ℕ} (h : BigRed53 μ0 l) (h51 : BigRed51 μ l) (hμ : μ0 ≤
    μ) :
    BigRed53 μ l :=
  ⟨h51, fun k hk => by
    obtain ⟨a, b, c⟩ := h.2 k hk
    exact ⟨a, b.trans hμ, c⟩⟩

/-- `Book.BigX72` is monotone in `μ`: it transfers from `μ'` to any smaller `μ`. -/
private theorem bigX72_mono {μ μ' : ℝ} {l : ℕ} (h : Book.BigX72 μ' l) (hμ : μ ≤ μ') (hμ1 : μ' < 1) :
    Book.BigX72 μ l := by
  refine ⟨h.1, lt_of_le_of_lt ?_ h.2⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- `Book.BigX72 μ l` holds for all large `l`, for any `μ`. -/
private theorem eventually_x72_general {μ : ℝ} : ∀ᶠ l : ℕ in atTop, Book.BigX72 μ l := by
  filter_upwards [eventually_ge_rpow (c := 3) (δ := (3 : ℝ) / 4) (by norm_num),
    eventually_gt_atTop ⌈1 / (1 - μ)⌉₊] with l h hl
  refine ⟨?_, ?_⟩
  · have : (3 : ℝ) ≤ (⌈(l:ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) := h.trans (Nat.le_ceil _)
    exact_mod_cast this
  · exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hl)

/-- The composite chain from its primitive ingredients, for arbitrary `μ`. -/
private theorem composite_of {μ : ℝ} {l N0 : ℕ}
    (hN0 : ∀ k : ℕ, N0 ≤ k →
      16 ≤ k ∧ BigHeightUpperBound k ∧ okFun26 k - okFun28 k ≤ k ∧ BigZZ82 k ∧ BigX711Ineq k ∧
      BigX78 k ∧ BigX79 k ∧ 0 < 1 - 2 * eps k ^ ((1 : ℝ) / 4))
    (a : N0 ≤ l) (b : BigBlue41 μ l) (c : BigRed51 μ l) (d : BigRed53 μ l) (e : BigY65Bblue l)
    (f : Book.BigX72 μ l) :
    BigX75 μ l ∧ BigX71 μ l ∧ BigZZ81 μ l := by
  have x75 : BigX75 μ l :=
    ⟨b, d, e, fun k hk => ⟨(hN0 k (a.trans hk)).2.1, (hN0 k (a.trans hk)).1,
      (hN0 k (a.trans hk)).2.2.1⟩⟩
  have x74 : BigX74 μ l := ⟨x75, d⟩
  have x710 : BigX710 μ l := ⟨x75, d⟩
  have x711 : BigX711 μ l :=
    ⟨x75, d, e, fun k hk => (hN0 k (a.trans hk)).2.2.2.2.1⟩
  have x712 : BigX712 μ l :=
    ⟨x711, x710, fun k hk => (hN0 k (a.trans hk)).2.2.2.2.2.2.1⟩
  have x76 : BigX76 μ l :=
    ⟨b, x712, fun k hk => ⟨(hN0 k (a.trans hk)).2.2.2.2.2.1, (hN0 k (a.trans hk)).2.2.2.2.2.2.2⟩⟩
  have x71 : BigX71 μ l := ⟨b, f, x74, x76⟩
  have zz : BigZZ81 μ l :=
    ⟨b, c, d, e, fun k hk => ⟨(hN0 k (a.trans hk)).2.1, (hN0 k (a.trans hk)).2.2.2.1,
      (hN0 k (a.trans hk)).1⟩⟩
  exact ⟨x75, x71, zz⟩

/-- μ-uniform eventual validity of all the Big* thresholds on `[μ0, μ1] ⊂ (0,1)`. -/
theorem eventually_uniform_big {μ0 μ1 : ℝ} (hμ0 : 0 < μ0) (hle : μ0 ≤ μ1) (hμ1 : μ1 < 1) : ∃ N : ℕ,
    ∀ l : ℕ, N ≤ l →
    ∀ μ : ℝ, μ0 ≤ μ → μ ≤ μ1 →
      BigBlue41 μ l ∧ BigRed51 μ l ∧ BigRed53 μ l ∧ BigY65Bblue l ∧ Book.BigX72 μ l ∧
      BigX75 μ l ∧ BigX71 μ l ∧ BigZZ81 μ l := by
  obtain ⟨N0, hN0⟩ := exists_kfacts
  have h : ∀ᶠ l : ℕ in atTop, N0 ≤ l ∧ (∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 → BigBlue41 μ l) ∧ BigRed51 μ1 l ∧
      BigRed53 μ0 l ∧ BigY65Bblue l ∧ Book.BigX72 μ1 l := by
    filter_upwards [eventually_ge_atTop N0, eventually_bigBlue41 (μ0 := μ0) (μ1 := μ1) hμ0,
      bigRed51 hμ1, bigRed53 hμ0 (lt_of_le_of_lt hle hμ1), eventually_Y65_l,
      eventually_x72_general] with l a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun l hl μ h0 h1 => ?_⟩
  obtain ⟨a, b, c, d, e, f⟩ := hN l hl
  have c' : BigRed51 μ l := bigRed51_mono c h1 hμ1
  have d' : BigRed53 μ l := bigRed53_of d c' h0
  have f' : Book.BigX72 μ l := bigX72_mono f h1 hμ1
  have b' := b μ ⟨h0, h1⟩
  obtain ⟨x75, x71, zz⟩ := composite_of hN0 a b' c' d' e f'
  exact ⟨b', c', d', e, f', x75, x71, zz⟩

end CGMS

end Main11HxsmallUniform


section Main11HxsmallFar93

/-!
### `BigFar93Numeric` and the `okFun95b` conditions

This section proves `BigFar93Numeric γ k` uniformly for `γ ∈ [μ0, 1/5]` (including a Stirling
upper bound `logstir n ≤ 2 + log₂ n`), and the `okFun95b` conditions of `BigCloser101` for
`basisHalf`.
-/

open Filter Topology
namespace CGMS

/-- The numerical margin `2/3 + 1/1000 ≤ (1 - min (1/200) (γ/20) / γ) * (1 + 1 / (e * (1 - γ)))⁻¹`
for `0 < γ ≤ 1/5`. -/
private theorem far93_main_margin {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1 / 5) :
    2 / 3 + 1 / 1000 ≤ (1 - min (1 / 200) (γ / 20) / γ) * (1 + 1 / (Real.exp 1 * (1 - γ)))⁻¹ := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hg : 0 < 1 - γ := by linarith
  have hc : 0 < 1 + 1 / (Real.exp 1 * (1 - γ)) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hc]
  have hden : 1 / (Real.exp 1 * (1 - γ)) ≤ 1 / (2.718 * (1 - γ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rcases le_total γ (1 / 10) with hγ | hγ
  · have hmin : min (1 / 200) (γ / 20) = γ / 20 := min_eq_right (by linarith)
    rw [hmin, show γ / 20 / γ = 1 / 20 by field_simp]
    have : 1 / (2.718 * (1 - γ)) ≤ 1 / (2.718 * 0.9) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : (2 / 3 + 1 / 1000 : ℝ) * (1 + 1 / (Real.exp 1 * (1 - γ))) ≤
        (2 / 3 + 1 / 1000) * (1 + 1 / (2.718 * 0.9)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    refine h2.trans ?_
    norm_num
  · have hmin : min (1 / 200) (γ / 20) = 1 / 200 := min_eq_left (by linarith)
    rw [hmin]
    have key : (2 / 3 + 1 / 1000 : ℝ) * (1 + 1 / (2.718 * (1 - γ))) ≤ 1 - 1 / 200 / γ := by
      have e1 : (1 + 1 / (2.718 * (1 - γ)) : ℝ) = (2.718 * (1 - γ) + 1) / (2.718 * (1 - γ)) := by
        field_simp
      have e2 : (1 - 1 / 200 / γ : ℝ) = (γ - 1 / 200) / γ := by field_simp
      rw [e1, e2, mul_div_assoc', div_le_div_iff₀ (by positivity) h0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr h1)]
    calc (2 / 3 + 1 / 1000 : ℝ) * (1 + 1 / (Real.exp 1 * (1 - γ)))
        ≤ (2 / 3 + 1 / 1000) * (1 + 1 / (2.718 * (1 - γ))) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ _ := key

/-- The Stirling-type bound `logstir n ≤ 2 + log₂ n`. -/
private theorem logstir_le {n : ℕ} (hn : 0 < n) : logstir n ≤ 2 + Real.logb 2 n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hsq : 0 < Real.sqrt (2 * Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < ((n:ℝ) / Real.exp 1) ^ n := by positivity
  have e1 : (1 + stir n) * Real.sqrt (2 * Real.pi * n) =
      (Nat.factorial n : ℝ) / ((n:ℝ) / Real.exp 1) ^ n := by
    unfold stir
    field_simp
    ring
  have hseq : Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    have := Stirling.stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
    simp only [Function.comp] at this
    rw [show Nat.succ (n - 1) = n by omega, show Nat.succ 0 = 1 by rfl] at this
    rwa [Stirling.stirlingSeq_one] at this
  have e2 : (Nat.factorial n : ℝ) / ((n:ℝ) / Real.exp 1) ^ n =
      Stirling.stirlingSeq n * Real.sqrt (2 * n) := by
    unfold Stirling.stirlingSeq
    have : 0 < Real.sqrt (2 * (n:ℝ)) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hs2 : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle : (1 + stir n) * Real.sqrt (2 * Real.pi * n) ≤ 4 * n := by
    rw [e1, e2, hs2]
    have hsn : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left hnpos.le]; nlinarith
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Stirling.stirlingSeq n * (Real.sqrt 2 * Real.sqrt n)
        ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_right hseq (by positivity)
      _ = Real.exp 1 * Real.sqrt n := by field_simp
      _ ≤ 3 * n := by nlinarith [Real.sqrt_nonneg (n:ℝ), Real.exp_pos 1]
      _ ≤ 4 * n := by nlinarith
  unfold logstir
  simp only [hn.ne', ↓reduceIte]
  have hpos : 0 < (1 + stir n) * Real.sqrt (2 * Real.pi * n) :=
    mul_pos (by linarith [stir_ge0 hn]) hsq
  calc Real.logb 2 ((1 + stir n) * Real.sqrt (2 * Real.pi * n)) ≤ Real.logb 2 (4 * n) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = 2 + Real.logb 2 n := by
        rw [Real.logb_mul (by norm_num) hnpos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast; ring


/-- The lower bound `-5 ≤ okFun72 γ k` for `0 < γ ≤ 1/5` and `k ≥ 3`. -/
private theorem okFun72_ge {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1 / 5) {k : ℕ} (hk : 3 ≤ k) :
    -5 ≤ Book.okFun72 γ k := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hg : 0 < 1 - γ := by linarith
  set x : ℝ := 1 / (k * (1 - γ)) with hx
  have hxpos : 0 < x := by positivity
  have hx2 : x ≤ 5 / (4 * k) := by
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hx1 : x < 1 := by
    have : 5 / (4 * (k:ℝ)) ≤ 5 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hlog : -x / (1 - x) ≤ Real.log (1 - x) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have hx0 : (1 - x) ≠ 0 := by linarith
    have e : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
    linarith
  have hxhalf : x ≤ 1 / 2 := by
    have : 5 / (4 * (k:ℝ)) ≤ 5 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hlog2 : -2 * x ≤ Real.log (1 - x) := by
    refine le_trans ?_ hlog
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  unfold Book.okFun72
  rw [← hx]
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have : -(5 : ℝ) * Real.log 2 ≤ k * Real.log (1 - x) := by
    have : (k:ℝ) * (-2 * x) ≤ k * Real.log (1 - x) := mul_le_mul_of_nonneg_left hlog2 hk0.le
    have e : (k:ℝ) * (-2 * x) ≥ -5 / 2 := by
      have : (k:ℝ) * x ≤ 5 / 4 := by
        calc (k:ℝ) * x ≤ k * (5 / (4 * k)) := mul_le_mul_of_nonneg_left hx2 hk0.le
          _ = 5 / 4 := by field_simp
      nlinarith
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith


/-- `γ`-independent upper bound for `okFun93g`. -/
@[expose] noncomputable def ubd (k : ℕ) : ℝ :=
  g112 k - okFun73 k - okFun74 k - okFun76 k + (2 + Real.logb 2 k) + 1 + 5

/-- `γ`-independent upper bound for `okFun93h`, built from `Ubd`. -/
@[expose] noncomputable def vbd (k : ℕ) : ℝ :=
  5 * (k : ℝ) ^ ((19 : ℝ) / 20) * Real.log k + Real.log 2 * ubd k

/-- `okFun93g γ k ≤ Ubd k` for `0 < γ ≤ 1/5` and `k ≥ 3`. -/
private theorem okFun93g_le {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1 / 5) {k : ℕ} (hk : 3 ≤ k) :
    okFun93g γ k ≤ ubd k := by
  have h72 := okFun72_ge h0 h1 hk
  have hl := logstir_le (show 0 < k by omega)
  unfold okFun93g ubd okFun94 okFun71 g112
  linarith

/-- `okFun93h γ k ≤ Vbd k` for `0 < γ ≤ 1/5` and `k ≥ 3`. -/
private theorem okFun93h_le {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1 / 5) {k : ℕ} (hk : 3 ≤ k) :
    okFun93h γ k ≤ vbd k := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hg := okFun93g_le h0 h1 hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogγ : Real.log γ ≤ 0 := Real.log_nonpos h0.le (by linarith)
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hp : 0 < (k:ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hk0 _
  have hY : 0 ≤ (k:ℝ) ^ ((19 : ℝ) / 20) * (2 * Real.log k) := by positivity
  have hX : (k:ℝ) ^ ((19 : ℝ) / 20) * (Real.log γ + 2 * Real.log k) ≤
      (k:ℝ) ^ ((19 : ℝ) / 20) * (2 * Real.log k) :=
    mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hc : 2 / (1 - γ) ≤ 5 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hc0 : 0 < 2 / (1 - γ) := div_pos (by norm_num) (by linarith)
  unfold okFun93h vbd
  have : 2 / (1 - γ) * (k:ℝ) ^ ((19 : ℝ) / 20) * (Real.log γ + 2 * Real.log k) ≤
      5 * (k:ℝ) ^ ((19 : ℝ) / 20) * Real.log k := by
    rw [mul_assoc]
    calc 2 / (1 - γ) * ((k:ℝ) ^ ((19 : ℝ) / 20) * (Real.log γ + 2 * Real.log k))
        ≤ 2 / (1 - γ) * ((k:ℝ) ^ ((19 : ℝ) / 20) * (2 * Real.log k)) :=
          mul_le_mul_of_nonneg_left hX hc0.le
      _ ≤ 5 / 2 * ((k:ℝ) ^ ((19 : ℝ) / 20) * (2 * Real.log k)) :=
          mul_le_mul_of_nonneg_right hc hY
      _ = 5 * (k:ℝ) ^ ((19 : ℝ) / 20) * Real.log k := by ring
  nlinarith [mul_le_mul_of_nonneg_right hg hl2.le]

/-- `Ubd k / k` tends to `0`. -/
private theorem tendsto_ubd : Tendsto (fun k : ℕ => ubd k / k) atTop (𝓝 0) := by
  have h1 := tendsto_g112
  have h2 := tendsto_ok73
  have h3 := tendsto_ok74
  have h4 := tendsto_ok76
  have h5 : Tendsto (fun k : ℕ => (2 + Real.logb 2 k + 1 + 5) / k) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ => (8 : ℝ) / k) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
      rw [mul_zero] at this
      exact this.congr (fun k => by ring)
    have hd := tendsto_log_div_nat.div_const (Real.log 2)
    rw [zero_div] at hd
    have := hc.add hd
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    unfold Real.logb
    field_simp
    ring
  have := (((h1.sub h2).sub h3).sub h4).add h5
  simp only [sub_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ubd
  field_simp
  ring

/-- `Vbd k / k` tends to `0`. -/
private theorem tendsto_vbd : Tendsto (fun k : ℕ => vbd k / k) atTop (𝓝 0) := by
  have hA := tendsto_log_mul_rpow_neg (a := (1 : ℝ) / 20) (by norm_num)
  have := (hA.const_mul 5).add (tendsto_ubd.const_mul (Real.log 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold vbd
  have e : (k:ℝ) ^ ((19 : ℝ) / 20) = (k:ℝ) ^ (-((1 : ℝ) / 20)) * k := by
    have := (Real.rpow_add hx (-((1 : ℝ) / 20)) 1).symm
    rw [Real.rpow_one] at this
    rw [this]; congr 1; norm_num
  rw [e]
  field_simp

/-- `BigFar93Numeric` holds uniformly for `γ ∈ [μ0, 1/5]`. -/
theorem eventually_bigFar93Numeric {μ0 : ℝ} (hμ0 : 0 < μ0) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∀ γ : ℝ, μ0 ≤ γ → γ ≤ 1 / 5 → BigFar93Numeric γ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_vbd.eventually (Iic_mem_nhds (show (0 : ℝ) < μ0 / 1000 by positivity))).and
      (eventually_ge_atTop 3))
  refine ⟨N, fun k hk γ h0 h1 => ?_⟩
  obtain ⟨hV, h3⟩ := hN k hk
  have hγ : 0 < γ := lt_of_lt_of_le hμ0 h0
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmain := far93_main_margin hγ h1
  have hhle := okFun93h_le hγ h1 h3
  have hc : 1 ≤ 1 + 1 / (Real.exp 1 * (1 - γ)) := by
    have : 0 < 1 / (Real.exp 1 * (1 - γ)) := by
      have : 0 < 1 - γ := by linarith
      positivity
    linarith
  have hγc : μ0 ≤ γ * (1 + 1 / (Real.exp 1 * (1 - γ))) := by nlinarith
  have hγc0 : 0 < γ * (1 + 1 / (Real.exp 1 * (1 - γ))) := by linarith
  unfold BigFar93Numeric
  have hterm : okFun93h γ k / (γ * (1 + 1 / (Real.exp 1 * (1 - γ)))) / k ≤ 1 / 1000 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have hVk : vbd k ≤ μ0 / 1000 * k := by
      have := hV; rw [div_le_iff₀ hkR] at this; exact this
    rcases le_total (okFun93h γ k) 0 with hn | hp
    · have : 0 ≤ γ * (1 + 1 / (Real.exp 1 * (1 - γ))) * k := by positivity
      nlinarith
    · calc okFun93h γ k ≤ vbd k := hhle
        _ ≤ μ0 / 1000 * k := hVk
        _ ≤ 1 / 1000 * (γ * (1 + 1 / (Real.exp 1 * (1 - γ))) * k) := by nlinarith
  linarith


/-- `okFun95b basisHalf.p0Min k / k` tends to `0`. -/
private theorem tendsto_ok95b : Tendsto (fun k : ℕ => okFun95b basisHalf.p0Min k / k) atTop (𝓝 0)
    := by
  have hB := tendsto_nat_rpow_neg (a := (1 : ℝ) / 20) (by norm_num)
  have h2k : Tendsto (fun k : ℕ => (2 : ℝ) / k) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    exact this.congr (fun k => by ring)
  have h1k : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := ((((tendsto_ok61.sub h2k).sub (hB.const_mul 4)).const_mul (Real.log 2)).sub h1k)
  simp only [sub_zero, mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold okFun95b okFun95a
  have e : (k:ℝ) ^ ((19 : ℝ) / 20) = (k:ℝ) ^ (-((1 : ℝ) / 20)) * k := by
    have := (Real.rpow_add hx (-((1 : ℝ) / 20)) 1).symm
    rw [Real.rpow_one] at this
    rw [this]; congr 1; norm_num
  rw [e]
  field_simp
  ring

/-- The `okFun95b` conditions of `BigCloser101` for `basisHalf`, uniformly for `γ ≥ μ0`. -/
theorem eventually_ok95 {μ0 : ℝ} (hμ0 : 0 < μ0) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∀ γ : ℝ, μ0 ≤ γ →
      (0 ≤ okFun95b basisHalf.p0Min k + γ * k / 60) ∧
      (1 / 10 ≤ γ → (k : ℝ) / 200 ≤ okFun95b basisHalf.p0Min k +
        (if x320 < γ then γ * k / 30 else γ * k / 15)) := by
  have hε : (0 : ℝ) < min (1 / 10000) (μ0 / 120) := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_ok95b.eventually (Ioi_mem_nhds (show (0 : ℝ) > -min (1 / 10000) (μ0 / 120) by
        linarith))).and
      (eventually_gt_atTop 0))
  refine ⟨N, fun k hk γ hγ => ?_⟩
  obtain ⟨hlow, hk0⟩ := hN k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hb : -(min (1 / 10000) (μ0 / 120)) * k ≤ okFun95b basisHalf.p0Min k := by
    have : -(min (1 / 10000) (μ0 / 120)) < okFun95b basisHalf.p0Min k / k := hlow
    rw [lt_div_iff₀ hkR] at this; exact this.le
  have hm1 : min (1 / 10000) (μ0 / 120) ≤ 1 / 10000 := min_le_left _ _
  have hm2 : min (1 / 10000) (μ0 / 120) ≤ μ0 / 120 := min_le_right _ _
  refine ⟨?_, fun h10 => ?_⟩
  · nlinarith
  · unfold x320
    split_ifs with hx
    · nlinarith
    · nlinarith

end CGMS

end Main11HxsmallFar93


section Main11HxsmallGamf

/-!
### The remaining numerical hypotheses of `BigCloser101`

This section proves the remaining numerical propositions assumed by `BigCloser101`:
`NumericGamfOneFifth`, `NumericGamfX320` and `MonoLogstir` (monotonicity of the Stirling
correction, via `(1 + 1/n) ^ n ≤ e`). Together with the previous sections, this establishes all six
numerical propositions that `BigCloser101` assumes.
-/

open Filter Topology
namespace CGMS

/-- `log (gamf x) = log (1 - x) / (1 - x)`. -/
private theorem log_gamf {x : ℝ} : Real.log (gamf x) = Real.log (1 - x) / (1 - x) := by
  unfold gamf; rw [Real.log_exp]

/-- `NumericGamfOneFifth`: `-1/3 + 1/20 ≤ log (gamf (1/5))`. -/
theorem numericGamfOneFifth : NumericGamfOneFifth := by
  unfold NumericGamfOneFifth
  rw [log_gamf]
  have h : (-17 / 75 : ℝ) ≤ Real.log (1 - 1 / 5) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 17 / 75 by norm_num)
    have h2 : (5 / 4 : ℝ) ≤ Real.exp (17 / 75) := by norm_num at h1 ⊢; linarith
    have h3 : Real.log (5 / 4) ≤ 17 / 75 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; exact h2
    have h4 : Real.log (1 - 1 / 5) = -Real.log (5 / 4) := by
      rw [← Real.log_inv]; norm_num
    rw [h4]; linarith
  rw [le_div_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

/-- `NumericGamfX320`: `-1/3 + 1/10 ≤ log (gamf x320)`. -/
theorem numericGamfX320 : NumericGamfX320 := by
  unfold NumericGamfX320
  rw [log_gamf]
  have hx : (1 - x320) = 127 / 150 := by unfold x320; norm_num
  rw [hx]
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 127 / 150 by norm_num)
  rw [le_div_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

/-- `logstir n = log₂ (n! / (n / e) ^ n)` for `n > 0`. -/
private theorem logstir_eq {n : ℕ} (hn : 0 < n) :
    logstir n = Real.logb 2 ((Nat.factorial n : ℝ) / ((n:ℝ) / Real.exp 1) ^ n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt (2 * Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < ((n:ℝ) / Real.exp 1) ^ n := by positivity
  have e1 : (1 + stir n) * Real.sqrt (2 * Real.pi * n) =
      (Nat.factorial n : ℝ) / ((n:ℝ) / Real.exp 1) ^ n := by
    unfold stir
    field_simp
    ring
  unfold logstir
  simp only [hn.ne', ↓reduceIte]
  rw [e1]

/-- The ratio `n! / (n / e) ^ n` is nondecreasing in `n`. -/
private theorem fact_ratio_mono {n : ℕ} (hn : 0 < n) :
    (Nat.factorial n : ℝ) / ((n:ℝ) / Real.exp 1) ^ n ≤
      (Nat.factorial (n+1) : ℝ) / (((n+1:ℕ):ℝ) / Real.exp 1) ^ (n+1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have he := Real.exp_pos 1
  have hf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.factorial_succ]
  push_cast
  have key : ((n:ℝ) + 1) ^ n ≤ Real.exp 1 * (n:ℝ) ^ n := by
    have h1 : (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp 1 := by
      calc (1 + 1 / (n:ℝ)) ^ n ≤ (Real.exp (1 / n)) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n:ℝ))]) n
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
    have h2 : ((n:ℝ) + 1) ^ n = (1 + 1 / (n:ℝ)) ^ n * (n:ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hpow : ((n:ℝ) + 1) ^ (n + 1) / Real.exp 1 ^ (n + 1) =
      ((n:ℝ) + 1) * ((n:ℝ) + 1) ^ n / (Real.exp 1 * Real.exp 1 ^ n) := by
    rw [pow_succ, pow_succ]; ring
  rw [div_pow, div_pow]
  have hEn : 0 < Real.exp 1 ^ n := by positivity
  have hn1 : (0 : ℝ) < (n:ℝ) + 1 := by linarith
  have hq : ((n:ℝ) + 1) ^ (n + 1) / Real.exp 1 ^ (n + 1) ≤ ((n:ℝ) + 1)
      * ((n:ℝ) ^ n / Real.exp 1 ^ n) := by
    rw [div_le_iff₀ (by positivity)]
    have : ((n:ℝ) + 1) * ((n:ℝ) ^ n / Real.exp 1 ^ n) * Real.exp 1 ^ (n + 1) =
        ((n:ℝ) + 1) * (Real.exp 1 * (n:ℝ) ^ n) := by
      rw [pow_succ (Real.exp 1) n]; field_simp
    rw [this, pow_succ]
    nlinarith [key]
  calc (Nat.factorial n : ℝ) * (((n:ℝ) + 1) ^ (n + 1) / Real.exp 1 ^ (n + 1))
      ≤ (Nat.factorial n : ℝ) * (((n:ℝ) + 1) * ((n:ℝ) ^ n / Real.exp 1 ^ n)) :=
        mul_le_mul_of_nonneg_left hq hf.le
    _ = _ := by ring

/-- `MonoLogstir`: `logstir` is monotone. -/
theorem monoLogstir : MonoLogstir := by
  unfold MonoLogstir
  apply monotone_nat_of_le_succ
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (0 : ℝ) ≤ logstir 1 := by
      rw [logstir_eq (by norm_num)]
      apply Real.logb_nonneg (by norm_num)
      norm_num [Nat.factorial]
    simpa [logstir] using h1
  · rw [logstir_eq hn, logstir_eq (Nat.succ_pos n)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact fact_ratio_mono hn

end CGMS

end Main11HxsmallGamf

/-!
### The `ffGG` double supremum

Lean counterpart of the `Sup`-based scaffolding in `The_Proof.thy` lines 136–146
(`bdd_above_ff_bigG` and `bdd_above_SUP_ff_bigG`), needed to state and use the conclusion of
`From_11_1`
and `From_11_1_Body` (`The_Proof.thy` lines 295 and 496):
`log₂ (RN k k) / k ≤ SUP x∈{0..1}. SUP y∈{0..3/4}. ffGG μ x y + η`.
-/

section TheProofFFGGSup

namespace CGMS

/-- **`ffGGSupY`**: `⨆ y∈[0,3/4]. ffGG μ x y+η`. Lean counterpart of
Isabelle's locally-defined `w` inside `From_11_1_Body`
(`The_Proof.thy` line 349), generalised to arbitrary `x`. -/
@[expose] noncomputable def ffGGSupY (μ x η : ℝ) : ℝ :=
  ⨆ y : ↥(Set.Icc (0 : ℝ) (3 / 4)), ffGG μ x y.val + η

/-- **`ffGGSup`**: `⨆ x∈[0,1]. ffGGSupY μ x η`. Lean counterpart of
the outer supremum in `From_11_1`/`From_11_1_Body`'s own conclusion
(`The_Proof.thy` lines 295, 496). -/
@[expose] noncomputable def ffGGSup (μ η : ℝ) : ℝ :=
  ⨆ x : ↥(Set.Icc (0 : ℝ) 1), ffGGSupY μ x.val η

/-- `[0, 3/4]` is nonempty, as a type. -/
private instance : Nonempty ↥(Set.Icc (0 : ℝ) (3 / 4)) := ⟨⟨0, by norm_num⟩⟩
/-- `[0, 1]` is nonempty, as a type. -/
private instance : Nonempty ↥(Set.Icc (0 : ℝ) (1 : ℝ)) := ⟨⟨0, by norm_num⟩⟩

/-- `ffGGSupY μ x η` is bounded above by `4+η`, given `x≤1`. Lean
counterpart of Isabelle's `bdd_above_ff_bigG` (`The_Proof.thy` lines
136–140), specialized to `u=3/4`. -/
private theorem bddAbove_ffGGSupY_range {μ x η : ℝ} (hx1 : x ≤ 1) :
    BddAbove (Set.range (fun y : ↥(Set.Icc (0 : ℝ) (3 / 4)) => ffGG μ x y.val + η)) := by
  refine ⟨4 + η, ?_⟩
  rintro z ⟨y, rfl⟩
  have hy1 : y.val ≤ 1 := le_trans y.property.2 (by norm_num)
  linarith [ff_bigG_bound (μ := μ) (x := x) (y := y.val) hx1 hy1]

/-- **`le_ffGGSupY`**: a point value `ffGG μ x y+η` (for `y∈[0,3/4]`)
is `≤ ffGGSupY μ x η`. Lean counterpart of the `le_ciSup`-style step
`From_11_1_Body`'s own proof needs when exhibiting `w` as an upper
bound (`The_Proof.thy` lines 349–353). -/
private theorem le_ffGGSupY {μ x η y : ℝ} (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 3 / 4) :
    ffGG μ x y + η ≤ ffGGSupY μ x η :=
  le_ciSup (f := fun z : ↥(Set.Icc (0 : ℝ) (3 / 4)) => ffGG μ x z.val + η)
    (bddAbove_ffGGSupY_range hx1) ⟨y, ⟨hy0, hy1⟩⟩

/-- `ffGGSupY μ x η` is bounded above by `4+η`, given `x≤1`. Lean
counterpart of Isabelle's `bdd_above_SUP_ff_bigG` (`The_Proof.thy` lines
142–146), specialized to `u=3/4`. -/
private theorem bddAbove_ffGGSup_range {μ η : ℝ} :
    BddAbove (Set.range (fun x : ↥(Set.Icc (0 : ℝ) 1) => ffGGSupY μ x.val η)) := by
  refine ⟨4 + η, ?_⟩
  rintro z ⟨x, rfl⟩
  have hx1 : x.val ≤ 1 := x.property.2
  apply ciSup_le
  rintro y
  have hy1 : y.val ≤ 1 := le_trans y.property.2 (by norm_num)
  linarith [ff_bigG_bound (μ := μ) (x := x.val) (y := y.val) hx1 hy1]

/-- **`le_ffGGSup`**: `ffGGSupY μ x η ≤ ffGGSup μ η`, given `x∈[0,1]`.
Lean counterpart of the outer `le_ciSup`-style step
`From_11_1_Body`'s own proof needs. -/
private theorem le_ffGGSup {μ x η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ffGGSupY μ x η ≤ ffGGSup μ η :=
  le_ciSup (f := fun z : ↥(Set.Icc (0 : ℝ) 1) => ffGGSupY μ z.val η)
    bddAbove_ffGGSup_range ⟨x, ⟨hx0, hx1⟩⟩

/-- **`le_ffGGSup_of_point`**: combines `le_ffGGSupY`/`le_ffGGSup` into
a single step from a point value to the outer double supremum. -/
theorem le_ffGGSup_of_point {μ x y η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 3 / 4) : ffGG μ x y + η ≤ ffGGSup μ η :=
  le_trans (le_ffGGSupY hx1 hy0 hy1) (le_ffGGSup hx0 hx1)

end CGMS

end TheProofFFGGSup

/-!
### The bound `f1_le_19`

Lean counterpart of `The_Proof.thy` lines 200–217 (Bhavik's `eleven_one_large_end`):
`f1 x y ≤ 1.9`, given `x ∈ [0.99, 1]` and `y ∈ [0, 3/4]`.
-/

section TheProofF1Le19

namespace CGMS

/-- `binEntropyTwo (100/101) ≤ 0.1`, the numerical core of `f1_le_19`, proved by hand from
elementary
logarithm bounds (see the section docstring). -/
private theorem binEntropyTwo_100_div_101_le : binEntropyTwo ((100 : ℝ) / 101) ≤ 0.1 := by
  rw [show (100 : ℝ) / 101 = 1 - 1 / 101 by norm_num, binEntropyTwo_one_sub]
  unfold binEntropyTwo
  rw [show (1 : ℝ) - 1 / 101 = 100 / 101 by norm_num]
  have hlog2 := Real.log_two_gt_d9
  have hl : 0 < Real.log 2 := by linarith
  -- `logb₂ 101 ≤ 7` since `101 ≤ 2 ^ 7`
  have h101 : Real.logb 2 (101 : ℝ) ≤ 7 := by
    calc Real.logb 2 (101 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 7) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 7 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  -- `logb₂ (101 / 100) ≤ (1 / 100) / log 2`
  have h100 : Real.logb 2 (101 / 100 : ℝ) ≤ (1 / 100) / Real.log 2 :=
    div_le_div_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)]) hl.le
  have h0207 : (1 / 100 : ℝ) / Real.log 2 ≤ 0.0208 := by
    rw [div_le_iff₀ hl]; linarith
  rw [show Real.logb 2 (1 / 101 : ℝ) = -Real.logb 2 101 by rw [one_div, Real.logb_inv],
    show Real.logb 2 (100 / 101 : ℝ) = -Real.logb 2 (101 / 100) by rw [← Real.logb_inv, inv_div]]
  linarith

/-- **`f1_le_19`**: `f1 x y ≤ 1.9`, given `x∈[0.99,1]`, `y∈[0,3/4]`.
Lean counterpart of `The_Proof.thy` lines 201–217. -/
private theorem f1_le_19 {x y : ℝ} (hx0 : (0.99 : ℝ) ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 3 / 4) : f1 x y ≤ 1.9 := by
  have h2 : (0 : ℝ) < 2 - x := by linarith
  have hi : 1 / (2 - x) ≤ 1 := by rw [div_le_one h2]; linarith
  have hH := binEntropyTwo_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 - x)) hi
  have hle : binEntropyTwo (1 / (2 - x)) ≤ 0.1 :=
    (binEntropyTwo_half_mono' (by norm_num : (1 / 2 : ℝ) ≤ 100 / 101)
      (by rw [div_le_div_iff₀ (by norm_num) h2]; linarith) hi).trans binEntropyTwo_100_div_101_le
  have : (2 - x) * binEntropyTwo (1 / (2 - x)) ≤ 1.01 * 0.1 := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 - x ≤ 1.01) hH]
  unfold f1
  linarith

end CGMS

end TheProofF1Le19

/-!
### The bound `bigF_le_f1`

Lean counterpart of `The_Proof.thy` lines 148–198 ("Claim (62)"): `FF k x y ≤ f1 x y`, given
`x, y ∈ [0, 1]`. This is a self-contained finite inequality (no `Sup`, no `Book` context) combining
`logb_choose_le_mul_binEntropy`, `binEntropyTwo_half_mono'` and `binEntropyTwo_nonneg` with
`ramseyNumber_le_add_choose`.
-/

section TheProofFFLeF1

namespace CGMS

open SimpleGraph

/-- **`bigF_le_f1`**: `FF k x y ≤ f1 x y`, given `x ∈ [0,1]`. Lean
counterpart of `The_Proof.thy` lines 149–198. -/
private theorem bigF_le_f1 {k : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bigF k x y ≤ f1 x y := by
  have h2 : (0 : ℝ) < 2 - x := by linarith
  have hH := binEntropyTwo_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 - x))
    (by rw [div_le_one h2]; linarith)
  set m : ℕ := ⌊(k : ℝ) - x * k⌋₊ with hmdef
  rcases m.eq_zero_or_pos with hm0 | hmpos
  · -- trivial case: `RN k 0 = 0`, so `FF k x y = x + y ≤ f1 x y`.
    have : bigF k x y = x + y := by
      unfold bigF
      rw [← hmdef, hm0, ramseyNumber_right_zero]
      simp
    rw [this]
    unfold f1
    nlinarith
  · have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by simp [hmdef, hk] at hmpos
    have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hmle : (m : ℝ) ≤ k - x * k := Nat.floor_le (by nlinarith)
    have hcross : (k : ℝ) + m ≤ k * (2 - x) := by linarith
    have hkm : (0 : ℝ) < k + m := by positivity
    -- `RN k m ≤ (k+m).choose m = (k+m).choose k`, then `logb_choose_le_mul_binEntropy`
    have hRN : ramseyNumber ![k, m] ≤ (k + m).choose k :=
      (ramseyNumber_le_add_choose k m hkpos hmpos).trans_eq Nat.choose_symm_add.symm
    have h1 : Real.logb 2 (ramseyNumber ![k, m] : ℝ) ≤ (k + m) * binEntropyTwo (k / (k + m)) := by
      refine (Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast ramseyNumber_pos hkpos hmpos) (Nat.cast_le.2 hRN)).trans ?_
      have := logb_choose_le_mul_binEntropy (a := k + m) (b := k) (Nat.le_add_right k m)
      push_cast at this
      exact this
    have hHm : binEntropyTwo (k / (k + m)) ≤ binEntropyTwo (1 / (2 - x)) :=
      binEntropyTwo_half_mono' (by rw [div_le_div_iff₀ (by norm_num) h2]; nlinarith)
        (by rw [div_le_div_iff₀ h2 hkm]; nlinarith) (by rw [div_le_one hkm]; linarith)
    unfold bigF f1
    rw [← hmdef]
    have : Real.logb 2 (ramseyNumber ![k, m] : ℝ) / k ≤ (2 - x) * binEntropyTwo (1 / (2 - x)) := by
      rw [div_le_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_left hHm hkm.le, mul_le_mul_of_nonneg_right hcross hH]
    linarith

end CGMS

end TheProofFFLeF1

/-!
### The bound `bigF_le_f2`

Lean counterpart of `The_Proof.thy` lines 219–280 ("Claim (63) in weakened form"):
`bigF k x y ≤ f2 x y + ok_fun_10_1 γ k / (k·ln 2)`, given `x ∈ [3/4, 1]`, `y ∈ [0, 1]`,
`l = k - xk` (as reals), `p0Min ≤ 1 - 1/5` and `γ := l / (k + l) > 0`.
-/

section TheProofFFLeF2

namespace CGMS

open SimpleGraph

/-- **`bigF_le_f2`**: `bigF k x y ≤ f2 x y + ok_fun_10_1 γ k / (k·ln 2)`,
given `x∈[3/4,1]`, `l=k-xk`, `p0Min≤1-1/5`, `γ:=l/(k+l)>0`.
Lean counterpart of `The_Proof.thy` lines 220–280. -/
private theorem bigF_le_f2 {k l : ℕ} {x y : ℝ} (basis : BookBasis) (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 1)
    (hl : (l : ℝ) = (k : ℝ) - x * k)
    (hp0min101 : basis.p0Min ≤ 1 - 1 / 5)
    (hγpos : 0 < (l : ℝ) / ((k : ℝ) + l)) :
    bigF k x y ≤ f2 x y + okFun101 basis ((l : ℝ) / ((k : ℝ) + l)) k / ((k : ℝ) * Real.log 2) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h] at hγpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h; simp at hl; linarith
  have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
  have h2 : (0 : ℝ) < 2 - x := by linarith
  have hkl : (k : ℝ) + l = k * (2 - x) := by rw [hl]; ring
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hA : γ = (1 - x) / (2 - x) := by rw [hγdef, hkl, hl]; field_simp
  have hB : ((k : ℝ) + l) / k = 2 - x := by rw [hkl]; field_simp
  have hγ : γ ≤ 1 / 5 := by
    rw [hA, div_le_div_iff₀ h2 (by norm_num)]
    linarith
  have hHeq : binEntropyTwo (1 / (2 - x)) = binEntropyTwo ((1 - x) / (2 - x)) := by
    rw [← show (1 : ℝ) - 1 / (2 - x) = (1 - x) / (2 - x) by field_simp; ring, binEntropyTwo_one_sub]
  have hRN := closer101_unconditional l k basis hγpos hγ hp0min101
  rw [← hγdef] at hRN
  have hc : (0 : ℝ) < ((k + l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left l k)
  have hlog : Real.logb 2 (ramseyNumber ![k, l] : ℝ) ≤
      (-(γ / 40) * k + okFun101 basis γ k) / Real.log 2 + ((k : ℝ) + l) * binEntropyTwo γ := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast ramseyNumber_pos hkpos hlpos) hRN
    rw [Real.logb_mul (Real.exp_pos _).ne' hc.ne'] at h1
    have h3 := logb_choose_le_mul_binEntropy (a := k + l) (b := l) (Nat.le_add_left l k)
    push_cast at h3
    simp only [Real.logb, Real.log_exp] at h1 h3 ⊢
    linarith
  have hd := div_le_div_of_nonneg_right hlog hk.le
  have hexpand : ((-(γ / 40) * k + okFun101 basis γ k) / Real.log 2 + ((k : ℝ) + l) * binEntropyTwo
      γ) / k =
      -γ / (40 * Real.log 2) + okFun101 basis γ k / (k * Real.log 2) +
        ((k : ℝ) + l) / k * binEntropyTwo γ := by
    field_simp
  rw [hexpand, hB, hA, ← hHeq] at hd
  unfold bigF f2 f1
  rw [show ⌊(k : ℝ) - x * k⌋₊ = l by rw [← hl, Nat.floor_natCast], hA,
    show ∀ t : ℝ, 1 / (40 * Real.log 2) * t = t / (40 * Real.log 2) from fun t => by ring]
  linarith [neg_div (40 * Real.log 2) ((1 - x) / (2 - x))]

end CGMS

end TheProofFFLeF2

/-!
### The case split `x < 0.99` / `x ≥ 0.99` in `From_11_1_Body`

Lean counterpart of `The_Proof.thy` lines 418–471, inside the proof of `From_11_1_Body`: given the
`DD` and `le_bigG` bounds (`from_11_1_DD`, `from_11_1_le_bigG`) and `y ≤ 3/4`
(`from_11_1_s_le_34`), it closes `log₂ (n + 1) / k ≤ ffGG μ x y + η` by a case split on
`x < 0.99`.
-/

section TheProofFromEleven1CaseSplit

namespace CGMS

/-- **`From_11_1_Body`'s case split**: `log₂(n+1)/k ≤ ffGG μ x y + η`,
given `DD`/`le_bigG`/`y≤3/4` and the `Big_*`-bundle facts. Lean
counterpart of `The_Proof.thy` lines 418–471. -/
private theorem from_11_1_case_split {k t s : ℕ} {μ η η' logn1 : ℝ} (basis : BookBasis)
    (hη0 : 0 < η) (hηle : η ≤ 1 / 12) (hη'eq : η' = η / 2)
    (hp0min12 : basis.p0Min ≤ 1 / 2)
    (hkpos : 0 < k) (htk : t < k)
    (hDD : logn1 / k ≤ bigF k ((t : ℝ) / k) ((s : ℝ) / k) + (2 - okFun61 basis.p0Min k) / k)
    (hleGG : logn1 / k ≤ bigG μ ((t : ℝ) / k) ((s : ℝ) / k) + okFun111 basis μ k / k)
    (hs34 : (s : ℝ) ≤ 3 / 4 * k)
    (hok111_le : okFun111 basis μ k / k ≤ η')
    (hxsmall : 3 / 4 ≤ (t : ℝ) / k → (t : ℝ) / k < 0.99 →
      okFun101 basis (((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) k = 3)
    (hok10_1_le : 3 / ((k : ℝ) * Real.log 2) ≤ η') :
    logn1 / k ≤ ffGG μ ((t : ℝ) / k) ((s : ℝ) / k) + η := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  set x : ℝ := (t : ℝ) / k with hxdef
  set y : ℝ := (s : ℝ) / k with hydef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hxdef, div_lt_one hkR]; exact_mod_cast htk
  have hy0 : 0 ≤ y := by positivity
  have hy34 : y ≤ 3 / 4 := by rw [hydef, div_le_iff₀ hkR]; linarith
  have hFFf1 : bigF k x y ≤ f1 x y := bigF_le_f1 hx0 hx1.le
  have hokle : (2 - okFun61 basis.p0Min k) / k ≤ okFun111 basis μ k / k :=
    div_le_div_of_nonneg_right (le_max_right _ _) hkR.le
  by_cases hxcase : x < 0.99
  · -- `x < 0.99`: bound via `ff`.
    have hFFcorr : bigF k x y ≤ ff x y + η' := by
      unfold ff
      split_ifs with hx34
      · linarith
      · push Not at hx34
        have hkt : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htk
        have hl : (((k - t : ℕ) : ℕ) : ℝ) = (k : ℝ) - x * k := by
          rw [hxdef, Nat.cast_sub htk.le]; field_simp
        have hFFf2 := bigF_le_f2 (y := y) basis hx34 hx1.le hl (by linarith)
          (div_pos hkt (by linarith))
        rw [hxsmall hx34 hxcase] at hFFf2
        linarith
    have hminle : min (ff x y) (bigG μ x y) ≤ ffGG μ x y := le_max_right _ _
    have : logn1 / k ≤ min (ff x y) (bigG μ x y) + η := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (by linarith)
    linarith
  · -- `x ≥ 0.99`: bound via `f1_le_19` directly.
    push Not at hxcase
    have hf119 : f1 x y ≤ 1.9 := f1_le_19 hxcase hx1.le hy34
    have hffGGge : (1.9 : ℝ) ≤ ffGG μ x y := le_max_left _ _
    linarith

end CGMS

end TheProofFromEleven1CaseSplit

/-!
### The core inequality of `From_11_1_Body`

Lean counterpart of `The_Proof.thy` lines 349 and 472–486, inside the proof of `From_11_1_Body`:
it combines the conclusion of `from_11_1_case_split` with `le_ffGGSup_of_point` (our version of
Isabelle's `cSup_upper2`/`w`/`bdd_above_ff_bigG` step) to reach `logn1 / k ≤ ffGGSup μ η` directly.
Like `from_11_1_case_split`, it is free-standing, with no `Book` context.
-/

section TheProofFromEleven1Core

namespace CGMS

/-- **`From_11_1_Body`'s core inequality**: `logn1 / k ≤ ffGGSup μ η`.
Lean counterpart of `The_Proof.thy` lines 349, 472–486 (combining `from_11_1_case_split` with the
`cSup_upper2` step, formalised as `le_ffGGSup_of_point`). -/
theorem from_11_1_body_core {k t s : ℕ} {μ η η' logn1 : ℝ} (basis : BookBasis)
    (hη0 : 0 < η) (hηle : η ≤ 1 / 12) (hη'eq : η' = η / 2)
    (hp0min12 : basis.p0Min ≤ 1 / 2)
    (hkpos : 0 < k) (htk : t < k)
    (hDD : logn1 / k ≤ bigF k ((t : ℝ) / k) ((s : ℝ) / k) + (2 - okFun61 basis.p0Min k) / k)
    (hleGG : logn1 / k ≤ bigG μ ((t : ℝ) / k) ((s : ℝ) / k) + okFun111 basis μ k / k)
    (hs34 : (s : ℝ) ≤ 3 / 4 * k)
    (hok111_le : okFun111 basis μ k / k ≤ η')
    (hxsmall : 3 / 4 ≤ (t : ℝ) / k → (t : ℝ) / k < 0.99 →
      okFun101 basis (((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) k = 3)
    (hok10_1_le : 3 / ((k : ℝ) * Real.log 2) ≤ η') :
    logn1 / k ≤ ffGGSup μ η := by
  have hpoint := from_11_1_case_split basis hη0 hηle hη'eq hp0min12 hkpos htk hDD
    hleGG hs34 hok111_le hxsmall hok10_1_le
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hx0 : (0 : ℝ) ≤ (t : ℝ) / k := by positivity
  have hx1 : (t : ℝ) / k ≤ 1 := by
    rw [div_le_one hkR]; exact_mod_cast htk.le
  have hy0 : (0 : ℝ) ≤ (s : ℝ) / k := by positivity
  have hy34 : (s : ℝ) / k ≤ 3 / 4 := by
    rw [div_le_iff₀ hkR]; linarith [hs34]
  exact le_trans hpoint (le_ffGGSup_of_point hx0 hx1 hy0 hy34)

end CGMS

end TheProofFromEleven1Core

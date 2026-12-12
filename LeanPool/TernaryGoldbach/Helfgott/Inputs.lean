/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Helfgott.Decay
public import LeanPool.TernaryGoldbach.Helfgott.Numerics
public import LeanPool.TernaryGoldbach.Helfgott.NonPrime
public import LeanPool.TernaryGoldbach.Helfgott.SupNorms
public import LeanPool.TernaryGoldbach.Helfgott.Chebyshev
public import LeanPool.TernaryGoldbach.MinorArcs.NumericsFinal
public import LeanPool.TernaryGoldbach.MajorArcs.MajorTotal

/-!
# The top-level inputs

The circle identity, major-arc estimate (14.27), minor-arc estimate (14.49),
and nonprime estimate (14.51) supply the analytic proof. The major-arc estimate uses
Platt's Theorem 7.1 for primitive Dirichlet L-functions at conductors greater than
one and his separate zeta verification in Theorem 5.1 for conductor one.
[Dirichlet verification](https://arxiv.org/pdf/1305.3087#page=14) ·
[Zeta verification](https://doi.org/10.1090/mcom/3198)

[H] H. A. Helfgott, *The ternary Goldbach problem*, arXiv:1501.05438, §14.4.
-/

@[expose] public section

open Complex MeasureTheory ArithmeticFunction

namespace TernaryGoldbach.Helfgott

/-! ## Analytic inputs (for odd `N ≥ 10²⁷`, with `x = xOf N`) -/

/-- **Circle method identity** [H, (10.3), (14.50)].  The sums `S_{η₊}`, `S_{η_*}` converge
absolutely because `η₊` and `η_*` decay rapidly (`TernaryGoldbach.Helfgott.Decay`), and the
integral over `[0, 1]` picks out the representations of `N` (`circle_identity_tsum`).

*Proved.* -/
theorem circle_identity_input (N : ℕ) (hN : 0 < N) :
    IntegrableOn (integrand N) (Set.Ioc 0 1) ∧
      ∫ α in Set.Ioc (0 : ℝ) 1, integrand N α = (repSum (fun _ => True) N : ℂ) := by
  have hx : 0 < xOf N := div_pos (by exact_mod_cast hN) xOf_denom_bounds.1
  have h := circle_identity_tsum N (summable_etaPlus hx) (summable_etaPlus hx)
    (summable_etaStar hx)
  have hfun : integrand N = fun α =>
      expTsum (fun n => ((Λ n * etaPlus (n / xOf N) : ℝ) : ℂ)) α *
        expTsum (fun n => ((Λ n * etaPlus (n / xOf N) : ℝ) : ℂ)) α *
        expTsum (fun n => ((Λ n * etaStar (n / xOf N) : ℝ) : ℂ)) α * e (-(N * α)) := by
    funext α; simp only [integrand, S, expTsum, sq]
  rw [hfun]
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [repSum, and_true, Complex.ofReal_sum, apply_ite (fun r : ℝ => (r : ℂ)),
    Complex.ofReal_zero, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- `x = xOf N ≥ 4.9·10²⁶` for `N ≥ 10²⁷`. -/
theorem xOf_ge (N : ℕ) (hN27 : 10 ^ 27 ≤ N) : (4.9e26 : ℝ) ≤ xOf N := by
  obtain ⟨h0, h1⟩ := xOf_denom_bounds
  have hN : (1e27 : ℝ) ≤ N := by
    have : (10 : ℝ) ^ 27 ≤ N := by exact_mod_cast hN27
    norm_num at this ⊢; linarith
  unfold xOf
  rw [le_div_iff₀ h0]
  nlinarith

/-- **Major arcs** [H, (14.27)], with `1.049` in place of [H]'s `1.058259`:
`Re ∫_{𝔐_{8,r₀}} S_{η₊}(α,x)² S_{η_*}(α,x) e(-Nα) dα ≥ 1.049 x²/κ` with `r₀ = 150000`.

*Proof:* `MajorArcs.major_total` (`MajorArcs/MajorTotal.lean`), following [H, §§14.1–14.2]. On the
arcs of modulus `q` the sums are compared with `μ(q)/φ(q) η̂(−βx)x` by Cor 7.1.3 and Prop 7.1.5
(the Part II results collected in `MinorArcs/PartIICited.lean`); the singular series is bounded
  below
with `∏_{3 ≤ p ≤ r₀} p/(p − 1) ≤ 15.5` (`MajorArcs.prod_p_div_le`, from the kernel computation of
`SmallMertensProd.lean`); and `C_{η◦,η_*}(N/x)` is computed. This uses `PlattGRH` and no other
hypothesis. -/
theorem major_arcs_input (hPlatt : PlattGRH) (N : ℕ) (hN : Odd N) (hN27 : 10 ^ 27 ≤ N) :
    1.049 * xOf N ^ 2 / κ ≤
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs 8 r₀ (xOf N), integrand N α).re := by
  have hx := xOf_ge N hN27
  have hNx : (N : ℝ) / xOf N = 2 + 9 / (8 * √(Real.pi / 2)) / κ := by
    have hN0 : (N : ℝ) ≠ 0 := by
      have : 0 < N := lt_of_lt_of_le (by positivity) hN27
      exact_mod_cast this.ne'
    have hs : √(2 * Real.pi) = 2 * √(Real.pi / 2) := by
      rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hs0 : 0 < √(Real.pi / 2) := Real.sqrt_pos.2 (by positivity)
    rw [xOf, hs, κ]
    field_simp
    ring
  exact (MajorArcs.major_total hPlatt) hN hx hNx

/-- **Minor arcs** [H, (14.49)]:
`∫_{(ℝ/ℤ) \ 𝔐_{8,r₀}} |S_{η_*}(α,x)| |S_{η₊}(α,x)|² dα ≤ 1.0376 x²/κ` for `x ≥ 4.9 · 10²⁶`
(true for `x = xOf N` when `N ≥ 10²⁷`, [H, (14.15)]).

`minor_total` uses the repair to [H, Thm 13.2.1] described under “Ch. 13: scale erratum
(repair 3)” in the pinned upstream `NOTES.md`. Its ℓ∞ input is available off the arcs at
scale `x/κ`. The repair uses Prop 13.1.2 at that scale above the base level, takes a fresh
Dirichlet approximation at each scale in (11.9), extends the levels to `≈ x^{0.3}` and bounds
the base gap with [H, Cor 7.1.3]. The proof also uses Theorem 3.1.1, Prop 12.2.4 with `c₊ = 2`,
`cor_7_1_3`, `prop_7_1_5`, `l2_major_14_7` and `E_le_14_28`. The proof of `numerics_M` uses
kernel-checked cells up to `x ≤ 4.9·10¹⁰¹`, generated by the upstream `scripts/gen_cells.py`,
and an analytic estimate beyond that range.

The proved upper bound uses `1.0376` compared with Helfgott's `1.00948`. Theorem 3.1.1 in
[H] states `0.5`, with `0.8102` given by its proof. The port retains the upstream value `0.8764`
using the corrected [H, (5.36)]. -/
theorem minor_arcs_input (hPlatt : PlattGRH) (N : ℕ) (hN27 : 10 ^ 27 ≤ N) :
    ∫ α in Set.Ioc (0 : ℝ) 1 \ majorArcs 8 r₀ (xOf N),
        ‖S etaStar (xOf N) α‖ * ‖S etaPlus (xOf N) α‖ ^ 2 ≤ 1.0376 * xOf N ^ 2 / κ := by
  have hx := xOf_ge N hN27
  exact (MinorArcs.minor_total hPlatt) hx (MinorArcs.numerics_M hx)

/-- **Non-prime and even terms**, a weaker form of [H, (14.51)]: the terms where some `nᵢ` is
even or not prime contribute at most `6.7 · 10⁶ · N^{3/2} log N`.

[H] gets the constant `7.3306` from the sharp sup norms `|η₊|_∞ ≤ 1.079955`,
`|η_*|_∞ ≤ 1.414` and the Rosser–Schoenfeld bounds `ψ(x) < 1.03883 x`,
`ψ(x) - θ(x) < 1.4262 √x`.  We use the easy bounds `|η₊| ≤ 400`, `|η_*| ≤ 6.2`
(`Helfgott/SupNorms.lean`) and the elementary `ψ(N) ≤ 1.387 N`, `ψ(N) - θ(N) ≤ 1.6 √N`
(`Helfgott/Chebyshev.lean`) instead; the final inequality still has room
(`final_inequality_crude`).

*Proved.* -/
theorem nonprime_input (N : ℕ) (hN27 : 10 ^ 27 ≤ N) :
    repSum (fun _ => True) N - repSum (fun n => n.Prime ∧ Odd n) N ≤
      6.7e6 * (N * √N) * Real.log N := by
  have hN : 1 ≤ N := le_trans (by norm_num) hN27
  have h := repSum_sub_le_of_bounds hN (fun t ht => abs_etaPlus_le_400 ht)
    (fun t _ => abs_etaStar_le_const t)
  have hpsi := psi_le N hN27
  have hpt := psi_sub_theta_le N hN27
  have hNr : (10 : ℝ) ^ 27 ≤ N := by exact_mod_cast hN27
  have hsq : (10 : ℝ) ^ 13 ≤ √N := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlog2 : Real.log 2 ≤ 0.0001 * √N := by
    have := Real.log_two_lt_d9; nlinarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hbad0 : 0 ≤ psi N - theta N + Real.log 2 :=
    (Finset.sum_nonneg fun n _ => ΛBad_nonneg n).trans (sum_ΛBad_le N)
  have hpsi0 : 0 ≤ psi N := Finset.sum_nonneg fun n _ => vonMangoldt_nonneg
  have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  calc repSum (fun _ => True) N - repSum (fun n => n.Prime ∧ Odd n) N
      ≤ 3 * (400 ^ 2 * 6.2) * Real.log N * (psi N - theta N + Real.log 2) * psi N := h
    _ ≤ 3 * (400 ^ 2 * 6.2) * Real.log N * (1.6001 * √N) * (1.387 * N) := by
        gcongr; linarith
    _ = (3 * (400 ^ 2 * 6.2) * 1.6001 * 1.387) * (N * √N) * Real.log N := by ring
    _ ≤ 6.7e6 * (N * √N) * Real.log N := by gcongr; norm_num

end TernaryGoldbach.Helfgott

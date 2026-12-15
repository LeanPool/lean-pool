/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.OuterWeightLogEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The outer pullback weight in the C¹ limit

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 350–353.
DAG node: `C07_OuterWeightC1Limit`.

A finite family with expansion `C_h = id - G/h + O_C²(h⁻²)` has positive values and
positive derivatives for all sufficiently large positive integers `h`. Its outer weight
converges to `exp(G/z)` together with its ambient first derivative, with error `O(1/h)`.
The same rate holds for the logarithm of the weight, whose limit is `G/z`.

The weight expression is local to the theorem and uses the same real powers as the
consumer in `Paper.OuterTransport`. No second global weight or C¹ norm definition is
introduced. All imports are upstream Mathlib modules.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- A uniform C² expansion at the identity yields the logarithmic outer-weight limit.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 350–353,
and `coord/PROOF_ROUTE.md`, Section 3, item 3. Node: `C07_OuterWeightC1Limit`.

The finite index set may be empty; `k = 1` gives the single-function assertion.
The hypotheses impose C² regularity at every point of the closed interval, hence on
open neighborhoods of it. Those neighborhoods may depend on the index and on `h`.
The derivatives are ambient derivatives, including at the endpoints. The three
`iteratedDeriv` bounds are on the actual remainder, not on a formal big-O expression.
For a finite family with individual remainder constants and thresholds, take their
maxima first, adjoining zero and one. Thus the common `A,h₀` premise loses no generality.

The four pointwise error bounds are precisely the two C¹ bounds, using the maximum
of the value supremum and derivative supremum. Negative powers here are pointwise
powers of real values; they are not inverse maps. Positive bases identify these powers
with reciprocal natural powers. Neither positivity nor logarithmic identities are
assumed for small `h`. The output threshold explicitly dominates the input threshold.

Proof, following the ten steps of the DAG:

1. For one index, C² regularity makes `G'` C¹ and makes `G,G',G''` continuous near
   `J = [a,b]`. Compactness gives a common bound `M ≥ 1` on their absolute values.
   Using the recorded compact-positive leaf, apply it to `1/(1+|f|)` for each of these
   three functions; a positive lower bound `c` gives `|f| ≤ 1/c - 1`.

2. Put `R_h = C_h - id + G/h`, `p = G/z`, `r_h = R_h/z`,
   `u_h = (C_h-z)/z = -p/h+r_h` and `v_h = C_h'-1`.
   Define `d = a⁻¹+a⁻²`, `P = M*d`, `E = A*d`, `U = (M+A)*d`, `V = M+A`.
   Since `z ≥ a > 0`, the quotient rule gives
   `p' = G'/z-G/z²` and `r_h' = R_h'/z-R_h/z²`.
   For `h ≥ h₀ ≥ 1`, both `|p|,|p'| ≤ P` and `|r_h|,|r_h'| ≤ E/h²`.
   It follows that `|u_h|,|u_h'| ≤ U/h`. The exact differentiated identities
   `v_h = -G'/h+R_h'` and `v_h' = C_h'' = -G''/h+R_h''` give
   `|v_h|,|v_h'| ≤ V/h`. The latter uses the second derivative remainder bound.

3. Choose an integer `h₁ ≥ h₀` with `h₁ ≥ 1`, `h₁ ≥ 2U` and `h₁ ≥ 2V`.
   For every `h ≥ h₁`, `|u_h|,|v_h| ≤ 1/2`, whence
   `C_h = z*(1+u_h) ≥ a/2` and `C_h' = 1+v_h ≥ 1/2` on `J`.
   For fixed `h`, continuity extends positivity of `z,C_h,C_h'` to an open
   neighborhood of `J`. All identities below hold locally there, so they may be
   differentiated using ambient derivatives even at the endpoints.

4. On `[-1/2,1/2]`, let `ell(t) = log(1+t)-t`.
   The log derivative gives `(log(1+t))' = 1/(1+t)` and
   `ell'(t) = -t/(1+t)`. On the segment from zero to a fixed `t`, their absolute
   values are at most `2` and `2*|t|`. The scalar mean value theorem, reversing
   endpoints for `t < 0`, gives `|log(1+t)| ≤ 2*|t|` and `|ell(t)| ≤ 2*t²`.
   At `t = 0` both assertions are immediate.

5. The exact spatial derivatives are
   `(ell(u_h))' = -u_h*u_h'/(1+u_h)` and
   `(log(1+v_h))' = v_h'/(1+v_h)`.
   Thus both the value and derivative of `ell(u_h)` are bounded by `2U²/h²`,
   and both the value and derivative of `log(1+v_h)` are bounded by `2V/h`.

6. Every factor of the weight is now positive. The log product and natural-power
   identities give `q_h := log weight_h = -h*log(C_h/z)-log C_h'`
   `= -h*log(1+u_h)-log(1+v_h)`. For the real-power expression below this follows
   equally from `x^(-h) = exp(log(x)*(-h))` for `x > 0` and `log(exp t) = t`.
   The reciprocal identity follows from applying the log product rule to `x*x⁻¹=1`.
   These identities hold on the positive neighborhood from step 3.

7. Substitute `u_h = -p/h+r_h` to obtain
   `q_h-p = -h*r_h-h*ell(u_h)-log(1+v_h)`.
   Differentiate this identity once. Steps 2 and 5 bound its value and derivative
   by `L/h`, where `L = E+2U²+2V`. In particular, for `B = P+L`,
   both `q_h` and `p` take values in `[-B,B]` for every `h ≥ h₁`.

8. The scalar mean value theorem for exp, whose derivative is positive and bounded
   by `exp B` on that interval, gives
   `|exp q_h-exp p| ≤ exp(B)*L/h`. Positivity gives `weight_h = exp q_h` locally.
   The chain rule yields
   `weight_h'-(exp p)' = exp(q_h)*(q_h'-p')+(exp(q_h)-exp(p))*p'`.
   Its absolute value is at most `exp(B)*L*(1+P)/h`.
   The constant `K = L+exp(B)*L*(1+P)` dominates all four error constants.

9. Given `ε > 0`, choose an integer `H ≥ h₁` with `H > K/ε`. Every `h ≥ H`
   then has value and derivative errors below `ε` at every point of `J`.
   This proves both uniform convergence statements, without interchanging a limit
   and a derivative.

10. Apply steps 1–9 to each index, then take the maximum of the finitely many
    output thresholds and constants, adjoining `h₀` and zero respectively.
    They work for every index and every later `h`. For `k = 0`, take `h₁ = h₀`
    and `K = 0`; the indexed conclusions and convergence statements are vacuous.
    No uniformity over infinite families or changing intervals is asserted.
-/
theorem outer_weight_c1_limit
    (k : ℕ) (a b : ℝ) (G : Fin k → ℝ → ℝ) (C : Fin k → ℕ → ℝ → ℝ)
    (ha : 0 < a) (hab : a < b)
    (hG : ∀ i, ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (G i) z)
    (hC : ∀ i h, 1 ≤ h → ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (C i h) z)
    (A : ℝ) (hA : 0 ≤ A) (h₀ : ℕ) (hh₀ : 1 ≤ h₀)
    (hR : ∀ h : ℕ, h₀ ≤ h → ∀ i : Fin k, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ Icc a b,
      |iteratedDeriv j (fun x ↦ C i h x - x + G i x / (h : ℝ)) z| ≤
        A / (h : ℝ) ^ 2) :
    let weight := fun (i : Fin k) (h : ℕ) (z : ℝ) ↦
      Real.rpow (C i h z) (-(h : ℝ)) /
        (Real.rpow z (-(h : ℝ)) * deriv (C i h) z)
    let logWeight := fun (i : Fin k) (h : ℕ) (z : ℝ) ↦ Real.log (weight i h z)
    let phase := fun (i : Fin k) (z : ℝ) ↦ G i z / z
    ∃ h₁ : ℕ, h₀ ≤ h₁ ∧ 1 ≤ h₁ ∧ ∃ K : ℝ, 0 ≤ K ∧
      (∀ h : ℕ, h₁ ≤ h → ∀ i : Fin k,
        (∀ z ∈ Icc a b, 0 < C i h z ∧ 0 < deriv (C i h) z) ∧
        (∀ z ∈ Icc a b,
          |logWeight i h z - phase i z| ≤ K / (h : ℝ) ∧
          |deriv (logWeight i h) z - deriv (phase i) z| ≤ K / (h : ℝ) ∧
          |weight i h z - Real.exp (phase i z)| ≤ K / (h : ℝ) ∧
          |deriv (weight i h) z - deriv (fun x ↦ Real.exp (phase i x)) z| ≤
            K / (h : ℝ))) ∧
      (∀ i : Fin k,
        TendstoUniformlyOn (fun h : ℕ ↦ weight i h)
          (fun z ↦ Real.exp (phase i z)) Filter.atTop (Icc a b) ∧
        TendstoUniformlyOn (fun h : ℕ ↦ deriv (weight i h))
          (deriv (fun z ↦ Real.exp (phase i z))) Filter.atTop (Icc a b)) := by
  classical
  dsimp only
  let W := fun (i : Fin k) (h : ℕ) (z : ℝ) ↦
    Real.rpow (C i h z) (-(h : ℝ)) /
      (Real.rpow z (-(h : ℝ)) * deriv (C i h) z)
  let p := fun (i : Fin k) (z : ℝ) ↦ G i z / z
  let q := fun (i : Fin k) (h : ℕ) (z : ℝ) ↦ Real.log (W i h z)
  obtain ⟨h₁, h₀₁, hh₁, L, hL, hlog⟩ :=
    outer_weight_log_estimate k a b G C ha hab hG hC A hA h₀ hh₀ hR
  have hpreg (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 2 (p i) z :=
    (hG i z hz).div contDiffAt_id (ne_of_gt (ha.trans_le hz.1))
  have hpcont (i : Fin k) : ContinuousOn (fun z ↦ |p i z| + |deriv (p i) z|) (Icc a b) := by
    intro z hz
    exact ((hpreg i z hz).continuousAt.abs.add
      ((hpreg i z hz).derivWithin (m := 1) (by norm_num)).continuousAt.abs).continuousWithinAt
  choose t ht htmax using fun i ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) (hpcont i)
  let P : ℝ := ∑ i : Fin k, (|p i (t i)| + |deriv (p i) (t i)|)
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hpbound (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) :
      |p i z| ≤ P ∧ |deriv (p i) z| ≤ P := by
    have hs : |p i z| + |deriv (p i) z| ≤ P :=
      (htmax i hz).trans (Finset.single_le_sum (f := fun j ↦ |p j (t j)| + |deriv (p j) (t j)|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
    constructor <;> linarith [abs_nonneg (p i z), abs_nonneg (deriv (p i) z)]
  let E := Real.exp (P + L)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let K := L + E * L * (1 + P)
  have hK : 0 ≤ K := add_nonneg hL (mul_nonneg (mul_nonneg hE hL) (by linarith))
  have hLK : L ≤ K := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hE hL) (by linarith))
  have hELK : E * L ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hE hL) hP]
  have estimates (h : ℕ) (hh : h₁ ≤ h) (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) :
      |q i h z - p i z| ≤ K / (h : ℝ) ∧
      |deriv (q i h) z - deriv (p i) z| ≤ K / (h : ℝ) ∧
      |W i h z - Real.exp (p i z)| ≤ K / (h : ℝ) ∧
      |deriv (W i h) z - deriv (fun x ↦ Real.exp (p i x)) z| ≤ K / (h : ℝ) := by
    have hhpos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < h₁) hh)
    have hhge : (1 : ℝ) ≤ h := by exact_mod_cast hh₁.trans hh
    obtain ⟨hcpos, hdpos, hq, hqd⟩ := hlog h hh i z hz
    have hδ : 0 ≤ L / (h : ℝ) := div_nonneg hL hhpos.le
    have hδL : L / (h : ℝ) ≤ L := (div_le_iff₀ hhpos).mpr (by nlinarith)
    have hp := hpbound i z hz
    have hpupper : p i z ≤ P + L := (le_abs_self _).trans (hp.1.trans (by linarith))
    have hqupper : q i h z ≤ P + L := by
      have := (abs_le.mp hq).2
      have := (le_abs_self (p i z)).trans hp.1
      dsimp [q, W, p] at *
      linarith
    have hwpos : 0 < W i h z := div_pos (Real.rpow_pos_of_pos hcpos _)
      (mul_pos (Real.rpow_pos_of_pos (ha.trans_le hz.1) _) hdpos)
    have hwexp : Real.exp (q i h z) = W i h z := Real.exp_log hwpos
    have hwE : W i h z ≤ E := hwexp ▸ Real.exp_le_exp.mpr hqupper
    have hdiffC := (hC i h (hh₁.trans hh) z hz).differentiableAt (by norm_num)
    have hdiffD := ((hC i h (hh₁.trans hh) z hz).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdiffW : DifferentiableAt ℝ (W i h) z :=
      (hdiffC.rpow_const (Or.inl hcpos.ne')).div
        ((differentiableAt_id.rpow_const (Or.inl (ha.trans_le hz.1).ne')).mul hdiffD)
        (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (ha.trans_le hz.1) _)) hdpos.ne')
    have hdW : deriv (W i h) z = W i h z * deriv (q i h) z := by
      have hdlog : deriv (q i h) z = deriv (W i h) z / W i h z :=
        deriv.log hdiffW hwpos.ne'
      rw [hdlog, mul_div_cancel₀ _ hwpos.ne']
    have hdexp : deriv (fun x ↦ Real.exp (p i x)) z =
        Real.exp (p i z) * deriv (p i) z :=
      ((hpreg i z hz).differentiableAt (by norm_num)).hasDerivAt.exp.deriv
    have hval : |W i h z - Real.exp (p i z)| ≤ E * (L / (h : ℝ)) := by
      have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (s := Iic (P + L))
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ show ‖Real.exp x‖ ≤ E by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
          exact Real.exp_le_exp.mpr hx)
        (convex_Iic (P + L)) hpupper hqupper
      have hLip' : |W i h z - Real.exp (p i z)| ≤ E * |q i h z - p i z| := by
        simpa only [Real.norm_eq_abs, hwexp] using hLip
      exact hLip'.trans (mul_le_mul_of_nonneg_left hq hE)
    refine ⟨hq.trans (div_le_div_of_nonneg_right hLK hhpos.le),
      hqd.trans (div_le_div_of_nonneg_right hLK hhpos.le),
      hval.trans ?_, ?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hELK hhpos.le
    · rw [hdW, hdexp]
      calc
        |W i h z * deriv (q i h) z - Real.exp (p i z) * deriv (p i) z| =
            |W i h z * (deriv (q i h) z - deriv (p i) z) +
              (W i h z - Real.exp (p i z)) * deriv (p i) z| := by congr 1; ring
        _ ≤ |W i h z * (deriv (q i h) z - deriv (p i) z)| +
              |(W i h z - Real.exp (p i z)) * deriv (p i) z| := abs_add_le _ _
        _ = W i h z * |deriv (q i h) z - deriv (p i) z| +
              |W i h z - Real.exp (p i z)| * |deriv (p i) z| := by
          rw [abs_mul, abs_mul, abs_of_pos hwpos]
        _ ≤ E * (L / (h : ℝ)) + (E * (L / (h : ℝ))) * P :=
          add_le_add (mul_le_mul hwE hqd (abs_nonneg _) hE)
            (mul_le_mul hval hp.2 (abs_nonneg _) (mul_nonneg hE hδ))
        _ = E * L * (1 + P) / (h : ℝ) := by ring
        _ ≤ K / (h : ℝ) := div_le_div_of_nonneg_right (by dsimp [K]; linarith) hhpos.le
  refine ⟨h₁, h₀₁, hh₁, K, hK, ?_, ?_⟩
  · intro h hh i
    exact ⟨fun z hz ↦ ⟨(hlog h hh i z hz).1, (hlog h hh i z hz).2.1⟩,
      fun z hz ↦ estimates h hh i z hz⟩
  · intro i
    constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
    all_goals
      obtain ⟨H, hH⟩ := exists_nat_gt (K / ε)
      filter_upwards [Filter.eventually_ge_atTop (max h₁ H)] with h hh
      have hh₁' : h₁ ≤ h := le_trans (le_max_left _ _) hh
      have hhpos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < h₁) hh₁')
      have hlt : K / (h : ℝ) < ε := (div_lt_iff₀ hhpos).mpr (by
        have hHh : (H : ℝ) ≤ h := by exact_mod_cast (le_trans (le_max_right h₁ H) hh)
        have := (div_lt_iff₀ hε).mp (hH.trans_le hHh)
        nlinarith)
      intro z hz
      rw [Real.dist_eq, abs_sub_comm]
    · exact lt_of_le_of_lt (estimates h hh₁' i z hz).2.2.1 hlt
    · exact lt_of_le_of_lt (estimates h hh₁' i z hz).2.2.2 hlt

end Hilbert16

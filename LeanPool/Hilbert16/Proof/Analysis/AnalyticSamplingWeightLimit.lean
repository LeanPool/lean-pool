/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.AnalyticSamplingLogEstimate
public import LeanPool.Hilbert16.Proof.WeightCoordinate
public import LeanPool.Hilbert16.Proof.Analysis.UniformC2TaylorRemainder
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Relative pullback weights of a sampled analytic family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 311–319.
Node: `C03_AnalyticSamplingWeightLimit`.
This scalar analytic estimate has no word, inverse-word or root-count assumptions.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- Sampling a positive analytic family with positive spatial derivative gives the C¹ weight limit.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 311–319.
Node: `C03_AnalyticSamplingWeightLimit`.

The compact spatial set may be empty or a singleton. The finite frequency list may be
empty, repeated, negative or zero; T is arbitrary. The domain U need not be bounded or
connected. All estimates are on K, but regularity is asserted on U. Derivatives are ordinary
ambient derivatives. The ratio uses the existing pointwise weight; no inverse map occurs.

Natural-language proof:

1. Apply `uniform_c2_taylor_remainder` to the singleton analytic family H on
   `(-r,r) × U`, the compact K and s=r/2. It gives analytic B,V on U and A≥0 with
   `R_t=H(t,·)-B-t*V` bounded together with its first two spatial derivatives by A*t²
   on K for |t|≤s. This uses mixed analytic derivatives through order four and is
   not differentiation of an unsupported big-O term.

2. Positivity at t=0 and compactness give positive lower bounds β for B and δ for B'.
   Analyticity bounds B,B',B'',V,V',V'' on K. If K is empty, all bounds on K are vacuous;
   the analytic statements on U still hold. For a fixed frequency put α=frequency*T
   and choose m₀≥1 so |α|/m≤s<r whenever m≥m₀. Then H(-α/m,·)=B-α*V/m+R_m,
   with all three spatial derivatives of R_m bounded by A*α²/m².

3. Set g=V/B, e_m=R_m/B, q_m=(H(-α/m,·)-B)/B=-α*g/m+e_m and
   p_m=(∂x H(-α/m,·)-B')/B'. The quotient rule and the lower bounds in step 2 give
   constants E,Q,P≥0 with |e_m|,|e_m'|≤E/m², |q_m|,|q_m'|≤Q/m and
   |p_m|,|p_m'|≤P/m on K. In particular
   `p_m'=(∂x² H(-α/m,·)-B'')/B'-(∂x H(-α/m,·)-B')*B''/(B')²`;
   the C² remainder supplies this last estimate. Increase m₀ so |q_m|,|p_m|≤1/2.

4. Write l(u)=log(1+u)-u. On [-1/2,1/2], log differentiation and the scalar
   mean value theorem give |log(1+u)|≤2|u| and |l(u)|≤2u². The exact spatial
   derivatives are `(l(q_m))'=-q_m*q_m'/(1+q_m)` and
   `(log(1+p_m))'=p_m'/(1+p_m)`. The first expression has size ≤2Q²/m²;
   the second has size ≤2P/m.

5. Positive values and derivatives on U give positive weights throughout U. The log
   product and power identities identify the actual log ratio as
   `L_m=-m*log(1+q_m)-log(1+p_m)`. For f=α*g the exact difference is
   `L_m-f=-m*e_m-m*l(q_m)-log(1+p_m)`. Its value and spatial derivative are bounded
   by (E+2Q²+2P)/m. All identities hold on open neighborhoods, including at points
   of a singleton K. Real powers at exponent -m agree with reciprocal natural powers.

6. Bound f,f' on K. The preceding estimate puts L_m,f in one bounded interval [-B₀,B₀].
   The exponential mean value estimate gives |exp L_m-exp f|≤exp(B₀)*|L_m-f|.
   Its derivative difference is
   `exp(L_m)*(L_m'-f')+(exp(L_m)-exp(f))*f'`, also bounded by a fixed constant/m.
   Since the ratio is positive, exp L_m equals the ratio. Increase C to dominate all
   four constants. Analyticity of each sampled slice and of its derivative, together
   with positive denominators, gives C¹ regularity of the ratio and logarithm on U.

7. For any ε>0 choose an integer beyond m₀ and C/ε. The four error bounds then imply
   uniform convergence of both functions and both ambient derivatives on K. Take the
   finite maximum of the thresholds and constants over the frequency labels, adjoining
   one and zero. For an empty frequency list only analyticity of B,V remains substantive.
   Earlier parameters and the compact set stay fixed throughout these choices.
-/
theorem analytic_sampling_weight_limit
    (k : ℕ) (H : ℝ × ℝ → ℝ) (K U : Set ℝ) (r : ℝ)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hr : 0 < r)
    (hH : AnalyticOnNhd ℝ H (Ioo (-r) r ×ˢ U))
    (hpos : ∀ t : ℝ, |t| < r → ∀ x ∈ U,
      0 < H (t, x) ∧ 0 < deriv (fun y ↦ H (t, y)) x)
    (frequency : Fin k → ℝ) (T : ℝ) :
    let B := fun x ↦ H (0, x)
    let V := fun x ↦ deriv (fun t ↦ H (t, x)) 0
    let parameter := fun (i : Fin k) (m : ℕ) ↦ -frequency i * T / (m : ℝ)
    let sampled := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦ H (parameter i m, x)
    let ratio := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
      WeightCoordinate.weight m (sampled i m) x / WeightCoordinate.weight m B x
    let logRatio := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦ Real.log (ratio i m x)
    let phase := fun (i : Fin k) (x : ℝ) ↦ frequency i * T * (V x / B x)
    AnalyticOnNhd ℝ B U ∧ AnalyticOnNhd ℝ V U ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        (∀ m : ℕ, m₀ ≤ m → ∀ i : Fin k,
          |parameter i m| < r ∧
          ContDiffOn ℝ 1 (ratio i m) U ∧ ContDiffOn ℝ 1 (logRatio i m) U ∧
          ∀ x ∈ K,
            |logRatio i m x - phase i x| ≤ C / (m : ℝ) ∧
            |deriv (logRatio i m) x - deriv (phase i) x| ≤ C / (m : ℝ) ∧
            |ratio i m x - Real.exp (phase i x)| ≤ C / (m : ℝ) ∧
            |deriv (ratio i m) x - deriv (fun y ↦ Real.exp (phase i y)) x| ≤
              C / (m : ℝ)) ∧
        (∀ i : Fin k,
          TendstoUniformlyOn (fun m : ℕ ↦ ratio i m)
            (fun x ↦ Real.exp (phase i x)) Filter.atTop K ∧
          TendstoUniformlyOn (fun m : ℕ ↦ deriv (ratio i m))
            (deriv (fun x ↦ Real.exp (phase i x))) Filter.atTop K ∧
          TendstoUniformlyOn (fun m : ℕ ↦ logRatio i m) (phase i) Filter.atTop K ∧
          TendstoUniformlyOn (fun m : ℕ ↦ deriv (logRatio i m))
            (deriv (phase i)) Filter.atTop K) := by
  classical
  -- Take Taylor expansions after logarithms, as justified by positivity and analyticity.
  -- This gives the source logarithmic estimate without separate quotient remainder bounds.
  have ht := uniform_c2_taylor_remainder (ι := Fin 1) (fun _ ↦ H) K U r
    hK hU hKU hr (fun _ ↦ hH)
  obtain ⟨hB, hV⟩ := ht.1 0
  dsimp only
  simp only [neg_mul]
  refine ⟨hB, hV, ?_⟩
  let W := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
    WeightCoordinate.weight m (fun y ↦ H (-(frequency i * T) / (m : ℝ), y)) x /
      WeightCoordinate.weight m (fun y ↦ H (0, y)) x
  let p := fun (i : Fin k) (x : ℝ) ↦
    frequency i * T * (deriv (fun t ↦ H (t, x)) 0 / H (0, x))
  let q := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦ Real.log (W i m x)
  obtain ⟨hpreg, m₀, hm₀, L, hL, hlog⟩ :=
    analytic_sampling_log_estimate k H K U r hK hU hKU hr hH hpos
      (fun i ↦ frequency i * T)
  have hpcont (i : Fin k) : ContinuousOn (fun x ↦ |p i x| + |deriv (p i) x|) K :=
    ((hpreg i).continuousOn.abs.add (hpreg i).deriv.continuousOn.abs).mono hKU
  choose c hc using fun i ↦ hK.exists_bound_of_continuousOn (hpcont i)
  let P : ℝ := ∑ i : Fin k, max 0 (c i)
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have hpbound (i : Fin k) (x : ℝ) (hx : x ∈ K) :
      |p i x| ≤ P ∧ |deriv (p i) x| ≤ P := by
    have hs : |p i x| + |deriv (p i) x| ≤ P := by
      calc
        _ ≤ c i := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg
            (add_nonneg (abs_nonneg (p i x)) (abs_nonneg (deriv (p i) x)))] using hc i x hx
        _ ≤ max 0 (c i) := le_max_right _ _
        _ ≤ P := Finset.single_le_sum
          (fun j _ ↦ le_max_left 0 (c j)) (Finset.mem_univ i)
    constructor <;> linarith [abs_nonneg (p i x), abs_nonneg (deriv (p i) x)]
  let E := Real.exp (P + L)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let C := L + E * L * (1 + P)
  have hC : 0 ≤ C := add_nonneg hL (mul_nonneg (mul_nonneg hE hL) (by linarith))
  have hLC : L ≤ C := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hE hL) (by linarith))
  have hELC : E * L ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hE hL) hP]
  have estimates (m : ℕ) (hm : m₀ ≤ m) (i : Fin k) (x : ℝ) (hx : x ∈ K) :
      |q i m x - p i x| ≤ C / (m : ℝ) ∧
      |deriv (q i m) x - deriv (p i) x| ≤ C / (m : ℝ) ∧
      |W i m x - Real.exp (p i x)| ≤ C / (m : ℝ) ∧
      |deriv (W i m) x - deriv (fun y ↦ Real.exp (p i y)) x| ≤ C / (m : ℝ) := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < m₀) hm)
    have hmge : (1 : ℝ) ≤ m := by exact_mod_cast hm₀.trans hm
    obtain ⟨_, hW, _, hWpos, hb⟩ := hlog m hm i
    obtain ⟨hq, hqd⟩ := hb x hx
    have hδ : 0 ≤ L / (m : ℝ) := div_nonneg hL hmpos.le
    have hδL : L / (m : ℝ) ≤ L := (div_le_iff₀ hmpos).mpr (by nlinarith)
    have hp := hpbound i x hx
    have hpupper : p i x ≤ P + L := (le_abs_self _).trans (hp.1.trans (by linarith))
    have hqupper : q i m x ≤ P + L := by
      have h₁ : q i m x - p i x ≤ L / (m : ℝ) := (abs_le.mp hq).2
      have h₂ := (le_abs_self (p i x)).trans hp.1
      linarith
    have hwpos : 0 < W i m x := hWpos x (hKU hx)
    have hwexp : Real.exp (q i m x) = W i m x := Real.exp_log hwpos
    have hwE : W i m x ≤ E := hwexp ▸ Real.exp_le_exp.mpr hqupper
    have hdiffW : DifferentiableAt ℝ (W i m) x := (hW x (hKU hx)).differentiableAt
    have hdW : deriv (W i m) x = W i m x * deriv (q i m) x := by
      have hdlog : deriv (q i m) x = deriv (W i m) x / W i m x :=
        deriv.log hdiffW hwpos.ne'
      rw [hdlog, mul_div_cancel₀ _ hwpos.ne']
    have hdexp : deriv (fun y ↦ Real.exp (p i y)) x =
        Real.exp (p i x) * deriv (p i) x :=
      (hpreg i x (hKU hx)).differentiableAt.hasDerivAt.exp.deriv
    have hval : |W i m x - Real.exp (p i x)| ≤ E * (L / (m : ℝ)) := by
      have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (s := Iic (P + L))
        (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt)
        (fun y hy ↦ show ‖Real.exp y‖ ≤ E by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
          exact Real.exp_le_exp.mpr hy)
        (convex_Iic (P + L)) hpupper hqupper
      have hLip' : |W i m x - Real.exp (p i x)| ≤ E * |q i m x - p i x| := by
        simpa only [Real.norm_eq_abs, hwexp] using hLip
      exact hLip'.trans (mul_le_mul_of_nonneg_left hq hE)
    refine ⟨hq.trans (div_le_div_of_nonneg_right hLC hmpos.le),
      hqd.trans (div_le_div_of_nonneg_right hLC hmpos.le), hval.trans ?_, ?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hELC hmpos.le
    · rw [hdW, hdexp]
      calc
        |W i m x * deriv (q i m) x - Real.exp (p i x) * deriv (p i) x| =
            |W i m x * (deriv (q i m) x - deriv (p i) x) +
              (W i m x - Real.exp (p i x)) * deriv (p i) x| := by congr 1; ring
        _ ≤ |W i m x * (deriv (q i m) x - deriv (p i) x)| +
              |(W i m x - Real.exp (p i x)) * deriv (p i) x| := abs_add_le _ _
        _ = W i m x * |deriv (q i m) x - deriv (p i) x| +
              |W i m x - Real.exp (p i x)| * |deriv (p i) x| := by
          rw [abs_mul, abs_mul, abs_of_pos hwpos]
        _ ≤ E * (L / (m : ℝ)) + (E * (L / (m : ℝ))) * P :=
          add_le_add (mul_le_mul hwE hqd (abs_nonneg _) hE)
            (mul_le_mul hval hp.2 (abs_nonneg _) (mul_nonneg hE hδ))
        _ = E * L * (1 + P) / (m : ℝ) := by ring
        _ ≤ C / (m : ℝ) := div_le_div_of_nonneg_right (by dsimp [C]; linarith) hmpos.le
  refine ⟨m₀, hm₀, C, hC, ?_, ?_⟩
  · intro m hm i
    obtain ⟨htr, hW, hq, _, _⟩ := hlog m hm i
    exact ⟨htr, hW.contDiffOn_of_completeSpace, hq.contDiffOn_of_completeSpace,
      fun x hx ↦ estimates m hm i x hx⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
    all_goals
      obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
      filter_upwards [Filter.eventually_ge_atTop (max m₀ N)] with m hm
      have hm₀' : m₀ ≤ m := le_trans (le_max_left _ _) hm
      have hmpos : (0 : ℝ) < m := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < m₀) hm₀')
      have hlt : C / (m : ℝ) < ε := (div_lt_iff₀ hmpos).mpr (by
        have hNm : (N : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_right m₀ N) hm)
        have := (div_lt_iff₀ hε).mp (hN.trans_le hNm)
        nlinarith)
      intro x hx
      rw [Real.dist_eq, abs_sub_comm]
    · exact lt_of_le_of_lt (estimates m hm₀' i x hx).2.2.1 hlt
    · exact lt_of_le_of_lt (estimates m hm₀' i x hx).2.2.2 hlt
    · exact lt_of_le_of_lt (estimates m hm₀' i x hx).1 hlt
    · exact lt_of_le_of_lt (estimates m hm₀' i x hx).2.1 hlt

end Hilbert16

/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ExponentialKernelMoments
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound

/-!
# Smooth exponential kernels under a bounded linear kernel assignment

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of `lem:dulac`, lines 265–267; the Lyapunov–Perron expansion in
`coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B2C_ExponentialKernelAssignmentRegularity`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff

namespace Hilbert16

/-- A real-linear assignment of integrable kernels into any real normed space,
with the scalar L1 domination bound, takes the exponential kernel to a smooth
curve. Its actual iterated derivatives are the assigned signed moment kernels.

Source: the agent expansion of the invariant-manifold invocation in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267;
steps 3–8 of `G09A2B2_ExponentialGreenOperators`.

Proof: Write q_n(c,u)=(-u)^n exp(-cu). Its scalar derivative in c is q_(n+1).
For c>0 set d=c/2. If |h|<=d, two-sided Taylor bounds the scalar remainder by
h² u^(n+2) exp(-du) for every u>=0, since c+v>=d for intermediate v.
The moment theorem makes each q_n(c,.) integrable and gives the exact mass of
the nonnegative remainder majorant. Kernel linearity identifies the assigned
remainder with V(q_n(c+h))-V(q_n(c))-h V(q_(n+1)(c)); domination bounds its norm
by h² (n+2)!/d^(n+3). Divide by |h|, including the zero remainder at h=0, and
squeeze to obtain the norm-valued derivative V(q_(n+1)(c)). Differentiability
implies continuity. Induct simultaneously on finite smoothness orders for all
n: the Frechet derivative is the continuous linear map h↦h V(q_(n+1)(c)),
so the successor criterion applies on the same open domain Ioi 0. All finite
orders give smoothness. Finally induct on n using the derivative equality on
an open neighborhood of each positive c to identify iteratedDeriv. No
continuity of the raw kernel assignment outside its integrable inputs is used.
-/
theorem exponentialKernelAssignmentRegularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : (ℝ → ℝ) → E)
    (hVL : ∀ k l, IntegrableOn k (Ioi 0) → IntegrableOn l (Ioi 0) → ∀ a b : ℝ,
      V (fun u ↦ a * k u + b * l u) = a • V k + b • V l)
    (hVB : ∀ k p, IntegrableOn k (Ioi 0) → IntegrableOn p (Ioi 0) →
      (∀ u ∈ Ioi (0 : ℝ), 0 ≤ p u) →
      (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), |k u| ≤ p u) →
      ‖V k‖ ≤ ∫ u in Ioi (0 : ℝ), p u) :
    let q : ℕ → ℝ → ℝ → ℝ := fun n c u ↦ (-u) ^ n * Real.exp (-c * u)
    ContDiffOn ℝ ∞ (fun c ↦ V (q 0 c)) (Ioi 0) ∧
      ∀ n c, 0 < c → iteratedDeriv n (fun c ↦ V (q 0 c)) c = V (q n c) := by
  dsimp only
  let q : ℕ → ℝ → ℝ → ℝ := fun n c u ↦ (-u) ^ n * Real.exp (-c * u)
  let M : ℕ → ℝ → ℝ := fun n c ↦ (Nat.factorial n : ℝ) / c ^ (n + 1)
  have hqint (n : ℕ) {c : ℝ} (hc : 0 < c) : IntegrableOn (q n c) (Ioi 0) := by
    obtain ⟨_, _, _, _, _, hk, _, _, _⟩ := exponentialKernelMoments n c hc
    exact hk
  have hqD (n : ℕ) (c u : ℝ) :
      HasDerivAt (fun v ↦ q n v u) (q (n + 1) c u) c := by
    convert ((((hasDerivAt_id c).neg.mul_const u).exp).const_mul ((-u) ^ n)) using 1 <;>
      simp [q, pow_succ]
    ring
  have hrem (n : ℕ) {c : ℝ} (hc : 0 < c) (h : ℝ) (hh : |h| ≤ c / 2)
      (u : ℝ) (hu : 0 ≤ u) :
      |q n (c + h) u - q n c u - h * q (n + 1) c u| ≤
        (u ^ (n + 2) * Real.exp (-(c / 2) * u)) * h ^ 2 := by
    let f : ℝ → ℝ := fun v ↦ q n (c + v) u
    have hd (k : ℕ) (v : ℝ) :
        HasDerivAt (fun w ↦ q k (c + w) u) (q (k + 1) (c + v) u) v := by
      simpa only [Function.comp_def, mul_one] using
        (hqD k (c + v) u).comp v ((hasDerivAt_id v).const_add c)
    have hder : deriv f = fun v ↦ q (n + 1) (c + v) u := by
      funext v
      exact (hd n v).deriv
    have hder2 (v : ℝ) : deriv (deriv f) v = q (n + 2) (c + v) u := by
      rw [hder]
      exact (hd (n + 1) v).deriv
    have ht := two_sided_taylor_bound f univ (c / 2)
      (u ^ (n + 2) * Real.exp (-(c / 2) * u)) isOpen_univ (by positivity)
      (mul_nonneg (pow_nonneg hu _) (Real.exp_pos _).le)
      (by dsimp [f, q]; fun_prop) (subset_univ _) (by
        intro v hv
        rw [hder2]
        simp only [q, abs_mul, abs_pow, abs_neg, abs_of_nonneg hu,
          abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu _)
        apply Real.exp_le_exp.mpr
        have hv' : c / 2 ≤ c + v := by linarith [hv.1]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hv') hu) h hh
    simpa only [hder, f, add_zero] using ht.2
  let F : ℕ → ℝ → E := fun n c ↦ V (q n c)
  have hFD (n : ℕ) {c : ℝ} (hc : 0 < c) : HasDerivAt (F n) (F (n + 1) c) c := by
    apply (hasDerivAt_iff_tendsto (f := F n) (f' := F (n + 1) c) (x := c)).mpr
    apply squeeze_zero'
      (Filter.Eventually.of_forall (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)))
      (g := fun y : ℝ ↦ M (n + 2) (c / 2) * ‖y - c‖)
    · filter_upwards [Metric.ball_mem_nhds c (show 0 < c / 2 by positivity)] with y hy
      have hy' : |y - c| ≤ c / 2 := le_of_lt (by simpa [Real.dist_eq] using hy)
      have hypos : 0 < y := by have := (abs_le.mp hy').1; linarith
      let r : ℝ → ℝ := fun u ↦ q n y u - q n c u - (y - c) * q (n + 1) c u
      let p : ℝ → ℝ := fun u ↦ (y - c) ^ 2 *
        (u ^ (n + 2) * Real.exp (-(c / 2) * u))
      have hri : IntegrableOn r (Ioi 0) :=
        ((hqint n hypos).sub (hqint n hc)).sub ((hqint (n + 1) hc).const_mul (y - c))
      obtain ⟨hpnonneg, hpi, _, hpmass, _, _, _, _, _⟩ :=
        exponentialKernelMoments (n + 2) (c / 2) (by positivity)
      have hVi : V r = F n y - F n c - (y - c) • F (n + 1) c := by
        have hsub : V (fun u ↦ q n y u - q n c u) = F n y - F n c := by
          simpa only [one_mul, neg_one_mul, one_smul, neg_one_smul, sub_eq_add_neg, F]
            using hVL (q n y) (q n c) (hqint n hypos) (hqint n hc) 1 (-1)
        have heq := hVL (fun u ↦ q n y u - q n c u) (q (n + 1) c)
          ((hqint n hypos).sub (hqint n hc)) (hqint (n + 1) hc) 1 (-(y - c))
        simpa only [one_mul, neg_mul, one_smul, neg_smul, ← sub_eq_add_neg, hsub, r, F]
          using heq
      have hb : ‖F n y - F n c - (y - c) • F (n + 1) c‖ ≤
          M (n + 2) (c / 2) * (y - c) ^ 2 := by
        rw [← hVi]
        have hp := hVB r p hri (hpi.const_mul ((y - c) ^ 2))
          (fun u hu ↦ mul_nonneg (sq_nonneg _)
            (hpnonneg u (show 0 ≤ u from (show 0 < u from hu).le))) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            simpa only [r, p, add_sub_cancel, mul_comm] using
              hrem n hc (y - c) hy' u (le_of_lt hu))
        calc
          ‖V r‖ ≤ ∫ u in Ioi (0 : ℝ), p u := hp
          _ = M (n + 2) (c / 2) * (y - c) ^ 2 := by
            dsimp only [p]
            rw [integral_const_mul, hpmass]
            exact mul_comm _ _
      calc
        ‖y - c‖⁻¹ * ‖F n y - F n c - (y - c) • F (n + 1) c‖ ≤
            ‖y - c‖⁻¹ * (M (n + 2) (c / 2) * (y - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M (n + 2) (c / 2) * ‖y - c‖ := by
          rw [Real.norm_eq_abs, ← sq_abs (y - c)]
          by_cases hz : |y - c| = 0
          · simp [hz]
          · field_simp
    · have hlim : Continuous (fun y : ℝ ↦ M (n + 2) (c / 2) * ‖y - c‖) := by
        fun_prop
      simpa using hlim.tendsto c
  have hC (k : ℕ) : ∀ n, ContDiffOn ℝ k (F n) (Ioi 0) := by
    induction k with
    | zero =>
      intro n
      exact contDiffOn_zero.mpr (fun c hc ↦ (hFD n hc).continuousAt.continuousWithinAt)
    | succ k ih =>
      intro n
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioi]
      refine ⟨fun c hc ↦ (hFD n hc).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact ((contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
          (ih (n + 1))).congr (fun c hc ↦ (hFD n hc).hasFDerivAt.fderiv)
  refine ⟨contDiffOn_infty.mpr (fun k ↦ hC k 0), ?_⟩
  intro n
  induction n with
  | zero => intro c hc; rfl
  | succ n ih =>
    intro c hc
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (F 0) =ᶠ[𝓝 c] F n := by
      filter_upwards [isOpen_Ioi.mem_nhds hc] with y hy using ih y hy
    exact heq.deriv_eq.trans (hFD n hc).deriv

end Hilbert16

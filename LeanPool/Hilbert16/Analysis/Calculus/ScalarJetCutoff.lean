/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A localized scalar monomial with small lower derivatives

Source: agent expansion of the endpoint-extension step in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213.
DAG node: `G11D_ScalarJetCutoff`.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter

namespace Hilbert16

/-- A compactly supported smooth function can realize one jet coefficient while making
all lower derivatives uniformly small.

Source: agent-written cutoff construction for the endpoint-extension argument in §2.2,
lines 209–213. DAG node: `G11D_ScalarJetCutoff`.

Proof: Choose a smooth compactly supported bump χ equal to one on a neighborhood of zero.
Put v(y) = c y^n χ(y)/n!. Every derivative v^(k) is bounded, since it is continuous
and compactly supported; let C be a common nonnegative bound for k≤n. Choose
0<r≤1 such that C r^(n-k)≤ε for all k<n. Such a radius exists: there are only
finitely many positive exponents n-k, and each expression tends to zero as r tends
to zero. For n=0 the condition is empty and r=1 suffices. Define
u(x)=r^n v((x-a)/r). It is smooth and compactly supported because r is nonzero.
The chain rule gives u^(k)(x)=r^(n-k) v^(k)((x-a)/r) for k<n, proving the required
uniform bound. In one real dimension this also bounds the norm of the Frechet
derivative. Near a the bump is one, so u(x)=c(x-a)^n/n!. Locality of iterated
derivatives and the monomial derivative formula give u^(k)(a)=0 when k≠n and c
when k=n; this includes k=0 and the case n=0. -/
theorem scalarJetCutoff (a c : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ k : ℕ, iteratedDeriv k u a = if k = n then c else 0) ∧
      ∀ k < n, ∀ x : ℝ, ‖iteratedFDeriv ℝ k u x‖ ≤ ε := by
  classical
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let v : ℝ → ℝ := fun y ↦ (c / (n.factorial : ℝ) * y ^ n) * χ y
  have hv : ContDiff ℝ ∞ v := (contDiff_const.mul (contDiff_id.pow n)).mul χ.contDiff
  have hvc : HasCompactSupport v := χ.hasCompactSupport.mul_left
  have hvj (k : ℕ) : iteratedDeriv k v 0 = if k = n then c else 0 := by
    have he : v =ᶠ[𝓝 0] (fun y ↦ c / (n.factorial : ℝ) * y ^ n) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp [v, show χ y = 1 from hy]
    rw [he.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    by_cases hk : k = n
    · simp [hk, Nat.factorial_ne_zero]
    · simp [hk]
  obtain ⟨C, hC, hbound⟩ := hvc.exists_bound_iteratedFDeriv hv n
  let r : ℝ := min 1 (ε / (C + 1))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hCr : r * C ≤ ε := by
    have h : r * (C + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  let u : ℝ → ℝ := fun x ↦ r ^ n * v (r⁻¹ * (x - a))
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul
    (hv.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have huc : HasCompactSupport u := by
    have h := (hvc.comp_homeomorph (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne'))).comp_homeomorph
      (Homeomorph.addRight (-a))
    have hc : HasCompactSupport (fun x : ℝ ↦ v (r⁻¹ * (x - a))) := by
      simpa only [Function.comp_def, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight,
        ← sub_eq_add_neg] using h
    exact hc.mul_left
  have hd (k : ℕ) (x : ℝ) :
      iteratedDeriv k u x = r ^ n * r⁻¹ ^ k * iteratedDeriv k v (r⁻¹ * (x - a)) := by
    dsimp [u]
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const k (fun y ↦ v (r⁻¹ * y)) a,
      iteratedDeriv_comp_const_mul (hv.of_le (by simp))]
    simp only [mul_assoc]
  refine ⟨u, hu, huc, ?_, ?_⟩
  · intro k
    rw [hd]
    simp only [sub_self, mul_zero, hvj]
    by_cases hk : k = n
    · subst k
      simp [inv_pow, pow_ne_zero n hr.ne']
    · simp [hk]
  · intro k hkn x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd]
    have hpow : r ^ n * r⁻¹ ^ k = r ^ (n - k) := by
      rw [inv_pow, ← pow_sub₀ r hr.ne' hkn.le]
    rw [hpow, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
    have hk : ‖iteratedDeriv k v (r⁻¹ * (x - a))‖ ≤ C := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        hbound k hkn.le (r⁻¹ * (x - a))
    calc
      r ^ (n - k) * ‖iteratedDeriv k v (r⁻¹ * (x - a))‖ ≤ r ^ (n - k) * C :=
        mul_le_mul_of_nonneg_left hk (pow_nonneg hr.le _)
      _ ≤ r * C := mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ n - k by omega)) hC
      _ ≤ ε := hCr

end Hilbert16

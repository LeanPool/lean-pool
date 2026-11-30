/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rescaling a weighted Dulac remainder

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 260–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11_WeightedErrorRescaling`.

The host's corrected forward Dulac estimate controls a remainder and its weighted spatial
derivative. Substituting a shrinking positive section scale gives uniform convergence to
zero of the remainder and its ordinary derivative on a fixed positive compact interval.
This module states that analytic implication using Mathlib's functions, derivatives and
uniform convergence. It introduces no replacement host or convergence predicate.
-/

@[expose] public section

namespace Hilbert16

open Set Filter
open scoped Topology

/-- Rescaling a weighted remainder gives ordinary C¹ decay on a positive compact interval.

Source: the weighted error estimate in §2.4, lines 260–265, and the section rescaling in
the proof of `thm:host`, lines 269–280, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. The complete eight-step agent
expansion is recorded in DAG node `G11_WeightedErrorRescaling`. The hypothesis is the
corrected forward Dulac estimate; this theorem does not invoke the printed reversed map.

All derivatives are in the spatial variable. The scale path only has to tend to zero and
be eventually positive; no parameter differentiability or continuity is assumed. The
fixed open interval `V` supplies ordinary derivatives at the endpoints of `Icc m M`, even
when `m = M`. The two estimates retain the power `η` of the shrinking scale. The exact
maximum `Bη` uses the lower endpoint when `η < 1`. No physical derivative at zero is used.

Natural-language proof:

1. From `0 < m ≤ M`, obtain `M > 0` and `m/2 < m ≤ M < 2*M`. Thus the fixed open
   interval V=(m/2,2M) contains J=[m,M] and lies in the positive half-line. Since
   scale tends to zero, eventually |scale(sigma)|<tStar/(2M). Intersect this event with
   eventual positivity and the C¹/error hypotheses, and choose a positive epsilon
   realizing the intersection on (0,epsilon). For each such sigma write l=scale(sigma).
   Every x in V then satisfies 0<l*x<l*(2M)<tStar, giving the required image inclusion.

2. Freeze sigma. The linear map x↦l*x is C¹ with constant derivative l. Compose it
   with error(sigma), which is C¹ on (0,tStar), using the image inclusion and
   M_C11_ContDiffComposition. This proves E(sigma) is C¹ on V. Because the physical
   interval is open, the ordinary derivative exists at l*x. C08_ScalarChainRule gives
   E(sigma)'(x)=l*error(sigma)'(l*x) at every x in V.

3. For positive l and x, M_G10_PositiveRpowExp and the elementary exp/log identities
   give (l*x)^η=l^η*x^η and x^(η-1)=x^η/x. Indeed log(l*x)=log l+log x,
   exp(a+b)=exp(a)*exp(b), and exp(log x)=x. All these positive-base powers are positive.
   The corresponding Mathlib rewrites are Real.mul_rpow and Real.rpow_sub_one.

4. For x in J put t=l*x. Each nonnegative summand in the weighted error estimate is
   bounded by C*t^η. Thus |E(sigma)(x)|≤C*l^η*x^η. For the derivative, the chain rule
   gives x*|E(sigma)'(x)|=t*|error(sigma)'(t)|≤C*t^η. Divide by the positive x and use
   step 3 to get |E(sigma)'(x)|≤C*l^η*x^(η-1). The scale factor in the chain rule
   cancels the singular factor of the physical derivative; no power of l is lost.
   No division by C occurs, so C=0 is included.

5. Write r=η-1. If r≥0, M_G11_RpowBaseMonoNonneg gives x^r≤M^r for x in J and
   m^r≤M^r, so Bη=M^r, attained at M. If r<0, M_G11_RpowBaseAntitoneNonpos gives
   x^r≤m^r and M^r≤m^r, so Bη=m^r, attained at m. This proves that Bη is in the image
   of J and bounds every element of that image, exactly the `IsGreatest` assertion.
   The case η=1 gives Bη=1, and both arguments allow m=M.

6. Since η>0, M_G11_RpowBaseMonoNonneg also gives x^η≤M^η for x in J. Multiply
   this inequality and x^(η-1)≤Bη by the nonnegative C*l^η. Together with step 4
   these give the four inequalities in the conclusion, including both pointwise
   estimates and their spatially uniform majorants.

7. Apply M_G11_PositivePowerAtZero to the scale limit and η>0 to obtain
   scale(sigma)^η→0. Therefore A(sigma)=C*scale(sigma)^η*M^η and
   D(sigma)=C*scale(sigma)^η*Bη both tend to zero. The multiplying constants are fixed
   and finite; the majorants are nonnegative on the common small-sigma interval.

8. Given any accuracy delta>0, intersect the domain threshold with the events
   |A(sigma)|<delta and |D(sigma)|<delta. Step 6 then bounds |E(sigma)(x)| and
   |E(sigma)'(x)| by quantities smaller than delta for every x in J. Apply
   M_G12_UniformConvergence separately to these value and ordinary derivative errors
   to obtain the two uniform limits to zero. The domain and derivative identities
   already hold on the fixed threshold from steps 1–6.
-/
theorem weighted_error_rescaling (C η tStar m M : ℝ)
    (scale : ℝ → ℝ) (error : ℝ → ℝ → ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hη : 0 < η) (htStar : 0 < tStar) (hC : 0 ≤ C)
    (hscale : Tendsto scale (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsmall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      0 < scale σ ∧ ContDiffOn ℝ 1 (error σ) (Ioo 0 tStar) ∧
      ∀ t ∈ Ioo 0 tStar,
        |error σ t| + t * |deriv (error σ) t| ≤ C * Real.rpow t η) :
    let E : ℝ → ℝ → ℝ := fun σ x ↦ error σ (scale σ * x)
    let V : Set ℝ := Ioo (m / 2) (2 * M)
    let Bη : ℝ := max (Real.rpow m (η - 1)) (Real.rpow M (η - 1))
    IsOpen V ∧ Icc m M ⊆ V ∧ V ⊆ Ioi 0 ∧
    IsGreatest ((fun x : ℝ ↦ Real.rpow x (η - 1)) '' Icc m M) Bη ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ σ ∈ Ioo 0 ε,
      MapsTo (fun x ↦ scale σ * x) V (Ioo 0 tStar) ∧
      ContDiffOn ℝ 1 (E σ) V ∧
      (∀ x ∈ V, deriv (E σ) x = scale σ * deriv (error σ) (scale σ * x)) ∧
      ∀ x ∈ Icc m M,
        |E σ x| ≤ C * Real.rpow (scale σ) η * Real.rpow x η ∧
        C * Real.rpow (scale σ) η * Real.rpow x η ≤
          C * Real.rpow (scale σ) η * Real.rpow M η ∧
        |deriv (E σ) x| ≤ C * Real.rpow (scale σ) η * Real.rpow x (η - 1) ∧
        C * Real.rpow (scale σ) η * Real.rpow x (η - 1) ≤
          C * Real.rpow (scale σ) η * Bη) ∧
    TendstoUniformlyOn E (fun _ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (Icc m M) ∧
    TendstoUniformlyOn (fun σ ↦ deriv (E σ)) (fun _ ↦ (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (Icc m M) := by
  let E : ℝ → ℝ → ℝ := fun σ x ↦ error σ (scale σ * x)
  let V : Set ℝ := Ioo (m / 2) (2 * M)
  let Bη : ℝ := max (Real.rpow m (η - 1)) (Real.rpow M (η - 1))
  have hM : 0 < M := hm.trans_le hmM
  have hJV : Icc m M ⊆ V := by
    intro x hx
    constructor <;> dsimp at * <;> linarith [hx.1, hx.2]
  have hVpos : V ⊆ Ioi 0 := by
    intro x hx
    exact (half_pos hm).trans hx.1
  have hmax : IsGreatest ((fun x : ℝ ↦ Real.rpow x (η - 1)) '' Icc m M) Bη := by
    by_cases hr : 0 ≤ η - 1
    · have hend := Real.rpow_le_rpow hm.le hmM hr
      have hB : Bη = Real.rpow M (η - 1) := max_eq_right hend
      rw [hB]
      refine ⟨⟨M, ⟨hmM, le_rfl⟩, rfl⟩, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact Real.rpow_le_rpow (hm.le.trans hx.1) hx.2 hr
    · have hr' : η - 1 ≤ 0 := le_of_not_ge hr
      have hend := Real.rpow_le_rpow_of_nonpos hm hmM hr'
      have hB : Bη = Real.rpow m (η - 1) := max_eq_left hend
      rw [hB]
      refine ⟨⟨m, ⟨le_rfl, hmM⟩, rfl⟩, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact Real.rpow_le_rpow_of_nonpos hm hx.1 hr'
  have hsizeLimit : Tendsto (fun σ ↦ scale σ * (2 * M))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hscale.mul_const (2 * M)
  have hsize := (tendsto_order.1 hsizeLimit).2 tStar htStar
  have hgood : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      MapsTo (fun x ↦ scale σ * x) V (Ioo 0 tStar) ∧
      ContDiffOn ℝ 1 (E σ) V ∧
      (∀ x ∈ V, deriv (E σ) x = scale σ * deriv (error σ) (scale σ * x)) ∧
      ∀ x ∈ Icc m M,
        |E σ x| ≤ C * Real.rpow (scale σ) η * Real.rpow x η ∧
        C * Real.rpow (scale σ) η * Real.rpow x η ≤
          C * Real.rpow (scale σ) η * Real.rpow M η ∧
        |deriv (E σ) x| ≤ C * Real.rpow (scale σ) η * Real.rpow x (η - 1) ∧
        C * Real.rpow (scale σ) η * Real.rpow x (η - 1) ≤
          C * Real.rpow (scale σ) η * Bη := by
    filter_upwards [hsmall, hsize] with σ hs hsz
    rcases hs with ⟨hσ, hreg, hbound⟩
    have hmaps : MapsTo (fun x ↦ scale σ * x) V (Ioo 0 tStar) := by
      intro x hx
      exact ⟨mul_pos hσ (hVpos hx), (mul_lt_mul_of_pos_left hx.2 hσ).trans hsz⟩
    have hE : ContDiffOn ℝ 1 (E σ) V :=
      hreg.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
    have hderiv : ∀ x ∈ V,
        deriv (E σ) x = scale σ * deriv (error σ) (scale σ * x) := by
      intro x hx
      have he := (hreg.contDiffAt (isOpen_Ioo.mem_nhds (hmaps hx))).differentiableAt_one
      have hl : HasDerivAt (fun y : ℝ ↦ scale σ * y) (scale σ) x := by
        simpa using (hasDerivAt_id x).const_mul (scale σ)
      simpa [E, Function.comp_def, mul_comm] using (he.hasDerivAt.comp x hl).deriv
    refine ⟨hmaps, hE, hderiv, ?_⟩
    intro x hx
    have hxpos : 0 < x := hm.trans_le hx.1
    have htpos : 0 < scale σ * x := mul_pos hσ hxpos
    have hb := hbound (scale σ * x) (hmaps (hJV hx))
    have hpower : Real.rpow (scale σ * x) η =
        Real.rpow (scale σ) η * Real.rpow x η := by
      simp only [Real.rpow_eq_pow]
      rw [Real.rpow_def_of_pos htpos, Real.log_mul hσ.ne' hxpos.ne', add_mul,
        Real.exp_add, ← Real.rpow_def_of_pos hσ, ← Real.rpow_def_of_pos hxpos]
    have hcancel : Real.rpow x (η - 1) * x = Real.rpow x η := by
      calc
        Real.rpow x (η - 1) * x =
            Real.exp (Real.log x * (η - 1)) * Real.exp (Real.log x) := by
          rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hxpos, Real.exp_log hxpos]
        _ = Real.exp (Real.log x * η) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ = Real.rpow x η := (Real.rpow_def_of_pos hxpos η).symm
    have hval : |E σ x| ≤ C * Real.rpow (scale σ) η * Real.rpow x η := by
      dsimp [E]
      calc
        |error σ (scale σ * x)| ≤
            |error σ (scale σ * x)| + (scale σ * x) *
              |deriv (error σ) (scale σ * x)| :=
          le_add_of_nonneg_right (mul_nonneg htpos.le (abs_nonneg _))
        _ ≤ C * Real.rpow (scale σ * x) η := hb
        _ = _ := by
          rw [hpower]
          simp only [Real.rpow_eq_pow, mul_assoc]
    have hweighted : x * |deriv (E σ) x| ≤
        C * Real.rpow (scale σ) η * Real.rpow x η := by
      rw [hderiv x (hJV hx), abs_mul, abs_of_pos hσ]
      calc
        x * (scale σ * |deriv (error σ) (scale σ * x)|) =
            (scale σ * x) * |deriv (error σ) (scale σ * x)| := by ring
        _ ≤ |error σ (scale σ * x)| +
            (scale σ * x) * |deriv (error σ) (scale σ * x)| :=
          le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ C * Real.rpow (scale σ * x) η := hb
        _ = _ := by
          rw [hpower]
          simp only [Real.rpow_eq_pow, mul_assoc]
    have hderivBound : |deriv (E σ) x| ≤
        C * Real.rpow (scale σ) η * Real.rpow x (η - 1) := by
      apply (mul_le_mul_iff_right₀ hxpos).mp
      calc
        x * |deriv (E σ) x| ≤
            C * Real.rpow (scale σ) η * Real.rpow x η := hweighted
        _ = x * (C * Real.rpow (scale σ) η * Real.rpow x (η - 1)) := by
          rw [← hcancel]
          ring
    have hcoeff : 0 ≤ C * Real.rpow (scale σ) η :=
      mul_nonneg hC (Real.rpow_pos_of_pos hσ η).le
    exact ⟨hval, mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hxpos.le hx.2 hη.le) hcoeff, hderivBound,
      mul_le_mul_of_nonneg_left (hmax.2 ⟨x, hx, rfl⟩) hcoeff⟩
  have hpow := hscale.rpow_const_nhds_zero hη
  have hA : Tendsto (fun σ ↦ C * Real.rpow (scale σ) η * Real.rpow M η)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow.const_mul C).mul_const (Real.rpow M η)
  have hD : Tendsto (fun σ ↦ C * Real.rpow (scale σ) η * Bη)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow.const_mul C).mul_const Bη
  refine ⟨isOpen_Ioo, hJV, hVpos, hmax, ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, hεgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgood
    exact ⟨ε, hε, fun σ hσ ↦ hεgood hσ⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hgood, (tendsto_order.1 hA).2 δ hδ] with σ hs hσ
    intro x hx
    simpa only [Real.dist_eq, zero_sub, abs_neg] using
      ((hs.2.2.2 x hx).1.trans (hs.2.2.2 x hx).2.1).trans_lt hσ
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hgood, (tendsto_order.1 hD).2 δ hδ] with σ hs hσ
    intro x hx
    simpa only [Real.dist_eq, zero_sub, abs_neg] using
      ((hs.2.2.2 x hx).2.2.1.trans (hs.2.2.2 x hx).2.2.2).trans_lt hσ

end Hilbert16

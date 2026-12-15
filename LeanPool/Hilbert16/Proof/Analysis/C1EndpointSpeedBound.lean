/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith

/-!
# A common linear bound at both zero endpoints

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
where regular oriented boundary edges are asserted to be complete connections.
DAG node: `G03_C1EndpointSpeedBound`.

The endpoint estimate supplies the upper speed bounds in the reciprocal-clock
argument. It requires C¹ regularity on an open neighborhood of the closed interval
and zero values at both endpoints. The speed may change sign, and its endpoint
derivatives may vanish. One positive constant controls both estimates everywhere
on the closed interval.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A C¹ real function vanishing at both endpoints of the unit interval admits
one positive linear bound in the distance to either endpoint.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213;
DAG node `G03_C1EndpointSpeedBound`. This is the compact derivative estimate in
the separation-of-variables justification of complete regular edge trajectories.

Proof, following the seven steps of the DAG:

1. Write `d = deriv a`. Apply `M_C07_ContDiffOnContinuous` to obtain continuity
   of a on U. Apply `M_C07_ContDiffOnDerivContinuous`, using openness of U, to
   obtain continuity of the ordinary derivative d on U. Restrict both to `[0,1]`.
   This uses the ambient derivative, including at the two interval endpoints.

2. For every r in `[0,1]`, the open set U is a neighborhood of r. Apply
   `M_G14A_ContDiffOnInterior` at order 1 to get C¹ regularity at r, then
   `M_G11E_C1DifferentiableAt` to get differentiability at r. The standard
   conversion `DifferentiableAt.hasDerivAt` supplies `HasDerivAt a (d(r)) r`.
   Thus the mean value theorem has actual derivative witnesses on each smaller
   open interval. No connectedness or global smoothness hypothesis on U is used.

3. The affine map `v ↦ v+1/2` sends `[-1/2,1/2]` into `[0,1]`, so
   `h(v)=d(v+1/2)` is continuous on that symmetric interval. Apply
   `M_G10_CompactContinuousBound` with radius `1/2` to obtain B such that
   `|h(v)| ≤ B` there. Substituting `v=r-1/2` gives `|d(r)| ≤ B` on `[0,1]`.

4. Set `M=max(B,0)+1`. Then `M>0` and `|d(r)| ≤ M` on `[0,1]`. Use this same
   M for every r and for both endpoint estimates. This also covers the zero
   function without requiring a positive derivative bound to be given in advance.

5. Fix `0<r<1`. Restrict continuity to `[0,r]` and the derivative witnesses to
   `(0,r)`. Apply `M_C11_RealMeanValue` with derivative function d. Some x in
   `(0,r)` satisfies `d(x)=(a(r)-a(0))/r=a(r)/r`. Since `r>0`, this gives
   `|a(r)|=r*|d(x)| ≤ r*M=M*r`.

6. Apply `M_C11_RealMeanValue` on `[r,1]` using the same derivative witnesses.
   Some y in `(r,1)` satisfies `d(y)=(a(1)-a(r))/(1-r)=-a(r)/(1-r)`.
   Since `1-r>0`, it follows that `|a(r)|=(1-r)*|d(y)| ≤ (1-r)*M=M*(1-r)`.
   Absolute values remove the sign of a and of the endpoint slopes.

7. At r=0 and r=1, the zero endpoint values give a zero left side in both
   inequalities, while each right side is nonnegative. Handle these cases
   directly without applying the mean value theorem to a degenerate interval.
   Every point of `[0,1]` is either an endpoint or covered by steps 5–6, so the
   same M from step 4 satisfies the entire conclusion.

No positivity hypothesis on a or nonzero endpoint derivative is required.
Higher-order or flat endpoint zeros are allowed. C¹ regularity only on `(0,1)`
would not suffice for the compact derivative bound used here.
-/
theorem c1EndpointSpeedBound (a : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hU_domain : Icc (0 : ℝ) 1 ⊆ U) (ha : ContDiffOn ℝ 1 a U)
    (ha_zero : a 0 = 0) (ha_one : a 1 = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      |a r| ≤ M * r ∧ |a r| ≤ M * (1 - r) := by
  have hac : ContinuousOn a (Icc (0 : ℝ) 1) := ha.continuousOn.mono hU_domain
  have had (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt a (deriv a r) r :=
    (ha.contDiffAt (hU.mem_nhds (hU_domain hr))).differentiableAt_one.hasDerivAt
  have hdc : ContinuousOn (deriv a) (Icc (0 : ℝ) 1) :=
    (ha.continuousOn_deriv_of_isOpen hU le_rfl).mono hU_domain
  have hshift : ContinuousOn (fun v ↦ deriv a (v + 1 / 2))
      (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    apply hdc.comp (continuous_id.add continuous_const).continuousOn
    intro v hv
    change v + (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [hv.1, hv.2]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hshift
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by
    dsimp [M]
    linarith [le_max_right B 0]
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |deriv a r| ≤ M := by
    have hmem : r - 1 / 2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      constructor <;> linarith [hr.1, hr.2]
    have hb : |deriv a r| ≤ B := by
      simpa only [sub_add_cancel, Real.norm_eq_abs] using hB (r - 1 / 2) hmem
    apply hb.trans
    dsimp [M]
    linarith [le_max_left B 0]
  refine ⟨M, hM, ?_⟩
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    simp [ha_zero, hM.le]
  by_cases hr1 : r = 1
  · subst r
    simp [ha_one, hM.le]
  have hrpos : 0 < r := by
    rcases hr.1.eq_or_lt with h | h
    · exact False.elim (hr0 h.symm)
    · exact h
  have hrlt : r < 1 := by
    rcases hr.2.eq_or_lt with h | h
    · exact False.elim (hr1 h)
    · exact h
  constructor
  · obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope a (deriv a) hrpos
      (hac.mono (fun x hx ↦ ⟨hx.1, hx.2.trans hr.2⟩))
      (fun x hx ↦ had x ⟨hx.1.le, hx.2.le.trans hr.2⟩)
    have hvalue : a r = deriv a x * r := by
      rw [ha_zero, sub_zero, sub_zero] at heq
      exact ((eq_div_iff hrpos.ne').mp heq).symm
    rw [hvalue, abs_mul, abs_of_pos hrpos]
    exact mul_le_mul_of_nonneg_right
      (hbound x ⟨hx.1.le, hx.2.le.trans hr.2⟩) hrpos.le
  · obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope a (deriv a) hrlt
      (hac.mono (fun y hy ↦ ⟨hr.1.trans hy.1, hy.2⟩))
      (fun y hy ↦ had y ⟨hr.1.trans hy.1.le, hy.2.le⟩)
    have hvalue : deriv a y * (1 - r) = -a r := by
      apply (eq_div_iff (sub_pos.mpr hrlt).ne').mp
      simpa only [ha_one, zero_sub] using heq
    calc
      |a r| = |deriv a y * (1 - r)| := by rw [hvalue, abs_neg]
      _ = |deriv a y| * (1 - r) := by rw [abs_mul, abs_of_pos (sub_pos.mpr hrlt)]
      _ ≤ M * (1 - r) := mul_le_mul_of_nonneg_right
        (hbound y ⟨hr.1.trans hy.1.le, hy.2.le⟩) (sub_nonneg.mpr hr.2)

end Hilbert16

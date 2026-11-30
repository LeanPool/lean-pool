/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# A fixed scalar bump and its rescalings on the state square

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: G09A2A1_ScaledSquareBump.

This supplies the fixed cutoff used by G09A2A_SmallSmoothCutoff. The manuscript
invokes the stable/unstable manifold theorem without this cutoff construction;
the proof is the explicit agent expansion recorded in the DAG. The state space is
the existing real product with its max norm. Only scalar smooth bump functions
and smooth coordinate projections are used in the construction.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- There is one scalar smooth bump and one positive constant controlling all
positive rescalings of its product on the state plane.

Source: §2.4, proof of `lem:dulac`, lines 265–267, and the eight proof steps of
G09A2A1_ScaledSquareBump. This is an agent expansion of the omitted cutoff argument.

The witnesses `chi` and `C` are chosen before the universal scale `rho`; in
particular, neither can depend on `rho`. The square cutoff is the explicit
let-bound function `w ↦ chi (w.1 / rho) * chi (w.2 / rho)`. Its state norm is
`max |w.1| |w.2|`. The inner plateau and outer vanishing both include their
radius boundaries. The derivative estimate is for the operator norm of the
ambient Fréchet derivative, at every point of the state plane.

Proof:

1. Take the existing scalar `ContDiffBump (0 : ℝ)` with inner radius one and
outer radius two, and let `chi` be its function coercion. The radius inequalities
are `0 < 1 < 2`; the real inner-product bump instance supplies the coercion.
M_G11D_SmoothBump gives global smoothness. Unfolding `ContDiffBump.toFun`, the
field `ContDiffBumpBase.mem_Icc` of the existing base-bump data gives
`0 ≤ chi x ≤ 1` at every real argument. Its two components are also exposed as
`ContDiffBump.nonneg` and `ContDiffBump.le_one`.

2. If `abs(x) ≤ 1`, then `x` lies in the closed inner ball, so
M_G09A2A1_BumpPlateau gives `chi x = 1`. If `2 ≤ abs(x)`, then the outer radius
is at most `dist x 0`, so M_G09A2A1_BumpVanish gives `chi x = 0`.
Both implications include equality, using `dist x 0 = abs(x)` on the real line.

3. Lower the smoothness order to one. M_C01_ContinuousDerivative makes
`deriv chi` continuous, and M_G10_CompactContinuousBound on `[-2,2]` gives a
finite `M0` with `abs(deriv chi x) ≤ M0` there. If `abs(x) > 2`, put
`eta = (abs(x)-2)/2 > 0`. For `abs(y-x) < eta`, the reverse triangle inequality
gives `abs(y) > (abs(x)+2)/2 > 2`, so `chi y = 0`. Thus `chi` is locally the
constant zero function at `x`, and its derivative there is zero. The boundary
points `x = ±2` are already covered by the closed-interval estimate. Set
`M = max 1 M0`, so `1 ≤ M` and `abs(deriv chi x) ≤ M` for all `x`.
Choose `C = 2*M > 0` now, independently of every subsequent scale.

4. Fix `rho > 0`. The maps `L1(u,v) = u/rho` and `L2(u,v) = v/rho` are
continuous real-linear maps, given by `rho⁻¹` times the two projections.
They are smooth, hence so are the two compositions with `chi` and their product
`chiRho`. This uses ordinary smooth composition and multiplication, not any
smoothness assertion about the max norm.

5. Both factors lie in `[0,1]`, so their product lies in `[0,1]`. If
`norm(w) ≤ rho`, then both coordinate absolute values are at most `rho`;
dividing by positive `rho` puts both arguments in `[-1,1]`, so the product is
one. If `2*rho ≤ norm(w)`, at least one coordinate absolute value is at least
`2*rho`; division puts that argument outside the open scalar radius-two ball,
so one factor vanishes. This includes boundary points and corners.

6. For `w=(u,v)` and `h=(h1,h2)`, compose the scalar derivative of `chi`
with the Fréchet derivative of each `Li`, using
`HasDerivAt.comp_hasFDerivAt`, then apply `HasFDerivAt.mul`. This gives the
ambient Fréchet derivative formula
`D chiRho(w)[h] = deriv chi (u/rho)*(h1/rho)*chi(v/rho)
                 + chi(u/rho)*deriv chi (v/rho)*(h2/rho)`.
Every differentiability hypothesis follows from steps 1 and 4. Thus the formula
identifies the full derivative, not merely separately existing partial derivatives.

7. Take absolute values and apply the triangle inequality, the bounds
`abs(chi) ≤ 1` and `abs(deriv chi) ≤ M`, and `abs(hi/rho) = abs(hi)/rho`.
This bounds the result by `(M/rho)*(abs(h1)+abs(h2))`.
Each coordinate absolute value is at most the max norm of `h`, so the bound is
`(2*M/rho)*norm(h) = (C/rho)*norm(h)`. All multipliers are nonnegative.
The argument includes `h=0` directly and never divides by its norm.

8. Apply M_G09A2A1_OperatorNormBound to the continuous linear map
`fderiv ℝ chiRho w`, the nonnegative constant `C/rho`, and the pointwise bound
of step 7. This gives the required operator norm estimate for every `w`.
The arbitrary positive scale was introduced after `chi` and `C`, so the same
witnesses satisfy every scale simultaneously. Combine with steps 1–5.

The scale zero is excluded: Lean's total division would then make the displayed
product constant one, contradicting outer vanishing. There is no restriction that
`rho ≤ 1`, no differentiability assumption on the max norm, and no assertion of
local vanishing at a point exactly on the outer support boundary.
-/
theorem scaledSquareBump :
    ∃ (chi : ℝ → ℝ) (C : ℝ),
      0 < C ∧ ContDiff ℝ ∞ chi ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
      (∀ x, |x| ≤ 1 → chi x = 1) ∧
      (∀ x, 2 ≤ |x| → chi x = 0) ∧
      ∀ rho : ℝ, 0 < rho →
        let chiRho : ℝ × ℝ → ℝ := fun w ↦ chi (w.1 / rho) * chi (w.2 / rho)
        ContDiff ℝ ∞ chiRho ∧
        (∀ w, 0 ≤ chiRho w ∧ chiRho w ≤ 1) ∧
        (∀ w, ‖w‖ ≤ rho → chiRho w = 1) ∧
        (∀ w, 2 * rho ≤ ‖w‖ → chiRho w = 0) ∧
        (∀ w, ‖fderiv ℝ chiRho w‖ ≤ C / rho) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hone (x : ℝ) (hx : |x| ≤ 1) : b x = 1 := by
    apply b.one_of_mem_closedBall
    simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
  have hzero (x : ℝ) (hx : 2 ≤ |x|) : b x = 0 := by
    apply b.zero_of_le_dist
    simpa [b, Real.dist_eq] using hx
  have hdc : Continuous (deriv (b : ℝ → ℝ)) :=
    (show ContDiff ℝ 1 (b : ℝ → ℝ) from b.contDiff).continuous_deriv_one
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      hdc.continuousOn
  let M : ℝ := max 1 M0
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hder (x : ℝ) : ‖deriv (b : ℝ → ℝ) x‖ ≤ M := by
    by_cases hx : |x| ≤ 2
    · exact (hM0 x (abs_le.mp hx)).trans (le_max_right _ _)
    · have hx' : x ∉ tsupport (b : ℝ → ℝ) := by
        rw [b.tsupport_eq]
        simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
      rw [deriv_of_notMem_tsupport hx', norm_zero]
      exact hM.le
  have hbnorm (x : ℝ) : ‖b x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  refine ⟨b, 2 * M, mul_pos (by norm_num) hM, hb, ?_, hone, hzero, ?_⟩
  · exact fun x ↦ ⟨b.nonneg, b.le_one⟩
  intro rho hrho
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hb.comp (contDiff_fst.div_const rho)).mul
      (hb.comp (contDiff_snd.div_const rho))
  · intro w
    refine ⟨mul_nonneg b.nonneg b.nonneg, ?_⟩
    calc
      b (w.1 / rho) * b (w.2 / rho) ≤ 1 * b (w.2 / rho) :=
        mul_le_mul_of_nonneg_right b.le_one b.nonneg
      _ ≤ 1 := by simpa using (b.le_one (x := w.2 / rho))
  · intro w hw
    have h1 : |w.1 / rho| ≤ 1 := by
      rw [abs_div, abs_of_pos hrho, div_le_one₀ hrho]
      exact (show |w.1| ≤ ‖w‖ from norm_fst_le w).trans hw
    have h2 : |w.2 / rho| ≤ 1 := by
      rw [abs_div, abs_of_pos hrho, div_le_one₀ hrho]
      exact (show |w.2| ≤ ‖w‖ from norm_snd_le w).trans hw
    rw [hone _ h1, hone _ h2, one_mul]
  · intro w hw
    have hw' : 2 * rho ≤ |w.1| ∨ 2 * rho ≤ |w.2| := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, le_max_iff] using hw
    rcases hw' with h1 | h2
    · have hx : 2 ≤ |w.1 / rho| := by
        rw [abs_div, abs_of_pos hrho, le_div_iff₀ hrho]
        exact h1
      rw [hzero _ hx, zero_mul]
    · have hx : 2 ≤ |w.2 / rho| := by
        rw [abs_div, abs_of_pos hrho, le_div_iff₀ hrho]
        exact h2
      rw [hzero _ hx, mul_zero]
  · intro w
    let L1 : (ℝ × ℝ) →L[ℝ] ℝ := rho⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
    let L2 : (ℝ × ℝ) →L[ℝ] ℝ := rho⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hbD (x : ℝ) : HasDerivAt (b : ℝ → ℝ) (deriv (b : ℝ → ℝ) x) x :=
      (hb.differentiable (by simp) x).hasDerivAt
    have h1 := (hbD (L1 w)).comp_hasFDerivAt w L1.hasFDerivAt
    have h2 := (hbD (L2 w)).comp_hasFDerivAt w L2.hasFDerivAt
    have heq : (fun z : ℝ × ℝ ↦ b (z.1 / rho) * b (z.2 / rho)) =
        (fun z ↦ b (L1 z) * b (L2 z)) := by
      ext z
      simp [L1, L2, div_eq_mul_inv, mul_comm]
    have hfd := (h1.mul h2).fderiv
    change fderiv ℝ (fun z ↦ b (L1 z) * b (L2 z)) w = _ at hfd
    rw [heq, hfd]
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) hrho.le)
    intro h
    have hL1 : ‖L1 h‖ ≤ ‖h‖ / rho := by
      calc
        ‖L1 h‖ = ‖h.1‖ / rho := by
          simp [L1, Real.norm_eq_abs, abs_of_pos hrho, div_eq_mul_inv, mul_comm]
        _ ≤ ‖h‖ / rho := div_le_div_of_nonneg_right (norm_fst_le h) hrho.le
    have hL2 : ‖L2 h‖ ≤ ‖h‖ / rho := by
      calc
        ‖L2 h‖ = ‖h.2‖ / rho := by
          simp [L2, Real.norm_eq_abs, abs_of_pos hrho, div_eq_mul_inv, mul_comm]
        _ ≤ ‖h‖ / rho := div_le_div_of_nonneg_right (norm_snd_le h) hrho.le
    calc
      _ ≤ ‖b (L1 w)‖ * (‖deriv (b : ℝ → ℝ) (L2 w)‖ * ‖L2 h‖) +
          ‖b (L2 w)‖ * (‖deriv (b : ℝ → ℝ) (L1 w)‖ * ‖L1 h‖) := by
        simpa [Function.comp_def, norm_smul]
          using norm_add_le (b (L1 w) • (deriv (b : ℝ → ℝ) (L2 w) • L2 h))
            (b (L2 w) • (deriv (b : ℝ → ℝ) (L1 w) • L1 h))
      _ ≤ 1 * (M * (‖h‖ / rho)) + 1 * (M * (‖h‖ / rho)) := by
        gcongr <;> first | exact hbnorm _ | exact hder _
      _ = (2 * M / rho) * ‖h‖ := by ring

end Hilbert16

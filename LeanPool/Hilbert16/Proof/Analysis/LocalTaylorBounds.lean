/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Local estimates at a nondegenerate quadratic zero

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 227 and
the proof of `lem:melnikov`, lines 243–251, especially line 250.
DAG node: `G07_LocalTaylorBounds`. See `coord/PROOF_ROUTE.md`, Section 2, item 3.

These estimates supply the local comparisons used in quadratic-zero concentration.
They concern arbitrary real functions on an open neighborhood; the host application
must supply the quadratic zero and the positive local density. The source omits the
local Taylor argument, which is expanded in the theorem's proof description below.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- Near a nondegenerate quadratic zero, the function is comparable to squared distance,
a positive continuous density has positive upper and lower bounds, and a vanishing C¹
multiplier is bounded by a constant times distance. All bounds hold on one closed interval
whose radius is strictly smaller than any prescribed positive cap.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 227 and
lines 243–251, especially line 250; DAG node `G07_LocalTaylorBounds`.
The following agent-written argument expands the local estimates omitted in the source.
No regularity outside `U`, endpoint density control, or parameter uniformity is asserted.

Proof to be formalized in stage 3:

1. Fix `ε > 0`. By `M_C05_ClosedNeighborhood`, choose `[a,b] ⊆ U` that is a
   neighborhood of `p`, so `a < p < b`. Put `r₀ = min (p-a) (b-p) / 2 > 0` and
   `V = (p-r₀,p+r₀)`. This is a convex open neighborhood contained in `U`.
   Restrict the C² and C¹ assumptions to `V`. Its within-neighborhood filter at `p`
   equals the full neighborhood filter. This restriction handles nonconvex `U`.

2. Write `d = deriv (deriv Z) p > 0`. Apply `M_G07_TaylorLittleO` on `V` with
   order two. Expand the finite sum defining the Taylor polynomial. By
   `M_G07_OpenIteratedDeriv`, its within-derivative coefficients at `p` equal the
   ordinary iterated derivatives. Orders zero, one and two are `Z`, `deriv Z` and
   `deriv (deriv Z)`; the factorials are `1,1,2`. Thus the Taylor polynomial is
   `Z(p) + (x-p)*Z'(p) + (d/2)*(x-p)^2`. The two vanishing hypotheses reduce it
   to `(d/2)*(x-p)^2`, and `R_Z(x) = Z(x) - (d/2)*(x-p)^2` is `o((x-p)^2)`
   in the full neighborhood filter of `p`.

3. Unpack this little-o assertion with tolerance `d/4 > 0`. On a neighborhood
   `W_Z` of `p`, `|R_Z(x)| ≤ (d/4)*(x-p)^2`, since real squares are nonnegative.
   Rearranging gives `(d/4)*(x-p)^2 ≤ Z(x) ≤ (3*d/4)*(x-p)^2`.
   Choose `α = d/4` and `β = 3*d/4`, both positive. At `x=p` all terms are zero;
   there is no division by `x-p` and the center need not be excluded.

4. Apply `M_G07_TaylorLittleO` to `Q` on `V` with order one, again converting
   the coefficients by `M_G07_OpenIteratedDeriv`. Since `Q(p)=0`, the remainder
   `R_Q(x) = Q(x) - (x-p)*Q'(p)` is `o(x-p)`. Tolerance one gives a neighborhood
   `W_Q` on which `|R_Q(x)| ≤ |x-p|`. The triangle inequality and the absolute
   value of a product imply `|Q(x)| ≤ (|Q'(p)|+1)*|x-p|`. Set
   `H = |Q'(p)|+1 ≥ 0`. This works on both sides and at the center, including
   when `Q` or `Q'(p)` is zero.

5. Let `m = ρ(p)/2` and `M = 3*ρ(p)/2`. Both are positive. Since `U` is open,
   continuity on `U` gives continuity of `ρ` at `p`. Apply
   `M_C09_StrictInequalityNeighborhood` to the constant `m` and `ρ`, and then
   to `ρ` and the constant `M`. Intersect the resulting neighborhoods to obtain
   `W_ρ` on which `m < ρ(x) < M`. Weakening these inequalities gives the desired
   non-strict bounds. No differentiability of the density is required.

6. The finite intersection `W = V ∩ W_Z ∩ W_Q ∩ W_ρ` is a neighborhood of `p`.
   By `M_C05_ClosedNeighborhood`, choose `[l,r] ⊆ W` with `l < p < r`.
   Set `δ = min ε (min (p-l) (r-p)) / 2`. All three entries are positive,
   so `0 < δ < ε`, `δ < p-l` and `δ < r-p`. If `|x-p| ≤ δ`, then
   `l < x < r`, hence `x ∈ W`. The quadratic, density and multiplier bounds
   therefore hold simultaneously, including at both closed interval endpoints,
   and `[p-δ,p+δ] ⊆ U`. Further positive shrinking preserves every conclusion.
-/
theorem localTaylorBounds
    (p : ℝ) (U : Set ℝ) (hU : IsOpen U) (hp : p ∈ U)
    (Z Q ρ : ℝ → ℝ)
    (hZ : ContDiffOn ℝ 2 Z U) (hQ : ContDiffOn ℝ 1 Q U)
    (hρ : ContinuousOn ρ U)
    (hZ_zero : Z p = 0) (hZ_deriv : deriv Z p = 0)
    (hZ_second : 0 < deriv (deriv Z) p)
    (hQ_zero : Q p = 0) (hρ_pos : 0 < ρ p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ α β m M H : ℝ,
      0 < δ ∧ δ < ε ∧ 0 < α ∧ 0 < β ∧ 0 < m ∧ 0 < M ∧ 0 ≤ H ∧
      Icc (p - δ) (p + δ) ⊆ U ∧
      ∀ x : ℝ, |x - p| ≤ δ →
        α * (x - p) ^ 2 ≤ Z x ∧ Z x ≤ β * (x - p) ^ 2 ∧
        m ≤ ρ x ∧ ρ x ≤ M ∧ |Q x| ≤ H * |x - p| := by
  obtain ⟨a, b, _, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hp)
  have hpv : p ∈ Ioo a b := Icc_mem_nhds_iff.mp hab
  have hVU : Ioo a b ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hcoeff (f : ℝ → ℝ) (n : ℕ) :
      iteratedDerivWithin n f (Ioo a b) p = iteratedDeriv n f p :=
    iteratedDerivWithin_of_isOpen isOpen_Ioo hpv
  have hZpoly (x : ℝ) : taylorWithinEval Z 2 (Ioo a b) p x =
      deriv (deriv Z) p / 2 * (x - p) ^ 2 := by
    simp [show (2 : ℕ) = 1 + 1 from rfl, taylorWithinEval_succ, hcoeff,
      iteratedDeriv_succ, iteratedDeriv_zero, hZ_zero, hZ_deriv, smul_eq_mul]
    ring
  have hQpoly (x : ℝ) : taylorWithinEval Q 1 (Ioo a b) p x =
      (x - p) * deriv Q p := by
    rw [taylorWithinEval_succ Q 0, taylor_within_zero_eval]
    simp [hcoeff, iteratedDeriv_one, hQ_zero, smul_eq_mul]
  have hZlittle := taylor_isLittleO (convex_Ioo a b) hpv (hZ.mono hVU)
  rw [isOpen_Ioo.nhdsWithin_eq hpv] at hZlittle
  have hZbound := hZlittle.def (div_pos hZ_second (by norm_num : (0 : ℝ) < 4))
  simp only [hZpoly, Real.norm_eq_abs, abs_sq] at hZbound
  have hZev : ∀ᶠ x in nhds p,
      deriv (deriv Z) p / 4 * (x - p) ^ 2 ≤ Z x ∧
      Z x ≤ 3 * deriv (deriv Z) p / 4 * (x - p) ^ 2 := by
    filter_upwards [hZbound] with x hx
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    constructor <;> nlinarith
  have hQlittle := taylor_isLittleO (convex_Ioo a b) hpv (hQ.mono hVU)
  rw [isOpen_Ioo.nhdsWithin_eq hpv] at hQlittle
  have hQbound := hQlittle.def (by norm_num : (0 : ℝ) < 1)
  simp only [hQpoly, Real.norm_eq_abs, pow_one, one_mul] at hQbound
  have hQev : ∀ᶠ x in nhds p, |Q x| ≤ (|deriv Q p| + 1) * |x - p| := by
    filter_upwards [hQbound] with x hx
    have htri := abs_add_le (Q x - (x - p) * deriv Q p) ((x - p) * deriv Q p)
    rw [sub_add_cancel, abs_mul] at htri
    nlinarith
  have hρat : ContinuousAt ρ p := hρ.continuousAt (hU.mem_nhds hp)
  have hρlo : ∀ᶠ x in nhds p, ρ p / 2 < ρ x :=
    continuousAt_const.eventually_lt hρat (by linarith)
  have hρhi : ∀ᶠ x in nhds p, ρ x < 3 * ρ p / 2 :=
    hρat.eventually_lt continuousAt_const (by linarith)
  have hall : ∀ᶠ x in nhds p, x ∈ U ∧
      deriv (deriv Z) p / 4 * (x - p) ^ 2 ≤ Z x ∧
      Z x ≤ 3 * deriv (deriv Z) p / 4 * (x - p) ^ 2 ∧
      ρ p / 2 ≤ ρ x ∧ ρ x ≤ 3 * ρ p / 2 ∧
      |Q x| ≤ (|deriv Q p| + 1) * |x - p| := by
    filter_upwards [hU.mem_nhds hp, hZev, hQev, hρlo, hρhi] with x hx hz hq hl hu
    exact ⟨hx, hz.1, hz.2, hl.le, hu.le, hq⟩
  obtain ⟨l, r, _, hlr, hW⟩ := exists_Icc_mem_subset_of_mem_nhds hall
  have hplr : l < p ∧ p < r := Icc_mem_nhds_iff.mp hlr
  let δ := min ε (min (p - l) (r - p)) / 2
  have hmin : 0 < min ε (min (p - l) (r - p)) :=
    lt_min hε (lt_min (sub_pos.mpr hplr.1) (sub_pos.mpr hplr.2))
  have hδpos : 0 < δ := div_pos hmin (by norm_num)
  have hδsmall : δ < min ε (min (p - l) (r - p)) := by dsimp [δ]; linarith
  have hδε : δ < ε := hδsmall.trans_le (min_le_left _ _)
  have hδleft : δ < p - l :=
    hδsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδright : δ < r - p :=
    hδsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmem (x : ℝ) (hx : |x - p| ≤ δ) : x ∈ Icc l r := by
    obtain ⟨hxl, hxr⟩ := abs_le.mp hx
    constructor <;> linarith
  refine ⟨δ, deriv (deriv Z) p / 4, 3 * deriv (deriv Z) p / 4,
    ρ p / 2, 3 * ρ p / 2, |deriv Q p| + 1, hδpos, hδε,
    by linarith, by linarith, by linarith, by linarith,
    by linarith [abs_nonneg (deriv Q p)], ?_, ?_⟩
  · intro x hx
    apply (hW (hmem x ?_)).1
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    exact (hW (hmem x hx)).2

end Hilbert16

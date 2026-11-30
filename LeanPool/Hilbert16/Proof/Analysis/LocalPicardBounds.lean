/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

/-!
# Local Picard solutions with uniform bounds

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_LocalPicardBounds`.

This is the local existence and comparison step used before proving C¹ dependence
on initial data. The proof retains the bundled Picard fixed points, so their range
in a common compact ball is established for the same family whose integral equation
and initial-state bound are asserted. All notions are existing Mathlib notions.
-/

@[expose] public section

open Set Metric
open scoped ContDiff

namespace Hilbert16

/-- A C¹ vector field on a finite-dimensional open domain admits one local family
of solutions confined to a compact ball, with a uniform initial-state estimate.

Source: §2.4, lines 265–267 and 269–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; `coord/PROOF_ROUTE.md`,
Section 2, item 4; the ten proof steps of `G09D_LocalPicardBounds`.
The manuscript omits these analytic details; the proof below expands that omission.

The constants `M,L` are real and explicitly nonnegative. Thus `Real.toNNReal L`
is exactly the field-Lipschitz constant `L`. The operator `fderiv ℝ X z` is the
ordinary Fréchet derivative, justified by C¹ regularity on the open set `Ω`.
The same total map `Φ` occurs in all conclusions. Its values outside `I ×ˢ K`
are unrestricted. The integral equation and comparison include both time endpoints;
the ordinary time derivative is asserted only on `Ioo (-h) h`.

Proof (to be formalized in stage 3):

1. Openness gives `ε>0` with `ball x₀ ε ⊆ Ω`. Set `a=ε/2`; then
   `B=closedBall x₀ a ⊆ Ω`. `M_G09D_FiniteDimensionalProper` supplies properness
   and hence completeness of `E`, and `M_G09_CompactParameterBall` supplies
   compactness of `B` via its general `isCompact_closedBall` declaration.
   `M_C07_ContDiffOnContinuous` gives continuity of `X`. At every point of `Ω`,
   openness converts within-C¹ regularity into ambient C¹ regularity, and
   `M_G11E_C1DifferentiableAt` gives ordinary differentiability.
   `M_G01Q_ContinuousFDerivOn` gives continuity of `DX=fderiv ℝ X` on `Ω`.

2. Apply the general compact norm-bound declaration recorded by
   `M_G10_CompactContinuousBound` to `X` and `DX` on `B`, and replace the two
   resulting real bounds by their maxima with zero. This gives `M,L≥0` and the
   stated norm bounds. The ball is convex by the norm triangle inequality.
   `M_G09A2_ConvexDerivativeBound` therefore gives
   `‖X z-X w‖≤L*‖z-w‖` on `B`, equivalently the displayed Lipschitz predicate.

3. Set `r=a/2` and
   `h=min 1 (min ((a-r)/(2*(M+1))) (1/(4*(L+1))))`.
   Every entry is positive, so `a,r,h>0` and `r<a`. The inequalities
   `M/(M+1)≤1` and `L/(L+1)≤1` give `h*M≤a-r` and `h*L≤1/4<1/2`.
   Put `I=[-h,h]`, `K=closedBall x₀ r`, `q=h*L` and `C=(1-q)⁻¹>0`.
   No division by `M` or `L` is used, so zero bounds are permitted.

4. Construct `IsPicardLindelof` for the autonomous field `f(t,z)=X z`, the
   initial time zero in `I`, state radius `a` and initial-state radius `r`.
   Its four fields are the Lipschitz bound, continuity of the constant time
   slices, the norm bound, and `M*max(h-0,0-(-h))≤a-r`. Mathlib names its speed
   bound `L` and its field-Lipschitz bound `K`; here those slots contain `M` and
   `L`, respectively. By `M_G09D_PicardFixedPoint`, for each `x∈K` choose a
   fixed point `α_x` of `ODE.FunSpace.next` in `ODE.FunSpace` with speed bound `M`.
   This is a single choice of bundled paths, without assumed parameter regularity.

5. For `x∈K` set `Φ(t,x)=α_x.compProj(t)`; for `x∉K` set `Φ(t,x)=x`.
   `M_G09D_PicardRange` gives range in `B` for every real time of each admissible
   initial state. The clamp `c_h(t)=max(-h,min(h,t))` is the identity on `I`
   and is 1-Lipschitz. The `FunSpace` speed bound therefore makes each extended
   path globally continuous and `M`-Lipschitz. `M_G09D_PicardIntegralEquation`
   identifies the fixed-point equation with the actual integral formula in the
   conclusion. At zero the integral vanishes, giving `Φ(0,x)=x`.

6. For fixed `x∈K`, the integrand `u ↦ X(Φ(u,x))` is globally continuous:
   the clamped path is continuous and takes values in `B⊆Ω`, where `X` is
   continuous. This supplies interval integrability and strong measurability
   at each neighborhood filter. The general vector-valued FTC declaration in
   `M_G14_IntegralPrimitiveDerivative` differentiates its primitive. At an
   interior time this primitive plus `x` agrees with `Φ(·,x)` on a neighborhood,
   so its derivative transfers to `Φ` and equals `X(Φ(t,x))`.

7. For `x,w∈K`, let `d(t)=‖Φ(t,x)-Φ(t,w)‖`. The nonempty compact interval `I`
   and `M_C07_CompactMaximum` give `t*∈I` attaining its maximum `D≥0`.
   Subtract the two integral equations; the integrands are continuous, so their
   difference is integrable. For every `u` between zero and `t∈I`, both states
   lie in `B` and the integrand difference has norm at most `L*D`.
   `M_G09D_IntervalIntegralNorm` bounds its integral by `L*D*|t|≤h*L*D`.
   Hence `d(t)≤‖x-w‖+h*L*D`. The absolute interval length covers negative times
   and both endpoints as well as positive times.

8. Evaluate at `t*` and rearrange to obtain `(1-q)*D≤‖x-w‖`.
   Since `1-q>0`, division gives `D≤C*‖x-w‖`; this bounds every `d(t)`.
   The argument applies to the same selected fixed-point paths without any
   assumption about continuity of their selection.

9. For `t,u∈I` and `x,w∈K`, the triangle inequality, step 8 and the time speed
   bound give `‖Φ(t,x)-Φ(u,w)‖≤C*‖x-w‖+M*|t-u|`. This is bounded by
   `(C+M)` times the maximum product distance, so the restriction to `I ×ˢ K`
   is Lipschitz and hence jointly continuous, including its boundary.

10. Return the same `a,r,h,M,L,Φ` from these steps. All clauses hold for this
    single family; none requires an invariant initial ball or a global ODE flow.
    Zero-dimensional spaces, equilibria and zero norm or Lipschitz bounds are
    allowed. No ODE assertion is made at exterior times for the clamped extension.
-/
theorem localPicardBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (X : E → E) (x₀ : E)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω) (hx₀ : x₀ ∈ Ω) :
    ∃ (a r h M L : ℝ) (Φ : ℝ → E → E),
      let B : Set E := closedBall x₀ a
      let K : Set E := closedBall x₀ r
      let I : Set ℝ := Icc (-h) h
      0 < a ∧ 0 < r ∧ 0 < h ∧ 0 ≤ M ∧ 0 ≤ L ∧ r < a ∧
      h * M ≤ a - r ∧ h * L < (1 / 2 : ℝ) ∧
      IsCompact B ∧ B ⊆ Ω ∧
      (∀ z ∈ B, ‖X z‖ ≤ M) ∧
      (∀ z ∈ B, ‖fderiv ℝ X z‖ ≤ L) ∧
      LipschitzOnWith (Real.toNNReal L) X B ∧
      ContinuousOn (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ K) ∧
      (∀ x ∈ K, Φ 0 x = x) ∧
      (∀ t ∈ I, ∀ x ∈ K, Φ t x ∈ B) ∧
      (∀ t ∈ I, ∀ x ∈ K, Φ t x = x + ∫ u in (0 : ℝ)..t, X (Φ u x)) ∧
      (∀ t ∈ Ioo (-h) h, ∀ x ∈ K,
        HasDerivAt (fun u ↦ Φ u x) (X (Φ t x)) t) ∧
      (∀ t ∈ I, ∀ x ∈ K, ∀ w ∈ K,
        ‖Φ t x - Φ t w‖ ≤ (1 - h * L)⁻¹ * ‖x - w‖) := by
  classical
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  have hBΩ : closedBall x₀ a ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  have hcX := hX.continuousOn
  have hcDX := hX.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ a).exists_bound_of_continuousOn
    (hcX.mono hBΩ)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ a).exists_bound_of_continuousOn
    (hcDX.mono hBΩ)
  let M := max M₀ 0
  let L := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  have hbM : ∀ z ∈ closedBall x₀ a, ‖X z‖ ≤ M :=
    fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  have hbL : ∀ z ∈ closedBall x₀ a, ‖fderiv ℝ X z‖ ≤ L :=
    fun z hz ↦ (hL₀ z hz).trans (le_max_left _ _)
  have hdX : ∀ z ∈ closedBall x₀ a, DifferentiableAt ℝ X z := by
    intro z hz
    exact ((hX z (hBΩ hz)).contDiffAt (hΩ.mem_nhds (hBΩ hz))).differentiableAt_one
  have hLip : LipschitzOnWith (Real.toNNReal L) X (closedBall x₀ a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simp only [dist_eq_norm, Real.coe_toNNReal _ hL]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdX hbL (convex_closedBall x₀ a) hw hz
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hra : r < a := half_lt_self ha
  let h := min 1 (min ((a - r) / (2 * (M + 1))) (1 / (4 * (L + 1))))
  have hh : 0 < h := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hhM : h * M ≤ a - r := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp
      (show h ≤ (a - r) / (2 * (M + 1)) from
        (min_le_right _ _).trans (min_le_left _ _))
    change h * (2 * (M + 1)) ≤ a - r at ht
    nlinarith
  have hhL : h * L < (1 / 2 : ℝ) := by
    have ht := (le_div_iff₀ (by positivity : 0 < 4 * (L + 1))).mp
      (show h ≤ 1 / (4 * (L + 1)) from
        (min_le_right _ _).trans (min_le_right _ _))
    change h * (4 * (L + 1)) ≤ 1 at ht
    nlinarith
  let I := Icc (-h) h
  let K := closedBall x₀ r
  have hzero : (0 : ℝ) ∈ I := ⟨by linarith, hh.le⟩
  let t₀ : I := ⟨0, hzero⟩
  let an : NNReal := ⟨a, ha.le⟩
  let rn : NNReal := ⟨r, hr.le⟩
  let Mn : NNReal := ⟨M, hM⟩
  have htime : (Mn : ℝ) * max (h - t₀) (t₀ - (-h)) ≤ (an : ℝ) - rn := by
    change M * max (h - 0) (0 - (-h)) ≤ a - r
    simpa only [sub_zero, zero_sub, neg_neg, max_self, mul_comm] using hhM
  have hp : IsPicardLindelof (fun _ ↦ X) t₀ x₀ an rn Mn (Real.toNNReal L) :=
    IsPicardLindelof.of_time_independent hbM hLip htime
  choose α hα using (fun x : K ↦ ODE.FunSpace.exists_isFixedPt_next hp x.property)
  let Φ : ℝ → E → E := fun t x ↦ if hx : x ∈ K then (α ⟨x, hx⟩).compProj t else x
  have hΦ (x : E) (hx : x ∈ K) : (fun t ↦ Φ t x) = (α ⟨x, hx⟩).compProj := by
    funext t
    simp [Φ, hx]
  have hcΦ (x : E) (hx : x ∈ K) : Continuous (fun t ↦ Φ t x) := by
    rw [hΦ x hx]
    exact ODE.FunSpace.continuous_compProj _
  have hΦB (t : ℝ) (x : E) (hx : x ∈ K) : Φ t x ∈ closedBall x₀ a := by
    change (fun u ↦ Φ u x) t ∈ _
    rw [hΦ x hx]
    exact (α ⟨x, hx⟩).compProj_mem_closedBall htime
  have heq (t : ℝ) (ht : t ∈ I) (x : E) (hx : x ∈ K) :
      Φ t x = x + ∫ u in (0 : ℝ)..t, X (Φ u x) := by
    simp only [Φ, dite_eq_left hx]
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact (ODE.FunSpace.isFixedPt_next_iff hp hx).mp (hα ⟨x, hx⟩) ⟨t, ht⟩
  have hcInt (x : E) (hx : x ∈ K) : Continuous (fun t ↦ X (Φ t x)) :=
    hcX.comp_continuous (hcΦ x hx) (fun t ↦ hBΩ (hΦB t x hx))
  have hderiv (t : ℝ) (ht : t ∈ Ioo (-h) h) (x : E) (hx : x ∈ K) :
      HasDerivAt (fun u ↦ Φ u x) (X (Φ t x)) t := by
    have hd := (intervalIntegral.integral_hasDerivAt_right
      ((hcInt x hx).intervalIntegrable 0 t)
      (hcInt x hx).stronglyMeasurable.stronglyMeasurableAtFilter
      (hcInt x hx).continuousAt).const_add x
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact heq u ⟨hu.1.le, hu.2.le⟩ x hx
  have hcomp : ∀ t ∈ I, ∀ x ∈ K, ∀ w ∈ K,
      ‖Φ t x - Φ t w‖ ≤ (1 - h * L)⁻¹ * ‖x - w‖ := by
    intro t ht x hx w hw
    obtain ⟨tmax, htmax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩
      (((hcΦ x hx).sub (hcΦ w hw)).norm.continuousOn)
    let D := ‖Φ tmax x - Φ tmax w‖
    have hD : 0 ≤ D := norm_nonneg _
    have hbound (s : ℝ) (hs : s ∈ I) :
        ‖Φ s x - Φ s w‖ ≤ ‖x - w‖ + h * L * D := by
      have hint : ‖∫ u in (0 : ℝ)..s, (X (Φ u x) - X (Φ u w))‖ ≤ L * D * |s| := by
        simpa only [sub_zero] using
          (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
            (C := L * D) (fun u hu ↦ by
              have huI : u ∈ I :=
                (uIcc_subset_Icc hzero hs) (uIoc_subset_uIcc hu)
              calc
                ‖X (Φ u x) - X (Φ u w)‖ ≤ L * ‖Φ u x - Φ u w‖ := by
                  simpa only [Real.coe_toNNReal _ hL] using
                    hLip.norm_sub_le (hΦB u x hx) (hΦB u w hw)
                _ ≤ L * D := mul_le_mul_of_nonneg_left (hmax huI) hL))
      calc
        ‖Φ s x - Φ s w‖ =
            ‖(x - w) + ∫ u in (0 : ℝ)..s, (X (Φ u x) - X (Φ u w))‖ := by
          rw [heq s hs x hx, heq s hs w hw,
            intervalIntegral.integral_sub ((hcInt x hx).intervalIntegrable 0 s)
              ((hcInt w hw).intervalIntegrable 0 s)]
          congr 1
          abel
        _ ≤ ‖x - w‖ + ‖∫ u in (0 : ℝ)..s, (X (Φ u x) - X (Φ u w))‖ := norm_add_le _ _
        _ ≤ ‖x - w‖ + L * D * |s| := add_le_add le_rfl hint
        _ ≤ ‖x - w‖ + h * L * D := by
          have habs : |s| ≤ h := abs_le.mpr hs
          nlinarith [mul_nonneg hL hD]
    have hpos : 0 < 1 - h * L := by linarith
    have hmaxbound : D ≤ (1 - h * L)⁻¹ * ‖x - w‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hpos]
      have hm := hbound tmax htmax
      change D ≤ ‖x - w‖ + h * L * D at hm
      nlinarith
    exact (hmax ht).trans hmaxbound
  have hjoint : ContinuousOn (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ K) := by
    have hpos : 0 < 1 - h * L := by linarith
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _
      (Real.toNNReal ((1 - h * L)⁻¹))
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx w hw
      simpa only [dist_eq_norm, Real.coe_toNNReal _ (by positivity : 0 ≤ (1 - h * L)⁻¹)]
        using hcomp t ht x hx w hw
    · intro x hx
      exact (hcΦ x hx).continuousOn
  refine ⟨a, r, h, M, L, Φ, ha, hr, hh, hM, hL, hra, hhM, hhL,
    isCompact_closedBall x₀ a, hBΩ, hbM, hbL, hLip, hjoint, ?_, ?_, heq, hderiv, hcomp⟩
  · intro x hx
    simpa using heq 0 hzero x hx
  · intro t ht x hx
    exact hΦB t x hx

end Hilbert16

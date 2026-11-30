/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScaledSquareBump
public import LeanPool.Hilbert16.Proof.Analysis.UniformStateJetSmallness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# A smooth cutoff with arbitrarily small state Lipschitz constant

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: G09A2A_SmallSmoothCutoff.

This is the cutoff of the zero-first-jet remainder used in the parameter-dependent
Lyapunov–Perron construction. The manuscript invokes the stable/unstable manifold
theorem without this analytic construction; the proof below is the explicit agent
expansion recorded by the DAG. The linear saddle part is not cut off.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- A jointly smooth remainder with zero state value and derivative at zero admits
a compactly supported state cutoff with any prescribed positive Lipschitz bound.

Source: §2.4, proof of `lem:dulac`, lines 265–267, and the nine proof steps of
G09A2A_SmallSmoothCutoff. This is an agent expansion of the omitted cutoff argument.

The norm on `ℝ × ℝ` is the max norm. `V` is the parameter neighborhood with compact
closure; the larger open `W ⊆ U` witnesses joint smoothness on a neighborhood of
`closure V ×ˢ univ`. The support bound holds for every parameter, while agreement
with `N`, the zero jets, and all uniform bounds are asserted on `closure V`.
The input `N` is total but is required to be smooth only on the open set `Ω`.

The bound on the joint `n`th iterated derivative includes every mixed parameter/state
derivative of total order `n`, by restricting its slots to the coordinate injections.
For each order there is a separate finite bound, on the same `V` and with the same
`rho`. The last clause concerns pure parameter derivatives of `p ↦ R p 0`, including
order zero. No vanishing of higher pure state derivatives is asserted.

Proof:

1. G09A2A1_ScaledSquareBump supplies a scalar smooth bump `chi`, taking values in
`[0,1]`, equal to one on `[-1,1]` and zero when `abs(x) ≥ 2`, and a constant `C > 0`.
For every positive scale, `chi_rho(u,v) = chi(u/rho)*chi(v/rho)` equals one on the
closed max-norm `rho` ball, vanishes outside the open `2*rho` ball, and satisfies
`norm(D chi_rho) ≤ C/rho`. The same `C` works for every scale. Fix this bump first,
then put `epsilon = ell/(1+2*C) > 0`.

2. Finite-dimensional `Q` is locally compact. Apply M_G11_CompactBetween to
`{p₀} ⊆ U`, obtaining a compact `L ⊆ U` with `p₀ ∈ interior L`. Set `V = interior L`
and `K = closure V`. Since compact `L` is closed, `K ⊆ L`, so `K` is compact and
contained in `U`. This construction also applies to a zero-dimensional parameter
space.

3. Apply G09A2A2_UniformStateJetSmallness to `K`, the open smooth domain `Ω`, and
`epsilon`. Joint smoothness implies the required joint C1 regularity. The zero
state derivative on the compact zero section gives an open parameter neighborhood
`W` of `K` and `delta > 0` with `W ×ˢ closedBall 0 delta ⊆ Ω`, state derivative
norm less than `epsilon` there, and `norm(N p w) ≤ epsilon*norm(w)` for `p ∈ K`
and `norm(w) ≤ delta`. The last estimate is the mean value bound along the segment
from zero to `w`, using `N p 0 = 0`. Intersect `W` with `U` and take `rho = delta/4`.
Thus `0 < rho` and `2*rho < delta`.

4. Define the total function `R p w = chi_rho(w) • N p w`. For `p ∈ W` and
`norm(w) < delta`, this product is jointly smooth near `(p,w)` because that point
lies in open `Ω`. If `norm(w) > 2*rho`, a whole state neighborhood lies outside the
support, so the total product is identically zero on a joint neighborhood,
independently of the regularity of `N` there. These two open conditions cover the
whole state plane because `2*rho < delta`. By locality, `R` is jointly smooth on
`W ×ˢ univ`. At `norm(w) = 2*rho`, use the first condition; do not claim local
vanishing at the support boundary.

5. The bump plateau and support give the stated agreement and vanishing, including
both radius boundaries. For every `p ∈ W`, the state functions `R p` and `N p`
agree near zero, hence their values and first state derivatives agree there and
are zero. Moreover `p ↦ R p 0` is identically zero on the open set `W`, so all its
iterated parameter derivatives vanish at every point of `W`, in particular on `K`.
The openness of `W`, not just equality on the compact `K`, justifies this conclusion.

6. Fix `p ∈ K`. On the closed `2*rho` ball, the product rule yields
`norm(D_w R) ≤ abs(chi_rho)*norm(D_w N) + norm(D chi_rho)*norm(N)`.
The bound is at most `epsilon + (C/rho)*epsilon*(2*rho) = ell`.
This includes the derivative of the cutoff and includes the support boundary,
which lies strictly inside the original smooth domain. Outside that closed ball,
`R p` is locally zero, so its derivative is zero. This proves the global state
derivative bound.

7. For `p ∈ K`, `R p` is differentiable everywhere by joint smoothness on
`W ×ˢ univ`. Apply M_G09A2_ConvexDerivativeBound to the convex whole plane and the
bound from step 6. This gives `norm(R p y - R p x) ≤ ell*norm(y-x)` for all `x,y`,
which is `LipschitzWith ⟨ell, hell.le⟩ (R p)`.

8. Fix a finite order `n`. Joint smoothness on an open set makes the joint iterated
derivative continuous there. The set `K ×ˢ closedBall 0 (2*rho)` is compact and
contained in the smooth domain. Apply the general compact-source theorem
`IsCompact.exists_bound_of_continuousOn` recorded by M_G10_CompactContinuousBound
to this derivative, and enlarge its finite norm bound to be nonnegative.
Outside that closed state ball, the joint map is locally zero; locality of iterated
derivatives makes them zero there. The bound thus holds on `K ×ˢ univ`.
Order zero bounds `R` itself. No domain is shrunk as the order changes.

9. The fixed parameter and state injections into the product have operator norm
at most one. Iterated chain rules identify mixed derivatives with restrictions of
the joint multilinear derivative to these injections. Its operator norm therefore
bounds every such mixed derivative. Combine steps 2–8 for the asserted witnesses.

The zero remainder permits the zero cutoff. The zero first state derivative is
essential: the identity remainder cannot agree near zero with a map having state
derivative norm less than one. Only `rho > 0` and `ell > 0` are asserted; there is
no bound uniform over derivative orders or as `rho` tends to zero.
-/
theorem smallSmoothCutoff
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (p₀ : Q) (hp₀ : p₀ ∈ U)
    (Ω : Set (Q × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ U, (p, (0 : ℝ × ℝ)) ∈ Ω)
    (N : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hN : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ N z.1 z.2) Ω)
    (hNzero : ∀ p ∈ U, N p 0 = 0)
    (hNderiv : ∀ p ∈ U, fderiv ℝ (N p) 0 = 0)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ (V W : Set Q) (rho : ℝ) (R : Q → (ℝ × ℝ) → (ℝ × ℝ)),
      IsOpen V ∧ p₀ ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ W ∧ IsOpen W ∧ W ⊆ U ∧ 0 < rho ∧
      ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (W ×ˢ univ) ∧
      (∀ p ∈ closure V, ∀ w, ‖w‖ ≤ rho → R p w = N p w) ∧
      (∀ p w, 2 * rho ≤ ‖w‖ → R p w = 0) ∧
      (∀ p ∈ closure V, R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0) ∧
      (∀ p ∈ closure V, ∀ w, ‖fderiv ℝ (R p) w‖ ≤ ell) ∧
      (∀ p ∈ closure V, LipschitzWith ⟨ell, hell.le⟩ (R p)) ∧
      (∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closure V, ∀ w,
        ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M) ∧
      (∀ p ∈ closure V, ∀ n : ℕ, iteratedFDeriv ℝ n (fun q ↦ R q 0) p = 0) := by
  obtain ⟨chi, C, hC, _, _, _, _, hbump⟩ := scaledSquareBump
  let ε : ℝ := ell / (1 + 2 * C)
  have hden : 0 < 1 + 2 * C := by positivity
  have hε : 0 < ε := div_pos hell hden
  obtain ⟨L, hL, hpL, hLU⟩ :=
    exists_compact_between (isCompact_singleton (x := p₀)) hU (singleton_subset_iff.mpr hp₀)
  let V := interior L
  have hVL : closure V ⊆ L := closure_minimal interior_subset hL.isClosed
  have hK : IsCompact (closure V) := hL.of_isClosed_subset isClosed_closure hVL
  have hKU : closure V ⊆ U := hVL.trans hLU
  obtain ⟨W₀, δ, hW₀, hKW₀, hδ, htube, hsmall, hvalue⟩ :=
    uniformStateJetSmallness (closure V) hK Ω hΩ
      (fun p hp ↦ hzero_mem p (hKU hp)) N (hN.of_le (by simp))
      (fun p hp ↦ hNzero p (hKU hp)) (fun p hp ↦ hNderiv p (hKU hp)) ε hε
  let W := W₀ ∩ U
  have hW : IsOpen W := hW₀.inter hU
  have hKW : closure V ⊆ W := fun p hp ↦ ⟨hKW₀ hp, hKU hp⟩
  let rho := δ / 4
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hrδ : 2 * rho < δ := by dsimp [rho]; linarith
  let b : (ℝ × ℝ) → ℝ := fun w ↦ chi (w.1 / rho) * chi (w.2 / rho)
  obtain ⟨hb, hbval, hbone, hbzero, hbder⟩ := hbump rho hrho
  change ContDiff ℝ ∞ b at hb
  change ∀ w, 0 ≤ b w ∧ b w ≤ 1 at hbval
  change ∀ w, ‖w‖ ≤ rho → b w = 1 at hbone
  change ∀ w, 2 * rho ≤ ‖w‖ → b w = 0 at hbzero
  change ∀ w, ‖fderiv ℝ b w‖ ≤ C / rho at hbder
  let R : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun p w ↦ b w • N p w
  have hRagree (p : Q) (w : ℝ × ℝ) (hw : ‖w‖ ≤ rho) : R p w = N p w := by
    change b w • N p w = N p w
    rw [hbone w hw, one_smul]
  have hRzero (p : Q) (w : ℝ × ℝ) (hw : 2 * rho ≤ ‖w‖) : R p w = 0 := by
    change b w • N p w = 0
    rw [hbzero w hw, zero_smul]
  have hloczero (p : Q) (w : ℝ × ℝ) (hw : 2 * rho < ‖w‖) :
      (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) =ᶠ[𝓝 (p, w)] (fun _ ↦ 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hw] with z hz
    exact hRzero z.1 z.2 hz.le
  have hRAt (p : Q) (hp : p ∈ W) (w : ℝ × ℝ) :
      ContDiffAt ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w) := by
    by_cases hw : ‖w‖ ≤ 2 * rho
    · have hz : (p, w) ∈ Ω := htube ⟨hp.1, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hw.trans hrδ.le⟩
      exact (hb.contDiffAt.comp (p, w) contDiffAt_snd).smul
        (hN.contDiffAt (hΩ.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hloczero p w (lt_of_not_ge hw))
  have hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (W ×ˢ univ) :=
    fun z hz ↦ (hRAt z.1 hz.1 z.2).contDiffWithinAt
  have hRstate (p : Q) (hp : p ∈ W) (w : ℝ × ℝ) : ContDiffAt ℝ ∞ (R p) w :=
    (hRAt p hp w).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hzerojet (p : Q) (hp : p ∈ W) : R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0 := by
    have heq : R p =ᶠ[𝓝 0] N p := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hrho] with w hw
      exact hRagree p w (le_of_lt (by
        simpa only [Metric.mem_ball, dist_zero_right] using hw))
    exact ⟨(hRagree p 0 (by simpa using hrho.le)).trans (hNzero p hp.2),
      heq.fderiv_eq.trans (hNderiv p hp.2)⟩
  have hder (p : Q) (hp : p ∈ closure V) (w : ℝ × ℝ) :
      ‖fderiv ℝ (R p) w‖ ≤ ell := by
    by_cases hw : ‖w‖ ≤ 2 * rho
    · have hwδ : ‖w‖ ≤ δ := hw.trans hrδ.le
      have hz : (p, w) ∈ Ω := htube ⟨hKW₀ hp, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hwδ⟩
      have hNd : DifferentiableAt ℝ (N p) w :=
        ((hN.contDiffAt (hΩ.mem_nhds hz)).comp w
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hbnorm : ‖b w‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbval w).1]
        exact (hbval w).2
      have hNb : ‖N p w‖ ≤ ε * (2 * rho) :=
        (hvalue p hp w hwδ).trans (mul_le_mul_of_nonneg_left hw hε.le)
      change ‖fderiv ℝ (fun w ↦ b w • N p w) w‖ ≤ ell
      rw [fderiv_fun_smul (hb.differentiable (by simp) w) hNd]
      calc
        _ ≤ ‖b w • fderiv ℝ (N p) w‖ + ‖(fderiv ℝ b w).smulRight (N p w)‖ :=
          norm_add_le _ _
        _ = ‖b w‖ * ‖fderiv ℝ (N p) w‖ + ‖fderiv ℝ b w‖ * ‖N p w‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * ε + (C / rho) * (ε * (2 * rho)) := by
          exact add_le_add
            (mul_le_mul hbnorm (hsmall p (hKW₀ hp) w hwδ).le (norm_nonneg _) zero_le_one)
            (mul_le_mul (hbder w) hNb (norm_nonneg _) (div_nonneg hC.le hrho.le))
        _ = ell := by dsimp [ε]; field_simp
    · have heq : R p =ᶠ[𝓝 w] (fun _ ↦ 0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (lt_of_not_ge hw)] with z hz
        exact hRzero p z hz.le
      simpa only [heq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero] using hell.le
  refine ⟨V, W, rho, R, isOpen_interior, hpL (mem_singleton p₀), hK, hKW,
    hW, inter_subset_right, hrho, hR, ?_, hRzero, ?_, hder, ?_, ?_, ?_⟩
  · exact fun p _ w hw ↦ hRagree p w hw
  · exact fun p hp ↦ hzerojet p (hKW hp)
  · intro p hp
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hRstate p (hKW hp) w).differentiableAt (by simp))
      (fun w _ ↦ hder p hp w) convex_univ (mem_univ y) (mem_univ x)
  · intro n
    have hc : ContinuousOn
        (iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2))
        (closure V ×ˢ Metric.closedBall (0 : ℝ × ℝ) (2 * rho)) := by
      intro z hz
      exact ((hRAt z.1 (hKW hz.1) z.2).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨M, hM⟩ :=
      (hK.prod (isCompact_closedBall (0 : ℝ × ℝ) (2 * rho))).exists_bound_of_continuousOn hc
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro p hp w
    by_cases hw : ‖w‖ ≤ 2 * rho
    · exact (hM (p, w) ⟨hp, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩).trans (le_max_right _ _)
    · have heq := ((hloczero p w (lt_of_not_ge hw)).iteratedFDeriv ℝ n).eq_of_nhds
      rw [heq, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact le_max_left _ _
  · intro p hp n
    have heq : (fun q ↦ R q 0) =ᶠ[𝓝 p] (fun _ ↦ 0) := by
      filter_upwards [hW.mem_nhds (hKW hp)] with q hq
      exact (hzerojet q hq).1
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
      (heq.iteratedFDeriv ℝ n).eq_of_nhds

end Hilbert16

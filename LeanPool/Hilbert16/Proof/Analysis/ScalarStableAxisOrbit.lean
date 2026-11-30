/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.BoundedLipschitzForwardCurve
public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue

/-! # The positive half-orbit of a scalar stable axis

Source: corrected §2.4, lines 265–267, factorized stable-axis equation.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16

/-- A uniformly positive scalar coefficient gives a complete positive stable tail.
Source: corrected §2.4, lines 265–267. Clip the state to [0,u] to obtain a bounded
globally Lipschitz field. Its forward solution is nonincreasing. It cannot cross
zero, since after a first zero the clipped field vanishes. Thus clipping is inactive
on the solution. A compact upper bound M for A and exponential comparison yield
u exp(-Mt) ≤ a(t) ≤ u exp(-ct). The lower bound gives strict positivity and the
upper bound gives convergence to zero. No rate uniformity outside [0,u] is needed. -/
theorem scalarStableAxisOrbit (A : ℝ → ℝ) (u c : ℝ)
    (hu : 0 < u) (hc : 0 < c)
    (hA : ContDiffOn ℝ 1 A (Ioo (-3 * u) (3 * u)))
    (hspeed : ∀ x ∈ Icc (0 : ℝ) u, c ≤ A x) :
    ∃ a : ℝ → ℝ, a 0 = u ∧
      IsIntegralCurveOn a (fun _ x ↦ -x * A x) (Ici 0) ∧
      (∀ t ≥ 0, a t ∈ Ioc (0 : ℝ) u ∧ a t ≤ u * Real.exp (-c * t)) ∧
      Tendsto a atTop (𝓝 0) := by
  let X : ℝ → ℝ := fun x ↦ -x * A x
  let P : ℝ → ℝ := fun x ↦ min (max x 0) u
  have hsub : Icc (0 : ℝ) u ⊆ Ioo (-3 * u) (3 * u) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hX : ContDiffOn ℝ 1 X (Ioo (-3 * u) (3 * u)) :=
    contDiffOn_id.neg.mul hA
  have hP (x : ℝ) : P x ∈ Icc (0 : ℝ) u :=
    ⟨le_min (le_max_right _ _) hu.le, min_le_right _ _⟩
  have hPid (x : ℝ) (hx : x ∈ Icc (0 : ℝ) u) : P x = x := by
    dsimp [P]
    rw [max_eq_left hx.1, min_eq_left hx.2]
  have hPlip : LipschitzWith 1 P :=
    (LipschitzWith.id.max_const 0).min_const u
  have hloc : LocallyLipschitzOn (Icc (0 : ℝ) u) X := by
    intro x hx
    obtain ⟨K, U, hU, hK⟩ :=
      (hX.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hclip : LipschitzWith K (X ∘ P) := by
    simpa using hK.comp (hPlip.lipschitzOnWith (s := univ)) (fun x _ ↦ hP x)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hX.continuousOn.mono hsub)
  obtain ⟨a, ha0, ha⟩ := boundedLipschitzForwardCurve (X ∘ P) K
    ⟨max L 0, le_max_right _ _⟩ hclip
    (fun x ↦ (hL (P x) (hP x)).trans (le_max_left _ _)) u
  have hcont : ContinuousOn a (Ici 0) := ha.continuousOn
  have hmono : AntitoneOn a (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (ha t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hP (a t)).1)
      (hc.le.trans (hspeed _ (hP (a t))))
  have hupper (t : ℝ) (ht : 0 ≤ t) : a t ≤ u := by
    simpa only [ha0] using hmono self_mem_Ici ht ht
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ a t := by
    by_contra hn
    have hn' : a t < 0 := lt_of_not_ge hn
    obtain ⟨s, hs, hszero⟩ := intermediate_value_Icc' ht
      (hcont.mono Icc_subset_Ici_self)
      (show (0 : ℝ) ∈ Icc (a t) (a 0) from ⟨hn'.le, by rw [ha0]; exact hu.le⟩)
    have hsub' : Icc s t ⊆ Ici (0 : ℝ) := fun _ hr ↦ hs.1.trans hr.1
    have hinc : MonotoneOn a (Icc s t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) (hcont.mono hsub')
        (fun r hr ↦ (ha r (hsub' (interior_subset hr))).mono
          (interior_subset.trans hsub'))
      intro r hr
      have hr' := interior_subset hr
      have hneg : a r ≤ 0 := by
        rw [← hszero]
        exact hmono hs.1 (hsub' hr') hr'.1
      simp [X, P, max_eq_right hneg, min_eq_left hu.le]
    have := hinc ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
    linarith
  have hmem (t : ℝ) (ht : 0 ≤ t) : a t ∈ Icc (0 : ℝ) u :=
    ⟨hnonneg t ht, hupper t ht⟩
  have hode : IsIntegralCurveOn a (fun _ x ↦ -x * A x) (Ici 0) := by
    intro t ht
    simpa only [Function.comp_apply, hPid _ (hmem t ht)] using ha t ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn.mono hsub)
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      u * Real.exp (-M * t) ≤ a t ∧ a t ≤ u * Real.exp (-c * t) := by
    have hd (r : ℝ) (hr : r ∈ Icc 0 t) :=
      (hode r hr.1).mono (show Icc (0 : ℝ) t ⊆ Ici 0 from Icc_subset_Ici_self)
    have hl := scalarExponentialComparison (K := -M) ht (fun r hr ↦ (hd r hr).neg)
      (fun r hr ↦ show -(-a r * A (a r)) ≤ -M * -a r by
        have hm : A (a r) ≤ M := (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using hM (a r) (hmem r hr.1))
        have := mul_le_mul_of_nonneg_left hm (hnonneg r hr.1)
        nlinarith)
    have hh := scalarExponentialComparison (K := -c) ht hd
      (fun r hr ↦ show -a r * A (a r) ≤ -c * a r by
        have := mul_le_mul_of_nonneg_left (hspeed _ (hmem r hr.1)) (hnonneg r hr.1)
        nlinarith)
    simp only [Pi.neg_apply, ha0, neg_mul] at hl hh ⊢
    exact ⟨by linarith, hh⟩
  refine ⟨a, ha0, hode, ?_, ?_⟩
  · intro t ht
    exact ⟨⟨(mul_pos hu (Real.exp_pos _)).trans_le (hbound t ht).1, hupper t ht⟩,
      (hbound t ht).2⟩
  · apply squeeze_zero' ((eventually_ge_atTop 0).mono (fun t ht ↦ hnonneg t ht))
      ((eventually_ge_atTop 0).mono (fun t ht ↦ (hbound t ht).2))
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa using hexp.const_mul u

end Hilbert16

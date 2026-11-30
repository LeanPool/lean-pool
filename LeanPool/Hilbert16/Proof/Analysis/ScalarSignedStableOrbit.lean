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

/-! # Signed scalar stable half-orbits on an open interval -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16

/-- Every signed initial value in a smooth inward-pointing scalar interval has a
complete forward orbit, with ordinary derivatives even at zero.
Source: corrected §2.4, lines 265–267, expanding the scalar axis step of G09A8.
For positive data clip the field to [0,a], use bounded Lipschitz existence, and use
monotonicity and the intermediate value theorem to keep the solution in [0,a].
Exponential comparison gives decay. Reflect the state for negative data and use the
constant orbit at zero. Finally extend the curve to negative times by the line with
slope -a*A(a). Its left derivative matches the right derivative at zero; the union
of the two one-sided derivative statements is the ordinary derivative. No equation
is required at negative times. The smoothness domain need only contain [0,a]. -/
theorem scalarSignedStableOrbit (A : ℝ → ℝ) (r c a : ℝ)
    (hr : 0 < r) (hc : 0 < c) (ha : a ∈ Ioo (-r) r)
    (hA : ContDiffOn ℝ 1 A (Ioo (-r) r))
    (hspeed : ∀ x ∈ Ioo (-r) r, c ≤ A x) :
    ∃ u : ℝ → ℝ, u 0 = a ∧
      (∀ t ≥ 0, u t ∈ Ioo (-r) r ∧ HasDerivAt u (-u t * A (u t)) t ∧
        |u t| ≤ |a| * Real.exp (-c * t)) ∧ Tendsto u atTop (𝓝 0) := by
  have positive (A : ℝ → ℝ) (u : ℝ) (hu : 0 < u) (hur : u < r)
      (hA : ContDiffOn ℝ 1 A (Ioo (-r) r))
      (hspeed : ∀ x ∈ Icc (0 : ℝ) u, c ≤ A x) :
      ∃ a : ℝ → ℝ, a 0 = u ∧
        IsIntegralCurveOn a (fun _ x ↦ -x * A x) (Ici 0) ∧
        (∀ t ≥ 0, a t ∈ Icc (0 : ℝ) u ∧ a t ≤ u * Real.exp (-c * t)) ∧
        Tendsto a atTop (𝓝 0) := by
    let X : ℝ → ℝ := fun x ↦ -x * A x
    let P : ℝ → ℝ := fun x ↦ min (max x 0) u
    have hsub : Icc (0 : ℝ) u ⊆ Ioo (-r) r := by
      intro x hx
      exact ⟨by linarith [hx.1], hx.2.trans_lt hur⟩
    have hX : ContDiffOn ℝ 1 X (Ioo (-r) r) :=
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
    have hbound (t : ℝ) (ht : 0 ≤ t) : a t ≤ u * Real.exp (-c * t) := by
      have hh := scalarExponentialComparison (K := -c) ht
        (fun s hs ↦ (hode s hs.1).mono Icc_subset_Ici_self)
        (fun s hs ↦ show -a s * A (a s) ≤ -c * a s by
          have := mul_le_mul_of_nonneg_left (hspeed _ (hmem s hs.1)) (hnonneg s hs.1)
          nlinarith)
      simpa only [ha0] using hh
    refine ⟨a, ha0, hode, ?_, ?_⟩
    · intro t ht
      exact ⟨hmem t ht, hbound t ht⟩
    · apply squeeze_zero' ((eventually_ge_atTop 0).mono (fun t ht ↦ hnonneg t ht))
        ((eventually_ge_atTop 0).mono (fun t ht ↦ hbound t ht))
      have hexp := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
      simpa using hexp.const_mul u
  have within : ∃ u : ℝ → ℝ, u 0 = a ∧
      IsIntegralCurveOn u (fun _ x ↦ -x * A x) (Ici 0) ∧
      (∀ t ≥ 0, u t ∈ Ioo (-r) r ∧ |u t| ≤ |a| * Real.exp (-c * t)) ∧
      Tendsto u atTop (𝓝 0) := by
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨u, hu0, hode, hbound, hlim⟩ := positive A a hpos ha.2 hA
        (fun x hx ↦ hspeed x ⟨by linarith [hx.1], hx.2.trans_lt ha.2⟩)
      refine ⟨u, hu0, hode, ?_, hlim⟩
      intro t ht
      obtain ⟨hmem, hb⟩ := hbound t ht
      exact ⟨⟨by linarith [hmem.1], hmem.2.trans_lt ha.2⟩,
        by simpa only [abs_of_nonneg hmem.1, abs_of_pos hpos] using hb⟩
    · subst a
      refine ⟨fun _ ↦ 0, rfl, ?_, ?_, tendsto_const_nhds⟩
      · intro t ht
        simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
      · intro t ht
        simp [hr]
    · have hAr : ContDiffOn ℝ 1 (fun x ↦ A (-x)) (Ioo (-r) r) :=
        hA.comp contDiffOn_id.neg (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      obtain ⟨u, hu0, hode, hbound, hlim⟩ := positive (fun x ↦ A (-x)) (-a)
        (neg_pos.mpr hneg) (by linarith [ha.1]) hAr
        (fun x hx ↦ hspeed (-x) ⟨by linarith [hx.2, ha.1], by linarith [hx.1]⟩)
      refine ⟨fun t ↦ -u t, by simp [hu0], ?_, ?_, by simpa using hlim.neg⟩
      · intro t ht
        convert (hode t ht).neg using 1
        dsimp
        ring
      · intro t ht
        obtain ⟨hmem, hb⟩ := hbound t ht
        refine ⟨⟨by linarith [hmem.2, ha.1], by linarith [hmem.1]⟩, ?_⟩
        simpa only [abs_neg, abs_of_nonneg hmem.1, abs_of_neg hneg] using hb
  obtain ⟨u, hu0, hode, hbound, hlim⟩ := within
  let v : ℝ → ℝ := fun t ↦ if 0 ≤ t then u t else a + t * (-a * A a)
  have hv (t : ℝ) (ht : 0 ≤ t) : v t = u t := by simp only [v, ite_eq_left ht]
  have hv0 : v 0 = a := (hv 0 le_rfl).trans hu0
  refine ⟨v, hv0, ?_, hlim.congr' ?_⟩
  · intro t ht
    refine ⟨by rw [hv t ht]; exact (hbound t ht).1, ?_,
      by rw [hv t ht]; exact (hbound t ht).2⟩
    have hright : HasDerivWithinAt v (-u t * A (u t)) (Ici 0) t :=
      (hode t ht).congr hv (hv t ht)
    rw [hv t ht]
    rcases ht.eq_or_lt with hzero | hpos
    · subst t
      have hleft : HasDerivWithinAt v (-a * A a) (Iic 0) 0 := by
        have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (-a * A a)).const_add a
        have hd' : HasDerivWithinAt (fun s : ℝ ↦ a + s * (-a * A a))
            (-a * A a) (Iic 0) 0 := by simpa using hd.hasDerivWithinAt
        apply hd'.congr
        · intro s hs
          change s ≤ 0 at hs
          rcases hs.eq_or_lt with rfl | hs
          · simp [hv0]
          · simp [v, not_le.mpr hs]
        · simp [hv0]
      rw [hu0] at hright ⊢
      simpa only [Ici_union_Iic, hasDerivWithinAt_univ] using hright.union hleft
    · exact hright.hasDerivAt (Ici_mem_nhds hpos)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hv t ht).symm

end Hilbert16

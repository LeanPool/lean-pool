/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PositiveRectangleBounds
public import LeanPool.Hilbert16.Proof.Analysis.BoundedLipschitzIntegralCurve
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Finite forward crossing of a positive saddle rectangle

Source: corrected §2.4 Lemma 2.3, lines 253–267. This is only the existence and
confinement part; it contains neither parameter uniformity nor an asymptotic estimate.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth saddle field with positive coordinate speeds crosses the upper face.

Source: corrected §2.4 Lemma 2.3; DAG G11B_PositiveRectangleCrossing.
Proof: On the buffered open rectangle apply local smooth ODE existence to
`X(x,y)=(-x*A(x,y),y*B(x,y))`. It applies at every state by using a singleton
reference interval in smoothODEDependence. On the closed rectangle both coefficients
are bounded, and A,B≥c>0. The integrating factor identities
`x(t)=u*exp(-integral A)` and `y(t)=a*exp(integral B)` preserve positivity.
Before the first upper-face hit, x strictly decreases and y strictly increases,
so the solution remains in [0,u]×[0,v]. Local flow neighborhoods cover this compact
set; take a finite subcover and the minimum of the smaller positive time radii.
Restarting these local solutions and using uniqueness on overlaps continues the
solution by this fixed time increment until a face hit, or to any prescribed
finite time. The first three faces cannot be hit: positivity excludes the axes
and x'<0 excludes a return to x=u. If the upper face were not hit by
`log(v/a)/c`, integrating y'≥cy gives y≥v there, a contradiction. Continuity
therefore supplies a first hit with y=v. Its time is positive because a<v.
At that time the integrating factor for x gives 0<x<u. Restrict the continued
solution to the closed flight interval to obtain the stated within derivatives.
The argument covers every c>0, including arbitrarily small saddle ratios; it
asserts no common flight-time bound as a tends to zero.
-/
theorem positiveRectangleCrossing (A B : (ℝ × ℝ) → ℝ) (u v c a : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (ha : a ∈ Ioo 0 v)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)))
    (hB : ContDiffOn ℝ ∞ B (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)))
    (hspeed : ∀ z ∈ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v, c ≤ A z ∧ c ≤ B z) :
    ∃ (b time : ℝ) (γ : ℝ → ℝ × ℝ),
      b ∈ Ioo (0 : ℝ) u ∧ 0 < time ∧
      IsIntegralCurveOn γ (fun _ z ↦ (-z.1 * A z, z.2 * B z)) (Icc 0 time) ∧
      γ 0 = (u, a) ∧ γ time = (b, v) ∧
      ∀ t ∈ Icc 0 time, γ t ∈ Ioc (0 : ℝ) u ×ˢ Ioc (0 : ℝ) v := by
  -- Extend the field by coordinate clipping. The extension is only auxiliary:
  -- the path constructed below solves the original field until its upper-face hit.
  let R : Set (ℝ × ℝ) := Icc 0 u ×ˢ Icc 0 v
  let Ω : Set (ℝ × ℝ) := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  let X : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-z.1 * A z, z.2 * B z)
  let P : (ℝ × ℝ) → ℝ × ℝ := fun z ↦
    (min (max z.1 0) u, min (max z.2 0) v)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hRΩ : R ⊆ Ω := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hX : ContDiffOn ℝ 1 X Ω :=
    ((contDiffOn_fst.neg.mul (hA.of_le (by simp))).prodMk
      (contDiffOn_snd.mul (hB.of_le (by simp))))
  have hP (z : ℝ × ℝ) : P z ∈ R := by
    exact ⟨⟨le_min (le_max_right _ _) hu.le, min_le_right _ _⟩,
      ⟨le_min (le_max_right _ _) hv.le, min_le_right _ _⟩⟩
  have hPid (z : ℝ × ℝ) (hz : z ∈ R) : P z = z := by
    dsimp [P]
    rw [max_eq_left hz.1.1, min_eq_left hz.1.2,
      max_eq_left hz.2.1, min_eq_left hz.2.2]
  have hPlip : LipschitzWith 1 P := by
    simpa using ((LipschitzWith.prod_fst.max_const 0).min_const u).prodMk
      ((LipschitzWith.prod_snd.max_const 0).min_const v)
  have hloc : LocallyLipschitzOn R X := by
    intro z hz
    obtain ⟨K, U, hU, hK⟩ :=
      (hX.contDiffAt (hΩ.mem_nhds (hRΩ hz))).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hR
  have hclipLip : LipschitzWith K (X ∘ P) := by
    have h := hK.comp (hPlip.lipschitzOnWith (s := Set.univ)) (fun z _ ↦ hP z)
    simpa using h
  obtain ⟨L, hL⟩ := hR.exists_bound_of_continuousOn (hX.continuousOn.mono hRΩ)
  obtain ⟨M, hM⟩ := hR.exists_bound_of_continuousOn (hA.continuousOn.mono hRΩ)
  have hupper (z : ℝ × ℝ) (hz : z ∈ R) : A z ≤ M :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM z hz)
  let H : ℝ := (v / a) / c
  have hH : 0 < H := div_pos (div_pos hv ha.1) hc
  obtain ⟨γ, hinit, hγ⟩ := boundedLipschitzIntegralCurve (X ∘ P) K
    ⟨max L 0, le_max_right _ _⟩ hclipLip
    (fun z ↦ (hL (P z) (hP z)).trans (le_max_left _ _)) (u, a) H hH.le
  have hx (t : ℝ) (ht : t ∈ Icc 0 H) : HasDerivWithinAt
      (fun s ↦ (γ s).1) (X (P (γ t))).1 (Icc 0 H) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  have hy (t : ℝ) (ht : t ∈ Icc 0 H) : HasDerivWithinAt
      (fun s ↦ (γ s).2) (X (P (γ t))).2 (Icc 0 H) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  have hxc : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 H) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hyc : ContinuousOn (fun t ↦ (γ t).2) (Icc 0 H) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hxmono : AntitoneOn (fun t ↦ (γ t).1) (Icc 0 H) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 H) hxc
      (fun t ht ↦ (hx t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hP (γ t)).1.1)
      (hc.le.trans (hspeed _ (hP (γ t))).1)
  have hymono : MonotoneOn (fun t ↦ (γ t).2) (Icc 0 H) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H) hyc
      (fun t ht ↦ (hy t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonneg (hP (γ t)).2.1 (hc.le.trans (hspeed _ (hP (γ t))).2)
  have hzero : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH.le⟩
  have hxupper (t : ℝ) (ht : t ∈ Icc 0 H) : (γ t).1 ≤ u := by
    simpa [hinit] using hxmono hzero ht ht.1
  have hylower (t : ℝ) (ht : t ∈ Icc 0 H) : a ≤ (γ t).2 := by
    simpa [hinit] using hymono hzero ht ht.1
  -- The clipped first component vanishes below zero. A nonincreasing solution
  -- therefore cannot cross zero: after a zero it would also be nondecreasing.
  have hxnonneg (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ (γ t).1 := by
    by_contra hn
    have hn' : (γ t).1 < 0 := lt_of_not_ge hn
    obtain ⟨s, hs, hszero⟩ := intermediate_value_Icc' ht.1
      (hxc.mono (Icc_subset_Icc_right ht.2))
      (show (0 : ℝ) ∈ Icc (γ t).1 (γ 0).1 from ⟨hn'.le, by simpa [hinit] using hu.le⟩)
    have hsub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs.1 ht.2
    have hconst : MonotoneOn (fun r ↦ (γ r).1) (Icc s t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) (hxc.mono hsub)
        (fun r hr ↦ (hx r (hsub (interior_subset hr))).mono
          (interior_subset.trans hsub))
      intro r hr
      have hr' := interior_subset hr
      have hneg : (γ r).1 ≤ 0 := by
        rw [← hszero]
        exact hxmono ⟨hs.1, hs.2.trans ht.2⟩ (hsub hr') hr'.1
      simp [X, P, max_eq_right hneg, min_eq_left hu.le]
    have := hconst ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
    linarith
  have hconfined (T : ℝ) (hT : T ∈ Icc 0 H) (hyT : (γ T).2 ≤ v) :
      ∀ t ∈ Icc 0 T, γ t ∈ R := by
    intro t ht
    have htH : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hT.2⟩
    exact ⟨⟨hxnonneg t htH, hxupper t htH⟩,
      ⟨ha.1.le.trans (hylower t htH), (hymono htH hT ht.2).trans hyT⟩⟩
  have horiginal (T : ℝ) (hT : T ∈ Icc 0 H) (hyT : (γ T).2 ≤ v) :
      IsIntegralCurveOn γ (fun _ z ↦ (-z.1 * A z, z.2 * B z)) (Icc 0 T) := by
    intro t ht
    have hd := (hγ t ⟨ht.1, ht.2.trans hT.2⟩).mono (Icc_subset_Icc_right hT.2)
    simpa only [Function.comp_apply, hPid _ (hconfined T hT hyT t ht)] using hd
  have hhit : v ≤ (γ H).2 := by
    by_contra hn
    have hle : (γ H).2 ≤ v := (lt_of_not_ge hn).le
    have hb := positiveRectangleBounds A B u v a c M H γ
      (horiginal H ⟨hH.le, le_rfl⟩ hle) hinit
      (hconfined H ⟨hH.le, le_rfl⟩ hle) hspeed hupper H ⟨hH.le, le_rfl⟩
    have hCH : c * H = v / a := by dsimp [H]; field_simp
    have hexp : v / a < Real.exp (v / a) := by
      linarith [Real.add_one_le_exp (v / a)]
    have hlarge : v < a * Real.exp (c * H) := by
      rw [hCH]
      calc
        v = a * (v / a) := by field_simp [ha.1.ne']
        _ < a * Real.exp (v / a) := mul_lt_mul_of_pos_left hexp ha.1
    linarith [hb.2.2]
  obtain ⟨T, hT, hTy⟩ := intermediate_value_Icc hH.le hyc
    (show v ∈ Icc (γ 0).2 (γ H).2 from ⟨by simpa [hinit] using ha.2.le, hhit⟩)
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT.1 ?_
    intro heq
    subst T
    simp only [hinit] at hTy
    exact ha.2.ne hTy
  have hode := horiginal T hT hTy.le
  have hrect := hconfined T hT hTy.le
  have hb := positiveRectangleBounds A B u v a c M T γ hode hinit hrect hspeed hupper
  have hxpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < (γ t).1 :=
    (mul_pos hu (Real.exp_pos _)).trans_le (hb t ht).1
  have hxlt : (γ T).1 < u :=
    (hb T ⟨hTpos.le, le_rfl⟩).2.1.trans_lt (by
      simpa using mul_lt_mul_of_pos_left
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hTpos)) hu)
  refine ⟨(γ T).1, T, γ, ⟨hxpos T ⟨hTpos.le, le_rfl⟩, hxlt⟩,
    hTpos, hode, hinit, ?_, ?_⟩
  · exact Prod.ext rfl hTy
  · intro t ht
    exact ⟨⟨hxpos t ht, (hrect t ht).1.2⟩,
      ⟨ha.1.trans_le (hylower t ⟨ht.1, ht.2.trans hT.2⟩), (hrect t ht).2.2⟩⟩

end Hilbert16

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RankPairAnalyticChart
public import LeanPool.C179Clock.C179Analytic.RecurrenceRegularJet

/-! # Recurrence Regular Chart

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.RecurrenceRegularChart
open Filter Set Module Topology RecurrenceRegularJet

private theorem scalar_regular_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {U : Set E} {x w : E} {g : E → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hg : AnalyticOnNhd ℝ g U)
    (hd : fderiv ℝ g x w ≠ 0) :
    ∃ m : ℕ, m + 1 = finrank ℝ E ∧ ∃ (V : Set E) (W : Set (Fin m → ℝ))
      (φ : (Fin m → ℝ) → E), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      AnalyticOnNhd ℝ φ W ∧ φ '' W = {y ∈ V | g y = 0} := by
  classical
  let D := (fderiv ℝ g x).toLinearMap
  let K := LinearMap.ker D
  have hw : D w ≠ 0 := hd
  have hs : Function.Surjective D := by
    intro a
    refine ⟨(a / D w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  obtain ⟨R, L, hL⟩ := surjectivePivotCompletion D hs
  let Rc := R.toContinuousLinearMap
  let F : E → ℝ × K := fun y => (g y, Rc y)
  have ha : AnalyticOnNhd ℝ F U := fun y hy => (hg y hy).prod (Rc.analyticAt y)
  have hder : fderiv ℝ F x = (fderiv ℝ g x).prod Rc :=
    ((hg x hx).differentiableAt.hasFDerivAt.prodMk (Rc.hasFDerivAt (x := x))).fderiv
  have hlinear (v : E) : fderiv ℝ F x v = L v := by
    rw [hder, hL]
    rfl
  obtain ⟨e, he, hxe, hse, h_inv⟩ := analyticPivotChartOfLinearEquivAt hU hx ha L hlinear
  have ef (y : E) : (e y).1 = g y := congrArg Prod.fst (congrFun he y)
  let m := finrank ℝ K
  let J : K ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ K).equivFun.toContinuousLinearEquiv
  let ins : (Fin m → ℝ) → ℝ × K := fun z => (0, J.symm z)
  have hi : AnalyticOnNhd ℝ ins Set.univ := fun z _ =>
    analyticAt_const.prod (J.symm.toContinuousLinearMap.analyticAt z)
  let W := ins ⁻¹' e.target
  let φ := e.symm ∘ ins
  have hW : IsOpen W := e.open_target.preimage
    (continuous_const.prodMk J.symm.continuous)
  have hφ : AnalyticOnNhd ℝ φ W := fun z hz => (h_inv (ins z) hz).comp (hi z trivial)
  have hdim := L.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at hdim
  refine ⟨m, (Nat.add_comm _ _).trans hdim.symm, e.source, W, φ, e.open_source, hxe, hse,
    hW, hφ, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨e.map_target hz, ?_⟩
    exact (ef _).symm.trans (congrArg Prod.fst (e.right_inv hz))
  · rintro ⟨hy, hgy⟩
    have h1 : (e y).1 = 0 := (ef y).trans hgy
    have hpair : ins (J (e y).2) = e y := by
      apply Prod.ext
      · exact h1.symm
      · exact J.symm_apply_apply _
    refine ⟨J (e y).2, ?_, ?_⟩
    · change ins _ ∈ e.target
      exact hpair.symm ▸ e.map_source hy
    · change e.symm (ins _) = y
      rw [hpair, e.left_inv hy]

/-- Chart the selected derivative cut in one lower intrinsic dimension;
retain *all* nine original minors, the M₀-positive window, and the exact
point when passing to a lower-dimensional chart. -/
theorem thirteen_mark_nonflat_fit_lower_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {U : Set E} (hU : IsOpen U) (Y : Fin 13 → E → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U)
    {x : E} (hx : x ∈ U) (hpos : 0 < Y 2 x - Y 1 x) (hfit : ∀ i, residual Y i x = 0)
    (hn : ¬ (∀ᶠ z in 𝓝 x, ∀ i, residual Y i z = 0)) :
    ∃ (i : Fin 9) (n k m : ℕ), m+1 = finrank ℝ E ∧
      ∃ (V : Set E) (W : Set (Fin m → ℝ)) (φ : (Fin m → ℝ) → E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ AnalyticOnNhd ℝ φ W ∧
        (∀ j, AnalyticOnNhd ℝ (fun z => Y j (φ z)) W) ∧
        φ '' W = {y ∈ V | jet (residual Y i) n k y = 0} ∧
        let fit := fun y => 0 < Y 2 y - Y 1 y ∧ ∀ j, residual Y j y = 0
        x ∈ φ '' {z ∈ W | fit (φ z)} ∧
        φ '' {z ∈ W | fit (φ z)} = {y ∈ V | jet (residual Y i) n k y = 0 ∧ fit y} := by
  obtain ⟨i,n,k,ha,h0,hd⟩ := (thirteen_mark_fit_flat_or_regular_cut Y hY hx hfit).resolve_left hn
  obtain ⟨m,hm,V,W,φ,hV,hxV,hVU,hW,hφ,him⟩ := scalar_regular_chart hU hx ha hd
  have hmap {z} (hz : z ∈ W) : φ z ∈ V ∧ jet (residual Y i) n k (φ z) = 0 := by
    change φ z ∈ {y ∈ V | jet (residual Y i) n k y = 0}
    rw [← him]
    exact ⟨z,hz,rfl⟩
  refine ⟨i,n,k,m,hm,V,W,φ,hV,hxV,hVU,hW,hφ,?_,him,?_⟩
  · intro j z hz
    exact (hY j _ (hVU (hmap hz).1)).comp (hφ z hz)
  · dsimp only
    constructor
    · have hx' : x ∈ φ '' W := him.symm ▸ (show x ∈ {y ∈ V | jet (residual Y i) n k y = 0} from
      ⟨hxV,h0⟩)
      obtain ⟨z,hz,hzx⟩ := hx'
      exact ⟨z,⟨hz,hzx.symm ▸ (And.intro hpos hfit)⟩,hzx⟩
    · ext y
      constructor
      · rintro ⟨z,⟨hz,hf⟩,rfl⟩
        exact ⟨(hmap hz).1,(hmap hz).2,hf⟩
      · rintro ⟨hy,hc,hf⟩
        have hy' : y ∈ φ '' W := him.symm ▸ (show y ∈ {y ∈ V | jet (residual Y i) n k y = 0} from
          ⟨hy,hc⟩)
        obtain ⟨z,hz,hzy⟩ := hy'
        exact ⟨z,⟨hz,hzy.symm ▸ hf⟩,hzy⟩

end C179Analytic.RecurrenceRegularChart

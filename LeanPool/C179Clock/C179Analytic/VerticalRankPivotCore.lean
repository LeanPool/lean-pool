/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Vertical Rank Pivot Core

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic

open Filter Set
open scoped Topology

/-- A pivot map with invertible derivative on an open analytic patch
has a local analytic inverse whose entire source lies in that very patch.
Both the vertical slice and the equal-rank graph use this same chart. -/
theorem analyticPivotChart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {x : E} {f : E → F}
    (hU : IsOpen U) (hx : x ∈ U) (hf : AnalyticOnNhd ℝ f U)
    (hinv : ∀ z ∈ U, ∃ L : E ≃L[ℝ] F, fderiv ℝ f z = (L : E →L[ℝ] F)) :
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = f ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      AnalyticOnNhd ℝ (e.symm : F → E) e.target := by
  obtain ⟨L, hL⟩ := hinv x hx
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] F) x := by
    rw [← hL]
    exact (hf x hx).hasStrictFDerivAt
  let e₀ := hs.toOpenPartialHomeomorph f
  let e := e₀.restrOpen U hU
  have hsource : e.source = e₀.source ∩ U := e₀.restrOpen_source U hU
  have hfun : (e : E → F) = f := rfl
  have hmem : x ∈ e.source := by
    rw [hsource]
    exact ⟨hs.mem_toOpenPartialHomeomorph_source, hx⟩
  have hsub : e.source ⊆ U := by
    rw [hsource]
    exact inter_subset_right
  refine ⟨e, hfun, hmem, hsub, ?_⟩
  intro y hy
  have hsY : e.symm y ∈ U := hsub (e.map_target hy)
  obtain ⟨M, hM⟩ := hinv (e.symm y) hsY
  apply e.analyticAt_symm (i := M) hy
  · rw [hfun]
    exact hf (e.symm y) hsY
  · rw [hfun]
    exact hM

/-- Once the rank kernel calculation has killed the free-coordinate
derivative, freeze that coordinate on the entire open convex fiber. -/
theorem pivotFreeFiberEq
    {A W G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set A} {V : Set W} {g : A × W → G}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hg : AnalyticOnNhd ℝ g (U ×ˢ V))
    (hzero : ∀ u ∈ U, ∀ v ∈ V, ∀ w : W, fderiv ℝ g (u, v) (0, w) = 0)
    {u : A} (hu : u ∈ U) {v w : W} (hv : v ∈ V) (hw : w ∈ V) :
    g (u, v) = g (u, w) := by
  have hslice (z : W) (hz : z ∈ V) :
      HasFDerivAt (fun z' : W => g (u, z')) (0 : W →L[ℝ] G) z := by
    have hlin : (fderiv ℝ g (u, z)).comp (ContinuousLinearMap.inr ℝ A W) = 0 := by
      apply ContinuousLinearMap.ext
      intro d
      change fderiv ℝ g (u, z) (0, d) = 0
      exact hzero u hu z hz d
    have hc := (hg (u, z) ⟨hu, hz⟩).hasStrictFDerivAt.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u z)
    rw [hlin] at hc
    exact hc
  exact hconv.is_const_of_fderivWithin_eq_zero
    (fun z hz => (hslice z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (fderivWithin_of_isOpen hV hz).trans (hslice z hz).fderiv) hv hw

/-- The increment branch, after the rank calculation factors the
three original host coordinates through the fixed pivot coordinates.
The germ goes through the exact original point, not a nearby fit. -/
theorem verticalPivotLine
    {E A W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : OpenPartialHomeomorph E (A × (ℝ × W)))
    {U : Set E} {x : E} (hx : x ∈ e.source) (hsub : e.source ⊆ U)
    (he : AnalyticOnNhd ℝ (e.symm : A × (ℝ × W) → E) e.target)
    {q : E → (Fin 3 → ℝ)} {t : E → ℝ} {Q : A → (Fin 3 → ℝ)}
    (hq : ∀ z ∈ e.source, q z = Q (e z).1)
    (ht : ∀ z ∈ e.source, (e z).2.1 = t z) :
    ∃ ell : ℝ → E, AnalyticAt ℝ ell (t x) ∧ ell (t x) = x ∧
      ∀ᶠ s in 𝓝 (t x), ell s ∈ U ∧ q (ell s) = q x ∧ t (ell s) = s := by
  let γ : ℝ → A × (ℝ × W) := fun s => ((e x).1, (s, (e x).2.2))
  have hγx : γ (t x) = e x := by
    rw [← ht x hx]
  have hγ : AnalyticAt ℝ γ (t x) := by
    change AnalyticAt ℝ (fun s : ℝ => ((e x).1, (s, (e x).2.2))) (t x)
    exact analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  have htgt : γ (t x) ∈ e.target := by
    rw [hγx]
    exact e.map_source hx
  refine ⟨fun s => e.symm (γ s), (he _ htgt).comp hγ, ?_, ?_⟩
  · change e.symm (γ (t x)) = x
    rw [hγx]
    exact e.left_inv hx
  · have hnear : ∀ᶠ s in 𝓝 (t x), γ s ∈ e.target :=
      hγ.continuousAt.eventually_mem (e.open_target.mem_nhds htgt)
    filter_upwards [hnear] with s hs
    have hsource := e.map_target hs
    have hright := e.right_inv hs
    refine ⟨hsub hsource, ?_, ?_⟩
    · rw [hq _ hsource, hq _ hx, hright]
    · rw [← ht _ hsource, hright]

/-- The equal-rank branch on a pivot rectangle: the image is contained
in an analytic graph over the original three host coordinates, using a
fixed projection of them. The rectangle is required to contain the
original point and live in the inverse's genuine target. -/
theorem equalPivotGraph
    {E A W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : OpenPartialHomeomorph E (A × W))
    {U : Set E} {x : E} (hx : x ∈ e.source) (hsub : e.source ⊆ U)
    (he : AnalyticOnNhd ℝ (e.symm : A × W → E) e.target)
    {B : Set A} {C : Set W} (hB : IsOpen B) (hC : IsOpen C) (hconv : Convex ℝ C)
    (hxB : (e x).1 ∈ B) (hxC : (e x).2 ∈ C) (hrect : B ×ˢ C ⊆ e.target)
    {q : E → (Fin 3 → ℝ)} {t : E → ℝ} {p : (Fin 3 → ℝ) → A}
    (hp : ∀ z ∈ e.source, (e z).1 = p (q z))
    (ht : AnalyticOnNhd ℝ t e.source)
    (hzero : ∀ b ∈ B, ∀ c ∈ C, ∀ w : W,
      fderiv ℝ (fun z : A × W => t (e.symm z)) (b, c) (0, w) = 0) :
    ∃ V : Set E, ∃ τ : A → ℝ,
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ AnalyticOnNhd ℝ τ B ∧
      ∀ z ∈ V, p (q z) ∈ B ∧ t z = τ (p (q z)) := by
  let V : Set E := e.source ∩ (e : E → A × W) ⁻¹' (B ×ˢ C)
  let g : A × W → ℝ := fun z => t (e.symm z)
  let τ : A → ℝ := fun b => g (b, (e x).2)
  have hg : AnalyticOnNhd ℝ g (B ×ˢ C) := by
    intro z hz
    have hz' := hrect hz
    exact (ht _ (e.map_target hz')).comp (he _ hz')
  have hτ : AnalyticOnNhd ℝ τ B := by
    intro b hb
    have hinn : AnalyticAt ℝ (fun b' : A => (b', (e x).2)) b :=
      analyticAt_id.prod analyticAt_const
    exact (hg (b, (e x).2) ⟨hb, hxC⟩).comp
      (f := fun b' : A => (b', (e x).2)) (x := b) hinn
  refine ⟨V, τ, e.isOpen_inter_preimage (hB.prod hC), ⟨hx, ⟨hxB, hxC⟩⟩,
    (fun _ hz => hsub hz.1), hτ, ?_⟩
  intro z hz
  have hz' : e z ∈ B ×ˢ C := hz.2
  have hzfactor := hp z hz.1
  refine ⟨?_, ?_⟩
  · rw [← hzfactor]
    exact hz'.1
  · have hflat := pivotFreeFiberEq hC hconv hg hzero hz'.1 hz'.2 hxC
    have hleft : e.symm ((e z).1, (e z).2) = z := e.left_inv hz.1
    change t (e.symm ((e z).1, (e z).2)) = τ ((e z).1) at hflat
    rw [hleft, hzfactor] at hflat
    exact hflat

end C179Analytic

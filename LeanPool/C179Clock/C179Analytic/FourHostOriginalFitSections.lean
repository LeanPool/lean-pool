/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RecurrenceCountableAtlas

/-! # Four Host Original Fit Sections

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.FourHostOriginalFitSections
open Set Filter Module Topology RecurrenceCountableAtlas

/-- Coordinates 0,1,2,3 are the two lifted port coordinates each; the four
remaining entries are normalized clock coordinates, not host coordinates. -/
@[expose] def host (s : Coord 8) (i : Fin 4) : ℝ := s (Fin.castAdd 4 i)

private theorem host_analytic (s : Coord 8) : AnalyticAt ℝ host s := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 4 i)).analyticAt s

private theorem regular_projection_section {m} {V : Set (Coord m)} {a : Coord m}
    {f : Coord m → Coord 4} (hV : IsOpen V) (ha : a ∈ V) (hf : AnalyticOnNhd ℝ f V)
    (hr : Function.Surjective (fderiv ℝ f a)) :
    ∃ (B : Set (Coord 4)) (η : Coord 4 → Coord m), IsOpen B ∧ f a ∈ B ∧
      AnalyticOnNhd ℝ η B ∧ η (f a) = a ∧ ∀ s ∈ B, η s ∈ V ∧ f (η s) = s := by
  let D := (fderiv ℝ f a).toLinearMap
  let K := LinearMap.ker D
  obtain ⟨R,L,hL⟩ := surjectivePivotCompletion D hr
  let Rc := R.toContinuousLinearMap
  let F : Coord m → Coord 4 × K := fun y => (f y,Rc y)
  have hF : AnalyticOnNhd ℝ F V := fun y hy => (hf y hy).prod (Rc.analyticAt y)
  have hd : fderiv ℝ F a = (fderiv ℝ f a).prod Rc :=
    ((hf a ha).differentiableAt.hasFDerivAt.prodMk (Rc.hasFDerivAt (x := a))).fderiv
  have hlinear (v : Coord m) : fderiv ℝ F a v = L v := by rw [hd,hL]; rfl
  obtain ⟨e,he,hae,hsub,hinv⟩ := analyticPivotChartOfLinearEquivAt hV ha hF L hlinear
  let ins : Coord 4 → Coord 4 × K := fun s => (s,Rc a)
  let B := ins ⁻¹' e.target
  let η := e.symm ∘ ins
  have hins (s : Coord 4) : AnalyticAt ℝ ins s := analyticAt_id.prod analyticAt_const
  have hi : ins (f a) = e a := (congrFun he a).symm
  have hB : IsOpen B := e.open_target.preimage (continuous_id.prodMk continuous_const)
  refine ⟨B,η,hB,by change ins (f a) ∈ e.target; exact hi.symm ▸ e.map_source hae,fun s hs => (hinv
    (ins s) hs).comp (hins s),?_,?_⟩
  · change e.symm (ins (f a)) = a
    rw [hi,e.left_inv hae]
  · intro s hs
    refine ⟨hsub (e.map_target hs),?_⟩
    exact (congrArg Prod.fst (congrFun he (η s))).symm.trans (congrArg Prod.fst (e.right_inv hs))

/-- Each member of this explicitly defined exceptional-value union comes
from the nonsurjective derivative locus of one of the actual incidence
parametrizations. Nullity of the union is NOT an input or conclusion. -/
theorem four_host_section_through_every_original_fit {U : Set (Coord 8)}
    (hU : IsOpen U) (Y : Fin 13 → Coord 8 → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U) :
    ∃ A : Set (Set (Coord 8)), A.Countable ∧ ⋃₀ A = fits U Y ∧
      ∃ (m : A → ℕ) (W : (i : A) → Set (Coord (m i))) (φ : (i : A) → Coord (m i) → Coord 8),
        (∀ i, m i ≤ 8 ∧ IsOpen (W i) ∧ AnalyticOnNhd ℝ (φ i) (W i) ∧ φ i '' W i = i.val) ∧
        ∀ x ∈ fits U Y,
          host x ∈ ⋃ i : A, (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i)
            z)} ∨
          ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host x ∈ B ∧
            AnalyticOnNhd ℝ σ B ∧ σ (host x) = x ∧ ∀ s ∈ B, σ s ∈ fits U Y ∧ host (σ s) = s := by
  classical
  obtain ⟨A,hAc,hrep,hunion⟩ := countable_positive_thirteen_mark_fit_atlas 8 hU Y hY
  choose m hm W φ hW hφ hIm using fun i : A => hrep i.val i.property
  refine ⟨A,hAc,hunion,m,W,φ,fun i => ⟨hm i,hW i,hφ i,hIm i⟩,?_⟩
  intro x hx
  by_cases hexc : host x ∈ ⋃ i : A, (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ
    (host ∘ φ i) z)}
  · exact Or.inl hexc
  right
  obtain ⟨T,hT,hxT⟩ := (hunion.symm ▸ hx : x ∈ ⋃₀ A)
  let i : A := ⟨T,hT⟩
  have hxIm : x ∈ φ i '' W i := (hIm i).symm ▸ hxT
  obtain ⟨a,ha,hax⟩ := hxIm
  let f := host ∘ φ i
  have hsur : Function.Surjective (fderiv ℝ f a) := by
    by_contra hn
    exact hexc (mem_iUnion.mpr ⟨i,a,⟨ha,hn⟩,congrArg host hax⟩)
  have hf : AnalyticOnNhd ℝ f (W i) := fun z hz => (host_analytic _).comp (hφ i z hz)
  obtain ⟨B,η,hB,hfa,hη,hηa,hηsect⟩ := regular_projection_section (hW i) ha hf hsur
  have hfa' : f a = host x := congrArg host hax
  refine ⟨B,φ i ∘ η,hB,hfa' ▸ hfa,?_,?_,?_⟩
  · intro s hs
    exact (hφ i _ (hηsect s hs).1).comp (hη s hs)
  · change φ i (η (host x)) = x
    rw [← hfa',hηa,hax]
  · intro s hs
    have him : φ i (η s) ∈ φ i '' W i := ⟨η s,(hηsect s hs).1,rfl⟩
    have hA : φ i (η s) ∈ ⋃₀ A := ⟨i.val,i.property,hIm i ▸ him⟩
    exact ⟨hunion ▸ hA,(hηsect s hs).2⟩

end C179Analytic.FourHostOriginalFitSections

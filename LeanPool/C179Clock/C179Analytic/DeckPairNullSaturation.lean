/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.MeasuredLiftHyperbolicArea
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Deck Pair Null Saturation

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.DeckPairNullSaturation
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix RecurrenceCountableAtlas
  NativeUpperHalfClock MeasuredLiftHyperbolicArea FourHostOriginalFitSections
    QuadraticClockSameMeasurement
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] upperBorel

/-- One real-analytic coordinate extension of each projective transformation
on each source/receiver pair, with no orientation assumption. -/
@[expose] def zact (A : GL (Fin 2) ℝ) (i j : Fin 4) (w : Coord 4) :=
  UpperHalfPlane.σ A (UpperHalfPlane.num A (raw i j w) / UpperHalfPlane.denom A (raw i j w))
/-- Orbit action on the two ports, expressed in four real coordinates. -/
@[expose] def action4 (A B : GL (Fin 2) ℝ) (w : Coord 4) : Coord 4 :=
  ![(zact A 0 1 w).re,(zact A 0 1 w).im,(zact B 2 3 w).re,(zact B 2 3 w).im]

private theorem zact_a (A : GL (Fin 2) ℝ) (i j : Fin 4) (w : Coord 4) (hw : 0 < w j) :
    AnalyticAt ℝ (zact A i j) w := by
  have p (t : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) t : Coord 4 →L[ℝ] ℝ).analyticAt w
  have a : AnalyticAt ℝ (raw i j) w :=
    ((Complex.ofRealCLM.analyticAt _).comp (p i)).add
      (((Complex.ofRealCLM.analyticAt _).comp (p j)).mul analyticAt_const)
  have hN : AnalyticAt ℝ (fun t => UpperHalfPlane.num A (raw i j t)) w :=
    (analyticAt_const.mul a).add analyticAt_const
  have hD : AnalyticAt ℝ (fun t => UpperHalfPlane.denom A (raw i j t)) w :=
    (analyticAt_const.mul a).add analyticAt_const
  exact ((UpperHalfPlane.σ A).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (hN.div hD (UpperHalfPlane.denom_ne_zero A (point i j w hw)))

private theorem action4_a (A B : GL (Fin 2) ℝ) (w : Coord 4) (hw : positive w) :
    AnalyticAt ℝ (action4 A B) w := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (Complex.reCLM.analyticAt _).comp (zact_a A 0 1 w hw.1)
  · exact (Complex.imCLM.analyticAt _).comp (zact_a A 0 1 w hw.1)
  · exact (Complex.reCLM.analyticAt _).comp (zact_a B 2 3 w hw.2)
  · exact (Complex.imCLM.analyticAt _).comp (zact_a B 2 3 w hw.2)

private theorem positive_lift (p : ℍ × ℍ) : positive (liftCoord p) := ⟨p.1.im_pos,p.2.im_pos⟩

private theorem raw_source (p : ℍ × ℍ) : raw 0 1 (liftCoord p) = (p.1 : ℂ) := by
  change (p.1.re : ℂ) + (p.1.im : ℂ)*Complex.I = (p.1 : ℂ)
  exact Complex.re_add_im _

private theorem raw_receiver (p : ℍ × ℍ) : raw 2 3 (liftCoord p) = (p.2 : ℂ) := by
  change (p.2.re : ℂ) + (p.2.im : ℂ)*Complex.I = (p.2 : ℂ)
  exact Complex.re_add_im _

theorem action4_lift (A B : GL (Fin 2) ℝ) (p : ℍ × ℍ) :
    action4 A B (liftCoord p) = liftCoord (A • p.1,B • p.2) := by
  have hA : zact A 0 1 (liftCoord p) = ((A • p.1 : ℍ) : ℂ) := by
    simpa only [zact,raw_source] using (UpperHalfPlane.coe_smul A p.1).symm
  have hB : zact B 2 3 (liftCoord p) = ((B • p.2 : ℍ) : ℂ) := by
    simpa only [zact,raw_receiver] using (UpperHalfPlane.coe_smul B p.2).symm
  unfold action4
  rw [hA,hB]
  rfl

/-- S is measurable/null and excludes bad coordinates simultaneously at
all actual lifts of every quotient representative orbit. The construction
uses the countable union of null images of N under inverse deck moves,
not equality of heights, and no given measure-preservation assumption. -/
theorem saturated_hull (Γ : Subgroup PGL(2, ℝ)) [Countable Γ]
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] {N : Set (Coord 4)} (h0 : μ N = 0) :
    ∃ S : Set (Coord 4), MeasurableSet S ∧ μ S = 0 ∧ ∀ (p : ℍ × ℍ), liftCoord p ∉ S →
      ∀ a b : Γ, liftCoord (a • p.1,b • p.2) ∉ N := by
  classical
  choose C hc using fun a : Γ => ProjGenLinGroup.mk_surjective a.val
  let J (q : Γ × Γ) := action4 (C q.1) (C q.2) '' (N ∩ {w | positive w})
  have hj (q : Γ × Γ) : μ (J q) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun w hw => (action4_a _ _ w hw.2).differentiableAt.differentiableWithinAt)
      (measure_mono_null inter_subset_left h0)
  obtain ⟨S,hsub,hm,hs⟩ := exists_measurable_superset_of_null (measure_iUnion_null hj)
  refine ⟨S,hm,hs,?_⟩
  intro p hp a b hbad
  apply hp
  apply hsub
  apply mem_iUnion.mpr
  refine ⟨(a⁻¹,b⁻¹),liftCoord (a • p.1,b • p.2),⟨hbad,positive_lift _⟩,?_⟩
  rw [action4_lift]
  have hact (g : Γ) (u : ℍ) : C g • u = g • u := by
    change C g • u = g.val • u
    rw [← hc g,UpperHalfPlane.pglMk_smul]
  simp only [hact,inv_smul_smul]

/-- A.E. for the product of the two *literal hyperbolic-area densities*,
all independent deck changes preserve the original section statement for
their own measured clock coordinates. -/
theorem upstairs_all_representatives (Γ : Subgroup PGL(2, ℝ)) [Countable Γ] :
    ∀ᵐ p ∂(portArea.prod portArea), ∀ (a b : Γ) (k : Fin 13 → Γ) (v : Coord 8) (y : Fin 13 → ℝ) (τ
      : ℝ),
      let g := fun j => (k j).val
      let X := fun j => nativeDist (g j)
      host v = liftCoord (a • p.1,b • p.2) → host v ∈ nativeDomain g →
        0 ≤ v 7 → (∀ j, 0 ≤ y j) → (∀ j, rhs X j v = y j+v 7*(y j)^2) →
        0 < Real.cosh (y 2)-Real.cosh (y 1) →
        (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) → sameFit X v y := by
  let μ : Measure (Coord 4) := addHaar
  obtain ⟨N,_,hn,hfit⟩ := all_deck_labels_measured_clock Γ μ
  obtain ⟨S,_,hs,hsat⟩ := saturated_hull Γ μ hn
  have hP : ∀ᵐ p ∂(portArea.prod portArea), liftCoord p ∉ S :=
    (native_hyperbolic_pair_lift_quasi μ).ae (show ∀ᵐ x ∂μ, x ∉ S from compl_mem_ae_iff.mpr hs)
  filter_upwards [hP] with p hp
  intro a b k v y τ
  dsimp only
  intro hv hD
  exact hfit k v y τ hD (by simpa only [hv] using hsat p hp a b)

end C179Analytic.DeckPairNullSaturation

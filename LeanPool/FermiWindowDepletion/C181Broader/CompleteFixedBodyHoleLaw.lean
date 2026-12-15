/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ObservedCanonicalHardRate
public import LeanPool.FermiWindowDepletion.C181Broader.HardShapeEqualityIff
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateMonotone
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateTranslationsAndDilations
public import LeanPool.FermiWindowDepletion.C181Broader.HardRateAffineCovariance

/-! # Complete Fixed Body Hole Law -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace C181Broader

/-- The third indexed body in the combined readback can always be instantiated
by the Minkowski sum: its compactness, convexity and nonempty interior do not
constitute an extra assumption on the two inputs in the paper. -/
theorem physical_hard_minkowski_admissible {d : ℕ} (F G : Set (PhysicalSpace d))
    (fc : IsCompact F) (gc : IsCompact G) (fv : Convex ℝ F) (gv : Convex ℝ G)
    (fi : (interior F).Nonempty) (gi : (interior G).Nonempty) :
    IsCompact (F + G) ∧ Convex ℝ (F + G) ∧ (interior (F + G)).Nonempty := by
  obtain ⟨x, hx⟩ := fi
  obtain ⟨y, hy⟩ := gi
  exact ⟨fc.add gc, fv.add gv, ⟨x + y, subset_interior_add (add_mem_add hx hy)⟩⟩

/-- C181 broader printed Theorem 1, hard only (v0.7, pp.2--3, Eqs.5--7).
All clauses concern the same canonical angular fixed-body J. The probabilistic
input is a simple locally finite configuration having the ordinary ordered
correlation law, not a supplied asymptotic or an independently chosen J. -/
theorem fixed_body_hard_hole_and_strict_shape {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ac : IsCompact A) (av : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (fc : ∀ i, IsCompact (F i)) (fv : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (sumF : F 2 = F 0 + F 1) :
    let r := ((d : ℝ) + 1)⁻¹
    let J := physicalHardRate (d:=d)
    let hom := ∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0)
    (∀ i, 0 < J A (F i) ∧ J A (F i)=J (F i) A) ∧
    (∀ (i : Fin 3) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Set (PhysicalSpace d)) (finite : ∀ R : ℝ, ∀ ω, ((X ω) ∩ R • A).Finite),
      (∀ R : ℝ, 1 ≤ R → AEMeasurable (fun ω => (finite R ω).toFinset.card) P) →
      (∀ R : ℝ, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal P
        (fun ω => (finite R ω).toFinset) (volume.restrict (R • A)) (eq10AngularCountKernel (F
          i))) →
      (∀ R : ℝ, 1 ≤ R → 0 < P.real {ω | X ω ∩ R • A = ∅}) ∧
      Tendsto (fun R : ℝ => -Real.log (P.real {ω | X ω ∩ R • A = ∅}) / R^(d + 1)) atTop (𝓝 (J A (F
        i)))) ∧
    (∀ i (u v : PhysicalSpace d) (b : ℝ), 0<b →
      J (physicalTranslate u A) (physicalTranslate v (F i))=J A (F i) ∧
      J A (b • F i)=b^(d + 1) * J A (F i) ∧ J (b • A) (F i)=b^(d + 1) * J A (F i)) ∧
    (∀ i (B : Set (PhysicalSpace d)), IsCompact B → Convex ℝ B → (interior B).Nonempty → A ⊆ B →
      J A (F i) ≤ J B (F i) ∧ J (F i) A ≤ J (F i) B) ∧
    (∀ i (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d),
      J (M '' A) ((physicalInverseTranspose M) '' F i)=J A (F i)) ∧
    ((J A (F 0))^r + (J A (F 1))^r ≤ (J A (F 2))^r ∧
      (J (F 0) A)^r + (J (F 1) A)^r ≤ (J (F 2) A)^r) ∧
    (((J A (F 0))^r + (J A (F 1))^r=(J A (F 2))^r ↔ hom) ∧
      ((J (F 0) A)^r + (J (F 1) A)^r=(J (F 2) A)^r ↔ hom)) := by
  refine ⟨fun i => ⟨(physicalHardRate_exists_pos hd A (F i) ac (fc i) av (fv i) ai (fi i)).1,
    physicalHardRate_symmetric hd A (F i) ac (fc i) av (fv i) ai (fi i)⟩, ?_,
    fun i u v _ bp => physicalHardRate_translate_and_dilate hd A (F i) ac (fc i) av (fv i) ai (fi
      i) u v bp,
    fun i B bc bv bi sub => physicalHardRate_body_mono hd A B (F i) ac bc (fc i) av bv (fv i) ai
      bi (fi i) sub,
    fun i M => (physicalHardRate_contragredient_GL M A (F i) ac).2,
    physicalHardRate_both_weak_BM hd A ac av ai F fc fv fi sumF,
    physicalHardRate_BM_equality_iff hd A ac av ai F fc fv fi sumF⟩
  intro i Ω _ P _ X finite hn hc
  exact (observed_canonical_Fermi_hole hd A (F i) ac (fc i) av (fv i) ai (fi i)).2 P X finite hn hc

end C181Broader

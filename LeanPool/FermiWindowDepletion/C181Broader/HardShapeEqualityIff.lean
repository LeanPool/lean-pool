/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FermiHardShapeRigidity

/-! # Hard Shape Equality Iff -/

public section
noncomputable section
open Set
open scoped Pointwise
namespace C181Broader

/-- Both BM shape equalities for the actual canonical physical hard rate.
Equality, in either the observation or frequency variable, is precisely
positive homothety of the two actual bodies, not of an assumed surrogate. -/
theorem physicalHardRate_BM_equality_iff {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ha : IsCompact A) (ca : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (hf : ∀ i, IsCompact (F i)) (cf : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (sumF : F 2 = F 0 + F 1) :
    let r := ((d : ℝ) + 1)⁻¹
    let hom := ∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0)
    ((physicalHardRate A (F 0))^r + (physicalHardRate A (F 1))^r=(physicalHardRate A (F 2))^r ↔
      hom) ∧
    ((physicalHardRate (F 0) A)^r + (physicalHardRate (F 1) A)^r=(physicalHardRate (F 2) A)^r ↔
      hom) := by
  dsimp only
  have equiv : (physicalHardRate A (F 0))^((d : ℝ) + 1)⁻¹+
      (physicalHardRate A (F 1))^((d : ℝ) + 1)⁻¹=(physicalHardRate A (F 2))^((d : ℝ) + 1)⁻¹ ↔
      ∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0) := by
    constructor
    · exact physicalHardRate_frequency_equality_imp_homothetic hd A ha ca ai F hf cf fi sumF
    · rintro ⟨b, v, bp, body⟩
      obtain ⟨x, y, z, _, _, _, one, two, three, eq⟩ := canonical_hard_homothetic_equality hd A
        (F 0) ha
        (hf 0) ca (cf 0) ai (fi 0) bp v
      have a0 : physicalHardRate A (F 0)=x := one.limUnder_eq
      have a1 : physicalHardRate A (physicalTranslate v (b • F 0))=y := two.limUnder_eq
      have a2 : physicalHardRate A (F 0 + physicalTranslate v (b • F 0))=z := three.limUnder_eq
      rw [sumF, body, a0, a1, a2]
      exact eq
  refine ⟨equiv, ?_⟩
  have ex (i : Fin 3) := physicalHardRate_symmetric hd A (F i) ha (hf i) ca (cf i) ai (fi i)
  rwa [← ex 0, ← ex 1, ← ex 2]

theorem physicalHardRate_BM_strict_of_not_homothetic {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ha : IsCompact A) (ca : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (hf : ∀ i, IsCompact (F i)) (cf : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (sumF : F 2 = F 0 + F 1)
    (nh : ¬∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0)) :
    let r := ((d : ℝ) + 1)⁻¹
    (physicalHardRate A (F 0))^r + (physicalHardRate A (F 1))^r < (physicalHardRate A (F 2))^r ∧
    (physicalHardRate (F 0) A)^r + (physicalHardRate (F 1) A)^r < (physicalHardRate (F 2) A)^r :=
      by
  obtain ⟨f, a⟩ := physicalHardRate_BM_equality_iff hd A ha ca ai F hf cf fi sumF
  obtain ⟨fw, aw⟩ := physicalHardRate_both_weak_BM hd A ha ca ai F hf cf fi sumF
  exact ⟨fw.lt_of_ne (fun eq => nh (f.mp eq)), aw.lt_of_ne (fun eq => nh (a.mp eq))⟩

end C181Broader

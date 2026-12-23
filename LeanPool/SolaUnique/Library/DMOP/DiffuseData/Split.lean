/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# The capacitary split of a finite signed measure

On a bounded open `Ω ⊆ ℝⁿ` every finite signed measure `μ` on `Ω` has exactly one capacitary
decomposition `μ = μd + μp - μm` in the sense of the frozen `PLaplace.IsCapacitaryDecomposition`
`PLaplace.DMOP.existsUnique_capSplit`.

The measure theory is done for an abstract class `Pol` of sets that is closed under countable
unions, binary unions and subsets and contains `∅`; for the theorem, `Pol E` is "the image of `E`
in `ℝⁿ` is polar", whose closure properties come from `PLaplace.Capacity.wholeCap_mono` and
`PLaplace.Capacity.wholeCap_iUnion_le`.

* Existence: a measurable `Pol`-set `P` of maximal total variation (`DD1_exists_maximal`,
  approximating the supremum by a sequence and taking the union); then `μd` is the signed measure
  represented by the two Jordan parts of `μ` restricted to `Pᶜ` (equivalently, `μ` restricted to
  `Pᶜ`), and `μp`, `μm` are the Jordan parts restricted to `P`.
* Uniqueness: the union `Q` of the four polar carriers of two decompositions; both diffuse parts
  vanish on `Q`, all concentrated parts vanish off `Q`, so the diffuse parts agree, and
  `MeasureTheory.JordanDecomposition.toSignedMeasure_injective` separates the concentrated parts.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

section DD1_helpers

variable {X : Type*} [MeasurableSpace X]

/-- For a finite measure `ν` and a class `Pol` closed under countable and binary unions and
subsets, there is a measurable `Pol`-set `P` such that `ν` charges no measurable `Pol`-set off
`P`. -/
theorem DD1_exists_maximal (Pol : Set X → Prop)
    (hU : ∀ A : ℕ → Set X, (∀ j, Pol (A j)) → Pol (⋃ j, A j))
    (hU2 : ∀ E F, Pol E → Pol F → Pol (E ∪ F))
    (hmono : ∀ E F, E ⊆ F → Pol F → Pol E) (hempty : Pol ∅)
    (ν : Measure X) [IsFiniteMeasure ν] :
    ∃ P, MeasurableSet P ∧ Pol P ∧ ∀ F, MeasurableSet F → Pol F → ν (F \ P) = 0 := by
  set S : Set ENNReal :={x | ∃ E, MeasurableSet E ∧ Pol E ∧ ν E = x} with hS
  have hSne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, hempty, measure_empty⟩
  have hSbdd : BddAbove S :=
    ⟨ν Set.univ, by rintro _ ⟨E, -, -, rfl⟩; exact measure_mono (Set.subset_univ E)⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose E hEm hEpol hEν using huS
  have hPm : MeasurableSet (⋃ k, E k) := MeasurableSet.iUnion hEm
  have hPpol : Pol (⋃ k, E k) := hU E hEpol
  refine ⟨⋃ k, E k, hPm, hPpol, fun F hF hFpol => ?_⟩
  have hPge : sSup S ≤ ν (⋃ k, E k) :=
    le_of_tendsto' hu fun k => by rw [← hEν k]; exact measure_mono (Set.subset_iUnion E k)
  have hFP : Pol ((⋃ k, E k) ∪ F \ ⋃ k, E k) := hU2 _ _ hPpol (hmono _ _ Set.sdiff_subset hFpol)
  have hle : ν (⋃ k, E k) + ν (F \ ⋃ k, E k) ≤ ν (⋃ k, E k) + 0 := by
    rw [add_zero, ← measure_union Set.disjoint_sdiff_right (hF.diff hPm)]
    exact (le_sSup (show ν ((⋃ k, E k) ∪ F \ ⋃ k, E k) ∈ S from
      ⟨_, hPm.union (hF.diff hPm), hFP, rfl⟩)).trans hPge
  exact le_antisymm (ENNReal.le_of_add_le_add_left (measure_ne_top ν _) hle) bot_le

/-- Existence of the split of a finite signed measure along a class `Pol` closed under countable
and binary unions and subsets. -/
theorem DD1_exists_split (Pol : Set X → Prop)
    (hU : ∀ A : ℕ → Set X, (∀ j, Pol (A j)) → Pol (⋃ j, A j))
    (hU2 : ∀ E F, Pol E → Pol F → Pol (E ∪ F))
    (hmono : ∀ E F, E ⊆ F → Pol F → Pol E) (hempty : Pol ∅) (μ : SignedMeasure X) :
    ∃ (μd : SignedMeasure X) (μp μm : FiniteMeasure X),
      μ = μd + (μp : Measure X).toSignedMeasure - (μm : Measure X).toSignedMeasure ∧
      (∀ E : Set X, MeasurableSet E → Pol E → μd.totalVariation E = 0) ∧
      (μp : Measure X) ⟂ₘ (μm : Measure X) ∧
      (∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μp : Measure X) Eᶜ = 0) ∧
      (∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μm : Measure X) Eᶜ = 0) := by
  set j := μ.toJordanDecomposition with hj
  obtain ⟨P, hPm, hPpol, hmax⟩ :=
    DD1_exists_maximal Pol hU hU2 hmono hempty (j.posPart + j.negPart)
  let jd : JordanDecomposition X :=
    ⟨j.posPart.restrict Pᶜ, j.negPart.restrict Pᶜ,
      ((j.mutuallySingular.restrict Pᶜ).symm.restrict Pᶜ).symm⟩
  refine ⟨jd.toSignedMeasure, ⟨j.posPart.restrict P, inferInstance⟩,
    ⟨j.negPart.restrict P, inferInstance⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hsplit : ∀ ν : Measure X, [IsFiniteMeasure ν] →
        ν.toSignedMeasure = (ν.restrict P).toSignedMeasure + (ν.restrict Pᶜ).toSignedMeasure :=
      fun ν _ => (Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl
          hPm)).symm.trans
        (Measure.toSignedMeasure_add _ _)
    have hμ : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
      μ.toSignedMeasure_toJordanDecomposition.symm
    refine hμ.trans ?_
    change _ = ((j.posPart.restrict Pᶜ).toSignedMeasure - (j.negPart.restrict Pᶜ).toSignedMeasure) +
      (j.posPart.restrict P).toSignedMeasure - (j.negPart.restrict P).toSignedMeasure
    rw [hsplit j.posPart, hsplit j.negPart]
    abel
  · intro E hE hEpol
    have h := hmax E hE hEpol
    simp only [SignedMeasure.totalVariation,
      JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    rw [add_apply, Measure.restrict_apply hE, Measure.restrict_apply hE,
      ← add_apply, ← Set.sdiff_eq]
    exact h
  · exact ((j.mutuallySingular.restrict P).symm.restrict P).symm
  · exact ⟨P, hPm, hPpol, by
      change j.posPart.restrict P Pᶜ = 0
      rw [Measure.restrict_apply hPm.compl, Set.compl_inter_self, measure_empty]⟩
  · exact ⟨P, hPm, hPpol, by
      change j.negPart.restrict P Pᶜ = 0
      rw [Measure.restrict_apply hPm.compl, Set.compl_inter_self, measure_empty]⟩

/-- Uniqueness of the split of a finite signed measure along a class `Pol` closed under binary
unions and subsets. -/
theorem DD1_unique_split (Pol : Set X → Prop)
    (hU2 : ∀ E F, Pol E → Pol F → Pol (E ∪ F))
    (hmono : ∀ E F, E ⊆ F → Pol F → Pol E) {μ μd μd' : SignedMeasure X}
    {μp μm μp' μm' : FiniteMeasure X}
    (h1 : μ = μd + (μp : Measure X).toSignedMeasure - (μm : Measure X).toSignedMeasure)
    (h2 : ∀ E : Set X, MeasurableSet E → Pol E → μd.totalVariation E = 0)
    (h3 : (μp : Measure X) ⟂ₘ (μm : Measure X))
    (h4 : ∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μp : Measure X) Eᶜ = 0)
    (h5 : ∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μm : Measure X) Eᶜ = 0)
    (h1' : μ = μd' + (μp' : Measure X).toSignedMeasure - (μm' : Measure X).toSignedMeasure)
    (h2' : ∀ E : Set X, MeasurableSet E → Pol E → μd'.totalVariation E = 0)
    (h3' : (μp' : Measure X) ⟂ₘ (μm' : Measure X))
    (h4' : ∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μp' : Measure X) Eᶜ = 0)
    (h5' : ∃ E : Set X, MeasurableSet E ∧ Pol E ∧ (μm' : Measure X) Eᶜ = 0) :
    μd = μd' ∧ μp = μp' ∧ μm = μm' := by
  obtain ⟨A, hAm, hApol, hA⟩ := h4
  obtain ⟨B, hBm, hBpol, hB⟩ := h5
  obtain ⟨C, hCm, hCpol, hC⟩ := h4'
  obtain ⟨D, hDm, hDpol, hD⟩ := h5'
  set Q := (A ∪ B) ∪ (C ∪ D) with hQ
  have hQm : MeasurableSet Q := (hAm.union hBm).union (hCm.union hDm)
  have hQpol : Pol Q := hU2 _ _ (hU2 _ _ hApol hBpol) (hU2 _ _ hCpol hDpol)
  -- concentrated parts vanish off `Q`
  have hoff : ∀ (ν : FiniteMeasure X) (E : Set X), (ν : Measure X) Eᶜ = 0 → E ⊆ Q →
      ∀ S, MeasurableSet S → (ν : Measure X).toSignedMeasure (S \ Q) = 0 := by
    intro ν E hν hEQ S hS
    have hsE : S \ Q ⊆ Eᶜ := by
      intro x hx hxE
      exact hx.2 (hEQ hxE)
    rw [Measure.toSignedMeasure_apply_measurable (hS.diff hQm), measureReal_def,
      measure_mono_null hsE hν, ENNReal.toReal_zero]
  -- diffuse parts vanish on `Q`
  have hon : ∀ ν : SignedMeasure X, (∀ E : Set X, MeasurableSet E → Pol E →
      ν.totalVariation E = 0) → ∀ S, MeasurableSet S → ν (S ∩ Q) = 0 := fun ν hν S hS =>
    SignedMeasure.null_of_totalVariation_zero ν
      (hν _ (hS.inter hQm) (hmono _ _ Set.inter_subset_right hQpol))
  have hd : μd = μd' := by
    refine VectorMeasure.ext fun S hS => ?_
    have hdisj : Disjoint (S ∩ Q) (S \ Q) :=
      Set.disjoint_of_subset_left Set.inter_subset_right Set.disjoint_sdiff_right
    rw [← Set.inter_union_sdiff S Q, VectorMeasure.of_union hdisj (hS.inter hQm) (hS.diff hQm),
      VectorMeasure.of_union hdisj (hS.inter hQm) (hS.diff hQm), hon μd h2 S hS,
      hon μd' h2' S hS, zero_add, zero_add]
    have e := congrArg (fun ν : SignedMeasure X => ν (S \ Q)) (h1.symm.trans h1')
    simp only [_root_.sub_apply, _root_.add_apply] at e
    rw [hoff μp A hA (fun x hx => Or.inl (Or.inl hx)) S hS,
      hoff μm B hB (fun x hx => Or.inl (Or.inr hx)) S hS,
      hoff μp' C hC (fun x hx => Or.inr (Or.inl hx)) S hS,
      hoff μm' D hD (fun x hx => Or.inr (Or.inr hx)) S hS] at e
    simpa using e
  have hc : (⟨μp, μm, h3⟩ : JordanDecomposition X).toSignedMeasure =
      (⟨μp', μm', h3'⟩ : JordanDecomposition X).toSignedMeasure := by
    have e := h1.symm.trans h1'
    rw [hd, add_sub_assoc, add_sub_assoc] at e
    exact add_left_cancel e
  have hJ := JordanDecomposition.toSignedMeasure_injective hc
  refine ⟨hd, FiniteMeasure.toMeasure_injective ?_, FiniteMeasure.toMeasure_injective ?_⟩
  · exact congrArg JordanDecomposition.posPart hJ
  · exact congrArg JordanDecomposition.negPart hJ

end DD1_helpers

/-- On a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, every finite signed measure on `Ω` has exactly
one capacitary decomposition `μ = μd + μp - μm`. -/
theorem existsUnique_capSplit {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    ∃! d : SignedMeasure ↥(Problem.dirichlet.carrier Ω) ×
        FiniteMeasure ↥(Problem.dirichlet.carrier Ω) ×
        FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ d.1 d.2.1 d.2.2 := by
  -- The split needs neither `2 ≤ n` nor the boundedness of `Ω`.
  have _ := hn
  have hmono : ∀ E F : Set ↥(Problem.dirichlet.carrier Ω), E ⊆ F →
      IsPolar p (Subtype.val '' F) → IsPolar p (Subtype.val '' E) := fun E F hEF hF =>
    le_antisymm ((Capacity.wholeCap_mono hp (Set.image_mono hEF)).trans_eq hF) bot_le
  have hU : ∀ A : ℕ → Set ↥(Problem.dirichlet.carrier Ω),
      (∀ j, IsPolar p (Subtype.val '' A j)) → IsPolar p (Subtype.val '' ⋃ j, A j) := by
    intro A hA
    rw [Set.image_iUnion]
    exact le_antisymm ((Capacity.wholeCap_iUnion_le hp _).trans_eq (tsum_eq_zero_iff.2 hA))
      bot_le
  have hU2 : ∀ E F : Set ↥(Problem.dirichlet.carrier Ω), IsPolar p (Subtype.val '' E) →
      IsPolar p (Subtype.val '' F) → IsPolar p (Subtype.val '' (E ∪ F)) := by
    intro E F hE hF
    refine hmono _ (⋃ j : ℕ, if j = 0 then E else F)
      (Set.union_subset (Set.subset_iUnion_of_subset 0 (by simp))
        (Set.subset_iUnion_of_subset 1 (by simp))) (hU _ fun j => ?_)
    split_ifs
    exacts [hE, hF]
  have hempty : IsPolar p (Subtype.val '' (∅ : Set ↥(Problem.dirichlet.carrier Ω))) := by
    rw [Set.image_empty]
    exact isPolar_empty hp
  obtain ⟨μd, μp, μm, h⟩ :=
    DD1_exists_split (fun E => IsPolar p (Subtype.val '' E)) hU hU2 hmono hempty μ
  refine ⟨(μd, μp, μm), h, ?_⟩
  rintro ⟨μd', μp', μm'⟩ ⟨h1', h2', h3', h4', h5'⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2, e3⟩ := DD1_unique_split (fun E => IsPolar p (Subtype.val '' E)) hU2 hmono
    h1' h2' h3' h4' h5' h1 h2 h3 h4 h5
  exact Prod.ext e1 (Prod.ext e2 e3)

end PLaplace.DMOP

end

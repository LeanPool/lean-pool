/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi

/-!
# Weak convergence after folding (`foldlem#vague`)

Clause (fo6). A compactly supported continuous test on the folded
patch gives a continuous test on the closure by adding its reflection, pulling back by the
inverse chart, and extending by zero.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem target_nonneg {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ Ψ.target) (hxΩ : x ∈ closure (Ω : Set (Fin (k + 1) → ℝ))) :
    0 ≤ Ψ.symm x (Fin.last k) := by
  by_contra! h
  have hm := Ψ.map_target hx
  rw [hΨ.1] at hm
  have hbad : x ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [← hΨ.2.2.2.2]
    exact ⟨Ψ.symm x, ⟨hm, h⟩, Ψ.right_inv hx⟩
  exact hbad.2 hxΩ

private theorem reflect_source {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {y : Fin (k + 1) → ℝ} (hy : y ∈ Ψ.source) :
    reflectLast y ∈ Ψ.source := by
  rw [hΨ.1] at hy ⊢
  change ∀ i ∈ Set.univ, reflectLast y i ∈ Set.Ioo (-1 : ℝ) 1
  change ∀ i ∈ Set.univ, y i ∈ Set.Ioo (-1 : ℝ) 1 at hy
  intro i hi
  specialize hy i hi
  rw [X4_reflectLast_apply]
  split_ifs
  · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · exact hy

private theorem nonneg_mem_image {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) {y : Fin (k + 1) → ℝ}
    (hy : y ∈ foldedPatch Ω Ψ O hO) (hyn : 0 ≤ y (Fin.last k)) : y ∈ Ψ.symm '' O := by
  rcases hy with hy | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · exact hy
  · have h := target_nonneg hO.1 (hO.2.1 hx).1 (hO.2.1 hx).2
    rw [X4_reflectLast_last] at hyn
    rw [X4_reflectLast_of_last_eq_zero (le_antisymm (neg_nonneg.mp hyn) h)]
    exact Set.mem_image_of_mem _ hx

/-- `foldlem#vague`: weak convergence on the closure gives vague
convergence on the folded patch. -/
theorem foldlem.vague {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (α : ℕ → SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (α₀ : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hα : ∀ φ : C(↥(closure (Ω : Set (Fin (k + 1) → ℝ))), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•α₀)))
    (Φ : (Fin (k + 1) → ℝ) → ℝ) (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : tsupport Φ ⊆ foldedPatch Ω Ψ O hO) :
    Tendsto (fun j => ∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO (α j))) atTop
      (𝓝 (∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α₀))) := by
  classical
  let D := closure (Ω : Set (Fin (k + 1) → ℝ))
  let S := foldedPatch Ω Ψ O hO
  let ψ : (Fin (k + 1) → ℝ) → ℝ := fun y => Φ y + Φ (reflectLast y)
  let K := tsupport Φ ∪ reflectLast '' tsupport Φ
  have hKs : K ⊆ S := by
    refine Set.union_subset hΦs ?_
    change reflectLast '' tsupport Φ ⊆ foldedPatch Ω Ψ O hO
    rw [← foldedPatch_reflect Ω Ψ O hO]
    exact Set.image_mono hΦs
  have hSs : S ⊆ Ψ.source := by
    rintro y (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact Ψ.map_target (hO.2.1 hx).1
    · exact reflect_source hO.1 (Ψ.map_target (hO.2.1 hx).1)
  have hKc : IsCompact K := hΦc.union (hΦc.image X4_continuous_reflectLast)
  have hK : IsClosed (Subtype.val ⁻¹' (⇑Ψ '' K) : Set D) :=
    (hKc.image_of_continuousOn (Ψ.continuousOn.mono (hKs.trans hSs))).isClosed.preimage
      continuous_subtypeVal
  have hψ : Continuous ψ := hΦ.add (hΦ.comp X4_continuous_reflectLast)
  have hψK {y : Fin (k + 1) → ℝ} (hy : ψ y ≠ 0) : y ∈ K := by
    by_contra hn
    have h₁ : y ∉ tsupport Φ := fun hy => hn (Or.inl hy)
    have h₂ : y ∉ reflectLast '' tsupport Φ := fun hy => hn (Or.inr hy)
    have hz : reflectLast y ∉ tsupport Φ := fun hm =>
      h₂ ⟨reflectLast y, hm, X4_reflectLast_reflectLast y⟩
    exact hy (by simp [ψ, image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport hz])
  let g : D → ℝ := fun x => if (x : Fin (k + 1) → ℝ) ∈ Ψ.target then ψ (Ψ.symm x) else 0
  have hgs : Function.support g ⊆ Subtype.val ⁻¹' (⇑Ψ '' K) := by
    intro x hx
    change g x ≠ 0 at hx
    by_cases ht : (x : Fin (k + 1) → ℝ) ∈ Ψ.target
    · exact ⟨Ψ.symm x, hψK (by simpa only [show g x = ψ (Ψ.symm x) from ite_eq_left ht] using
        hx), Ψ.right_inv ht⟩
    · exact (hx (ite_eq_right ht)).elim
  have hgc : Continuous g := continuous_of_tsupport fun x hx => by
    obtain ⟨y, hy, he⟩ := (closure_minimal hgs hK) hx
    have ht : (x : Fin (k + 1) → ℝ) ∈ Ψ.target := he ▸ Ψ.map_source (hSs (hKs hy))
    have hn : ∀ᶠ z : D in 𝓝 x, (z : Fin (k + 1) → ℝ) ∈ Ψ.target :=
      (Ψ.open_target.preimage continuous_subtypeVal).mem_nhds ht
    have hc : ContinuousAt (fun z : D => ψ (Ψ.symm z)) x :=
      hψ.continuousAt.comp (((Ψ.continuousOn_symm.continuousAt
        (Ψ.open_target.mem_nhds ht))).comp continuous_subtypeVal.continuousAt)
    exact hc.congr (hn.mono fun z hz => (ite_eq_left hz).symm)
  have hgO {x : D} (hx : (x : Fin (k + 1) → ℝ) ∉ O) : g x = 0 := by
    by_cases ht : (x : Fin (k + 1) → ℝ) ∈ Ψ.target
    · rw [show g x = ψ (Ψ.symm x) from ite_eq_left ht]
      by_contra! hn
      obtain ⟨z, hz, he⟩ := nonneg_mem_image hO (hKs (hψK hn)) (target_nonneg hO.1 ht x.property)
      have := congrArg (⇑Ψ) he
      rw [Ψ.right_inv (hO.2.1 hz).1, Ψ.right_inv ht] at this
      exact hx (this ▸ hz)
    · exact ite_eq_right ht
  have hOm : MeasurableSet (Subtype.val ⁻¹' O : Set D) := by
    obtain ⟨W, hW, rfl⟩ := hO.2.2
    exact measurable_subtypeVal (hW.measurableSet.inter isClosed_closure.measurableSet)
  obtain ⟨C, hC⟩ := hΦc.exists_bound_of_continuous hΦ
  have heq (μ : SignedMeasure D) :
      ∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO μ) = ∫ᵛ x, g x ∂<•μ := by
    rw [← VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (foldedPatch_isOpen Ω Ψ O hO).measurableSet
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun hs => hy (hΦs hs)))]
    have h := (foldMeasure_integral Ω Ψ O hO μ Φ
      (hΦ.comp continuous_subtypeVal).measurable ⟨C, fun y _ => hC y⟩).2.2
    refine h.trans ((VectorMeasure.setIntegral_congr_fun (fun x hx => ?_)).trans
      (VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hOm (fun _ hx => hgO hx)))
    exact (ite_eq_left (hO.2.1 hx).1).symm
  simpa only [heq] using (show Tendsto (fun j => ∫ᵛ x, g x ∂<•(α j)) atTop
    (𝓝 (∫ᵛ x, g x ∂<•α₀)) from hα ⟨g, hgc⟩)

end PLaplace.Paper

end

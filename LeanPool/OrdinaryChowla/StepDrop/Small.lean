/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Section

/-! # Height of the lifted rational subgroup

A section lifts a spanning set of the subgroup in the quotient.
The original top layer supplies the remaining generators. Independent
generators are then selected and padded to the ambient dimension. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Module
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M N ι : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s t r d e f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (Q : RationalFilteredNilmanifold N r f)

theorem Small.of_spanning [Finite ι] {p : ℝ} (hp : 0 ≤ p) (K : LieSubalgebra ℚ L)
    (v : ι → L) (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hh : ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p) : Small D K p := by
  let _ := Fintype.ofFinite ι
  classical
  let : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a ha
  have hd : Fintype.card κ ≤ Fintype.card (Fin d) :=
    (hlin.fintype_card_le_finrank).trans_eq (finrank_eq_card_basis D.basis)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hd
  let u := Function.extend j (v ∘ a) (fun _ => 0)
  have hu (i : κ) : u (j i) = v (a i) := j.injective.extend_apply _ _ _
  have hor (i : Fin d) : u i = 0 ∨ ∃ k, u i = v (a k) := by
    by_cases h : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := h
      exact Or.inr ⟨k, hu k⟩
    · exact Or.inl (Function.extend_apply' (f := j) _ _ _ h)
  refine ⟨u, le_antisymm ?_ ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hor i with h | ⟨k, h⟩
    · rw [h]; exact Submodule.zero_mem _
    · rw [h, ← hv]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rw [← hv, ← hspan]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨j k, hu k⟩
  · intro i l
    rcases hor i with h | ⟨k, h⟩
    · simpa [h, rationalLogHeight] using hp
    · rw [h]; exact hh _ _

theorem span_preimage (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M) (hB : Function.RightInverse B ψ)
    (K : LieSubalgebra ℚ N) (k : ι → M) (v : Fin f → N)
    (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule) :
    Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v))) = (K.comap ψ).toSubmodule := by
  let V := Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v)))
  have hk' : Submodule.span ℚ (Set.range k) ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  have hB' : K.toSubmodule.map B ≤ V := by
    rw [← hv, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨Sum.inr j, rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl j =>
      change ψ (k j) ∈ K
      rw [(hk _).mpr (Submodule.subset_span ⟨j, rfl⟩)]
      exact LieSubalgebra.zero_mem _
    | inr j =>
      change ψ (B (v j)) ∈ K.toSubmodule
      rw [hB, ← hv]
      exact Submodule.subset_span ⟨j, rfl⟩
  · intro y hy
    have h₁ : y - B (ψ y) ∈ V := hk' ((hk _).mp (by rw [map_sub, hB, sub_self]))
    have h₂ : B (ψ y) ∈ V := hB' ⟨ψ y, hy, rfl⟩
    simpa only [sub_add_cancel] using V.add_mem h₁ h₂

theorem Small.through [Finite ι] {p : ℝ} (hp : 0 ≤ p)
    (he : (e : ℝ) ≤ p) (hf : (f : ℝ) ≤ p)
    (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M)
    (hφ : MatrixBound E D φ.toLinearMap p) (hB : MatrixBound Q E B p)
    (hsec : Function.RightInverse B ψ)
    (k : ι → M) (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hk' : ∀ i j, rationalLogHeight (E.basis.repr (k i) j) ≤ p)
    (K : LieSubalgebra ℚ N) (hK : Small Q K p) :
    Small D (Chowla.StepDrop.through φ ψ K) (((p + 2) ^ 4 + 2) ^ 4) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨v, hv, hv'⟩ := hK
  let u := Sum.elim k (B ∘ v)
  have hspan : Submodule.span ℚ (Set.range (φ.toLinearMap ∘ u)) =
      (Chowla.StepDrop.through φ ψ K).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span, span_preimage ψ B hsec K k v hk hv]
    rfl
  have hpr : p ≤ (p + 2) ^ 4 := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
    (le_self_pow₀ (by linarith) (by decide))
  apply Small.of_spanning D (by positivity) _ _ hspan
  intro i
  apply MatrixBound.apply E D (hp.trans hpr) (he.trans hpr) (hφ.mono E D hpr)
  cases i with
  | inl j => exact fun i => (hk' j i).trans hpr
  | inr j => exact MatrixBound.apply Q E hp hf hB _ (hv' j)

theorem top_span (A : RationalFilteredNilmanifold M (t + 1) e) (x : M) :
    topProjection A.filtration x = 0 ↔
      x ∈ Submodule.span ℚ (Set.range (fun j => (A.layerBasis (Fin.last t).castSucc j : M))) := by
  let P := A.filtration.layer (t + 1)
  let b := A.layerBasis (Fin.last t).castSucc
  have h : Submodule.span ℚ (Set.range (P.subtype ∘ b)) = P := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, P.range_subtype]
  change topProjection A.filtration x = 0 ↔ x ∈ Submodule.span ℚ (Set.range (P.subtype ∘ b))
  rw [h]
  exact lieQuotientMap_eq_zero _ _

end Chowla.StepDrop

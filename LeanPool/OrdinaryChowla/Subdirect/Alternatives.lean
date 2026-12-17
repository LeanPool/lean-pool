/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.ImageRepresentatives
public import LeanPool.OrdinaryChowla.Progressions.Linear.AdaptedBasisGeometry
public import LeanPool.OrdinaryChowla.Subdirect.Graph

/-! # Height-controlled subdirect product alternatives -/

@[expose] public section
noncomputable section

/-! ## Bounded spanning sets and adapted rational bases -/

section

open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Vectors whose coordinates have bounded numerator and denominator. -/
def small (e : Basis (Fin m) ℚ L) (H : ℕ) : Set L :=
  {x | ∀ i, RationalHeightLE (e.repr x i) H}

/-- A bounded family of generators suffices, with no bound on its cardinality. -/
def Generated (e : Basis (Fin m) ℚ L) (U : Submodule ℚ L) (H : ℕ) : Prop :=
  Submodule.span ℚ (small e H ∩ (U : Set L)) = U

theorem Generated.of_span {ι : Type*} (v : ι → L)
    (h : Submodule.span ℚ (Set.range v) = U) (hv : ∀ i, v i ∈ small e H) :
    Generated e U H := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨hv i, by rw [← h]; exact Submodule.subset_span (Set.mem_range_self i)⟩

theorem Generated.mono {F : ℕ} (h : Generated e U H) (hle : H ≤ F) :
    Generated e U F := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun x hx => ⟨fun i => (hx.1 i).mono hle, hx.2⟩

theorem Generated.subset (h : Generated e U H) (hle : U ≤ V) :
    U ≤ Submodule.span ℚ (small e H ∩ (V : Set L)) := by
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hle hx.2⟩

theorem Generated.sup (h : Generated e U H) (g : Generated e V H) :
    Generated e (U ⊔ V) H :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (sup_le (h.subset le_sup_left) (g.subset le_sup_right))

theorem span_small (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (small e H) = ⊤ := by
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact fun j => (basis_repr_height_one e i j).mono hH

theorem layer_generated (e : Basis (Fin m) ℚ L)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    Generated e (layer L n).toSubmodule (lieCoordinateHeight m H n) := by
  obtain ⟨r, _, v, hv, hb⟩ := exists_bounded_layer_spanning e hc n
  rw [Fintype.card_fin] at hb
  exact Generated.of_span v hv hb

theorem bounded_flag {n : ℕ} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (P : Fin n → Submodule ℚ L) (hP : Antitone P) (h : ∀ i, Generated e (P i) H) :
    ∃ (b : Basis (Fin m) ℚ L) (k : Fin n → ℕ),
      (∀ j, b j ∈ small e H) ∧ (∀ i, k i ≤ m) ∧ ∀ i, P i = basisTail b (k i) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set P hP (small e H) (span_small e hH) h
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b, w, hw, _, hb, he⟩ := hf
  exact ⟨b, fun i => weightCut w i.val, hb, fun _ => weightCut_le _ _,
    fun i => (he i).trans (span_weight_gt_eq_basisTail b w hw i.val)⟩

/-- Any spanning family contains a basis. -/
theorem basis_from_span (e : Basis (Fin m) ℚ L) (S : Set L)
    (hS : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin m) ℚ L, ∀ j, b j ∈ S := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set (fun _ : Fin 0 => (⊤ : Submodule ℚ L))
    (fun _ _ _ => le_rfl) S hS (fun i => Fin.elim0 i)
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b, _, _, _, hb, _⟩ := hf
  exact ⟨b, hb⟩

end Chowla.Subdirect

end

/-! ## Bounded annihilators and bounded maps from bounded generators -/

section

open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Matrix-entry bound for a linear map in a specified basis. -/
def MapHeight (e : Basis (Fin m) ℚ L) (φ : L →ₗ[ℚ] L) (H : ℕ) : Prop :=
  ∀ i, φ (e i) ∈ small e H

/-- All values of the form on the given basis have bounded rational height. -/
def FormHeight (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (H : ℕ) : Prop :=
  ∀ i, RationalHeightLE (χ (e i)) H

theorem bounded_annihilator (hH : 1 ≤ H) (h : Generated e U H) (hu : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (rationalSolveHeight m H) := by
  obtain ⟨b, k, hb, hk, he⟩ := bounded_flag e hH (fun _ : Fin 1 => U)
    (fun _ _ _ => le_rfl) (fun _ => h)
  have h₀ : 0 < k 0 := by
    by_contra! hn
    exact hu ((he 0).trans (by rw [Nat.eq_zero_of_le_zero hn, basisTail_zero]))
  let i : Fin m := ⟨0, h₀.trans_le (hk 0)⟩
  refine ⟨b.coord i, ?_, ?_, ?_⟩
  · intro hzero
    have ht := DFunLike.congr_fun hzero (b i)
    simp [Basis.coord_apply] at ht
  · intro x hx
    rw [he 0] at hx
    exact hx i h₀
  · have hinv := inverse_basis_entries_height e b hH hb
    rw [Fintype.card_fin] at hinv
    exact fun j => hinv j i

/-- Height allowance for the matrix obtained by solving the rational system. -/
def mapCost (m H : ℕ) : ℕ := (m + 1) * (rationalSolveHeight m H * H) ^ m

theorem map_height_of_basis (e b : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (hb : ∀ i, b i ∈ small e H) (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (b i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  have hinv := inverse_basis_entries_height e b hH hb
  rw [Fintype.card_fin] at hinv
  intro i j
  have hsum := rationalHeightLE_sum (fun t => b.repr (e i) t * e.repr (φ (b t)) j)
    (fun t => (hinv i t).mul (hφ t j))
  rw [Fintype.card_fin] at hsum
  change RationalHeightLE (e.coord j (φ (e i))) _
  rw [← b.sum_repr (e i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hsum

theorem map_height_of_span {ι : Type*} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (v : ι → L) (h : Submodule.span ℚ (Set.range v) = ⊤) (hv : ∀ i, v i ∈ small e H)
    (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (v i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  obtain ⟨b, hb⟩ := basis_from_span e _ h
  refine map_height_of_basis e b hH ?_ φ ?_
  · intro i
    obtain ⟨a, ha⟩ := hb i
    rw [← ha]
    exact hv a
  · intro i
    obtain ⟨a, ha⟩ := hb i
    rw [← ha]
    exact hφ a

theorem span_projection {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (π : L × L →ₗ⁅ℚ⁆ L) :
    Submodule.span ℚ (Set.range (fun i => π (v i))) = (π.comp K.incl).range.toSubmodule := by
  change Submodule.span ℚ (Set.range (π.toLinearMap ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, h]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, y.property, rfl⟩

end Chowla.Subdirect

end

open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem Graph.left_top (h : Graph K φ) : (left K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨(x, φ.symm x), (h _ _).mpr (φ.apply_symm_apply x).symm⟩, rfl⟩

theorem Graph.right_top (h : Graph K φ) : (right K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨⟨(φ y, y), (h _ _).mpr rfl⟩, rfl⟩

theorem Graph.bounded (hg : Graph K φ) (hH : 1 ≤ H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
      MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  have he (i : ι) : (v i).1 = φ (v i).2 := by
    apply (hg _ _).mp
    change v i ∈ K.toSubmodule
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hL : Submodule.span ℚ (Set.range (fun i => (v i).1)) = ⊤ :=
    (span_projection v h (LieHom.fst ℚ L L)).trans hg.left_top
  have hR : Submodule.span ℚ (Set.range (fun i => (v i).2)) = ⊤ :=
    (span_projection v h (LieHom.snd ℚ L L)).trans hg.right_top
  constructor
  · apply map_height_of_span e hH _ hR hr
    intro i
    change φ (v i).2 ∈ small e H
    rw [← he i]
    exact hl i
  · apply map_height_of_span e hH _ hL hl
    intro i
    change φ.symm (v i).1 ∈ small e H
    rw [he i, φ.symm_apply_apply]
    exact hr i

theorem input_le_layer_cost (m H n : ℕ) : H ≤ lieCoordinateHeight m H n := by
  refine le_trans ?_ (lieCoordinateHeight_mono_length m H (Nat.zero_le n))
  simp only [lieCoordinateHeight, pow_zero, pow_one]
  omega

/-- Height bound for a separating form in Lie algebra coordinates. -/
def formCost (m H : ℕ) : ℕ := rationalSolveHeight m (lieCoordinateHeight m H 1)

theorem bounded_horizontal (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (h : Generated e U H) (hu : U ⊔ comm L ≠ ⊤) :
    ∃ χ, χ ≠ 0 ∧ Horizontal χ ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (formCost m H) := by
  have hg := (h.mono (input_le_layer_cost m H 1)).sup (layer_generated e hc 1)
  obtain ⟨χ, hχ, hker, hh⟩ := bounded_annihilator (lieCoordinateHeight_pos _ _ _) hg hu
  obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ, hχ, (horizontal_iff χ).mpr h₂, h₁, hh⟩

/-- The horizontal obstructions and both directions of the graph have
    bounds independent of the size of the supplied spanning family. -/
theorem bounded_alternatives (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    (∃ χ, Obstruction K χ ∧ FormHeight e χ (formCost m H)) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
        MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  classical
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases h₁ : LeftCenter K
      · exact Or.inl h₁
      right
      by_cases h₂ : RightCenter K
      · exact Or.inl h₂
      obtain ⟨φ, hg⟩ := graph_of_abelianization hnil hd hL hR h₁ h₂
      exact Or.inr ⟨φ, hg, hg.bounded hH v h hl hr⟩
    have hgen : Generated e (right K).range.toSubmodule H :=
      Generated.of_span _ (span_projection v h (LieHom.snd ℚ L L)) hr
    obtain ⟨χ, hχ, hh, hker, hb⟩ := bounded_horizontal hc hgen hR
    exact Or.inl ⟨χ, ⟨hχ, hh, Or.inr
      (fun x y hxy => hker ((right K).mem_range_self ⟨(x, y), hxy⟩))⟩, hb⟩
  have hgen : Generated e (left K).range.toSubmodule H :=
    Generated.of_span _ (span_projection v h (LieHom.fst ℚ L L)) hl
  obtain ⟨χ, hχ, hh, hker, hb⟩ := bounded_horizontal hc hgen hL
  exact Or.inl ⟨χ, ⟨hχ, hh, Or.inl
    (fun x y hxy => hker ((left K).mem_range_self ⟨(x, y), hxy⟩))⟩, hb⟩

end Chowla.Subdirect

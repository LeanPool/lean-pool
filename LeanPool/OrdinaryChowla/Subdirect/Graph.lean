/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Lower

/-! # The obstruction trichotomy and the rational graph -/

@[expose] public section
noncomputable section

/-! ## Detecting the one-sided center from a nonzero kernel -/

section

open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- A subspace stable under bracketing and missing the full one-dimensional
    center must vanish. This induction starts at the last central layer
    and does not require a choice of a flag of ideals. -/
theorem zero_of_missing_center (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (P : L → Prop) (hsmul : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (hbr : ∀ x y : L, P x → P ⁅y, x⁆)
    (h : ¬ ∀ z ∈ center ℚ L, P z) :
    ∀ x, P x → x = 0 := by
  classical
  suffices h₀ : ∀ x ∈ layer L 0, P x → x = 0 from
    fun x hx => h₀ x (LieSubmodule.mem_top _) hx
  refine Nat.decreasingInduction (motive := fun n _ => ∀ x ∈ layer L n, P x → x = 0)
    ?_ ?_ (Nat.zero_le s)
  · intro n _ ih x hx hp
    have hc : x ∈ center ℚ L := fun y => ih _ (bracket_mem y hx) (hbr x y hp)
    by_contra hne
    apply h
    intro z hz
    have hx' : (⟨x, hc⟩ : center ℚ L) ≠ 0 := fun he => hne (congrArg Subtype.val he)
    obtain ⟨c, he⟩ := exists_smul_eq_of_finrank_eq_one hd hx' ⟨z, hz⟩
    have he' : c • x = z := congrArg Subtype.val he
    exact he' ▸ hsmul c x hp
  · rw [hnil]
    exact fun x hx _ => (LieSubmodule.mem_bot x).mp hx

variable (K : LieSubalgebra ℚ (L × L))

/-- Projection of the given Lie subalgebra to the first factor. -/
def left : K →ₗ⁅ℚ⁆ L := (LieHom.fst ℚ L L).comp K.incl

/-- Projection to the second factor. -/
def right : K →ₗ⁅ℚ⁆ L := (LieHom.snd ℚ L L).comp K.incl

@[simp] theorem left_apply (u : K) : left K u = u.val.1 := rfl

@[simp] theorem right_apply (u : K) : right K u = u.val.2 := rfl

/-- The subalgebra contains the center in the first factor. -/
def LeftCenter : Prop := ∀ z ∈ center ℚ L, (z, 0) ∈ K

/-- The subalgebra contains the center in the second factor. -/
def RightCenter : Prop := ∀ z ∈ center ℚ L, (0, z) ∈ K

theorem right_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (h : ¬ LeftCenter K) :
    Function.Injective (right K) := by
  have h₀ : ∀ x, (x, 0) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (x, 0) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u, rfl⟩ := hL y
      simpa only [left_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.2 = b.val.2 := he
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp (h₀ _ ?_)) he')
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1, a.val.2) ∈ K from a.property)
      (show (b.val.1, b.val.2) ∈ K from b.property)

theorem left_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hR : Function.Surjective (right K)) (h : ¬ RightCenter K) :
    Function.Injective (left K) := by
  have h₀ : ∀ x, (0, x) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (0, x) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u, rfl⟩ := hR y
      simpa only [right_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using
        K.lie_mem u.property hx
  intro a b he
  have he' : a.val.1 = b.val.1 := he
  refine Subtype.ext (Prod.ext he' (sub_eq_zero.mp (h₀ _ ?_)))
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1, a.val.2) ∈ K from a.property)
      (show (b.val.1, b.val.2) ∈ K from b.property)

end Chowla.Subdirect

end

open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {K : LieSubalgebra ℚ (L × L)}

/-- The automorphism sends the second projection to the first. -/
def Graph (K : LieSubalgebra ℚ (L × L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x y, (x, y) ∈ K ↔ x = φ y

theorem graph_of_surjective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (hR : Function.Surjective (right K))
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ := by
  let e := LieEquiv.ofBijective (left K) ⟨left_injective K hnil hd hR hr, hL⟩
  let d := LieEquiv.ofBijective (right K) ⟨right_injective K hnil hd hL hl, hR⟩
  refine ⟨d.symm.trans e, ?_⟩
  intro x y
  constructor
  · intro hxy
    let u : K := ⟨(x, y), hxy⟩
    change e u = e (d.symm (d u))
    rw [d.symm_apply_apply]
  · intro he
    have h1 : (d.symm y).val.1 = x := he.symm
    have h2 : (d.symm y).val.2 = y := d.apply_symm_apply y
    rw [← show (d.symm y).val = (x, y) from Prod.ext h1 h2]
    exact (d.symm y).property

theorem Graph.unique {φ ψ : L ≃ₗ⁅ℚ⁆ L} (hφ : Graph K φ) (hψ : Graph K ψ) : φ = ψ := by
  apply LieEquiv.ext
  intro y
  exact (hψ _ _).mp ((hφ _ _).mpr rfl)

theorem surjective_of_abelianization {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (hnil : layer L s = ⊥) (g : M →ₗ⁅ℚ⁆ L) (h : g.range.toSubmodule ⊔ comm L = ⊤) :
    Function.Surjective g := by
  intro x
  exact (g.mem_range x).mp (by rw [subalgebra_eq_top hnil g.range h]; trivial)

theorem graph_of_abelianization (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : (left K).range.toSubmodule ⊔ comm L = ⊤)
    (hR : (right K).range.toSubmodule ⊔ comm L = ⊤)
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ :=
  graph_of_surjective hnil hd (surjective_of_abelianization hnil _ hL)
    (surjective_of_abelianization hnil _ hR) hl hr

/-- A horizontal form killing one of the two projected subalgebras. -/
def Obstruction (K : LieSubalgebra ℚ (L × L)) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  χ ≠ 0 ∧ Horizontal χ ∧
    ((∀ x y, (x, y) ∈ K → χ x = 0) ∨ (∀ x y, (x, y) ∈ K → χ y = 0))

theorem alternatives (hnil : layer L s = ⊥) (hd : Module.finrank ℚ (center ℚ L) = 1)
    (K : LieSubalgebra ℚ (L × L)) :
    (∃ χ, Obstruction K χ) ∨ LeftCenter K ∨ RightCenter K ∨ ∃ φ, Graph K φ := by
  classical
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases hl : LeftCenter K
      · exact Or.inl hl
      right
      by_cases hr : RightCenter K
      · exact Or.inl hr
      exact Or.inr (graph_of_abelianization hnil hd hL hR hl hr)
    obtain ⟨χ, hχ, hker⟩ := separating_form _ hR
    obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hker
    exact Or.inl ⟨χ, hχ, (horizontal_iff χ).mpr h₂, Or.inr
      (fun x y hxy => h₁ ((right K).mem_range_self ⟨(x, y), hxy⟩))⟩
  obtain ⟨χ, hχ, hker⟩ := separating_form _ hL
  obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hker
  exact Or.inl ⟨χ, hχ, (horizontal_iff χ).mpr h₂, Or.inl
    (fun x y hxy => h₁ ((left K).mem_range_self ⟨(x, y), hxy⟩))⟩

end Chowla.Subdirect

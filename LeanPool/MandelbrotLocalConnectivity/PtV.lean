/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtP
public import LeanPool.MandelbrotLocalConnectivity.PtR

/-! # Bushes in the normal form: the pair of degree 1, and heights of all bushes of a level

Package B6 of `notes-review/PartB-blueprint.md`, M4 (`d = 1`) and the trap "`BddW` speaks of the
bush of `0`": `f^m` takes the bush `X₁` to `X₂` without critical points. In the filled covers it
is the identity, over the lift `ι` of the
inclusion; so the height at `X₁` is at least that at `X₂`. (There is no factor 2: `f^(p-i)` has
degree 1 on the bush `i ≠ 0`.) -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

/--
the data in the plane: `f^m` takes the bush `X₁` to `X₂`, and no critical value of `f^m` is in `X₂`
-/
structure Pl₁ (c : ℂ) (V 𝒦 X₁ X₂ : Set ℂ) (m : ℕ) : Prop where
  bdd : Bornology.IsBounded V
  pull : ∀ z, (f c)^[m] z ∈ V → z ∈ V
  inv : ∀ z ∈ 𝒦, (f c)^[m] z ∈ 𝒦
  pre : ∀ z ∈ 𝒦, (f c)^[m] z ∈ X₂ → z ∈ X₁
  maps : ∀ z ∈ X₁, (f c)^[m] z ∈ X₂
  surj : X₂ ⊆ (f c)^[m] '' X₁
  orb : ∀ i < m, (f c)^[i] c ∈ 𝒦
  off : ∀ i < m, (f c)^[i] c ∉ X₂

/-- the pair of degree 1 between two filled covers -/
structure Sgl (F : ℂ → ℂ) (X₁ X₂ K₁ K₂ : Set ℂ) (ρ₁ ρ₂ : ℂ → ℂ) (ι : ℂ → ℂ) : Prop where
  self : Self ι
  zero : ι 0 = 0
  comm : ∀ x, ‖x‖ < 1 → F (ρ₁ (ι x)) = ρ₂ x
  mem : ∀ x, ‖x‖ < 1 → (ι x ∈ K₁ ↔ x ∈ K₂)
  onto : ∀ y ∈ K₁, ∃ x ∈ K₂, ι x = y
  inj : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → ι x = ι y → x ∈ K₂ → x = y
  img₁ : ρ₁ '' K₁ = X₁
  img₂ : ρ₂ '' K₂ = X₂
  inj₂ : InjOn ρ₂ K₂

private lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-- **the pair of degree 1** -/
theorem pair_single {c : ℂ} {V 𝒦 X₁ X₂ : Set ℂ} {m : ℕ} (H : Pl₁ c V 𝒦 X₁ X₂ m) {h₁ h₂ : ℝ}
    {P₁ P₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ} {ρ₁ E₁ ρ₂ E₂ : ℂ → ℂ}
    (F₁ : Filled V 𝒦 X₁ h₁ P₁ (ball 0 1) K₁ ρ₁ E₁)
    (F₂ : Filled V 𝒦 X₂ h₂ P₂ (ball 0 1) K₂ ρ₂ E₂) (h0 : (0 : ℂ) ∈ K₁)
    (hα : (f c)^[m] (ρ₁ 0) = ρ₂ 0) :
    ∃ ι : ℂ → ℂ, Sgl (f c)^[m] X₁ X₂ K₁ K₂ ρ₁ ρ₂ ι ∧ InjOn ι (K₂ ∪ E₂ '' S (h₂ / 2)) :=
  by
  have hi2 := rho_inj F₂
  have k2 : ∀ y ∈ ball (0 : ℂ) 1, ρ₂ y ∈ 𝒦 → y ∈ K₂ := fun y hy h => F₂.pre ▸ ⟨hy, h⟩
  have k2' : ∀ y ∈ K₂, ρ₂ y ∈ X₂ := fun y hy => F₂.img ▸ mem_image_of_mem ρ₂ hy
  obtain ⟨W, w1, w2, w3, -⟩ :=
    lift_free (c := c) (W₀ := ρ₂) F₂.holo b0 m (b := ρ₁ 0) hα fun i hi x hx e =>
      H.off i hi (e ▸ k2' _ (k2 x hx (e ▸ H.orb i hi)))
  have hh := F₂.ac.h_pos
  have cE := colE F₂
  have hS2 : S (h₂ / 2) ⊆ S h₂ := S_mono (by linarith)
  set N := D K₂ E₂ (h₂ / 2) with hN
  have Nb : N ⊆ ball 0 1 :=
    union_subset F₂.sub (by rintro _ ⟨z, hz, rfl⟩; exact (F₂.e_maps (hS2 hz)).1)
  have hWi : InjOn W N := fun x hx y hy e =>
    hi2 hx hy (by rw [← w2 x (Nb hx), e, w2 y (Nb hy)])
  have eT : {x : ℂ | ‖x‖ < 1 ∧ id x ∈ K₂} = K₂ := by ext x; exact ⟨fun h => h.2, fun h =>
      ⟨mem_ball1.1 (F₂.sub h), h⟩⟩
  obtain ⟨ι, i1, i2, i3, i4, i5, i6⟩ :=
    lift_pair F₁ F₂ h0 (g := id) ⟨differentiableOn_id, mapsTo_id _⟩
      (by rw [eT]; exact fcont F₂) (cE.nhd _ (by linarith) (by linarith))
      (cE.isConnected_D (by linarith) (by linarith)) (hull_D cE (by linarith) (by linarith))
      (by rw [eT]; exact subset_union_left) Nb w1 hWi (fun x hx => w2 x hx) H.pull H.bdd
      H.inv H.pre H.maps (a := 0) (by simp) w3
  have hcomm : ∀ x, ‖x‖ < 1 → (f c)^[m] (ρ₁ (ι x)) = ρ₂ x := fun x hx => by
    rw [i2 x (mem_ball1.2 hx)]; exact w2 x (mem_ball1.2 hx)
  have hmem : ∀ x, ‖x‖ < 1 → (ι x ∈ K₁ ↔ x ∈ K₂) := fun x hx =>
    ⟨i5 x hx, fun h => by
      obtain ⟨u, hu, e⟩ := H.surj (k2' x h)
      obtain ⟨u, hu', rfl⟩ : u ∈ ρ₁ '' K₁ := F₁.img.symm ▸ hu
      obtain ⟨x', h1, h2, rfl⟩ := i6 u hu'
      have h2 : x' ∈ K₂ := h2
      rw [hcomm x' h1] at e
      rwa [← hi2 (.inl h2) (.inl h) e]⟩
  refine
    ⟨ι,
      ⟨⟨i1.1, i1.2⟩, i3, hcomm, hmem, fun y hy => by
        obtain ⟨x, -, h2, h3⟩ := i6 y hy
        exact ⟨x, h2, h3⟩, fun x y hx hy e hxK => ?_, F₁.img, F₂.img, fun x hx y hy e =>
        hi2 (.inl hx) (.inl hy) e⟩,
      ?_⟩
  · have hyK := (hmem y hy).1 (e ▸ (hmem x hx).2 hxK)
    exact
      hWi (.inl hxK) (.inl hyK) (by rw [← i2 x (mem_ball1.2 hx), e, i2 y (mem_ball1.2 hy)])
  · exact fun x hx y hy e => hWi hx hy (by rw [← i2 x (Nb hx), e, i2 y (Nb hy)])

end MLC.Pt

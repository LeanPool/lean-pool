/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Polar
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# Polar faces are faces, and the two face maps invert each other

* for `G ⊆ X` the polar face `G^◇` is a face of `X°`, and for a convex `X` and `H ⊆ X°` the dual
  face `H^◆` is a face of `X`; both maps are antitone. The subset hypotheses are necessary.
* for a face `G` of a polytope with core point `0`, `G^◇◆ = G`. For `G` nonempty and proper,
  `G = X^ψ` (`IsFaceOf.exists_eq_argmax`) with maximum `h > 0` since `0` is a core point, and
  `ψ / h` cuts out exactly `G`.
* for a face `H` of `X°` (finite dimension), `H^◆◇ = H`: expose `H` in the polytope `X°`
  by a functional on `E**`, write it as `Module.evalEquiv` of a point `x`, and use
  `PolytopeSet.mem_iff_forall_mem_polar` to get `x / h ∈ X`.
* the polar of a set centred at `0` is centred at `0`, and `(-G)^◇ = -G^◇`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X G : Set E} {H : Set (Module.Dual ℝ E)}

/-! ### Polar faces are faces -/

/-- The polar face `G^◇` of a subset `G ⊆ X` is a face of the polar `X°`. -/
theorem isFaceOf_polarFace (hG : G ⊆ X) : IsFaceOf (polarFace X G) (polar X) := by
  refine ⟨?_, ⟨fun ℓ hℓ ↦ hℓ.1, ?_⟩⟩
  · intro ℓ hℓ ℓ' hℓ' a b ha hb hab
    refine ⟨convex_polar X hℓ.1 hℓ'.1 ha hb hab, fun x hx ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hℓ.2 x hx, hℓ'.2 x hx]
    linarith
  · rintro ℓ₁ h₁ ℓ₂ h₂ ℓ ⟨-, hG1⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨h₁, fun x hx ↦ ?_⟩
    have h := hG1 x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    have := h₁ x (hG hx)
    have := h₂ x (hG hx)
    nlinarith

/-- The dual face `H^◆` of a set `H ⊆ X°` of functionals is a face of the convex set `X`. -/
theorem isFaceOf_copolarFace (hX : Convex ℝ X) (hH : H ⊆ polar X) :
    IsFaceOf (copolarFace X H) X := by
  refine ⟨?_, ⟨fun x hx ↦ hx.1, ?_⟩⟩
  · intro x hx x' hx' a b ha hb hab
    refine ⟨hX hx.1 hx'.1 ha hb hab, fun ℓ hℓ ↦ ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2 ℓ hℓ, hx'.2 ℓ hℓ]
    linarith
  · rintro x₁ h₁ x₂ h₂ z ⟨-, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨h₁, fun ℓ hℓ ↦ ?_⟩
    have h := hz ℓ hℓ
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    have := hH hℓ x₁ h₁
    have := hH hℓ x₂ h₂
    nlinarith

/-- `G ↦ G^◇` reverses inclusion. -/
theorem polarFace_anti (X : Set E) : Antitone (polarFace X) :=
  fun _ _ h _ hℓ ↦ ⟨hℓ.1, fun x hx ↦ hℓ.2 x (h hx)⟩

/-- `H ↦ H^◆` reverses inclusion. -/
theorem copolarFace_anti (X : Set E) : Antitone (copolarFace X) :=
  fun _ _ h _ hx ↦ ⟨hx.1, fun ℓ hℓ ↦ hx.2 ℓ (h hℓ)⟩

/-! ### `G^◇◆ = G` -/

/-- A nonempty proper face `G` of a polytope `X` with core point `0` has a functional `ℓ ∈ G^◇`
with `ℓ = 1` on `X` only on `G`: scale an exposing functional by the inverse of its (positive)
maximum. -/
theorem exists_polarFace_eq (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hG : IsFaceOf G X) (hne : G.Nonempty) (hGX : G ≠ X) :
    ∃ ℓ ∈ polarFace X G, ∀ x ∈ X, ℓ x = 1 → x ∈ G := by
  have h0X := zero_mem_of_core h0
  obtain ⟨ψ, hψ⟩ := hG.exists_eq_argmax hX hne
  obtain ⟨g, hg⟩ := hne
  have hgmax : g ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ ▸ hg
  have hpos : 0 < ψ g := by
    rcases (hgmax.2 0 h0X).lt_or_eq with hlt | heq
    · simpa using hlt
    · refine absurd (eq_of_isFaceOf_of_zero_mem hG h0 ?_) hGX
      rw [hψ]
      refine ⟨h0X, fun y hy ↦ ?_⟩
      rw [heq]
      exact hgmax.2 y hy
  have happ : ∀ x, ((ψ g)⁻¹ • ψ) x = (ψ g)⁻¹ * ψ x := fun x ↦ by simp
  refine ⟨(ψ g)⁻¹ • ψ, ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩, fun x hx h1 ↦ ?_⟩
  · rw [happ, inv_mul_le_iff₀ hpos, mul_one]
    exact hgmax.2 y hy
  · have hx' : x ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ ▸ hx
    rw [happ, le_antisymm (hgmax.2 x hx'.1) (hx'.2 g hgmax.1), inv_mul_cancel₀ hpos.ne']
  · rw [happ, inv_mul_eq_one₀ hpos.ne'] at h1
    rw [hψ]
    exact ⟨hx, fun y hy ↦ h1 ▸ hgmax.2 y hy⟩

/-- `G^◇◆ = G` for every face `G` of a polytope `X` with core point `0`. -/
theorem copolarFace_polarFace (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hG : IsFaceOf G X) : copolarFace X (polarFace X G) = G := by
  refine Subset.antisymm ?_ (fun x hx ↦ ⟨hG.isExtreme.subset hx, fun ℓ hℓ ↦ hℓ.2 x hx⟩)
  rcases G.eq_empty_or_nonempty with rfl | hne
  · rintro x ⟨-, hx⟩
    have := hx 0 ⟨zero_mem_polar X, fun _ h ↦ h.elim⟩
    simp at this
  by_cases hGX : G = X
  · subst hGX
    exact fun x hx ↦ hx.1
  obtain ⟨ℓ, hℓ, hℓG⟩ := exists_polarFace_eq hX h0 hG hne hGX
  exact fun x hx ↦ hℓG x hx.1 (hx.2 ℓ hℓ)

/-! ### `H^◆◇ = H` -/

/-- `H^◆◇ = H` for every face `H` of the polar `X°` of a polytope `X` with core point `0`. -/
theorem polarFace_copolarFace [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (hH : IsFaceOf H (polar X)) :
    polarFace X (copolarFace X H) = H := by
  have h0X := zero_mem_of_core h0
  refine Subset.antisymm ?_ (fun ℓ hℓ ↦ ⟨hH.isExtreme.subset hℓ, fun x hx ↦ hx.2 ℓ hℓ⟩)
  rcases H.eq_empty_or_nonempty with rfl | hne
  · rintro ℓ ⟨-, hℓ⟩
    have := hℓ 0 ⟨h0X, fun _ h ↦ h.elim⟩
    simp at this
  by_cases hHQ : H = polar X
  · subst hHQ
    exact fun ℓ hℓ ↦ hℓ.1
  obtain ⟨Φ, hΦ⟩ := hH.exists_eq_argmax (PolytopeSet.polytopeSet_polar hX h0) hne
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  have hmax : ℓ₀ ∈ {ℓ ∈ polar X | ∀ ℓ' ∈ polar X, Φ ℓ' ≤ Φ ℓ} := hΦ ▸ hℓ₀
  have hpos : 0 < Φ ℓ₀ := by
    rcases (hmax.2 0 (zero_mem_polar X)).lt_or_eq with hlt | heq
    · simpa using hlt
    · refine absurd (eq_of_isFaceOf_of_zero_mem hH (PolytopeSet.core_polar hX) ?_) hHQ
      rw [hΦ]
      refine ⟨zero_mem_polar X, fun ℓ hℓ ↦ ?_⟩
      rw [heq]
      exact hmax.2 ℓ hℓ
  set x := (Module.evalEquiv ℝ E).symm Φ
  have hΦx : ∀ ℓ : Module.Dual ℝ E, Φ ℓ = ℓ x := fun ℓ ↦ by
    conv_lhs => rw [← (Module.evalEquiv ℝ E).apply_symm_apply Φ]
    rfl
  have hx : (Φ ℓ₀)⁻¹ • x ∈ copolarFace X H := by
    refine ⟨(PolytopeSet.mem_iff_forall_mem_polar hX h0X).2 fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, ← hΦx, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax.2 ℓ hℓ
    · have hℓ' : ℓ ∈ {ℓ ∈ polar X | ∀ ℓ' ∈ polar X, Φ ℓ' ≤ Φ ℓ} := hΦ ▸ hℓ
      rw [map_smul, smul_eq_mul, ← hΦx,
        le_antisymm (hmax.2 ℓ hℓ'.1) (hℓ'.2 ℓ₀ hmax.1), inv_mul_cancel₀ hpos.ne']
  rintro ℓ ⟨hℓQ, hℓ1⟩
  have h1 := hℓ1 _ hx
  rw [map_smul, smul_eq_mul, ← hΦx, inv_mul_eq_one₀ hpos.ne'] at h1
  rw [hΦ]
  exact ⟨hℓQ, fun ℓ' hℓ' ↦ h1 ▸ hmax.2 ℓ' hℓ'⟩

/-! ### Central symmetry -/

/-- The polar of a set centred at `0` is centred at `0` (since `(-ℓ) x = ℓ (-x)`). -/
theorem centralAt_polar (hc : CentralAt 0 X) : CentralAt 0 (polar X) := by
  intro ℓ hℓ x hx
  have h : -x ∈ X := by simpa [Equiv.pointReflection_apply] using hc x hx
  have := hℓ _ h
  simpa [Equiv.pointReflection_apply] using this

/-- `(-G)^◇ = -G^◇` for a set `X` centred at `0`. -/
theorem polarFace_neg (hc : CentralAt 0 X) (G : Set E) :
    polarFace X (-G) = -polarFace X G := by
  have hneg : ∀ ℓ : Module.Dual ℝ E, ℓ ∈ polar X → -ℓ ∈ polar X := fun ℓ hℓ ↦ by
    simpa [Equiv.pointReflection_apply] using centralAt_polar hc ℓ hℓ
  ext ℓ
  simp only [polarFace, Set.mem_neg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hℓ, h⟩
    exact ⟨hneg ℓ hℓ, fun x hx ↦ by simpa using h (-x) (by simpa using hx)⟩
  · rintro ⟨hℓ, h⟩
    refine ⟨by simpa using hneg _ hℓ, fun x hx ↦ ?_⟩
    simpa using h (-x) hx

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagTransport
public import LeanPool.KalaiD5.Geometry.Polar
public import LeanPool.KalaiD5.LocalGeometry.FullDifference

/-!
# Intrinsic coordinates with core point `0`

* (a) `PolytopeSet.exists_injective_core_preimage`: a nonempty polytope `X` is the image of a
  polytope `T ⁻¹' X` in `vectorSpan ℝ X` having core point `0`, under an injective affine map `T`.
  It composes `PolytopeSet.exists_injective_fullDim_preimage` with the translation by a core point
  (`PolytopeSet.exists_core`).
* (b) is already in the project: `natCard_rank_image_of_injective`, `combEquiv_image_of_injective`,
  `faceCount_image_of_injective`.
* (c) `faceCount_image_sub_image`: `s(φ '' X - φ '' X) = s(X - X)`, since the difference body of the
  image is the image of the difference body under the linear part, which is injective.
* (d) `isStrictlyAntipodal_image_iff`, `natCard_isStrictlyAntipodal_image`: an injective affine map
  preserves and reflects strictly antipodal pairs, and every strictly antipodal pair of `φ '' X`
  lies in `φ '' X`, so the numbers of ordered pairs agree. A functional on `W` is pulled back from
  `E` along a left inverse of the linear part (a linear extension of `ℓ' ∘ φ.linear⁻¹`).
-/

@[expose] public section

open Module Set Pointwise

namespace KalaiD5

section Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Part (a): a nonempty polytope `X` is the image `T '' (T ⁻¹' X)` of a
polytope `T ⁻¹' X` in the direction space of its affine hull with core point `0`, under an
injective affine map `T`. We take `T w = w + c + p` for a point `p ∈ X` and a core point `c` of the
full-dimensional intrinsic copy `X - p`. -/
theorem PolytopeSet.exists_injective_core_preimage {X : Set E} (hX : PolytopeSet X)
    (hne : X.Nonempty) :
    ∃ T : vectorSpan ℝ X →ᵃ[ℝ] E, Function.Injective T ∧ T '' (T ⁻¹' X) = X ∧
      PolytopeSet (T ⁻¹' X) ∧ ∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ T ⁻¹' X := by
  obtain ⟨T₁, hT₁, himage, hX₁, hfull⟩ := hX.exists_injective_fullDim_preimage hne
  obtain ⟨c, -, hc⟩ := hX₁.exists_core hfull
  let S : vectorSpan ℝ X →ᵃ[ℝ] vectorSpan ℝ X :=
    (AffineEquiv.constVAdd ℝ (vectorSpan ℝ X) c).toAffineMap
  have hS : ∀ w, S w = c + w := fun w ↦ rfl
  let T : vectorSpan ℝ X →ᵃ[ℝ] E := T₁.comp S
  have hTw : ∀ w, T w = T₁ (c + w) := fun w ↦ by simp [T, hS]
  have hT : Function.Injective T := fun u v h ↦ by
    rw [hTw, hTw] at h
    exact add_left_cancel (hT₁ h)
  have hrange : X ⊆ range T := fun x hx ↦ by
    rw [← himage] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y - c, by simp [hTw]⟩
  refine ⟨T, hT, image_preimage_eq_of_subset hrange, hX.preimage_of_injective T hT hrange, ?_⟩
  intro x
  obtain ⟨t, ht, hx⟩ := hc x
  exact ⟨t, ht, show T (t • x) ∈ X by rw [hTw]; exact hx⟩

end Core

section Difference

variable {W E : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]

/-- The difference body of an affine image is the image of the difference body under the linear
part. -/
private theorem image_sub_image_eq (φ : W →ᵃ[ℝ] E) (X : Set W) :
    φ '' X - φ '' X = φ.linear.toAffineMap '' (X - X) := by
  ext z
  simp only [mem_sub, mem_image, LinearMap.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by simpa using φ.linear_apply_vsub x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ y, ⟨y, hy, rfl⟩, by simpa using (φ.linear_apply_vsub x y).symm⟩

/-- Part (c): the face count of the difference body is invariant under
injective affine maps, `s(φ '' X - φ '' X) = s(X - X)`. -/
theorem faceCount_image_sub_image (φ : W →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set W) :
    faceCount (φ '' X - φ '' X) = faceCount (X - X) := by
  rw [image_sub_image_eq]
  exact faceCount_image_of_injective _ (AffineMap.linear_injective_iff φ |>.2 hφ) _

end Difference

section Argmax

variable {W E : Type*}

/-- The maximizers of a function on the image of a set are the images of the maximizers of its
pullback. -/
private theorem argmax_image (φ : W → E) (X : Set W) (f : E → ℝ) :
    {x ∈ φ '' X | ∀ y ∈ φ '' X, f y ≤ f x} =
      φ '' {x ∈ X | ∀ y ∈ X, f (φ y) ≤ f (φ x)} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun y hy ↦ h _ ⟨y, hy, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩

/-- The minimizers of a function on the image of a set are the images of the minimizers of its
pullback. -/
private theorem argmin_image (φ : W → E) (X : Set W) (f : E → ℝ) :
    {x ∈ φ '' X | ∀ y ∈ φ '' X, f x ≤ f y} =
      φ '' {x ∈ X | ∀ y ∈ X, f (φ x) ≤ f (φ y)} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun y hy ↦ h _ ⟨y, hy, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩

end Argmax

section Antipodal

variable {W E : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]

/-- A functional on `E` and its pullback `ℓ' = ℓ ∘ φ.linear` to `W` differ along `φ` by a
constant. -/
private theorem apply_affine_eq (φ : W →ᵃ[ℝ] E) (ℓ : Module.Dual ℝ E) (y : W) :
    ℓ (φ y) = ℓ.comp φ.linear y + ℓ (φ 0) := by
  have h : φ y = φ.linear y + φ 0 := by simpa using φ.map_vadd 0 y
  rw [h, map_add]
  rfl

/-- Support sets of `φ '' X` for `ℓ` are the images of the support sets of `X` for the pullback
`ℓ ∘ φ.linear`, and conversely, when `φ` is injective. -/
private theorem support_image_iff (φ : W →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set W)
    (ℓ : Module.Dual ℝ E) (ℓ' : Module.Dual ℝ W) (hℓ : ℓ.comp φ.linear = ℓ') (a b : W) :
    ({x ∈ φ '' X | ∀ y ∈ φ '' X, ℓ y ≤ ℓ x} = {φ a} ∧
        {x ∈ φ '' X | ∀ y ∈ φ '' X, ℓ x ≤ ℓ y} = {φ b}) ↔
      ({x ∈ X | ∀ y ∈ X, ℓ' y ≤ ℓ' x} = {a} ∧ {x ∈ X | ∀ y ∈ X, ℓ' x ≤ ℓ' y} = {b}) := by
  have hmax : {x ∈ X | ∀ y ∈ X, ℓ (φ y) ≤ ℓ (φ x)} = {x ∈ X | ∀ y ∈ X, ℓ' y ≤ ℓ' x} := by
    refine Set.ext fun x ↦ and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    rw [apply_affine_eq φ ℓ y, apply_affine_eq φ ℓ x, hℓ]
    exact add_le_add_iff_right _
  have hmin : {x ∈ X | ∀ y ∈ X, ℓ (φ x) ≤ ℓ (φ y)} = {x ∈ X | ∀ y ∈ X, ℓ' x ≤ ℓ' y} := by
    refine Set.ext fun x ↦ and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    rw [apply_affine_eq φ ℓ y, apply_affine_eq φ ℓ x, hℓ]
    exact add_le_add_iff_right _
  rw [argmax_image, argmin_image, hmax, hmin, ← image_singleton, ← image_singleton,
    hφ.image_injective.eq_iff, hφ.image_injective.eq_iff]

/-- Part (d): an injective affine map preserves and reflects strictly
antipodal pairs. For the converse, a functional `ℓ'` on `W` is `ℓ ∘ φ.linear` for a functional `ℓ`
on `E`, extended from the range of the injective linear part. -/
theorem isStrictlyAntipodal_image_iff (φ : W →ᵃ[ℝ] E) (hφ : Function.Injective φ) {X : Set W}
    {a b : W} :
    IsStrictlyAntipodal (φ '' X) (φ a) (φ b) ↔ IsStrictlyAntipodal X a b := by
  have hne : φ a ≠ φ b ↔ a ≠ b := hφ.ne_iff
  have hlin : Function.Injective φ.linear := (AffineMap.linear_injective_iff φ).2 hφ
  refine and_congr hne ⟨?_, ?_⟩
  · rintro ⟨ℓ, h⟩
    exact ⟨ℓ.comp φ.linear, (support_image_iff φ hφ X ℓ _ rfl a b).1 h⟩
  · rintro ⟨ℓ', h⟩
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective φ.linear
      (LinearMap.ker_eq_bot.2 hlin)
    refine ⟨ℓ'.comp g, (support_image_iff φ hφ X (ℓ'.comp g) ℓ' ?_ a b).2 h⟩
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]

/-- Every strictly antipodal pair of a set lies in the set. -/
private theorem IsStrictlyAntipodal.left_mem {F : Set E} {a b : E} (h : IsStrictlyAntipodal F a b) :
    a ∈ F := by
  obtain ⟨-, ℓ, ha, -⟩ := h
  exact (show a ∈ {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} by rw [ha]; rfl).1

/-- Part (d): an injective affine map `φ` preserves the number of ordered
strictly antipodal pairs, `a(φ '' X) = a(X)` (as counts of ordered pairs). Every strictly antipodal
pair of `φ '' X` lies in `φ '' X`. -/
theorem natCard_isStrictlyAntipodal_image (φ : W →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set W) :
    Nat.card {p : E × E // IsStrictlyAntipodal (φ '' X) p.1 p.2} =
      Nat.card {p : W × W // IsStrictlyAntipodal X p.1 p.2} := by
  let f : {p : W × W // IsStrictlyAntipodal X p.1 p.2} →
      {p : E × E // IsStrictlyAntipodal (φ '' X) p.1 p.2} :=
    fun p ↦ ⟨(φ p.val.1, φ p.val.2), (isStrictlyAntipodal_image_iff φ hφ).2 p.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (hφ (congrArg Prod.fst h')) (hφ (congrArg Prod.snd h')))
    · rintro ⟨⟨u, v⟩, h⟩
      obtain ⟨a, -, rfl⟩ := h.left_mem
      obtain ⟨b, -, rfl⟩ := h.symm.left_mem
      exact ⟨⟨(a, b), (isStrictlyAntipodal_image_iff φ hφ).1 h⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Antipodal

end KalaiD5

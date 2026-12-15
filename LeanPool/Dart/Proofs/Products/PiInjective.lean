/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Ideal.Maps

/-! # Self-injectivity of a product ring, along a single coordinate

For a family of rings `R i`, this file shows that `∀ i, R i`, as a module over itself, is
injective as soon as every factor `R i` is self-injective — for an **arbitrary** index type, no
finiteness needed (this is DART's `METAPROP_000006` for `PROP_000080`, self-injective).

`vanish_of_eq_zero` is the key elementary fact: a coordinate-`i`-vanishing element of a left ideal
`I` of `∀ j, R j` is sent by any `(∀ j, R j)`-linear map `g` to a coordinate-`i`-vanishing element
too, i.e. `x i = 0 → (g x) i = 0`. Proof: `x i = 0` forces `x = (1 - single i 1) • x` (the central
idempotent trick), so `g x = (1 - single i 1) • g x` by linearity, and evaluating coordinate `i` of
the right side kills it (`(1 - single i 1) i = 0`).

From `vanish_of_eq_zero`, `x ↦ (g x) i` descends to a well-defined, `R i`-linear map on the image
ideal `{x i : x ∈ I}` (well-definedness is exactly the vanishing fact applied to a difference); `R
i`'s own self-injectivity extends this to all of `R i`. Combining these coordinatewise extensions
produces the extension of `g` itself. -/

@[expose] public section

namespace DartLean

universe u



variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

section Vanish

variable {i : ι} {I : Ideal (∀ j, R j)}

/-- The central idempotent trick: if `x ∈ I` has vanishing `i`-th coordinate, then so does
`g x`, for any `(∀ j, R j)`-linear `g` defined on `I`. -/
theorem vanish_of_eq_zero (g : I →ₗ[∀ j, R j] ∀ j, R j) {x : I}
    (hx : (x : ∀ j, R j) i = 0) : (g x : ∀ j, R j) i = 0 := by
  classical
  set c : ∀ j, R j := 1 - Pi.single i (1 : R i) with hc
  have hfix : c • (x : ∀ j, R j) = (x : ∀ j, R j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simpa [hc] using hx.symm
    · simp [hc, Pi.single_eq_of_ne hj]
  have hfix' : c • x = x := Subtype.ext (by simpa using hfix)
  have hgx : g x = c • g x := by
    calc g x = g (c • x) := by rw [hfix']
      _ = c • g x := g.map_smul c x
  have hci : c i = 0 := by simp [hc]
  have hcong := congrFun hgx i
  simpa [hci] using hcong

/-- Well-definedness: `g`'s `i`-th coordinate depends only on the `i`-th coordinate of its
argument. -/
theorem eq_of_apply_eq (g : I →ₗ[∀ j, R j] ∀ j, R j) {x y : I}
    (hxy : (x : ∀ j, R j) i = (y : ∀ j, R j) i) :
    (g x : ∀ j, R j) i = (g y : ∀ j, R j) i := by
  have hz : ((x - y : I) : ∀ j, R j) i = 0 := by
    have : ((x - y : I) : ∀ j, R j) = (x : ∀ j, R j) - (y : ∀ j, R j) := rfl
    rw [this]; simp [hxy]
  have hv := vanish_of_eq_zero R g hz
  have hsub : (g (x - y) : ∀ j, R j) = (g x : ∀ j, R j) - (g y : ∀ j, R j) := by
    rw [map_sub]
  rw [hsub] at hv
  have hd : (g x : ∀ j, R j) i - (g y : ∀ j, R j) i = 0 := by simpa using hv
  exact sub_eq_zero.mp hd

end Vanish

section Extend

variable {I : Ideal (∀ j, R j)} (g : I →ₗ[∀ j, R j] ∀ j, R j)

/-- **The per-coordinate extension.** If `R i` is self-injective, `g`'s `i`-th coordinate
`x ↦ (g x) i` (defined on `I`) extends to a `(∀ j, R j)`-linear map on all of `∀ j, R j`, valued
in `R i`. This is the one place `R i`'s own self-injectivity (via `Module.Baer`) enters. -/
theorem exists_extension (i : ι) (hRi : Module.Injective (R i) (R i)) :
    ∃ Φ : (∀ j, R j) → R i,
      (∀ s t, Φ (s + t) = Φ s + Φ t) ∧ (∀ s t, Φ (s * t) = s i * Φ t) ∧
      (∀ x : I, Φ x = (g x : ∀ j, R j) i) := by
  classical
  -- The image ideal of `I` under evaluation at `i`.
  set Ji : Ideal (R i) := Ideal.map (Pi.evalRingHom R i) I with hJi
  have hmem : ∀ y : R i, y ∈ Ji ↔ ∃ x : I, (x : ∀ j, R j) i = y := by
    intro y
    rw [hJi, Ideal.mem_map_iff_of_surjective (Pi.evalRingHom R i) (Function.surjective_eval _)]
    constructor
    · rintro ⟨x, hxI, rfl⟩; exact ⟨⟨x, hxI⟩, rfl⟩
    · rintro ⟨⟨x, hxI⟩, rfl⟩; exact ⟨x, hxI, rfl⟩
  choose pre hpre using fun (y : Ji) => (hmem y.val).1 y.property
  -- The well-defined descent of `x ↦ (g x) i` to `Ji`.
  set φ₀ : Ji → R i := fun y => (g (pre y) : ∀ j, R j) i with hφ₀
  have hφ₀_eq : ∀ (y : Ji) (x : I), (x : ∀ j, R j) i = y.val → φ₀ y = (g x : ∀ j, R j) i := by
    intro y x hx
    exact eq_of_apply_eq R g ((hpre y).trans hx.symm)
  have hφ₀_add : ∀ y z : Ji, φ₀ (y + z) = φ₀ y + φ₀ z := by
    intro y z
    have hxz : ((pre y : I) + pre z : ∀ j, R j) i = (y + z : Ji).val := by
      change (pre y : ∀ j, R j) i + (pre z : ∀ j, R j) i = (y : R i) + z
      rw [hpre y, hpre z]
    rw [hφ₀_eq (y + z) (pre y + pre z) hxz]
    change (g (pre y + pre z) : ∀ j, R j) i = _
    rw [map_add]
    change (g (pre y) : ∀ j, R j) i + (g (pre z) : ∀ j, R j) i = _
    rfl
  have hφ₀_smul : ∀ (r : R i) (y : Ji), φ₀ (r • y) = r * φ₀ y := by
    intro r y
    have hxz : ((Pi.single i r : ∀ j, R j) * pre y : ∀ j, R j) i = (r • y : Ji).val := by
      change (Pi.single i r : ∀ j, R j) i * (pre y : ∀ j, R j) i = r * y.val
      rw [hpre y]
      simp
    rw [hφ₀_eq (r • y) (Pi.single i r • pre y) hxz]
    change (g (Pi.single i r • pre y) : ∀ j, R j) i = r * φ₀ y
    rw [g.map_smul]
    change (Pi.single i r : ∀ j, R j) i * (g (pre y) : ∀ j, R j) i = r * φ₀ y
    simp [hφ₀]
  set φ : Ji →ₗ[R i] R i :=
    { toFun := φ₀
      map_add' := hφ₀_add
      map_smul' := by intro r y; simpa using hφ₀_smul r y } with hφ
  obtain ⟨Φ₀, hΦ₀⟩ := (Module.Baer.of_injective hRi) Ji φ
  refine ⟨fun s => Φ₀ (Pi.evalRingHom R i s), fun s t => by simp, fun s t => ?_, ?_⟩
  · change Φ₀ ((s * t : ∀ j, R j) i) = s i * Φ₀ (t i)
    have hst : (s * t : ∀ j, R j) i = s i • (t i) := rfl
    rw [hst, Φ₀.map_smul]
    rfl
  · intro x
    change Φ₀ (Pi.evalRingHom R i (x : ∀ j, R j)) = (g x : ∀ j, R j) i
    have hxJi : (Pi.evalRingHom R i (x : ∀ j, R j) : R i) ∈ Ji := by
      rw [hmem]; exact ⟨x, rfl⟩
    have hΦ₀x := hΦ₀ (Pi.evalRingHom R i (x : ∀ j, R j)) hxJi
    rw [hΦ₀x]
    exact (hφ₀_eq ⟨Pi.evalRingHom R i (x : ∀ j, R j), hxJi⟩ x rfl)

end Extend

/-- **`MP6` for self-injective rings: an arbitrary product of self-injective rings is
self-injective.** No finiteness on the index type is needed — unlike the analogous statement for
chain conditions (Noetherian/Artinian), which genuinely fails for infinite products, the
coordinatewise extension argument above (`exists_extension`) works for any index type. -/
theorem injective_pi (hR : ∀ i, Module.Injective (R i) (R i)) :
    Module.Injective (∀ i, R i) (∀ i, R i) := by
  refine Module.Baer.injective (fun I g => ?_)
  choose Φ hΦadd hΦmul hΦg using fun i => exists_extension R g i (hR i)
  refine ⟨{ toFun := fun s i => Φ i s
            map_add' := by intro s t; funext i; exact hΦadd i s t
            map_smul' := by intro s t; funext i; exact hΦmul i s t }, ?_⟩
  intro x mem
  funext i
  exact hΦg i ⟨x, mem⟩

end DartLean

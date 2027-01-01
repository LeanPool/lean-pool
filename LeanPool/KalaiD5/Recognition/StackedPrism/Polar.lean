/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Recognition.StackedPrism.PolarOne
public import LeanPool.KalaiD5.Recognition.StackedPrism.PolarTwo
public import LeanPool.KalaiD5.Recognition.StackedPrism.Antipodes
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore

/-!
# Strict pairs of the polar of a stacked prism: the uniform statement and the consumer form

* `PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism` (a): if `F ⊆ W`
  is a realization of `F_h` with core point `0`, `h ≤ 2`, then `F°` has at least `28` ordered
  strictly antipodal pairs, that is `a(F°) ≥ 14`. The cases `h = 2` and `h = 1` are
  `..._polar_of_stackedPrism_two` and `..._one`; for `h = 0`, `F°` is a realization
  of `F_0` (`combEquiv_polar_of_stackedPrism_zero`), hence of the stacking type
  (`CombEquiv.exists_isStacking_of_stackedPrism`), and
  `le_natCard_isStrictlyAntipodal_of_stackedPrism`
  at `h = 0` gives `2 * 14`.
* `twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_stackedPrism` (b): a polytope
  `X'` of type `F_h°` has at least `28` ordered strictly antipodal pairs. Proof: pull `X'` back to
  a polytope `X''` with core point `0` along the injective affine map `T` of
  `PolytopeSet.exists_injective_core_preimage`; then `Face X''` is the order dual of `Face F`
  (`polarFaceEquiv`), so `X''°` has type `F` (`combEquiv_polar_iff`) and is a realization of `F_h`
  with core point `0`; apply (a) to it, and move along the bipolar theorem
  (`PolytopeSet.polar_polar`, `Module.evalEquiv`) and `T` (`natCard_isStrictlyAntipodal_image`).
  No dimension hypothesis is taken: `dim X' = 4` follows from `CombEquiv`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-- Uniform form: for a realization `F ⊆ W` of `F_h`, `h ≤ 2`, with
core point `0`, the polar `F°` has at least `28` ordered strictly antipodal pairs (`a(F°) ≥ 14`).

The cases `h = 2` and `h = 1` are `..._polar_of_stackedPrism_two` and `..._one`. For `h = 0`,
`F°` is combinatorially equivalent to `F`, so is a stacking of a
prism, and `le_natCard_isStrictlyAntipodal_of_stackedPrism` gives `2 * 14`. -/
theorem PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
    (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    28 ≤ Nat.card
      {p : Module.Dual ℝ W × Module.Dual ℝ W // IsStrictlyAntipodal (polar F) p.1 p.2} := by
  interval_cases h
  · have hc : CombEquiv (polar F) F := combEquiv_polar_of_stackedPrism_zero hF h0 hT
    obtain ⟨Y, G, w, hs, hM⟩ := CombEquiv.exists_isStacking_of_stackedPrism
      (hF.polytopeSet_polar h0) hc hh hT
    have := le_natCard_isStrictlyAntipodal_of_stackedPrism (X := polar F) (h := 0) hh
      ⟨Y, G, w, hs, hM⟩
    simpa using this
  · exact twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism_one hF h0 hT
  · exact twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism_two hF h0 hT

/-- If `X'` has the type of a nonempty set, it is nonempty: the face poset of the empty set has one
element. -/
private theorem nonempty_of_combEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {X' : Set E} {Q : Set V} (hQ : PolytopeSet Q)
    (hne : Q.Nonempty) (h : CombEquiv X' Q) : X'.Nonempty := by
  by_contra hX
  rw [Set.not_nonempty_iff_eq_empty] at hX
  obtain ⟨e⟩ := h
  let bot : Face Q := ⟨∅, IsFaceOf.empty⟩
  let top : Face Q := ⟨Q, IsFaceOf.self hQ.convex⟩
  have hsub : ∀ K : Face X', (K : Set E) = ∅ := fun K ↦ by
    exact Set.eq_empty_of_subset K.isFaceOf.isExtreme.subset hX
  have h1 : e.symm bot = e.symm top := SetLike.coe_injective (by rw [hsub, hsub])
  have h2 : bot = top := e.symm.injective h1
  obtain ⟨x, hx⟩ := hne
  have : x ∈ (bot : Set V) := by rw [h2]; exact hx
  exact this

/-- Consumer form: a polytope `X'` of type `F_h°` (that is,
combinatorially equivalent to `F°` for a realization `F` of `F_h` with core point `0`, `h ≤ 2`) has
at least `28` ordered strictly antipodal pairs, `a(X') ≥ 14`. No dimension hypothesis is needed:
`dim X' = 4` follows from the equivalence. -/
theorem twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_stackedPrism
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {F : Set V} (hF : PolytopeSet F) (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {h : ℕ}
    (hh : h ≤ 2)
    (hT : ∃ (Y G : Set V) (w : V), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hX'F : CombEquiv X' (polar F)) :
    28 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  have hne : X'.Nonempty :=
    nonempty_of_combEquiv (hF.polytopeSet_polar h0) ⟨0, zero_mem_polar F⟩ hX'F
  obtain ⟨T, hTi, himage, hX'', hcore⟩ := hX'.exists_injective_core_preimage hne
  set X'' := T ⁻¹' X' with hX''def
  have hXX : CombEquiv X'' (polar F) := (combEquiv_image_of_injective T hTi X'').trans
    (by rw [himage]; exact hX'F)
  -- `Face X''` is the order dual of `Face F`, so `X''°` has the type of `F`
  have hdual : Nonempty (Face X'' ≃o (Face F)ᵒᵈ) := by
    obtain ⟨e⟩ := hXX
    exact ⟨e.trans ((OrderIso.dualDual _).trans (OrderIso.dual (polarFaceEquiv hF h0).symm))⟩
  have hpol : CombEquiv (polar X'') F := (combEquiv_polar_iff hX'' hcore).2 hdual
  have hQ := hX''.polytopeSet_polar hcore
  have hQ0 := hX''.core_polar
  obtain ⟨Y, G, w, hs, hM⟩ := CombEquiv.exists_isStacking_of_stackedPrism hQ hpol hh hT
  have key := PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism hQ hQ0
    hh ⟨Y, G, w, hs, hM⟩
  have hev : Nat.card {p : Module.Dual ℝ (Module.Dual ℝ (vectorSpan ℝ X')) ×
        Module.Dual ℝ (Module.Dual ℝ (vectorSpan ℝ X')) //
        IsStrictlyAntipodal (Module.evalEquiv ℝ (vectorSpan ℝ X') '' X'') p.1 p.2} =
      Nat.card {p : vectorSpan ℝ X' × vectorSpan ℝ X' // IsStrictlyAntipodal X'' p.1 p.2} :=
    natCard_isStrictlyAntipodal_image
      (Module.evalEquiv ℝ (vectorSpan ℝ X')).toLinearMap.toAffineMap
      (Module.evalEquiv ℝ (vectorSpan ℝ X')).injective X''
  rw [hX''.polar_polar (zero_mem_of_core hcore), hev,
    ← natCard_isStrictlyAntipodal_image T hTi X'', himage] at key
  exact key

end KalaiD5

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeThermalOverlay
public import LeanPool.NoisyCubicShell.U1.CubicNativeThermalProbabilities

/-! # Cubic Native Overlay Mass -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

variable (N : ℕ) [NeZero N] (ell : ℕ)

/-- Candidate pairs of contour restrictions whose combined typed syndrome
support is the designated set. Choosing the two subsets of this support
uniquely determines the underlying admissible contour configurations. -/
def torusOverlayConfigurations (T : Finset (TypedTorusCheck N)) :
    Finset (Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) :=
  univ.filter
    (fun p =>
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) p.1 ∧
        pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
            p.2 ∧
          torusGasSupport N ell p.1 ∪ torusGasSupport N ell p.2 = T)

theorem torusOverlayConfigurations_card (T : Finset (TypedTorusCheck N)) :
    (torusOverlayConfigurations N ell T).card ≤ 4 ^ T.card := by
  let F := torusOverlayConfigurations N ell T
  let f (p : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) :=
    (torusGasSupport N ell p.1, torusGasSupport N ell p.2)
  have hi : Set.InjOn f ↑F := by
    intro x hx y hy he
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    exact Prod.ext
      (torusGasSupport_injOn N ell ex.1 ey.1 (congrArg Prod.fst he))
      (torusGasSupport_injOn N ell ex.2.1 ey.2.1 (congrArg Prod.snd he))
  have hs : F.image f ⊆ T.powerset ×ˢ T.powerset := by
    intro xy hxy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hxy
    have ht := (mem_filter.mp hp).2.2.2
    refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩
    · rw [←ht]
      exact subset_union_left
    · rw [←ht]
      exact subset_union_right
  calc
    _ = (F.image f).card := (card_image_of_injOn hi).symm
    _ ≤ (T.powerset ×ˢ T.powerset).card := card_le_card hs
    _ = 4 ^ T.card := by rw [card_product, card_powerset, ←mul_pow]; rfl

/-- Some restrictions of the two configurations realize the designated typed
support. Occupation is not required to consist solely of this support. -/
def torusOverlayOccupied (T : Finset (TypedTorusCheck N))
    (p : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) : Prop :=
  ∃ q ∈ torusOverlayConfigurations N ell T, q.1 ⊆ p.1 ∧ q.2 ⊆ p.2

/-- A specified overlaid typed support of size s costs at most (4u)^s. This
charges both colorings, allowing coincident typed nodes across colors, and
does not assume independent occupation within either color. -/
theorem torusOverlayOccupied_mass (T : Finset (TypedTorusCheck N)) (u : ℝ)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    finiteEventMass (doubleMass (torusNativeGasMass N ell u)) (torusOverlayOccupied N ell T) ≤
      (4 * u) ^ T.card := by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let act (U : TorusSmallSpec N ell) := u ^ U.val.card
  let μ := torusNativeGasMass N ell u
  have hμ := torusNativeGasMass_nonneg N ell u hu
  let F := torusOverlayConfigurations N ell T
  refine (finiteEventMass_cover_sum (doubleMass μ) (fun p => mul_nonneg (hμ _) (hμ _))
    _ F (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _q ∈ F, u ^ T.card := by
      apply sum_le_sum
      intro q hq
      rw [double_gas_occupation_factor]
      have hL := gas_delete (pairAllowed C) (pairAllowed_empty C) (pairAllowed_hereditary C) act
        (fun _ => pow_nonneg hu _) q.1
      have hR := gas_delete (pairAllowed C) (pairAllowed_empty C) (pairAllowed_hereditary C) act
        (fun _ => pow_nonneg hu _) q.2
      change jointOccupation μ gasOcc q.1 ≤ _ at hL
      change jointOccupation μ gasOcc q.2 ≤ _ at hR
      have hg := (mem_filter.mp hq).2
      have hl : (torusGasSupport N ell q.1).card = ∑ U ∈ q.1, U.val.card :=
        torusGasSupport_card N ell ⟨q.1, hg.1⟩
      have hr : (torusGasSupport N ell q.2).card = ∑ U ∈ q.2, U.val.card :=
        torusGasSupport_card N ell ⟨q.2, hg.2.1⟩
      have hm : T.card ≤ (∑ U ∈ q.1, U.val.card) + (∑ U ∈ q.2, U.val.card) := by
        rw [←hl, ←hr, ←hg.2.2]
        exact card_union_le _ _
      refine (mul_le_mul hL hR (finiteEventMass_nonneg μ hμ _)
        (prod_nonneg fun _ _ => pow_nonneg hu _)).trans ?_
      simp only [act, prod_pow_eq_pow_sum, ←pow_add]
      exact pow_le_pow_of_le_one hu hu₁ hm
    _ = (F.card : ℝ) * u ^ T.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ T.card * u ^ T.card := mul_le_mul_of_nonneg_right
      (by exact_mod_cast torusOverlayConfigurations_card N ell T) (pow_nonneg hu _)
    _ = _ := by rw [mul_pow]

omit [NeZero N] in
theorem torusGasSupport_union (S W : Finset (TorusSmallSpec N ell)) :
    torusGasSupport N ell (S ∪ W) = torusGasSupport N ell S ∪ torusGasSupport N ell W :=
  by
  ext a
  constructor
  · intro ha
    obtain ⟨V, hV, hp⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hV with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨V, h, hp⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨V, h, hp⟩)
  · intro ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨V, hV, hp⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨V, mem_union_left _ hV, hp⟩
    · obtain ⟨V, hV, hp⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨V, mem_union_right _ hV, hp⟩

/-- A collection selected from two valid copies automatically witnesses an
occupied overlaid support by restricting each copy to that collection. -/
theorem torusOverlayOccupied_of_subunion
    (p : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell))
    (hL :
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) p.1)
    (hR :
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) p.2)
    (W : Finset (TorusSmallSpec N ell)) (hW : W ⊆ p.1 ∪ p.2) :
    torusOverlayOccupied N ell (torusGasSupport N ell W) p :=
  by
  let q := (W ∩ p.1, W ∩ p.2)
  have hu : q.1 ∪ q.2 = W := by
    ext x
    simp only [q, mem_union, mem_inter]
    exact
      ⟨fun h => h.elim And.left And.left, fun hx =>
        (mem_union.mp (hW hx)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  refine
    ⟨q,
      mem_filter.mpr
        ⟨mem_univ _, pairAllowed_hereditary _ _ _ inter_subset_right hL,
          pairAllowed_hereditary _ _ _ inter_subset_right hR, ?_⟩,
      inter_subset_right, inter_subset_right⟩
  rw [← torusGasSupport_union, hu]

end
end U1.Chi

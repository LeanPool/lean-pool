/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeThermalCovariance
public import LeanPool.NoisyCubicShell.U1.ThermalRestrictedComparison

/-! # Cubic Native Restricted Boundary -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

variable (N : ℕ) [NeZero N] (ell : ℕ)

/-- The restricted gas uses exactly the native species supported inside a fixed typed box. -/
def torusGasBoxMass (box : Finset (TypedTorusCheck N)) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell)) : ℝ :=
  gasMass
    (restrictedAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
      (fun U => U.val ⊆ box))
    (fun U => u ^ U.val.card) G

theorem torusGasBoxMass_nonneg (box : Finset (TypedTorusCheck N)) (u : ℝ) (hu : 0 ≤ u)
    (G : Finset (TorusSmallSpec N ell)) : 0 ≤ torusGasBoxMass N ell box u G :=
  gasMass_nonneg _ (restrictedAllowed_empty _ _) _ (fun _ => pow_nonneg hu _) G

theorem torusGasBoxMass_forbidden (box : Finset (TypedTorusCheck N)) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell))
    (hG :
      ¬restrictedAllowed
          (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          (fun U => U.val ⊆ box) G) :
    torusGasBoxMass N ell box u G = 0 := by simp [torusGasBoxMass, gasMass, gasWeight, hG]

/-- The same connected-overlay cost applies to a mixed full/restricted pair.
An occupied collection is charged using the actual hereditary deletion law of its own gas. -/
theorem torusOverlayOccupied_mixed_mass (box T : Finset (TypedTorusCheck N))
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    finiteEventMass (mixedGasMass (torusNativeGasMass N ell u) (torusGasBoxMass N ell box u))
      (torusOverlayOccupied N ell T) ≤ (4*u)^T.card := by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let inside (U : TorusSmallSpec N ell) := U.val⊆box
  let act (U : TorusSmallSpec N ell) := u^U.val.card
  let μ := torusNativeGasMass N ell u
  let ν := torusGasBoxMass N ell box u
  have hμ := torusNativeGasMass_nonneg N ell u hu
  have hν := torusGasBoxMass_nonneg N ell box u hu
  let F := torusOverlayConfigurations N ell T
  refine (finiteEventMass_cover_sum (mixedGasMass μ ν) (fun p => mul_nonneg (hμ _) (hν _))
    _ F (fun q p => q.1⊆p.1 ∧ q.2⊆p.2) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _q ∈ F,u^T.card := by
      apply sum_le_sum
      intro q hq
      rw [mixed_gas_occupation_factor]
      have hL := gas_delete (pairAllowed C) (pairAllowed_empty C) (pairAllowed_hereditary C) act
        (fun _ => pow_nonneg hu _) q.1
      have hR := gas_delete (restrictedAllowed C inside) (restrictedAllowed_empty C inside)
        (restrictedAllowed_hereditary C inside) act (fun _ => pow_nonneg hu _) q.2
      change jointOccupation μ gasOcc q.1≤_ at hL
      change jointOccupation ν gasOcc q.2≤_ at hR
      have hg := (mem_filter.mp hq).2
      have hl : (torusGasSupport N ell q.1).card=∑ U ∈ q.1,U.val.card :=
        torusGasSupport_card N ell ⟨q.1,hg.1⟩
      have hr : (torusGasSupport N ell q.2).card=∑ U ∈ q.2,U.val.card :=
        torusGasSupport_card N ell ⟨q.2,hg.2.1⟩
      have hm : T.card≤(∑ U ∈ q.1,U.val.card)+(∑ U ∈ q.2,U.val.card) := by
        rw [←hl,←hr,←hg.2.2]
        exact card_union_le _ _
      refine (mul_le_mul hL hR (finiteEventMass_nonneg ν hν _)
        (prod_nonneg fun _ _ => pow_nonneg hu _)).trans ?_
      simp only [act,prod_pow_eq_pow_sum,←pow_add]
      exact pow_le_pow_of_le_one hu hu₁ hm
    _ = (F.card:ℝ)*u^T.card := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4:ℝ)^T.card*u^T.card := mul_le_mul_of_nonneg_right
      (by exact_mod_cast torusOverlayConfigurations_card N ell T) (pow_nonneg hu _)
    _ = _ := by rw [mul_pow]

/-- All typed points in one side of a connected overlay are within twice its
mass of a physical fill hit. This controls restricted boundary seeds directly. -/
theorem torusOverlay_near_filled_site (hEll : 2 * ell + 1 ≤ N)
    (X : Finset (TorusSmallSpec N ell)) (U : TorusSmallSpec N ell) (hU : U ∈ X)
    (p : TorusSite N) (hp : torusSmallFill N ell hEll U p ≠ 0) (b : TypedTorusCheck N)
    (_hb : b ∈ torusGasSupport N ell X)
    (hP :
      Relation.ReflTransGen (shortEdgeIn N (torusGasSupport N ell X)) (torusSmallRoot N ell U)
        b) :
    b ∈ possibleFillRoots N (2 * (torusGasSupport N ell X).card) p :=
  by
  let S := torusGasSupport N ell X
  let a := torusSmallRoot N ell U
  have ha : a ∈ S := torusSpecies_support_le N ell hU (torusSmallRoot_mem N ell U)
  obtain ⟨xs, hpath⟩ := exists_speciesPath_of_reachable (shortTorusCheckEdge N) S a b ha hP
  obtain ⟨d, hd, he⟩ := shortTorusPath_lift N S a b xs hpath
  have hlen : xs.length ≤ S.card :=
    by
    have h :=
      card_le_card
        (show xs.toFinset ⊆ S from fun x hx => hpath.members x (List.mem_toFinset.mp hx))
    rwa [List.toFinset_card_of_nodup hpath.nodup] at h
  obtain ⟨e, he', heq⟩ := torusSmallFill_local N ell hEll U p hp
  have hmass : U.val.card ≤ S.card := card_le_card (torusSpecies_support_le N ell hU)
  have hshort :=
    cubicShort_mono (show U.val.card + xs.length ≤ 2 * S.card by omega)
      (cubicShort_add he' (cubicShort_negate hd))
  obtain ⟨i, hi⟩ := cubicCenteredVector_covers (2 * S.card) (e + (-d)) hshort
  refine mem_image.mpr ⟨(b.1, i), mem_univ _, Prod.ext rfl ?_⟩
  change -p - torusProject N (cubicCenteredVector (2 * S.card) i) = b.2
  change -p = a.2 + torusProject N e at heq
  rw [hi, map_add, map_neg, heq, he]
  abel

omit [NeZero N] in
theorem possibleFillRoots_mono {r s : ℕ} (hrs : r ≤ s) (p : TorusSite N) :
    possibleFillRoots N r p ⊆ possibleFillRoots N s p :=
  by
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  have h : cubicShort r (cubicCenteredVector r i.2) :=
    by
    intro k
    rcases i with ⟨c, i, j, k'⟩
    cases k
    · change -(r : ℤ) ≤ (i : ℤ) - r ∧ (i : ℤ) - r ≤ r
      have hz := i.isLt
      omega
    · change -(r : ℤ) ≤ (j : ℤ) - r ∧ (j : ℤ) - r ≤ r
      have hz := j.isLt
      omega
    · change -(r : ℤ) ≤ (k' : ℤ) - r ∧ (k' : ℤ) - r ≤ r
      have hz := k'.isLt
      omega
  obtain ⟨j, hj⟩ := cubicCenteredVector_covers s _ (cubicShort_mono hrs h)
  exact mem_image.mpr ⟨(i.1, j), mem_univ _, Prod.ext rfl (by rw [hj])⟩

end
end U1.Chi

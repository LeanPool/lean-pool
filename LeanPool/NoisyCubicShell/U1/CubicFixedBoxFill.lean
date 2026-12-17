/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicFixedBoxCatalog

/-! # Cubic Fixed Box Fill -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The unique finite Laurent preimage of a signed box species. -/
def cubicFixedFill (R : ℕ) (U : CubicFixedSpec R) : CubicLaurent :=
  (cubicLaurent_unique_filling _ _ U.property.2.2).exists.choose

theorem cubicFixedFill_syndrome (R : ℕ) (U : CubicFixedSpec R) :
    typedBitmap U.val false = cubicLaurentF * cubicFixedFill R U ∧
      typedBitmap U.val true = cubicLaurentG * cubicFixedFill R U :=
  (cubicLaurent_unique_filling _ _ U.property.2.2).exists.choose_spec

theorem cubicFixedFill_short (R : ℕ) (U : CubicFixedSpec R) :
    cubicLaurentShort R (cubicFixedFill R U) :=
  by
  apply cubicLaurentShort_of_box
  refine
    cubicLaurent_filling_in_box _ _ _ _ _ (fun i => ?_)
      (cubicLaurentShort_to_box R _ (typedBitmap_short_of_box R U.val U.property.1 false))
      (cubicLaurentShort_to_box R _ (typedBitmap_short_of_box R U.val U.property.1 true))
      (cubicFixedFill_syndrome R U).1 (cubicFixedFill_syndrome R U).2
  rw [cubicAxis_neg, cubicBoxDiag_axis]
  omega

theorem cubicLaurentPhysical_short (N R : ℕ) (a : CubicLaurent) (ha : cubicLaurentShort R a) :
    torusSpinShort N R (cubicLaurentPhysical N a) :=
  by
  intro p hp
  have ht : -p ∈ (cubicLaurentProject N a).coeff.support := Finsupp.mem_support_iff.mpr hp
  have hs : -p ∈ a.coeff.support.image (torusProject N) := Finsupp.mapDomain_support ht
  obtain ⟨x, hx, h⟩ := mem_image.mp hs
  exact ⟨x, (mem_cubicSignedSites R x).mpr (ha x hx), h⟩

theorem torusSpinShort_mono (N : ℕ) {R S : ℕ} (h : R ≤ S) {w : TorusSpin N}
    (hw : torusSpinShort N R w) : torusSpinShort N S w :=
  by
  intro p hp
  obtain ⟨x, hx, he⟩ := hw p hp
  exact
    ⟨x, (mem_cubicSignedSites S x).mpr (cubicShort_mono h ((mem_cubicSignedSites R x).mp hx)),
      he⟩

theorem torusSpinShort_sub (N R : ℕ) {w v : TorusSpin N} (hw : torusSpinShort N R w)
    (hv : torusSpinShort N R v) : torusSpinShort N R (w - v) :=
  by
  intro p hp
  by_cases h : w p = 0
  · apply hv p
    intro h'
    exact hp (by simp [h, h'])
  · exact hw p h

/-- Native chosen torus fills of a fixed-box species are seated in a cutoff-independent
signed box, using the root and the true mass of that species. -/
theorem cubicFixedSpec_torusFill_short (N : ℕ) [NeZero N] (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (hEll : 2 * ell + 1 ≤ N) (U : CubicFixedSpec R) :
    torusSpinShort N (R + (cubicTypedBox R).card)
      (torusSmallFill N ell hEll (cubicFixedSpecProject N ell R hN hCut U).val) :=
  by
  let V := (cubicFixedSpecProject N ell R hN hCut U).val
  let a := torusSmallRoot N ell V
  have ha : a ∈ U.val.image (projectTypedCheck N) := torusSmallRoot_mem N ell V
  obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
  intro p hp
  obtain ⟨d, hd, hpd⟩ := torusSmallFill_local N ell hEll V p hp
  have hMass : V.val.card ≤ (cubicTypedBox R).card :=
    (cubicFixedSpec_project_mass N ell R hN hCut U).le.trans (card_le_card U.property.1)
  have hShort : cubicShort (R + (cubicTypedBox R).card) (x.2 + d) :=
    cubicShort_add ((mem_cubicTypedBox R x).mp (U.property.1 hx)) (cubicShort_mono hMass hd)
  refine ⟨x.2 + d, (mem_cubicSignedSites _ _).mpr hShort, ?_⟩
  rw [map_add, hpd]
  exact congrArg (fun y => y + torusProject N d) (congrArg Prod.snd hxa)

/-- The chosen physical torus fill equals the projection of the unique finite
signed fill; one cannot accidentally insert a localized periodic ground spin. -/
theorem fixedSpec_periodic_fill_eq (N : ℕ) [NeZero N] (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (hEll : 2 * ell + 1 ≤ N)
    (hMargin : 2 * (R + (cubicTypedBox R).card + 1) < N) (U : CubicFixedSpec R) :
    torusSmallFill N ell hEll (cubicFixedSpecProject N ell R hN hCut U).val =
      cubicLaurentPhysical N (cubicFixedFill R U) :=
  by
  let V := (cubicFixedSpecProject N ell R hN hCut U).val
  let w := torusSmallFill N ell hEll V
  let v := cubicLaurentPhysical N (cubicFixedFill R U)
  have hw : torusSyndrome N w = torusTypedBitmap N V.val :=
    torusSmallFill_syndrome N ell hEll V
  have hv : torusSyndrome N v = torusTypedBitmap N V.val :=
    by
    obtain ⟨hA, hB⟩ := cubicFixedFill_syndrome R U
    change
      torusSyndrome N (cubicLaurentPhysical N (cubicFixedFill R U)) =
        torusTypedBitmap N (U.val.image (projectTypedCheck N))
    rw [cubicLaurentPhysical_syndrome, ← hA, ← hB]
    exact
      Prod.ext (funext (cubicTypedBox_bitmap_project N R (by omega) U.val U.property.1 false))
        (funext (cubicTypedBox_bitmap_project N R (by omega) U.val U.property.1 true))
  have hGround : torusSyndrome N (w - v) = 0 := by rw [map_sub, hw, hv, sub_self]
  have hShort : torusSpinShort N (R + (cubicTypedBox R).card) (w - v) :=
    torusSpinShort_sub N _ (cubicFixedSpec_torusFill_short N ell R hN hCut hEll U)
      (torusSpinShort_mono N (by omega)
        (cubicLaurentPhysical_short N R _ (cubicFixedFill_short R U)))
  exact sub_eq_zero.mp (torusSpinShort_ground_zero N _ hMargin _ hShort hGround)

/-- Physical local readback of each fixed-box fill on any observation inside the
signed box, exactly independent of the sufficiently large torus period. -/
theorem fixedSpec_fill_readback (N : ℕ) [NeZero N] (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (hEll : 2 * ell + 1 ≤ N)
    (hMargin : 2 * (R + (cubicTypedBox R).card + 1) < N) (U : CubicFixedSpec R) (p : Site)
    (hp : cubicShort R p) :
    torusSmallFill N ell hEll (cubicFixedSpecProject N ell R hN hCut U).val
        (torusProject N p) =
      (cubicFixedFill R U).coeff (-p) :=
  by
  rw [fixedSpec_periodic_fill_eq N ell R hN hCut hEll hMargin U]
  unfold cubicLaurentPhysical
  rw [← map_neg (torusProject N) p,
    cubicLaurentProject_coeff_cubicShort N R (by omega) _ (cubicFixedFill_short R U) _
      (cubicShort_negate hp)]

end
end U1.Chi

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicThermalSpeciesTranslation

/-! # Cubic Thermal Fill Translation -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- The native chosen fill remains localized from any occupied root, with
twice the actual species radius to account for changing the root. -/
theorem torusSmallFill_short_from_root (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) (a : TypedTorusCheck N) (ha : a ∈ U.val) :
    torusSpinShort N (2 * U.val.card) (fun p => torusSmallFill N ell hEll U (p - a.2)) :=
  by
  let b := torusSmallRoot N ell U
  have hCard := U.property.1
  have hPaths (z : TypedTorusCheck N) (hz : z ∈ U.val) :
    Relation.ReflTransGen (fun x y => x ∈ U.val ∧ y ∈ U.val ∧ shortTorusCheckEdge N x y) a
      z :=
    Relation.ReflTransGen.mono
      (fun _ _ h => by
        obtain ⟨p, hx, hy⟩ := h.2.2
        exact ⟨h.1, h.2.1, torusIncidentChecks_short_edge N p _ _ hx hy⟩)
      _ _ (U.property.2.1.2 a ha z hz)
  obtain ⟨r, ⟨hr, hb⟩, _⟩ :=
    smallConnectedTorus_lifts N U.val a ha (by omega) hPaths b (torusSmallRoot_mem N ell U)
  intro p hp
  obtain ⟨d, hd, he⟩ := torusSmallFill_local N ell hEll U (p - a.2) hp
  change -(p - a.2) = b.2 + torusProject N d at he
  have hs : cubicShort (2 * U.val.card) (r + d) := by
    simpa only [two_mul] using cubicShort_add hr hd
  refine ⟨r + d, (mem_cubicSignedSites _ _).mpr hs, ?_⟩
  rw [hb] at he
  rw [map_add]
  rw [neg_sub] at he
  linear_combination -he

/-- The actual independently chosen root fills translate because their difference,
recentered at the translated original root, is a short ground spin. -/
theorem torusSmallFill_translate (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (hMargin : 2 * (2 * ell + 1) < N) (t : TorusSite N) (U : TorusSmallSpec N ell)
    (p : TorusSite N) :
    torusSmallFill N ell hEll (torusSmallSpecTranslate N ell t U) p =
      torusSmallFill N ell hEll U (p - t) :=
  by
  let V := torusSmallSpecTranslate N ell t U
  let a := torusCheckTranslate N t (torusSmallRoot N ell U)
  let v : TorusSpin N := torusSmallFill N ell hEll V
  let w : TorusSpin N := fun q => torusSmallFill N ell hEll U (q - t)
  let v' : TorusSpin N := fun q => v (q - a.2)
  let w' : TorusSpin N := fun q => w (q - a.2)
  have ha : a ∈ V.val := mem_map_of_mem _ (torusSmallRoot_mem N ell U)
  have hCards : V.val.card = U.val.card := torusSmallSpecTranslate_card N ell t U
  have hCard := U.property.1
  have hV : torusSpinShort N (2 * U.val.card) v' :=
    by
    rw [← hCards]
    exact torusSmallFill_short_from_root N ell hEll V a ha
  have hW : torusSpinShort N (2 * U.val.card) w' :=
    by
    intro q hq
    let b := torusSmallRoot N ell U
    change torusSmallFill N ell hEll U (q - a.2 - t) ≠ 0 at hq
    obtain ⟨d, hd, he⟩ := torusSmallFill_local N ell hEll U (q - a.2 - t) hq
    change -(q - a.2 - t) = b.2 + torusProject N d at he
    have hab : a.2 = b.2 - t := rfl
    rw [hab] at he
    refine ⟨d, (mem_cubicSignedSites _ _).mpr (cubicShort_mono (by omega) hd), ?_⟩
    linear_combination -he
  have hS : torusSyndrome N v = torusSyndrome N w :=
    by
    dsimp only [v, w]
    rw [torusSyndrome_translate_spin, torusSmallFill_syndrome, torusSmallFill_syndrome]
    exact torusTypedBitmap_translate N t U.val
  have hS' : torusSyndrome N v' = torusSyndrome N w' :=
    by
    dsimp only [v', w']
    rw [torusSyndrome_translate_spin, torusSyndrome_translate_spin, hS]
  have hG : torusSyndrome N (v' - w') = 0 := by rw [map_sub, hS', sub_self]
  have hEq : v' = w' :=
    sub_eq_zero.mp
      (torusSpinShort_ground_zero N _ (by omega) _ (torusSpinShort_sub N _ hV hW) hG)
  have hAt := congrFun hEq (p + a.2)
  simpa only [v', w', v, w, add_sub_cancel_right] using hAt

end
end U1.Chi

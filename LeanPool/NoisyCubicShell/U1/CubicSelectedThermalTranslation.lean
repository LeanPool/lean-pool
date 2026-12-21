/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicThermalFillTranslation

/-! # Cubic Selected Thermal Translation -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

theorem torusNativeGasMass_translate (N : ℕ) [NeZero N] (ell : ℕ) (t : TorusSite N) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell)) :
    torusNativeGasMass N ell u (G.map (torusSmallSpecTranslate N ell t).toEmbedding) =
      torusNativeGasMass N ell u G :=
  by
  let e := torusSmallSpecTranslate N ell t
  let conflict (A B : TorusSmallSpec N ell) := torusContourConflict N A.val B.val
  have hAllowed : pairAllowed conflict (G.map e.toEmbedding) ↔ pairAllowed conflict G :=
    by
    constructor
    · intro h A hA B hB hne hc
      exact
        h (e A) (mem_map_of_mem _ hA) (e B) (mem_map_of_mem _ hB) (e.injective.ne hne)
          ((torusSmallSpecTranslate_conflict N ell t A B).mpr hc)
    · intro h A hA B hB hne hc
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hA
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hB
      exact
        h a ha b hb (fun he => hne (congrArg e he))
          ((torusSmallSpecTranslate_conflict N ell t a b).mp hc)
  change gasMass (pairAllowed conflict) (fun U => u ^ U.val.card) (G.map e.toEmbedding) = _
  unfold torusNativeGasMass gasMass gasWeight
  change
    (if pairAllowed conflict (G.map e.toEmbedding) then _ else 0) / _ =
      (if pairAllowed conflict G then _ else 0) / _
  rw [hAllowed, prod_map]
  simp only [Equiv.coe_toEmbedding, e, torusSmallSpecTranslate_card, conflict]

theorem torusGasFill_translate (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (hMargin : 2 * (2 * ell + 1) < N) (t : TorusSite N) (G : Finset (TorusSmallSpec N ell))
    (p : TorusSite N) :
    torusGasFill N ell hEll (G.map (torusSmallSpecTranslate N ell t).toEmbedding) p =
      torusGasFill N ell hEll G (p - t) :=
  by
  simp only [torusGasFill, Finset.sum_apply, sum_map, Equiv.coe_toEmbedding]
  exact sum_congr rfl fun U _ => torusSmallFill_translate N ell hEll hMargin t U p

/-- The native finite thermal expectations agree at every selected period with
enough room for comparing localized fillings based at different roots. -/
theorem selectedThermalExpect_translate_of_margin {W : Type*} (u : ℝ) (q : W → Site)
    (a : Site) (f : (W → Bit) → ℝ) (j : ℕ)
    (hMargin :
      2 * (2 * cubicWrapCutoff (cubicSelectedPeriod j) + 1) < cubicSelectedPeriod j) :
    selectedThermalExpect u (fun w => q w + a) f j = selectedThermalExpect u q f j :=
  by
  let N := cubicSelectedPeriod j
  let : NeZero N := cubicSelectedPeriod_nonzero j
  let ell := cubicWrapCutoff N
  let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
  let t := torusProject N a
  let e := torusSmallSpecTranslate N ell t
  change
    (∑ G,
        torusNativeGasMass N ell u G *
          f (fun w => torusGasFill N ell hEll G (torusProject N (q w + a)))) =
      ∑ G,
        torusNativeGasMass N ell u G *
          f (fun w => torusGasFill N ell hEll G (torusProject N (q w)))
  symm
  refine Fintype.sum_equiv e.finsetCongr _ _ (fun G => ?_)
  rw [Equiv.finsetCongr_apply, torusNativeGasMass_translate]
  congr 2
  funext w
  rw [torusGasFill_translate N ell hEll hMargin, map_add]
  exact congrArg (torusGasFill N ell hEll G) (add_sub_cancel_right _ _).symm

theorem selectedThermalExpect_translate_eventually {W : Type*} (u : ℝ) (q : W → Site)
    (a : Site) (f : (W → Bit) → ℝ) :
    selectedThermalExpect u (fun w => q w + a) f =ᶠ[atTop] selectedThermalExpect u q f := by
  have hlarge : ∀ᶠ j in atTop, 3 ≤ cubicWrapCutoff (cubicSelectedPeriod j) :=
    (cubicWrapCutoff_tendsto.comp cubicSelectedPeriod_tendsto).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with j hj
  apply selectedThermalExpect_translate_of_margin
  let ell := cubicWrapCutoff (cubicSelectedPeriod j)
  have hℓ : 3≤ell := hj
  have hsq : 9 ≤ ell^2 := Nat.pow_le_pow_left hℓ 2
  change 2*(2*ell+1)<cubicSelectedPeriod j
  calc
    2*(2*ell+1) < ell*9 := by omega
    _ ≤ ell*ell^2 := Nat.mul_le_mul_left ell hsq
    _ = ell^3 := by ring
    _ ≤ cubicSelectedPeriod j := cubicWrapCutoff_lower_pow _

/-- Stationarity of the actual selected thermal correction, before the
independent Haar ground field and detector noise are applied. -/
theorem selectedThermalAtom_translate {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (a : Site) (b : W → Bit) :
    selectedThermalAtom u hu hs (fun w => q w + a) b = selectedThermalAtom u hu hs q b := by
  classical
  apply
    tendsto_nhds_unique
      ((selectedThermalAtom_tendsto u hu hs (fun w => q w + a) b).congr'
        (selectedThermalExpect_translate_eventually u q a (fun y => if y = b then 1 else 0)))
  exact selectedThermalAtom_tendsto u hu hs q b

end
end U1.Chi

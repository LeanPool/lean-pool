/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGlobalCatalog

/-! # Cubic Native Fixed Count -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Decode literal distinct-site unordered sets by at most ⌊k/3⌋ actual shell
anchors and k entries from the uniform displacement catalog. Padding the anchor
array does not assert that every code decodes to a valid relation. -/
theorem shell_fixed_count (k : ℕ) (hk : 0 < k) : ∃ C d : ℕ, ∀ R,
    relationCount (fun i : ↥(sites R) => siteM i.val) 0 k ≤
      (sites R).card ^ (k / 3) * ((k / 3) * (C * (Nat.log 2 R + 3) ^ d)) ^ k := by
  classical
  obtain ⟨C, d, allR⟩ := shell_global_catalog k
  refine ⟨C, d, ?_⟩
  intro R
  obtain ⟨D, hD, bank⟩ := allR R
  let m := k / 3
  let IX := (Fin m → ↥(sites R)) × (Fin k → Fin m × ↥D)
  let decode (v : IX) : Finset Site := univ.image (fun j => (v.1 (v.2 j).1).val + (v.2 j).2.val)
  let good := (univ : Finset (Finset ↥(sites R))).filter
    (fun S => S.card = k ∧ (∑ i ∈ S, siteM i.val) = 0)
  let emb : ↥(sites R) ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  have covered : Set.MapsTo (Finset.map emb) (↑good) (↑((univ : Finset IX).image decode)) := by
    intro S hs
    obtain ⟨siz, hz⟩ := (mem_filter.mp hs).2
    let e := S.equivFinOfCardEq siz
    let p (i : Fin k) : Site := (e.symm i).val.val
    have ini : Function.Injective p :=
      Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
    have zero : (∑ i, siteM (p i)) = 0 := by
      have swap := e.symm.sum_comp (fun j : ↥S => siteM j.val.val)
      exact swap.trans ((S.sum_attach _).trans hz)
    obtain ⟨A, hA, ha⟩ := bank p (fun i => (e.symm i).val.property) ini zero
    choose sel hsel disp using ha
    have : Nonempty ↥A := ⟨⟨_, hsel ⟨0, hk⟩⟩⟩
    have less : A.card ≤ m := by dsimp [m]; omega
    let f : ↥A ↪ Fin m := A.equivFin.toEmbedding.trans (Fin.castLEEmb less)
    let g := Function.invFun f
    have gi : Function.LeftInverse g f := Function.leftInverse_invFun f.injective
    let v : IX := (fun h => (e.symm (g h).val).val, fun j => (f ⟨sel j, hsel j⟩, ⟨_, disp j⟩))
    have check (j : Fin k) : (v.1 (v.2 j).1).val + (v.2 j).2.val = p j := by
      change p (g (f ⟨sel j, hsel j⟩)).val + (p j - p (sel j)) = p j
      rw [gi]; abel
    refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := mem_image.mp hx
      exact mem_map.mpr ⟨(e.symm j).val, (e.symm j).property, (check j).symm.trans hj⟩
    · intro hx
      obtain ⟨z, hz, he⟩ := mem_map.mp hx
      let j := e ⟨z, hz⟩
      exact mem_image.mpr ⟨j, mem_univ _, (check j).trans ((by simp [p, j] : p j = z.val).trans he)⟩
  calc
    _ = good.card := rfl
    _ ≤ ((univ : Finset IX).image decode).card :=
      card_le_card_of_injOn _ covered (map_injective emb).injOn
    _ ≤ Fintype.card IX := card_image_le
    _ = (sites R).card ^ m * (m * D.card) ^ k := by simp [IX, Fintype.card_prod]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hD) _)

end
end U1.Chi.Descent

/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagCount

/-! Generator bounds descend through a coarser projection, also
when the two homomorphisms are only compared on a subgroup. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W H J : Type} [Group W] [Group H] [Group J]
    {f : W →* H} {g : W →* J} {U L : Subgroup W} {r : ℕ}

open Classical in
theorem slice_preimage {V : Subgroup J} (h : V ≤ L.map g) :
    (L ⊓ V.comap g).map g = V := by
  apply le_antisymm (map_le_iff_le_comap.mpr inf_le_right)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h hx
  exact ⟨y, ⟨hy, hx⟩, rfl⟩

open Classical in
theorem RankLE.down (h : RankLE (L.map f) r)
    (ker : ∀ x ∈ L, f x = 1 → g x = 1) : RankLE (L.map g) r := by
  intro V le
  let B := L ⊓ V.comap g
  have b : B ≤ L := inf_le_left
  obtain ⟨Y, ny, eq⟩ := h (B.map f) (map_mono b)
  obtain ⟨X, nx, s, e⟩ := select_lifts f eq
  refine ⟨X.image g, card_image_le.trans (nx.trans ny),?_⟩
  rw [span_image, ← slice_preimage le]
  refine le_antisymm (map_mono s) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, v⟩ := e.ge (show f x ∈ B.map f from ⟨_, hx, rfl⟩)
  have w := ker (y * x⁻¹) (L.mul_mem (b (s hy)) (L.inv_mem (b hx)))
    (by rw [map_mul, map_inv, v, mul_inv_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at w
  exact ⟨y, hy, w⟩

open Classical in
theorem projected_class (a : L.map f ≤ upperCentralSeries H r)
    (onto : L.map g = ⊤) (ker : ∀ x ∈ L, f x = 1 → g x ∈ center J) :
    upperCentralSeries J (r + 1) = ⊤ := by
  have move (n : ℕ) {x : W} (hx : x ∈ L) (e : f x ∈ upperCentralSeries H n) :
      g x ∈ upperCentralSeries J (n + 1) := by
    induction n generalizing x with
    | zero =>
      rw [upperCentralSeries_one]
      exact ker x hx e
    | succ n ih =>
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y
      obtain ⟨z, hz, rfl⟩ := onto.ge (mem_top y)
      have h := ih (L.mul_mem (L.mul_mem (L.mul_mem hx hz) (L.inv_mem hx)) (L.inv_mem hz))
        (by rw [map_mul, map_mul, map_mul, map_inv, map_inv]
            exact mem_upperCentralSeries_succ_iff.mp e (f z))
      rwa [map_mul, map_mul, map_mul, map_inv, map_inv] at h
  apply top_unique
  rw [← onto]
  rintro _ ⟨x, hx, rfl⟩
  exact move r hx (a ⟨x, hx, rfl⟩)

open Classical in
theorem RankLE.onto {U : Subgroup W} (h : RankLE U r) (f : W →* H) :
    RankLE (U.map f) r := by
  have aux : RankLE (U.map (MonoidHom.id W)) r := by simpa using h
  exact aux.down (fun x _ e => by rw [show x = 1 from e, map_one])

end BGT.Layers

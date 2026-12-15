/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RankProject

/-! Intersect projected kernels. The generator rank costs add,
including for subgroups which are not normal. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W H J M : Type} [Group W] [Group H] [Group J] [Group M]
    {f : W →* H} {g : W →* J} {p : W →* M} {L : Subgroup W} {r s : ℕ}

open Classical in
theorem RankLE.joint (a : RankLE (L.map f) r) (b : RankLE (L.map g) s)
    (ker : ∀ x ∈ L, f x = 1 → g x = 1 → p x = 1) : RankLE (L.map p) (r + s) := by
  intro V le
  let B := L ⊓ V.comap p
  let C := B ⊓ f.ker
  have bl : B ≤ L := inf_le_left
  have cb : C ≤ B := inf_le_left
  obtain ⟨X₀, xr, xf⟩ := a (B.map f) (map_mono bl)
  obtain ⟨X, xc, xb, xg⟩ := select_lifts f xf
  obtain ⟨Y₀, yr, yf⟩ := b (C.map g) (map_mono (cb.trans bl))
  obtain ⟨Y, yc, ys, yg⟩ := select_lifts g yf
  refine ⟨(X ∪ Y).image p, card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (xc.trans xr) (yc.trans yr))),?_⟩
  rw [span_image, ← slice_preimage le, span, coe_union, Subgroup.closure_union]
  refine le_antisymm (map_mono (sup_le xb (ys.trans cb))) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, ex⟩ := xg.ge (show f z ∈ B.map f from ⟨z, hz, rfl⟩)
  have hc : x⁻¹ * z ∈ C := ⟨B.mul_mem (B.inv_mem (xb hx)) hz, by
    change f (x⁻¹ * z) = 1
    rw [map_mul, map_inv, ex, inv_mul_cancel]⟩
  obtain ⟨y, hy, ey⟩ := yg.ge (show g (x⁻¹ * z) ∈ C.map g from ⟨_, hc, rfl⟩)
  have d := C.mul_mem (ys hy) (C.inv_mem hc)
  have h := ker _ (bl (cb d)) d.2 (by rw [map_mul, map_inv, ey, mul_inv_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_inv, eq_inv_mul_iff_mul_eq] at h
  refine ⟨x * y,?_, by rw [map_mul]; exact h⟩
  exact (span X ⊔ span Y).mul_mem ((le_sup_left : span X ≤ span X ⊔ span Y) hx)
    ((le_sup_right : span Y ≤ span X ⊔ span Y) hy)

open Classical in
theorem RankLE.pair (a : RankLE (⊤ : Subgroup H) r) (b : RankLE (⊤ : Subgroup J) s)
    (f : W →* H) (g : W →* J) (p : W →* M) (onto : Function.Surjective p)
    (ker : ∀ x, f x = 1 → g x = 1 → p x = 1) :
    RankLE (⊤ : Subgroup M) (r + s) := by
  have ah : RankLE ((⊤ : Subgroup W).map f) r := fun V _ => a V le_top
  have bh : RankLE ((⊤ : Subgroup W).map g) s := fun V _ => b V le_top
  rw [← map_top_of_surjective p onto]
  exact ah.joint bh (fun x _ => ker x)

end BGT.Layers

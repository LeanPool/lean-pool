/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLaw

/-! # Cubic Thermal Species Translation -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A positive physical translation is negative on reflected check coordinates. -/
def torusCheckTranslate (N : ℕ) (t : TorusSite N) : TypedTorusCheck N ≃ TypedTorusCheck N
    where
  toFun a := (a.1, a.2 - t)
  invFun a := (a.1, a.2 + t)
  left_inv a := Prod.ext rfl (sub_add_cancel a.2 t)
  right_inv a := Prod.ext rfl (add_sub_cancel_right a.2 t)

theorem torusCheckTranslate_incident (N : ℕ) (t p : TorusSite N) :
    (torusIncidentChecks N p).map (torusCheckTranslate N t) = torusIncidentChecks N (p - t) :=
  by
  have h (x : TorusSite N) : p - x - t = p - t - x := by abel
  simp [torusIncidentChecks, torusCheckTranslate, h]

theorem torusCheckTranslate_edge (N : ℕ) (t : TorusSite N) (a b : TypedTorusCheck N) :
    torusRuleEdge N (torusCheckTranslate N t a) (torusCheckTranslate N t b) ↔
      torusRuleEdge N a b :=
  by
  let e := torusCheckTranslate N t
  constructor
  · rintro ⟨p, ha, hb⟩
    have hp : p + t - t = p := add_sub_cancel_right _ _
    rw [← hp, ← torusCheckTranslate_incident] at ha hb
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyb⟩ := List.mem_map.mp hb
    exact ⟨p + t, e.injective hxa ▸ hx, e.injective hyb ▸ hy⟩
  · rintro ⟨p, ha, hb⟩
    refine ⟨p - t, ?_, ?_⟩
    · rw [← torusCheckTranslate_incident]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [← torusCheckTranslate_incident]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem torusSyndrome_translate_spin (N : ℕ) (t : TorusSite N) (w : TorusSpin N) :
    torusSyndrome N (fun p => w (p - t)) =
      (fun p => (torusSyndrome N w).1 (p - t), fun p => (torusSyndrome N w).2 (p - t)) :=
  by
  have h (p a : TorusSite N) : p + a - t = p - t + a := by abel
  apply Prod.ext <;> funext p
  · change
      w (p - t) + w (p + torusProject N (1, 0, 0) - t) + w (p + torusProject N (0, 1, 0) - t) =
        w (p - t) + w (p - t + torusProject N (1, 0, 0)) + w (p - t + torusProject N (0, 1, 0))
    rw [h, h]
  · change
      w (p - t) + w (p + torusProject N (1, 1, 0) - t) + w (p + torusProject N (0, 0, 1) - t) =
        w (p - t) + w (p - t + torusProject N (1, 1, 0)) + w (p - t + torusProject N (0, 0, 1))
    rw [h, h]

theorem torusTypedBitmap_translate (N : ℕ) (t : TorusSite N)
    (U : Finset (TypedTorusCheck N)) :
    torusTypedBitmap N (U.map (torusCheckTranslate N t).toEmbedding) =
      (fun p => (torusTypedBitmap N U).1 (p - t), fun p =>
        (torusTypedBitmap N U).2 (p - t)) :=
  by
  let e := torusCheckTranslate N t
  have h (c : Bool) (p : TorusSite N) : (c, -p) ∈ U.map e.toEmbedding ↔ (c, -(p - t)) ∈ U :=
    by
    have he : e (c, -(p - t)) = (c, -p) :=
      Prod.ext rfl
        (by
          change -(p - t) - t = -p
          abel)
    rw [← he]
    exact mem_map' e.toEmbedding
  apply Prod.ext <;> funext p <;> simp only [torusTypedBitmap, h, e]

/-- Translating the actual bitmap keeps its connected support and preserves realizability. -/
theorem torusSmallSpec_translate_property (N : ℕ) (ell : ℕ) (t : TorusSite N)
    (U : TorusSmallSpec N ell) :
    let V := U.val.map (torusCheckTranslate N t).toEmbedding
    V.card < ell ∧
      torusConnectedSupport N V ∧ torusTypedBitmap N V ∈ LinearMap.range (torusSyndrome N) :=
  by
  let e := torusCheckTranslate N t
  let V := U.val.map e.toEmbedding
  change V.card < ell ∧ torusConnectedSupport N V ∧ _
  refine ⟨by simpa [V] using U.property.1, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := U.property.2.1.1
    exact ⟨e a, mem_map_of_mem _ ha⟩
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact
      (U.property.2.1.2 x hx y hy).lift e
        (fun a b h =>
          ⟨mem_map_of_mem _ h.1, mem_map_of_mem _ h.2.1,
            (torusCheckTranslate_edge N t a b).mpr h.2.2⟩)
  · obtain ⟨w, hw⟩ := LinearMap.mem_range.mp U.property.2.2
    refine LinearMap.mem_range.mpr ⟨fun p => w (p - t), ?_⟩
    rw [torusSyndrome_translate_spin, hw]
    exact (torusTypedBitmap_translate N t U.val).symm

/-- Translation permutes genuine typed species, including the realizability restriction. -/
def torusSmallSpecTranslate (N : ℕ) (ell : ℕ) (t : TorusSite N) :
    TorusSmallSpec N ell ≃ TorusSmallSpec N ell
    where
  toFun U := ⟨_, torusSmallSpec_translate_property N ell t U⟩
  invFun U := ⟨_, torusSmallSpec_translate_property N ell (-t) U⟩
  left_inv
    U := by
    apply Subtype.ext
    change
      (U.val.map (torusCheckTranslate N t).toEmbedding).map
          (torusCheckTranslate N (-t)).toEmbedding =
        U.val
    rw [map_map]
    have h :
      (torusCheckTranslate N t).toEmbedding.trans (torusCheckTranslate N (-t)).toEmbedding =
        Function.Embedding.refl _ :=
      by
      apply Function.Embedding.ext
      intro a
      change (a.1, a.2 - t - (-t)) = a
      exact Prod.ext rfl (by rw [sub_neg_eq_add, sub_add_cancel])
    rw [h, map_refl]
  right_inv
    U := by
    apply Subtype.ext
    change
      (U.val.map (torusCheckTranslate N (-t)).toEmbedding).map
          (torusCheckTranslate N t).toEmbedding =
        U.val
    rw [map_map]
    have h :
      (torusCheckTranslate N (-t)).toEmbedding.trans (torusCheckTranslate N t).toEmbedding =
        Function.Embedding.refl _ :=
      by
      apply Function.Embedding.ext
      intro a
      change (a.1, a.2 - (-t) - t) = a
      exact Prod.ext rfl (by rw [sub_neg_eq_add, add_sub_cancel_right])
    rw [h, map_refl]

theorem torusSmallSpecTranslate_card (N : ℕ) (ell : ℕ) (t : TorusSite N)
    (U : TorusSmallSpec N ell) : (torusSmallSpecTranslate N ell t U).val.card = U.val.card :=
  card_map _

theorem torusSmallSpecTranslate_conflict (N : ℕ) (ell : ℕ) (t : TorusSite N)
    (U V : TorusSmallSpec N ell) :
    torusContourConflict N (torusSmallSpecTranslate N ell t U).val
        (torusSmallSpecTranslate N ell t V).val ↔
      torusContourConflict N U.val V.val :=
  by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact ⟨x, hx, y, hy, (torusCheckTranslate_edge N t x y).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact
      ⟨torusCheckTranslate N t a, mem_map_of_mem _ ha, torusCheckTranslate N t b,
        mem_map_of_mem _ hb, (torusCheckTranslate_edge N t a b).mpr h⟩

end
end U1.Chi

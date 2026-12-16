/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerVolume

/-! Tracking a word-length budget while passing to a fibre. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {W : Type} [Group W] [DecidableEq W] {S X Y : Finset W} {F G : Subgroup W}
  {m n j : ℕ} {a x y : W}

open Classical in
/-- A finite subset of the specified subgroup represented by words of bounded length. -/
structure Short (S : Finset W) (F : Subgroup W) (n : ℕ) (X : Finset W) : Prop where
  inside : (X : Set W) ⊆ F
  cost : X ⊆ S ^ n

namespace Short

open Classical in
theorem mono (h : Short S F n X) (p : 1 ∈ S) (le : n ≤ m) : Short S F m X :=
  ⟨h.inside, h.cost.trans (pow_subset_pow_right p le)⟩

open Classical in
theorem sub (h : Short S G n X) (l : G ≤ F) : Short S F n X :=
  ⟨fun _ hx => l (h.inside hx), h.cost⟩

open Classical in
theorem small (h : Short S F n X) (s : Y ⊆ X) : Short S F n Y :=
  ⟨fun _ hx => h.inside (s hx), s.trans h.cost⟩

open Classical in
theorem mul (h : Short S F n X) (k : Short S F m Y) : Short S F (n + m) (X * Y) := by
  constructor
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp (show z ∈ X * Y from hz)
    exact F.mul_mem (h.inside ha) (k.inside hb)
  rw [pow_add]
  exact mul_subset_mul h.cost k.cost

open Classical in
theorem single (hx : x ∈ S ^ n) (hf : x ∈ F) : Short S F n {x} :=
  ⟨by simpa using hf, singleton_subset_iff.mpr hx⟩

open Classical in
theorem one (S : Finset W) (F : Subgroup W) : Short S F 0 1 :=
  ⟨by simp, by simp⟩

open Classical in
theorem inv {x : W} (h : Short S F n X) (sym : ∀ a ∈ S, a⁻¹ ∈ S)
    (hx : x ∈ X) : Short S F n {x⁻¹} := by
  have t : S⁻¹ ⊆ S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_inv.mp hw
    exact sym v hv
  apply single _ (F.inv_mem (h.inside hx))
  have p := inv_mem_inv (h.cost hx)
  rw [← inv_pow] at p
  exact pow_subset_pow_left t p

end Short

variable {H Q : Type} [Group H] [CommGroup Q] [DecidableEq Q] {π : W →* H}
  {f : W → Q} {E : Finset W}

namespace Layer
variable (p : Layer π F G f)
include p

open Classical in
theorem left (u : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S) (h : Short S F n X)
    (l : Short S F n E) (hx : x ∈ X) (he : a ∈ E) :
    Short S G (4 * n) ({(x * a)⁻¹} * fibre f X (f x) * {a}) := by
  have b := h.mul l
  have t := ((b.inv sym (mul_mem_mul hx he)).mul
    (h.small (filter_subset (fun z => f z = f x) _))).mul (l.small (singleton_subset_iff.mpr he))
  refine ⟨?_, (t.mono u (by omega : n + n + n + n ≤ 4 * n)).cost⟩
  intro z hz
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_mul.mp (show z ∈ _ * ({a} : Finset W) from hz)
  obtain ⟨p', hp, y, hy, rfl⟩ := mem_mul.mp hv
  obtain rfl := mem_singleton.mp hw
  obtain rfl := mem_singleton.mp hp
  obtain ⟨hy', e⟩ := mem_filter.mp hy
  have xa := b.inside (mul_mem_mul hx he)
  have f1 := F.inv_mem xa
  have f2 := h.inside hy'
  have f3 := l.inside he
  apply (p.ker (F.mul_mem (F.mul_mem f1 f2) f3)).mp
  rw [p.mul (F.mul_mem f1 f2) f3, p.mul f1 f2, p.inv xa, p.mul (h.inside hx) f3, e,
    mul_assoc, inv_mul_cancel]

open Classical in
theorem right (u : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S) (k : Short S F n Y)
    (hy : y ∈ Y) : Short S G (4 * n) (fibre f Y (f y) * {y⁻¹}) := by
  have t := (k.small (filter_subset (fun z => f z = f y) _)).mul (k.inv sym hy)
  refine ⟨?_, (t.mono u (by omega : n + n ≤ 4 * n)).cost⟩
  intro z hz
  obtain ⟨w, hw, v, hv, rfl⟩ := mem_mul.mp (show z ∈ _ * ({y⁻¹} : Finset W) from hz)
  obtain rfl := mem_singleton.mp hv
  obtain ⟨hw', e⟩ := mem_filter.mp hw
  have f1 := k.inside hw'
  have f2 := F.inv_mem (k.inside hy)
  apply (p.ker (F.mul_mem f1 f2)).mp
  rw [p.mul f1 f2, p.inv (k.inside hy), e, mul_inv_cancel]

end Layer

end BGT.Layers

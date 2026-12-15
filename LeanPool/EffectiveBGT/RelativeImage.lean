/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeNormal

/-! Growth estimates pass through a homomorphism, with a large
section of the kernel giving an absolute bound on the image. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F] {S T X : Finset G}
variable {a b k n t r m : ℕ} (q : G →* F)

open Classical in
omit [DecidableEq G] in
theorem alpha_image (s : Alphabet S) : Alphabet (S.image q) := by
  refine ⟨mem_image.mpr ⟨1, s.unit, map_one q⟩,?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_, s.inv _ hy, map_inv q _⟩

open Classical in
omit [DecidableEq G] in
theorem gen_image : gen (S.image q) = (gen S).map q := by
  apply le_antisymm
  · apply gen_le.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨_, letter hy, rfl⟩
  apply Subgroup.map_le_iff_le_comap.mpr
  exact gen_le.mpr fun _ e => letter (mem_image_of_mem q e)

open Classical in
theorem power_image_gen (s : Alphabet S) (top : gen S = ⊤)
    (sur : Function.Surjective q) (tp : 0 < t) : gen ((S ^ t).image q) = ⊤ := by
  have grow : gen S ≤ gen (S ^ t) := gen_mono (fun _ hx => in_power s.unit hx tp)
  rw [top] at grow
  rw [gen_image, top_unique grow, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr sur]

open Classical in
theorem image_product (S T : Finset G) :
    (S.image q).card * T.card ≤ (S * T).card * (T.image q).card := by
  let V := S.image q
  have pick (i : ↥V) : ∃ t ∈ S, q t = i.val := mem_image.mp i.property
  choose v hv eq using pick
  let f : ↥V × ↥T → ↥(S * T) × ↥(T.image q) :=
    fun p => ⟨⟨_, mul_mem_mul (hv p.1) p.2.property⟩, ⟨_, mem_image_of_mem q p.2.property⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have e : v x * a.val = v y * b.val := congrArg (fun p => p.1.val) h
    have z : q a.val = q b.val := congrArg (fun p => p.2.val) h
    have u := congrArg q e
    rw [map_mul, map_mul, eq, eq, z] at u
    obtain rfl : x = y := Subtype.ext (mul_right_cancel u)
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [V, Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ inj

open Classical in
theorem image_kernel (ker : gen T ≤ q.ker) :
    (S.image q).card * T.card ≤ (S * T).card := by
  have sub : T.image q ⊆ {1} := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact mem_singleton.mpr (ker (letter ht))
  have bd := (image_product q S T).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  rwa [card_singleton, mul_one] at bd

open Classical in
theorem image_volume (s : Alphabet S) (cap : t * n + t * r ≤ m)
    (bound : (S ^ m).card ≤ k * (S ^ (t * r)).card) :
    (((S ^ t).image q) ^ n).card ≤ k * (((S ^ t).image q) ^ r).card := by
  rw [← image_pow, ← image_pow, ← pow_mul, ← pow_mul]
  have e := image_product q (S ^ (t * n)) (S ^ (t * r))
  rw [← pow_add] at e
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ⟨1, one_mem_pow s.unit⟩ :
    0 < (S ^ (t * r)).card)
  exact e.trans ((Nat.mul_le_mul_right _
    ((card_le_card (pow_subset_pow_right s.unit cap)).trans bound)).trans_eq (by ring))

open Classical in
theorem image_growth (s : Alphabet S) (cap : t * n + t ≤ m)
    (bound : (S ^ m).card ≤ k * (S ^ t).card) :
    (((S ^ t).image q) ^ n).card ≤ k * ((S ^ t).image q).card := by
  simpa only [pow_one] using image_volume q s (m := m) (r := 1) (by rwa [mul_one]) (by rwa
      [mul_one])

open Classical in
theorem image_bound (s : Alphabet S) (cap : t * n + b ≤ m) (sub : T ⊆ S ^ b) (ker : gen T ≤ q.ker)
    (bound : (S ^ m).card ≤ k * T.card) (pos : 0 < T.card) :
    (((S ^ t).image q) ^ n).card ≤ k := by
  rw [← image_pow, ← pow_mul]
  apply Nat.le_of_mul_le_mul_right _ pos
  refine (image_kernel q ker).trans ((card_le_card ?_).trans bound)
  intro x hx
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_mul.mp hx
  exact mem_power_le s.unit hv (sub hw) cap

end BGT.Gap

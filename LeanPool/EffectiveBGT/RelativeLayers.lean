/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativePullback

/-! A scale factor for an abelian quotient of infinite order.
The count carries forward the volume of a section of the next subgroup. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {H K : Subgroup G} {r b D R : ℕ}

open Classical in
theorem Covers.finite_bot (c : Covers ⊥ H) : Finite H := by
  obtain ⟨T, h⟩ := c
  have sub : (H : Set G) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, e⟩ := h _ hx
    rwa [← (inv_mul_eq_one.mp (Subgroup.mem_bot.mp e))]
  exact (T.finite_toSet.subset sub).to_subtype

open Classical in
theorem FiniteDown.character [Group.FG H] (d : FiniteDown H) (inf : Infinite H) :
    ∃ f : Characters H, f ≠ 0 ∧ ∀ x ∈ ⁅H, H⁆, read f x = 0 := by
  have ch : ∃ f : Characters H, f ≠ 0 := by
    by_contra! h
    have e : Enough H ⊥ := fun f _ => h f
    exact inf.not_finite (e.of_finite_down bot_le d).finite_bot
  obtain ⟨f, nz⟩ := ch
  refine ⟨f, nz, read_zero_bracket f (down_le H.le_normalizer 1) ?_⟩
  intro x hx y hy
  let a : H →* Multiplicative ℤ := AddMonoidHom.toMultiplicative f
  let u : H := ⟨x, hx⟩
  let v : H := ⟨y, hy⟩
  have e : a ⁅u, v⁆ = 1 :=
    by rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
  rw [read_def f (comm_mem hx hy)]
  exact e

variable [DecidableEq G] {S T W Z : Finset G}

open Classical in
theorem section_fibres (s : Alphabet S) (inc : ∀ z ∈ Z, z ∈ K) (sub : W ⊆ S ^ r) :
    Z.card * W.card ≤ (Z * W).card * (sectionBall S K (r + r)).card := by
  let B := sectionBall S K (r + r)
  have pick (i : ↥(Z * W)) : ∃ z ∈ Z, ∃ w ∈ W, z * w = i.val := mem_mul.mp i.property
  choose v hv u hu e using pick
  let p : ↥Z × ↥W → ↥(Z * W) := fun x => ⟨_, mul_mem_mul x.1.property x.2.property⟩
  have val (x : ↥Z × ↥W) : (v (p x))⁻¹ * x.1.val ∈ B := by
    refine section_spec.mpr ⟨?_, K.mul_mem (K.inv_mem (inc _ (hv _))) (inc _ x.1.property)⟩
    have b : v (p x) * u (p x) = x.1.val * x.2.val := e _
    rw [show (v (p x))⁻¹ * x.1.val = u (p x) * x.2.val⁻¹ by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, b, mul_inv_cancel_right]]
    exact mem_power (sub (hu _)) (inv_power s.inv (sub x.2.property))
  let f : ↥Z × ↥W → ↥(Z * W) × ↥B := fun x => ⟨p x, ⟨_, val x⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨a, b⟩ h
    have eq : p (x, y) = p (a, b) := congrArg Prod.fst h
    have u : (v (p (x, y)))⁻¹ * x.val = (v (p (a, b)))⁻¹ * a.val := congrArg (fun w => w.2.val) h
    rw [eq] at u
    obtain rfl : x = a := Subtype.ext (mul_left_cancel u)
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel
      (show x.val * y.val = x.val * b.val from congrArg Subtype.val eq)))
  simpa only [B, Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ inj

open Classical in
theorem layer_digits (s : Alphabet S) (sub : K ≤ H) (w : Alphabet W)
    (genW : gen W = H) (inc : W ⊆ S ^ r)
    (f : Characters H) (nz : f ≠ 0) (van : ∀ x ∈ K, read f x = 0)
    (room : r * (3 * D) + (b + r) ≤ R) :
    D * (sectionBall S K b * W).card ≤ (sectionBall S H R).card := by
  obtain ⟨y, hy, pos, bd⟩ := extreme w genW f nz
  have yh : y ∈ H := genW ▸ letter hy
  let A := sectionBall S K b * W
  let B := (univ : Finset (Fin D)) ×ˢ A
  let p := fun z : Fin D × G => y ^ (3 * z.1.val) * z.2
  have dec (i : Fin D) (x : G) (hx : x ∈ A) :
      ∃ z ∈ W, read f (p (i, x)) = (↑(3 * i.val : ℕ) : ℤ) * read f y + read f z := by
    obtain ⟨t, ht, z, hz, rfl⟩ := mem_mul.mp hx
    have th := (section_spec.mp ht).2
    have zh : z ∈ H := genW ▸ letter hz
    refine ⟨z, hz,?_⟩
    change read f (y ^ (3 * i.val) * (t * z)) = _
    rw [read_mul f (H.pow_mem yh _) (H.mul_mem (sub th) zh), read_pow f yh,
      read_mul f (sub th) zh, van _ th, zero_add]
  have inj : Set.InjOn p B := by
    rintro ⟨i, x⟩ h₁ ⟨j, z⟩ h₂ e
    obtain ⟨a, ha, da⟩ := dec i x (mem_product.mp h₁).2
    obtain ⟨c, hc, dc⟩ := dec j z (mem_product.mp h₂).2
    have ij : i = j := Fin.ext (spaced pos (bd _ ha) (bd _ hc)
      (da.symm.trans ((congrArg (read f) e).trans dc)))
    subst j
    exact Prod.ext rfl (mul_left_cancel e)
  have im : B.image p ⊆ sectionBall S H R := by
    intro x hx
    obtain ⟨⟨i, x⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, z, hz, rfl⟩ := mem_mul.mp (mem_product.mp hp).2
    refine section_spec.mpr ⟨mem_power_le s.unit (repeated (inc hy) _) (mem_power
      (section_spec.mp ht).1 (inc hz)) ?_, H.mul_mem (H.pow_mem yh _)
        (H.mul_mem (sub (section_spec.mp ht).2) (genW ▸ letter hz))⟩
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.mul_le_mul_left 3 i.isLt.le)) _).trans
        room
  have b := card_le_card im
  rw [card_image_of_injOn inj] at b
  simpa only [B, A, card_product, card_univ, Fintype.card_fin] using b

open Classical in
theorem layer_count (s : Alphabet S) (ts : T ⊆ S ^ r) (d : FiniteDown (gen T))
    (inf : Infinite (gen T)) (room : r * (3 * D) + (b + r) ≤ R) :
    D * (sectionBall S ⁅gen T, gen T⁆ b).card * (sectionBall S (gen T) r).card ≤
      (sectionBall S (gen T) R).card * (sectionBall S ⁅gen T, gen T⁆ (r + r)).card := by
  have := gen_fg T
  obtain ⟨f, nz, z⟩ := d.character inf
  have e := layer_digits s (down_le (gen T).le_normalizer 1) (section_alpha s _ _)
    (section_gen s ts le_rfl) (filter_subset _ _) f nz z room
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left D (section_fibres s
    (fun _ hx => (section_spec.mp hx).2) (filter_subset _ _))).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ e

end BGT.Gap

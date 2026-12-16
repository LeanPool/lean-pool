/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeAmplification
public import Mathlib.Combinatorics.Additive.RuzsaCovering

/-! A dense set of short words which remain short under conjugation
throughout a prescribed word ball. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X Y : Finset G}
variable {a b j m n k r t : ℕ} {x y z : G}

open Classical in
theorem radius_cover (s : Alphabet S) (bd : (S ^ (r + b)).card ≤ k * (S ^ b).card) :
    ∃ X ⊆ S ^ r, X.card ≤ k ∧ S ^ r ⊆ X * S ^ (b + b) := by
  have cap : ((S ^ r * S ^ b).card : ℝ) ≤ k * (S ^ b).card := by rw [← pow_add]; exact_mod_cast bd
  obtain ⟨X, sub, sz, cover⟩ := ruzsa_covering_mul ⟨_, one_mem_pow s.unit⟩ cap
  refine ⟨X, sub, by exact_mod_cast sz,?_⟩
  apply cover.trans
  apply mul_subset_mul (Subset.refl _)
  intro w hw
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_div.mp hw
  rw [div_eq_mul_inv]
  exact mem_power ha (inv_power s.inv hc)

open Classical in
/-- The elements of a small word ball whose conjugates by the outer ball stay bounded. -/
def narrow (S : Finset G) (r b : ℕ) :=
  (S ^ (b + b)).filter fun x => ∀ z ∈ S ^ r, z⁻¹ * x * z ∈ S ^ (8 * b)

open Classical in
theorem narrow_alpha (s : Alphabet S) (r b : ℕ) : Alphabet (narrow S r b) := by
  constructor
  · refine mem_filter.mpr ⟨one_mem_pow s.unit, fun z _ => ?_⟩
    rw [mul_one, inv_mul_cancel]
    exact one_mem_pow s.unit
  intro x hx
  obtain ⟨a, e⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨inv_power s.inv a, fun z hz => ?_⟩
  rw [show z⁻¹ * x⁻¹ * z = (z⁻¹ * x * z)⁻¹ by group]
  exact inv_power s.inv (e z hz)

open Classical in
theorem common_cell (s : Alphabet S) (hx : x ∈ S ^ b) (hy : y ∈ S ^ b)
    (cover : S ^ r ⊆ X * S ^ (b + b))
    (eq : ∀ a ∈ X, ∃ d : G, ∃ c ∈ S ^ (b + b), ∃ e ∈ S ^ (b + b), d * c = x * a ∧ d * e = y * a) :
    x⁻¹ * y ∈ narrow S r b := by
  refine mem_filter.mpr ⟨mem_power (inv_power s.inv hx) hy, fun z hz => ?_⟩
  obtain ⟨a, ha, w, hw, rfl⟩ := mem_mul.mp (cover hz)
  obtain ⟨d, c, hc, e, he, l, u⟩ := eq a ha
  have id : (a * w)⁻¹ * (x⁻¹ * y) * (a * w) = w⁻¹ * (c⁻¹ * e) * w := by
    calc
      _ = w⁻¹ * ((x * a)⁻¹ * (y * a)) * w := by group
      _ = _ := by rw [← l, ← u]; group
  rw [id]
  exact mem_power_le s.unit (mem_power (inv_power s.inv hw)
    (mem_power (inv_power s.inv hc) he)) hw (by omega)

open Classical in
omit [DecidableEq G] in
theorem mark_count {β : Type} [Fintype β] (f : ↥X → β)
    (pairs : ∀ x y, f x = f y → x.val⁻¹ * y.val ∈ T) :
    X.card ≤ Fintype.card β * T.card := by
  let V := (univ : Finset ↥X).image f
  have pick (i : ↥V) : ∃ t, f t = i.val := by
    obtain ⟨t, _, e⟩ := mem_image.mp i.property
    exact ⟨t, e⟩
  choose v hv using pick
  let p : ↥X → ↥V := fun x => ⟨f x, mem_image_of_mem _ (mem_univ _)⟩
  let g : ↥X → ↥V × ↥T := fun x =>
    ⟨p x, ⟨_, pairs (v (p x)) x (hv _)⟩⟩
  have inj : Function.Injective g := by
    intro x y he
    have e : p x = p y := congrArg Prod.fst he
    have h : (v (p x)).val⁻¹ * x.val = (v (p y)).val⁻¹ * y.val := congrArg
      (fun z : ↥V × ↥T => z.2.val) he
    rw [e] at h
    exact Subtype.ext (mul_left_cancel h)
  have bd := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at bd
  exact bd.trans (Nat.mul_le_mul_right _ (card_le_univ _))

open Classical in
theorem narrow_dense (s : Alphabet S) (kp : 0 < k)
    (bd : (S ^ (b + r + b)).card ≤ k * (S ^ b).card) :
    (S ^ b).card ≤ k ^ k * (narrow S r b).card := by
  obtain ⟨X, sub, sz, cov⟩ := radius_cover s (r := r)
    ((card_le_card (pow_subset_pow_right s.unit (by omega : r + b ≤ b + r + b))).trans bd)
  obtain ⟨Y, _, ys, cover⟩ := radius_cover s bd
  have choose (x : ↥(S ^ b)) (a : ↥X) : ∃ d : ↥Y, ∃ c ∈ S ^ (b + b), d.val * c = x.val * a.val := by
    obtain ⟨d, hd, c, hc, e⟩ := mem_mul.mp (cover (mem_power x.property (sub a.property)))
    exact ⟨⟨_, hd⟩, c, hc, e⟩
  choose f hf using choose
  have bound : Fintype.card (↥X → ↥Y) ≤ k ^ k := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.pow_le_pow_left ys _).trans (Nat.pow_le_pow_right kp sz)
  apply le_trans _ (Nat.mul_le_mul_right _ bound)
  apply mark_count f
  intro x y e
  apply common_cell s x.property y.property cov
  intro a ha
  let i : ↥X := ⟨a, ha⟩
  obtain ⟨c, hc, h⟩ := hf x i
  obtain ⟨v, hv, g⟩ := hf y i
  rw [e] at h
  exact ⟨_, c, hc, v, hv, h, g⟩

end BGT.Gap

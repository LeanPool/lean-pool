/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp.Term

/-!
# Demand and supply as bundles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

variable {S D : Type} [Fintype D]

open scoped Classical in
/-- Pin product tensor (edge equalities), as a TensorPrice representative. -/
def kit (e : D → Bool → S) (q : D → ℕ) : Raw ℚ S :=
  Raw.of (rim e q) ask

open scoped Classical in
/-- Single-bit wire. -/
def edge (e : Bool → S) : Obj ℚ S :=
  (Raw.edge ℚ (e false) (e true) (Fin 2)).obj

open scoped Classical in
/-- Full wire stock as TensorPrice object. -/
def bundle (e : D → Bool → S) (q : D → ℕ) :=
  ∏ i, edge (e i) ^ q i

open scoped Classical in
lemma edge_pow (e : Bool → S) (n : ℕ) :
    edge e ^ n = (Raw.edge ℚ (e false) (e true) (Bits n)).obj := by
  rw [edge, Raw.edge_pow]
  exact Raw.edge_equiv _ _ _ (Fintype.equivOfCardEq (by simp [Bits]))

variable (e : D → Bool → S) (q : D → ℕ)

open scoped Classical in
lemma kit_obj : (kit e q).obj = bundle e q := by
  simp only [bundle, edge_pow]
  rw [← Raw.pi_obj, Raw.obj_eq]
  let f : Pins q ≃ (∀ i, Bits (q i) × Bits (q i)) := {
    toFun x i := (x i false, x i true)
    invFun x i t := if t then (x i).2 else (x i).1
    left_inv x := by ext i t; cases t <;> rfl
    right_inv x := rfl
  }
  refine .inl ⟨f, fun _ _ _ h i => ⟨h i false, h i true⟩, fun x => ?_⟩
  change ask x = ∏ i, Tensor.wire (Bits (q i)) ℚ (x i false, x i true)
  simp only [ask, Tensor.wire]
  split
  case isTrue h => simp [h]
  case isFalse h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

open scoped Classical in
lemma bundle_zero : bundle e 0 = 1 := by simp [bundle]

open scoped Classical in
lemma bundle_add (q') : bundle e (q + q') = bundle e q * bundle e q' := by
  simp [bundle, pow_add, Finset.prod_mul_distrib]

open scoped Classical in
lemma bundle_smul (n : ℕ) : bundle e (n • q) = (bundle e q) ^ n := by
  simp [bundle, pow_mul', Finset.prod_pow]

open scoped Classical in
lemma bundle_ne : bundle e q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Raw.edge_ne _ _ _ _)

open scoped Classical in
/-- Price of bundle expressed via wire distance. -/
def tariff (p : Price ℚ S) (e : D → Bool → S) (q : D → ℕ) :=
  ∑ i, q i * distOn p (e i)

variable (p : Price ℚ S)

open scoped Classical in
lemma bundle_price : p (bundle e q) = tariff p e q := by
  rw [bundle, p.prod _ (fun i => edge (e i) ^ q i) (fun _ _ => pow_ne_zero _ (Raw.edge_ne _ _ _ _))]
  simp only [Price.pow]; rfl

open scoped Classical in
lemma tariff_zero : tariff p e 0 = 0 := by simp [tariff]

open scoped Classical in
lemma tariff_add (q') : tariff p e (q + q') = tariff p e q + tariff p e q' := by
  simp [tariff, add_mul, Finset.sum_add_distrib]

open scoped Classical in
lemma tariff_single [DecidableEq D] (i : D) (n : ℕ) :
    tariff p e (Pi.single i n) = n * distOn p (e i) := by
  simp [tariff, Pi.single_apply]

open scoped Classical in
lemma tariff_bound {u} (h : ∀ i, distOn p (e i) ≤ u) :
    tariff p e q ≤ qty q * u := by
  rw [qty, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

open scoped Classical in
lemma tariff_scale (c h) : tariff (p.scale c h) e q = c * tariff p e q := by
  simp [tariff, distOn, mul_left_comm _ c, ← Finset.mul_sum]

open scoped Classical in
lemma tariff_many {q' : D → ℕ} {n : ℕ} (h : ∀ i, n * q i ≤ q' i) :
    n * tariff p e q ≤ tariff p e q' := by
  unfold tariff; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (p.d_nonneg ..)

end OAI.NumberTheory.HeckeWeil.Flats.Stamp

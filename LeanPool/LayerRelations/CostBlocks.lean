/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.CostBlockDefs
public import LeanPool.LayerRelations.CostMul
public import LeanPool.LayerRelations.CostPhi
public import LeanPool.LayerRelations.LayerGrowth

/-!
# Bounding a period from a numerical certificate

Combining the block budgets gives a bound for the weight. The application to
uniform substitutions assumes a certificate for each least positive eventual period.
-/

namespace NP13

private theorem positive_lcm {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (pos : ∀ i ∈ s, 0 < f i) : 0 < s.lcm f :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (pos i hi).ne')

/-- Subadditivity for a finite lcm of positive entries, including an empty family. -/
public theorem weight_finset_lcm {ι : Type*} {s : Finset ι} (f : ι → ℕ)
    (pos : ∀ i ∈ s, 0 < f i) :
    weight (s.lcm f) ≤ ∑ i ∈ s, weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert i s hi ih =>
    have h := pos i (Finset.mem_insert_self ..)
    have ht : ∀ j ∈ s, 0 < f j := fun j hj => pos j (Finset.mem_insert_of_mem hj)
    rw [Finset.lcm_insert, lcm_eq_nat_lcm, Finset.sum_insert hi]
    exact (weight_lcm h (positive_lcm ht)).trans (Nat.add_le_add_left (ih ht) _)

public theorem CostBlock.K_pos (J : CostBlock) : 0 < J.K :=
  positive_lcm (f := id) (s := J.orders) J.orders_pos

/-- The positive rank allowance also covers zero total weight. -/
public theorem CostBlock.K_cost (J : CostBlock) : max 1 (weight J.K) ≤ J.r := by
  refine max_le J.r_pos ?_
  calc
    weight J.K ≤ ∑ d ∈ J.orders, weight d :=
      weight_finset_lcm (s := J.orders) id J.orders_pos
    _ ≤ ∑ d ∈ J.orders, d.totient := Finset.sum_le_sum fun d hd =>
      (le_max_right 1 (weight d)).trans (weight_phi (J.orders_pos d hd))
    _ ≤ J.r := J.phi_le

public theorem CostBlock.weight_le (J : CostBlock) : weight J.multiplier ≤ J.b := by
  calc
    weight J.multiplier ≤ max 1 (weight (J.a * J.K)) := le_max_right _ _
    _ ≤ J.a * max 1 (weight J.K) := weight_dilate J.a_pos J.K_pos
    _ ≤ J.a * J.r := Nat.mul_le_mul_left _ J.K_cost
    _ ≤ J.b := J.fits

/-- A certificate on an alphabet of size n suffices for the period cost bound. -/
public theorem weight_of_blocks {n P : ℕ} (cert : HasBlocks n P) : weight P ≤ n - 1 := by
  obtain ⟨_, t, J, dvd, dim⟩ := cert
  have pos : ∀ i ∈ (Finset.univ : Finset (Fin t)), 0 < (J i).multiplier :=
    fun i _ => Nat.mul_pos (J i).a_pos (J i).K_pos
  calc
    weight P ≤ weight (Finset.univ.lcm (fun i => (J i).multiplier)) :=
      weight_dvd (positive_lcm pos) dvd
    _ ≤ ∑ i, weight (J i).multiplier := weight_finset_lcm _ pos
    _ ≤ ∑ i, (J i).b := Finset.sum_le_sum fun i _ => (J i).weight_le
    _ ≤ n - 1 := dim

/-- Uniform in the morphism length, conditional on a block certificate
for the least eventual period of the actual relation sequence. -/
public theorem layer_subexp_of_blocks (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (_ : ∀ x, (φ x).length = k) (h : Q → B),
      (∀ d, Least φ h d → HasBlocks (Fintype.card Q) d) →
        (R φ h) ^ m < 2 ^ Fintype.card Q := by
  obtain ⟨n₀, bound⟩ := layer_subexp_of_weight m hm
  refine ⟨n₀, ?_⟩
  intro Q B inst small k φ u h blocks
  exact bound Q B small k φ u h fun d hd => weight_of_blocks (blocks d hd)

end NP13

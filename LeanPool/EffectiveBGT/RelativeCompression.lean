/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RelativeConjugates

/-! A small increment after padding yields short expressions for
all conjugates needed to translate the averaging rows. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
variable {g x y u v w z : G} {a b i j k l m n p r R : ℕ}

open Classical in
theorem compressed_conj (s : Alphabet S) (t : Alphabet T)
    (hu : u ∈ (spin S T i) ^ n) (hv : v ∈ S ^ (R + R)) (hw : w ∈ (spin S T i) ^ n)
    (hz : z ∈ S ^ R) (hg : g ∈ T) (m : ℕ) :
    (u * v * w * z)⁻¹ * g ^ m * (u * v * w * z) ∈ (spin S T (i + 3 * R)) ^ (4 * n + m) := by
  let P := spin S T (i + 3 * R)
  have a : z⁻¹ * w * z ∈ P ^ n := by
    simpa only [inv_inv] using spin_conj_pow s (inv_power s.inv hz) hw
      (show R + i ≤ i + 3 * R by omega)
  have b : (v * z)⁻¹ * u * (v * z) ∈ P ^ n := by
    simpa only [inv_inv] using spin_conj_pow s (inv_power s.inv (mem_power hv hz)) hu
      (show (R + R + R) + i ≤ i + 3 * R by omega)
  have c : (v * z)⁻¹ * g * (v * z) ∈ P := by
    apply mem_spin.mpr
    exact ⟨_, s.pad (inv_power s.inv (mem_power hv hz)) (by omega), g, hg, by rw [inv_inv]⟩
  have d : (v * z)⁻¹ * g ^ m * (v * z) ∈ P ^ m := by
    have e := repeated (show (v * z)⁻¹ * g * (v * z) ∈ P ^ 1 by rwa [pow_one]) m
    rw [one_mul] at e
    have e' : ((v * z)⁻¹ * g * (v * z)) ^ m = (v * z)⁻¹ * g ^ m * (v * z) := by
      simpa only [inv_inv] using (conj_pow (a := (v * z)⁻¹) (b := g) (i := m))
    rwa [e'] at e
  have sym := (spin_alpha s t (i + 3 * R)).inv
  have prod := mem_power (mem_power (mem_power (mem_power
    (inv_power sym a) (inv_power sym b)) d) b) a
  rw [show 4 * n + m = n + n + m + n + n by omega]
  convert prod using 1
  group

open Classical in
/-- The relative product pool built from conjugated small letters and a word ball. -/
def Pool (S T : Finset G) (i n r : ℕ) := (spin S T i) ^ n * S ^ r

open Classical in
theorem pool_mono (s : Alphabet S) (t : Alphabet T)
    (ij : i ≤ j) (mn : m ≤ n) (ar : a ≤ r) : Pool S T i m a ⊆ Pool S T j n r := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
  exact mul_mem_mul (spin_pow s t ij mn hy) (s.pad hz ar)

open Classical in
theorem slab_pool (s : Alphabet S) (t : Alphabet T) (gap : k * r ≤ R)
    (room : 2 * k * p ≤ m) :
    (slab S T (i + 3 * R) r p) ^ k ⊆ Pool S T (i + 4 * R) m R :=
  fun _ hx => pool_mono s t le_rfl room gap (slab_product s t hx (by omega))

open Classical in
theorem slab_conj (s : Alphabet S) (t : Alphabet T) (gap : k * r ≤ R)
    (size : (Pool S T (i + 4 * R) (l + n) R).card < 2 * (Pool S T i n R).card)
    (room : 2 * k * p ≤ l) (hx : x ∈ (slab S T (i + 3 * R) r p) ^ k) (hg : g ∈ T) (m : ℕ) :
    x⁻¹ * g ^ m * x ∈ (spin S T (i + 3 * R)) ^ (4 * n + m) := by
  have f := slab_pool s t (i := i) (k := k) (r := r) (p := p) (m := l) (R := R) gap room
  have w := @f x hx
  unfold Pool at w
  obtain ⟨a, ha, z, hz, rfl⟩ := mem_mul.mp w
  have e := compress (U := spin S T (i + 4 * R)) (n := n) (m := l) (spin_alpha s t i) (s.power R)
      (spin_mono s (by omega)) size ha
  rw [← pow_mul, show R * 2 = R + R by omega] at e
  obtain ⟨b, hb, w, hw, rfl⟩ := mem_mul.mp e
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hb
  exact compressed_conj s t hu hv hw hz hg m


open Classical in
theorem slab_limit (k2 : 2 ≤ k) (np : 0 < n) (pj : p ≤ (k ^ monitoringEndpointExponent + 1) * (4 *
    n + k ^ monitoringExponent)) :
    2 * 200 * p ≤ n * k ^ slabExponent := by
  have kp : 0 < k := by omega
  have aux : 1 ≤ k ^ monitoringExponent := Nat.one_le_pow _ _ kp
  have b : 4 * n + k ^ monitoringExponent ≤ n * k ^ (monitoringExponent + 3) := by
    calc
      _ ≤ 4 * (n * k ^ monitoringExponent) + n * k ^ monitoringExponent :=
        Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ aux))
          (Nat.le_mul_of_pos_left _ np)
      _ = (n * k ^ monitoringExponent) * 5 := by omega
      _ ≤ n * k ^ monitoringExponent * k ^ 3 := Nat.mul_le_mul_left _ (le_trans (by decide)
        (Nat.pow_le_pow_left k2 3))
      _ = _ := by rw [mul_assoc, ← pow_add]
  have c : k ^ monitoringEndpointExponent + 1 ≤ k ^ (monitoringEndpointExponent + 1) := by
    have z := Nat.one_le_pow monitoringEndpointExponent k kp
    rw [pow_succ k monitoringEndpointExponent]
    exact (show k ^ monitoringEndpointExponent + 1 ≤ k ^ monitoringEndpointExponent * 2 by
        omega).trans (Nat.mul_le_mul_left _ k2)
  have d : 2 * 200 ≤ k ^ 9 := le_trans (by decide) (Nat.pow_le_pow_left k2 9)
  calc
    _ ≤ k ^ 9 * (k ^ (monitoringEndpointExponent + 1) * (n * k ^ (monitoringExponent + 3))) :=
        Nat.mul_le_mul d (pj.trans
        (Nat.mul_le_mul c b))
    _ = n * k ^ (9 + (monitoringEndpointExponent + 1) + (monitoringExponent + 3)) := by
      rw [pow_add k (9 + (monitoringEndpointExponent + 1)) (monitoringExponent + 3),
        pow_add k 9 (monitoringEndpointExponent + 1)]
      have reorder (a b c d : ℕ) : a * (b * (d * c)) = d * (a * b * c) := by ac_rfl
      exact reorder _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_left n (Nat.pow_le_pow_right kp
      (by decide : 9 + (monitoringEndpointExponent + 1) + (monitoringExponent + 3) ≤ slabExponent))

end BGT.Gap

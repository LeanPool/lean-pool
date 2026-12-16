/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapTorsion
public import LeanPool.EffectiveBGT.GapHall

/-! Turning unipotence on integral characters into nilpotence
of a finite-index cyclic extension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Characters
open Finset Subgroup Module
open scoped commutatorElement

variable {G : Type} [Group G] {N E : Subgroup G} {g : G}
variable {p k : ℕ}

/-- The common kernel of the characters in the image of the linear operator on characters. -/
def ann (N : Subgroup G) (D : Module.End ℤ (Characters N)) : Subgroup G :=
  (⨅ f : Characters N, (MonoidHom.toAdditiveLeft.symm (D f)).ker).map N.subtype

theorem mem_ann {D : Module.End ℤ (Characters N)} {x : G} :
    x ∈ ann N D ↔ ∃ y : N, (∀ f, val (D f) y = 0) ∧ y.val = x := by
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨y, fun f => Subgroup.mem_iInf.mp h f, rfl⟩
  rintro ⟨y, h, rfl⟩
  exact ⟨y, Subgroup.mem_iInf.mpr fun f => h f, rfl⟩

theorem derived_ann (D : Module.End ℤ (Characters N)) : ⁅N, N⁆ ≤ ann N D := by
  apply commutator_le.mpr
  intro x hx y hy
  let a := (⟨x, hx⟩ : N)
  let b := (⟨y, hy⟩ : N)
  refine mem_ann.mpr ⟨⁅a, b⁆,?_, rfl⟩
  intro f
  simp only [commutatorElement_def, mul, inv]
  abel

theorem comm_ann (norm : g ∈ Subgroup.normalizer N) (p : ℕ)
    (i j : ℕ) (D : Module.End ℤ (Characters N))
    (eq : D = action (turn norm) ^ p - 1)
    (test : down (extendBy N (g ^ p)) N i ≤ ann N (D ^ (j + 1))) :
    down (extendBy N (g ^ p)) N (i + 1) ≤ ann N (D ^ j) := by
  have n := extend_normalizes ((Subgroup.normalizer (N : Set G)).pow_mem norm p)
  rw [down, commutator_comm]
  apply comm_extended (normalizes_down n i)
  · exact (commutator_mono le_rfl (down_le n i)).trans (derived_ann _)
  intro x hx
  obtain ⟨y, t, rfl⟩ := mem_ann.mp (test hx)
  let σ := turn norm
  refine mem_ann.mpr ⟨(σ ^ p) y * y⁻¹,?_,?_⟩
  · intro f
    have e := t f
    rw [pow_succ', mul_apply_eq_comp] at e
    have d : val (D ((D ^ j) f)) y = val ((D ^ j) f) ((σ ^ p) y) - val ((D ^ j) f) y := by
      conv_lhs => arg 1; lhs; rw [eq]
      rw [LinearMap.sub_apply, one_apply_eq_self, sub, action_pow]
    rw [mul, inv, ← sub_eq_add_neg, ← d]
    exact e
  rw [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def, turn_pow]

theorem unipotent_down (norm : g ∈ Subgroup.normalizer N) (p : ℕ)
    (D : Module.End ℤ (Characters N)) (eq : D = action (turn norm) ^ p - 1)
    (nil : D ^ k = 0) :
    down (extendBy N (g ^ p)) N k ≤ ann N 1 := by
  have aux (i j : ℕ) (e : i + j = k) :
      down (extendBy N (g ^ p)) N i ≤ ann N (D ^ j) := by
    induction i generalizing j with
    | zero =>
      rw [zero_add] at e
      rw [e, nil]
      intro x hx
      exact mem_ann.mpr ⟨⟨x, hx⟩, fun _ => rfl, rfl⟩
    | succ i ih => exact comm_ann norm p i j D eq (ih (j + 1) (by omega))
  simpa only [pow_zero] using aux k 0 rfl

theorem kill_ann [Group.FG N] (norm : g ∈ Subgroup.normalizer N) (p : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ ann N 1, ⁅g ^ (p * q), x⁆ ∈ ⁅N, N⁆ := by
  obtain ⟨q, hq, t⟩ := torsion_power (turn norm ^ p)
  refine ⟨q, hq,?_⟩
  intro x hx
  obtain ⟨y, a, rfl⟩ := mem_ann.mp hx
  rw [← map_subtype_commutator]
  refine ⟨_, t y a,?_⟩
  rw [← pow_mul]
  change ((turn norm ^ (p * q)) y * y⁻¹).val = _
  rw [Subgroup.coe_mul, Subgroup.coe_inv, turn_pow, commutatorElement_def]

theorem power_nilpotent [Group.FG N] (norm : g ∈ Subgroup.normalizer N)
    (nil : Group.IsNilpotent N) (hp : 0 < p)
    (unip : (action (turn norm) ^ p - 1) ^ k = 0) :
    ∃ t : ℕ, 0 < t ∧ Group.IsNilpotent (extendBy N (g ^ t)) := by
  obtain ⟨q, hq, t⟩ := kill_ann norm p
  let H := extendBy N (g ^ p)
  let K := extendBy N (g ^ (p * q))
  have a : K ≤ H := extend_le (base_le _ _) (by
    rw [pow_mul]; exact H.pow_mem (extension_mem _ _) _)
  have n : H ≤ Subgroup.normalizer N := extend_normalizes ((Subgroup.normalizer (N : Set
      G)).pow_mem norm p)
  have s := unipotent_down norm p _ rfl unip
  have e : ⁅K, down H N k⁆ ≤ ⁅N, N⁆ := by
    apply comm_extended (a.trans (normalizes_down n k))
    · exact commutator_mono le_rfl (down_le n k)
    exact fun x hx => t x (s hx)
  have d : down K N (k + 1) ≤ ⁅N, N⁆ := by
    rw [down, commutator_comm]
    exact (commutator_mono le_rfl (down_mono a le_rfl k)).trans e
  exact ⟨_, Nat.mul_pos hp hq, hall (base_le _ _) (a.trans n) nil d
    (extend_derived ((Subgroup.normalizer (N : Set G)).pow_mem norm _))⟩

end BGT.Gap.Characters

/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapAlphabet
public import Mathlib.GroupTheory.Nilpotent

/-! Cyclic extensions and powers of a finite family that still generates up to finite index. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] {H K E : Subgroup G} {g : G} {r : ℕ}

open Classical in
/-- The existence of a finite-index nilpotent subgroup. -/
def Virtual (H : Subgroup G) : Prop :=
  ∃ N : Subgroup G, N ≤ H ∧ Covers N H ∧ Group.IsNilpotent N

open Classical in
/-- The subgroup obtained by adjoining the powers of one element. -/
def extendBy (H : Subgroup G) (g : G) := H ⊔ Subgroup.zpowers g

open Classical in
theorem base_le (H : Subgroup G) (g : G) : H ≤ extendBy H g := le_sup_left

open Classical in
theorem extension_mem (H : Subgroup G) (g : G) : g ∈ extendBy H g :=
  Subgroup.zpowers_le.mp le_sup_right

open Classical in
theorem extend_le (le : H ≤ K) (hg : g ∈ K) : extendBy H g ≤ K :=
  sup_le le (Subgroup.zpowers_le.mpr hg)

open Classical in
theorem conjugate_mem (h : g ∈ Subgroup.normalizer H) {x : G} (hx : x ∈ H) : g * x * g⁻¹ ∈ H :=
  (Subgroup.mem_normalizer_iff.mp h _).mp hx

open Classical in
theorem normalizes_of_comm (le : H ≤ K) (comm : ⁅K, K⁆ ≤ H) (hg : g ∈ K) :
    g ∈ Subgroup.normalizer H := by
  have f {x y : G} (hx : x ∈ K) (hy : y ∈ H) : x * y * x⁻¹ ∈ H := by
    have e := H.mul_mem (comm (Subgroup.commutator_mem_commutator hx (le hy))) hy
    rwa [commutatorElement_def, inv_mul_cancel_right] at e
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  exact ⟨f hg, fun a => by simpa [mul_assoc] using f (K.inv_mem hg) a⟩

open Classical in
theorem extend_form (hg : g ∈ Subgroup.normalizer H) {x : G} (hx : x ∈ extendBy H g) :
    ∃ (z : ℤ) (y : G), y ∈ H ∧ x = g ^ z * y := by
  rw [extendBy, Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction (p := fun x _ => ∃ (z : ℤ) (y : G), y ∈ H ∧ x = g ^ z * y)
    ?_ ?_ ?_ ?_ hx
  · intro a ha
    rcases ha with ha|ha
    · exact ⟨0, a, ha, by simp⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact ⟨n, 1, H.one_mem, by simp⟩
  · exact ⟨0, 1, H.one_mem, by simp⟩
  · rintro a b _ _ ⟨m, c, hc, rfl⟩ ⟨n, d, hd, rfl⟩
    have e := conjugate_mem ((Subgroup.normalizer (H : Set G)).inv_mem ((Subgroup.normalizer (H :
        Set G)).zpow_mem hg n)) hc
    exact ⟨m + n, _, H.mul_mem e hd, by rw [zpow_add]; group⟩
  · rintro a _ ⟨m, c, hc, rfl⟩
    exact ⟨-m, _, conjugate_mem ((Subgroup.normalizer (H : Set G)).zpow_mem hg m) (H.inv_mem hc),
        by rw [zpow_neg]; group⟩

variable [DecidableEq G] {S : Finset G}

open Classical in
theorem gen_insert (S : Finset G) (g : G) : gen (insert g S) = extendBy (gen S) g := by
  apply le_antisymm
  · apply gen_le.mpr
    intro x h
    rcases mem_insert.mp h with rfl|e
    · exact extension_mem _ _
    exact base_le _ _ (letter e)
  exact extend_le (gen_mono (subset_insert _ _)) (letter (mem_insert_self _ _))

open Classical in
omit [DecidableEq G] in
theorem Virtual.extend (v : Virtual H) (le : H ≤ K) (c : Covers H K) : Virtual K := by
  obtain ⟨N, sub, fi, nil⟩ := v
  exact ⟨N, sub.trans le, fi.trans c, nil⟩

open Classical in
omit [DecidableEq G] in
theorem Covers.cyclic (c : Covers E H) (hg : g ∈ Subgroup.normalizer H) {p : ℕ} (hp : 0 < p)
    (power : g ^ p ∈ E) : Covers E (extendBy H g) := by
  obtain ⟨T, ht⟩ := c
  refine ⟨((range p).image (fun n => g ^ n)) * T,?_⟩
  intro x hx
  obtain ⟨z, y, hy, rfl⟩ := extend_form hg hx
  let i := (z % (p : ℤ)).toNat
  let m := z / (p : ℤ)
  have a : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have b : i < p := (Int.toNat_lt a).mpr (Int.emod_lt_of_pos _ (by omega))
  have eq : g ^ z = g ^ i * (g ^ p) ^ m := by
    rw [← zpow_natCast g i, ← zpow_natCast g p, ← zpow_mul, ← zpow_add]
    unfold i m
    rw [Int.toNat_of_nonneg a, Int.emod_add_mul_ediv]
  have u := conjugate_mem ((Subgroup.normalizer (H : Set G)).zpow_mem ((Subgroup.normalizer (H :
      Set G)).pow_mem hg p) m) hy
  obtain ⟨t, tT, k⟩ := ht _ u
  refine ⟨g ^ i * t, mul_mem_mul (mem_image_of_mem _ (mem_range.mpr b)) tT,?_⟩
  rw [eq]
  have e := E.mul_mem k (E.zpow_mem power m)
  convert e using 1
  group

open Classical in
/-- All common positive powers of at most r elements generate up to finite index. -/
def PowerRank (H : Subgroup G) (r : ℕ) : Prop :=
  ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ T.card ≤ r ∧
    ∀ p : ℕ, 0 < p → Covers (gen (T.image (fun g => g ^ p))) H

open Classical in
theorem PowerRank.mono (a : PowerRank H r) {s : ℕ} (le : r ≤ s) : PowerRank H s := by
  obtain ⟨T, h, c, p⟩ := a
  exact ⟨T, h, c.trans le, p⟩

open Classical in
theorem PowerRank.extend (a : PowerRank H r) (le : H ≤ K) (c : Covers H K) : PowerRank K r := by
  obtain ⟨T, h, size, p⟩ := a
  exact ⟨T, fun _ e => le (h _ e), size, fun n hn => (p n hn).trans c⟩

open Classical in
theorem PowerRank.cyclic (a : PowerRank H r) (hg : g ∈ Subgroup.normalizer H) :
    PowerRank (extendBy H g) (r + 1) := by
  obtain ⟨T, h, size, f⟩ := a
  refine ⟨insert g T,?_, (card_insert_le _ _).trans (Nat.add_le_add_right size 1),?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|e
    · exact extension_mem _ _
    exact base_le _ _ (h _ e)
  intro p hp
  exact ((f p hp).mono (gen_mono (Finset.image_mono _ (subset_insert _ _)))).cyclic hg hp
    (letter (mem_image_of_mem _ (mem_insert_self _ _)))

open Classical in
omit [DecidableEq G] in
theorem finite_cover (fin : Finite H) (K : Subgroup G) : Covers K H := by
  have := Fintype.ofFinite H
  refine ⟨univ.image (fun a : H => a.val),?_⟩
  intro x hx
  exact ⟨x, mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩, by simp⟩

open Classical in
omit [DecidableEq G] in
theorem virtual_finite (fin : Finite H) : Virtual H :=
  ⟨⊥, bot_le, finite_cover fin _, Group.isNilpotent_of_subsingleton⟩

open Classical in
theorem rank_finite (fin : Finite H) : PowerRank H 0 :=
  ⟨∅, by simp, by simp, fun _ _ => finite_cover fin _⟩

end BGT.Gap

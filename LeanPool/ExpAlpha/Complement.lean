/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.FieldSimp

/-!
# Every subspace of K^ι has a complement spanned by coordinate vectors.
-/

@[expose] public section

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- no nonzero element of `N` is supported on `s` -/
def CoordIndep (N : Submodule K (ι → K)) (s : Finset ι) : Prop :=
  ∀ κ ∈ N, (∀ a, a ∉ s → κ a = 0) → κ = 0

theorem exists_coord_complement (N : Submodule K (ι → K)) :
    ∃ s : Finset ι, CoordIndep N s ∧
      (∀ κ : ι → K, ∃ κ' ∈ N, ∀ a, a ∉ s → κ a = κ' a) ∧
      s.card + finrank K N = Fintype.card ι := by
  classical
  have hP0 : CoordIndep N ∅ := by
    intro κ _ h
    funext a
    exact h a (Finset.notMem_empty a)
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (CoordIndep N)) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  have hPs : CoordIndep N s := (Finset.mem_filter.mp hs).2
  have hν : ∀ a, a ∉ s → ∃ ν ∈ N, (∀ b, b ∉ s → b ≠ a → ν b = 0) ∧ ν a ≠ 0 := by
    intro a ha
    have hnot : ¬ CoordIndep N (insert a s) := by
      intro hPi
      have h1 := hmax (insert a s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
      rw [Finset.card_insert_of_notMem ha] at h1
      omega
    by_contra hcon
    apply hnot
    intro κ hκ hsupp
    by_contra hκ0
    apply hcon
    refine ⟨κ, hκ, ?_, ?_⟩
    · intro b hb hba
      exact hsupp b (fun h => (Finset.mem_insert.mp h).elim hba hb)
    · intro hκa
      apply hκ0
      apply hPs κ hκ
      intro b hb
      by_cases hba : b = a
      · rw [hba]
        exact hκa
      · exact hsupp b (fun h => (Finset.mem_insert.mp h).elim hba hb)
  choose! ν hνN hνsupp hνa using hν
  have hsurj : ∀ κ : ι → K, ∃ κ' ∈ N, ∀ a, a ∉ s → κ a = κ' a := by
    intro κ
    refine ⟨∑ a ∈ sᶜ, (κ a / ν a a) • ν a, ?_, ?_⟩
    · exact Submodule.sum_mem _
        (fun a ha => Submodule.smul_mem _ _ (hνN a (Finset.mem_compl.mp ha)))
    · intro b hb
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have h0 := hνa b hb
        field_simp
      · intro a ha hab
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hνsupp a (Finset.mem_compl.mp ha) b hb (Ne.symm hab), mul_zero]
      · intro hb'
        exact absurd (Finset.mem_compl.mpr hb) hb'
  refine ⟨s, hPs, hsurj, ?_⟩
  let ρ : N →ₗ[K] ((sᶜ : Finset ι) → K) :=
    { toFun := fun x a => (x : ι → K) a
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply hPs x.1 x.2
    intro a ha
    exact congrFun hx ⟨a, Finset.mem_compl.mpr ha⟩
  have hsur : Function.Surjective ρ := by
    intro c
    obtain ⟨κ', hκ', h⟩ := hsurj (fun a => if ha : a ∈ sᶜ then c ⟨a, ha⟩ else 0)
    refine ⟨⟨κ', hκ'⟩, ?_⟩
    funext a
    have h1 := h a.1 (Finset.mem_compl.mp a.2)
    rw [dite_eq_left a.2] at h1
    exact h1.symm
  have hfin := (LinearEquiv.ofBijective ρ ⟨hinj, hsur⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl] at hfin
  have hle := Finset.card_le_univ s
  omega

end ExpAlpha

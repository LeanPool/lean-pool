/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Féray–Śniady combinatorial engine

Self-contained Lean 4 formalization of the finite-permutation combinatorics behind the explicit
Féray–Śniady character bound (Lemma 3.12 in `paper/paper.tex`). The labels Lemma 2.3 to Lemma 2.6
below are local to this file:

1. Cycle counts `numCycles` and transposition length `permLength` on `Equiv.Perm α`.
2. Joint orbits `jointOrbits`, excess `excessO`, and orbit reduction (`exists_orbit_reduction`,
   Lemma 2.4).
3. Compatibility counts `compatCount` and the star-forest bound (`star_forest_bound`, Lemma 2.3).
4. Exact Catalan geodesic count (`card_geodesic_eq_prod_catalan`, `card_geodesic_le_four_pow`,
   Lemma 2.5).
5. Direct Stirling product (`sum_pow_permLength`, `sum_inv_pow_permLength`, Lemma 2.6) and the
   combined compatibility-sum bound (`sum_compatCount_le`).
-/

public section

namespace Lieb

section PermCongrHelpers

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ := by
  classical
  ext x
  simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ := by
  classical
  apply eq_inv_of_mul_eq_one_left
  rw [← permCongr_mul, inv_mul_cancel]
  ext x
  simp [Equiv.permCongr_apply]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) :
    e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
  classical
  induction n with
  | zero =>
    ext x
    simp [Equiv.permCongr_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, permCongr_mul, ih]

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℤ) :
    e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
  classical
  cases n with
  | ofNat n => simpa using permCongr_pow e σ n
  | negSucc n =>
    simp only [zpow_negSucc, permCongr_inv, permCongr_pow]

end PermCongrHelpers

section CycleLength

variable {α : Type*} [Fintype α]

/-- Number of cycles (including fixed points) of a permutation `σ : Equiv.Perm α`. -/
@[expose] noncomputable def numCycles (σ : Equiv.Perm α) : ℕ := by
  classical
  exact Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- Transposition length `|σ| = |α| - c(σ)` of a permutation `σ : Equiv.Perm α`. -/
@[expose] noncomputable def permLength (σ : Equiv.Perm α) : ℕ :=
  Fintype.card α - numCycles σ

theorem numCycles_le_card (σ : Equiv.Perm α) : numCycles σ ≤ Fintype.card α := by
  classical
  exact Fintype.card_le_of_surjective _
    (Quotient.mk_surjective (s := Equiv.Perm.SameCycle.setoid σ))

theorem numCycles_pos [Nonempty α] (σ : Equiv.Perm α) : 0 < numCycles σ := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a⟩

theorem permLength_le_card_sub_one [Nonempty α] (σ : Equiv.Perm α) :
    permLength σ ≤ Fintype.card α - 1 := by
  classical
  have hpos := numCycles_pos σ
  unfold permLength
  omega

theorem numCycles_one : numCycles (1 : Equiv.Perm α) = Fintype.card α := by
  classical
  unfold numCycles
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift id (fun _ _ h => Equiv.Perm.sameCycle_one.mp h)
      invFun := Quotient.mk (Equiv.Perm.SameCycle.setoid 1)
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

theorem permLength_one : permLength (1 : Equiv.Perm α) = 0 := by
  classical
  simp [permLength, numCycles_one]

theorem numCycles_inv (σ : Equiv.Perm α) : numCycles σ⁻¹ = numCycles σ := by
  classical
  unfold numCycles
  have hset : Equiv.Perm.SameCycle.setoid σ⁻¹ = Equiv.Perm.SameCycle.setoid σ := by
    ext x y
    exact Equiv.Perm.sameCycle_inv
  rw [hset]

theorem permLength_inv (σ : Equiv.Perm α) : permLength σ⁻¹ = permLength σ := by
  classical
  simp [permLength, numCycles_inv]

theorem numCycles_equiv_conj {β : Type*} [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) : numCycles (e.permCongr σ) = numCycles σ := by
  classical
  unfold numCycles
  have h1 : ∀ b₁ b₂ : β, (e.permCongr σ).SameCycle b₁ b₂ →
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm b₁) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm b₂) := by
    rintro b₁ b₂ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, ?_⟩
    rw [← permCongr_zpow, Equiv.permCongr_apply] at hk
    exact e.injective (by simpa using hk)
  have h2 : ∀ a₁ a₂ : α, σ.SameCycle a₁ a₂ →
      Quotient.mk (Equiv.Perm.SameCycle.setoid (e.permCongr σ)) (e a₁) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (e.permCongr σ)) (e a₂) := by
    rintro a₁ a₂ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, ?_⟩
    rw [← permCongr_zpow, Equiv.permCongr_apply, e.symm_apply_apply, hk]
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun b => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm b)) h1
      invFun := Quotient.lift (fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid (e.permCongr σ))
        (e a)) h2
      left_inv := fun q => Quotient.inductionOn q (fun _ => by
        simp only [Quotient.lift_mk, Equiv.apply_symm_apply])
      right_inv := fun q => Quotient.inductionOn q (fun _ => by
        simp only [Quotient.lift_mk, Equiv.symm_apply_apply]) }

theorem permLength_equiv_conj {β : Type*} [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) : permLength (e.permCongr σ) = permLength σ := by
  classical
  simp [permLength, numCycles_equiv_conj, Fintype.card_congr e]

theorem numCycles_conj (g σ : Equiv.Perm α) : numCycles (g * σ * g⁻¹) = numCycles σ := by
  classical
  have h : g * σ * g⁻¹ = g.permCongr σ := by
    ext x
    simp [Equiv.Perm.mul_apply]
  rw [h]
  exact numCycles_equiv_conj g σ

theorem permLength_conj (g σ : Equiv.Perm α) : permLength (g * σ * g⁻¹) = permLength σ := by
  classical
  simp [permLength, numCycles_conj]

theorem numCycles_mul_comm (σ τ : Equiv.Perm α) : numCycles (σ * τ) = numCycles (τ * σ) := by
  classical
  have h : τ * σ = σ⁻¹ * (σ * τ) * (σ⁻¹)⁻¹ := by group
  rw [h, numCycles_conj]

theorem permLength_mul_comm (σ τ : Equiv.Perm α) : permLength (σ * τ) = permLength (τ * σ) := by
  classical
  simp [permLength, numCycles_mul_comm]

omit [Fintype α] in
private theorem sameCycle_of_step [Finite α] {σ : Equiv.Perm α} {R : α → α → Prop}
    (hR : Equivalence R) (hstep : ∀ x, R x (σ x)) {x y : α}
    (h : σ.SameCycle x y) : R x y := by
  classical
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact hR.refl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hR.trans ih (hstep _)

private theorem exists_min_pow_eq {γ : Type*} {σ : Equiv.Perm γ} {a b : γ}
    (h : ∃ k : ℕ, 0 < k ∧ (σ ^ k) a = b) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) a = b ∧ ∀ j, 0 < j → j < k → (σ ^ j) a ≠ b := by
  classical
  let k := Nat.find h
  have hk := Nat.find_spec h
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hjpos hjlt heq
  exact Nat.find_min h hjlt ⟨hjpos, heq⟩

variable [DecidableEq α]

omit [Fintype α] in
private theorem swap_mul_sameCycle_of_not_sameCycle [Finite α] {σ : Equiv.Perm α} {a b : α}
    (h : ¬ σ.SameCycle a b) : (Equiv.swap a b * σ).SameCycle a b := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (σ ^ k) a = a :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  obtain ⟨k, hkpos, hka, hmin⟩ := exists_min_pow_eq hex
  let τ := Equiv.swap a b * σ
  have hpow : ∀ j, j < k → (τ ^ j) a = (σ ^ j) a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj)]
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hne_a : σ ((σ ^ j) a) ≠ a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact hmin (j + 1) (Nat.succ_pos j) hj
      have hne_b : σ ((σ ^ j) a) ≠ b := by
        intro heq
        apply h
        refine ⟨(j + 1 : ℕ), ?_⟩
        rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
        exact heq
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  refine ⟨(k : ℕ), ?_⟩
  rw [zpow_natCast]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  rw [pow_succ', Equiv.Perm.mul_apply, hpow k' (Nat.lt_succ_self k')]
  have hσk : σ ((σ ^ k') a) = a := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using hka
  simp [Equiv.Perm.mul_apply, hσk]

omit [Fintype α] in
private theorem swap_mul_not_sameCycle_of_sameCycle [Finite α] {σ : Equiv.Perm α} {a b : α}
    (h : σ.SameCycle a b) (hab : a ≠ b) : ¬ (Equiv.swap a b * σ).SameCycle a b := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (σ ^ k) a = b := by
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [pow_zero, Equiv.Perm.one_apply] at hk
      exact absurd hk hab
    · exact ⟨k, hpos, hk⟩
  obtain ⟨k, hkpos, hkb, hmin⟩ := exists_min_pow_eq hex
  let τ := Equiv.swap a b * σ
  have hne_a : ∀ j, 0 < j → j < k → (σ ^ j) a ≠ a := by
    intro j hjpos hjlt heq
    have : (σ ^ (k - j)) a = b := by
      have h1 : (σ ^ (k - j)) ((σ ^ j) a) = (σ ^ k) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      rw [heq, hkb] at h1
      exact h1
    exact hmin (k - j) (Nat.sub_pos_of_lt hjlt) (Nat.sub_lt hkpos hjpos) this
  have hpow : ∀ j, j < k → (τ ^ j) a = (σ ^ j) a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj)]
      rw [pow_succ', Equiv.Perm.mul_apply]
      have ha' : σ ((σ ^ j) a) ≠ a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact hne_a (j + 1) (Nat.succ_pos j) hj
      have hb' : σ ((σ ^ j) a) ≠ b := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact hmin (j + 1) (Nat.succ_pos j) hj
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha' hb']
  have hτk : (τ ^ k) a = a := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    rw [pow_succ', Equiv.Perm.mul_apply, hpow k' (Nat.lt_succ_self k')]
    have hσk : σ ((σ ^ k') a) = b := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using hkb
    change Equiv.swap a b (σ ((σ ^ k') a)) = a
    rw [hσk, Equiv.swap_apply_right]
  have hmod : ∀ n : ℕ, (τ ^ n) a = (τ ^ (n % k)) a := by
    intro n
    have hq : ∀ q : ℕ, (τ ^ (k * q)) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hτk, ih]
    conv_lhs => rw [← Nat.div_add_mod n k, Nat.add_comm]
    rw [pow_add, Equiv.Perm.mul_apply, hq]
  intro hτab
  obtain ⟨n, hn⟩ := hτab.exists_nat_pow_eq
  rw [hmod n, hpow (n % k) (Nat.mod_lt n hkpos)] at hn
  rcases Nat.eq_zero_or_pos (n % k) with h0 | hpos
  · rw [h0, pow_zero, Equiv.Perm.one_apply] at hn
    exact hab hn
  · exact hmin (n % k) hpos (Nat.mod_lt n hkpos) hn

omit [Fintype α] in
private theorem sameCycle_swap_mul_iff_of_not_sameCycle [Finite α] {σ : Equiv.Perm α} {a b : α}
    (h : ¬ σ.SameCycle a b) (x y : α) :
    (Equiv.swap a b * σ).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  classical
  let τ := Equiv.swap a b * σ
  have hτab : τ.SameCycle a b := swap_mul_sameCycle_of_not_sameCycle h
  have hstep_σ : ∀ z, τ.SameCycle z (σ z) := by
    intro z
    by_cases hza : σ z = a
    · have hτz : τ z = b := by simp [τ, Equiv.Perm.mul_apply, hza]
      rw [hza]
      exact Equiv.Perm.sameCycle_apply_left.mp (by rw [hτz]; exact hτab.symm)
    · by_cases hzb : σ z = b
      · have hτz : τ z = a := by simp [τ, Equiv.Perm.mul_apply, hzb]
        rw [hzb]
        exact Equiv.Perm.sameCycle_apply_left.mp (by rw [hτz]; exact hτab)
      · have hτz : τ z = σ z := by
          simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [← hτz]
        exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  have hσ_to_τ : ∀ {u v}, σ.SameCycle u v → τ.SameCycle u v :=
    fun huv => sameCycle_of_step (Equiv.Perm.SameCycle.equivalence τ) hstep_σ huv
  constructor
  · intro hτxy
    let R : α → α → Prop := fun u v =>
      σ.SameCycle u v ∨ ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b))
    have hR : Equivalence R := by
      refine ⟨fun _ => Or.inl Equiv.Perm.SameCycle.rfl, ?_, ?_⟩
      · rintro u v (huv | ⟨hu, hv⟩)
        · exact Or.inl huv.symm
        · exact Or.inr ⟨hv, hu⟩
      · rintro u v w (huv | ⟨hu, hv⟩) (hvw | ⟨hv', hw⟩)
        · exact Or.inl (huv.trans hvw)
        · refine Or.inr ⟨?_, hw⟩
          rcases hv' with hva | hvb
          · exact Or.inl (huv.trans hva)
          · exact Or.inr (huv.trans hvb)
        · refine Or.inr ⟨hu, ?_⟩
          rcases hv with hva | hvb
          · exact Or.inl (hvw.symm.trans hva)
          · exact Or.inr (hvw.symm.trans hvb)
        · exact Or.inr ⟨hu, hw⟩
    have hstep_τ : ∀ z, R z (τ z) := by
      intro z
      by_cases hza : σ z = a
      · have hτz : τ z = b := by simp [τ, Equiv.Perm.mul_apply, hza]
        refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [← hza]
          exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
        · rw [hτz]
      · by_cases hzb : σ z = b
        · have hτz : τ z = a := by simp [τ, Equiv.Perm.mul_apply, hzb]
          refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩
          · rw [← hzb]
            exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
          · rw [hτz]
        · have hτz : τ z = σ z := by
            simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
          rw [hτz]
          exact Or.inl (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    exact sameCycle_of_step hR hstep_τ hτxy
  · rintro (hxy | ⟨hx, hy⟩)
    · exact hσ_to_τ hxy
    · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact (hσ_to_τ hxa).trans (hσ_to_τ hya).symm
      · exact (hσ_to_τ hxa).trans (hτab.trans (hσ_to_τ hyb).symm)
      · exact (hσ_to_τ hxb).trans (hτab.symm.trans (hσ_to_τ hya).symm)
      · exact (hσ_to_τ hxb).trans (hσ_to_τ hyb).symm

theorem numCycles_swap_mul_of_not_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : ¬ σ.SameCycle a b) : numCycles (Equiv.swap a b * σ) + 1 = numCycles σ := by
  classical
  let τ := Equiv.swap a b * σ
  let Qσ := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let Qτ := Quotient (Equiv.Perm.SameCycle.setoid τ)
  let qb : Qσ := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) b
  let qa : Qσ := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a
  have hqab : qa ≠ qb := fun heq => h (Quotient.exact heq)
  let f : {q : Qσ // q ≠ qb} → Qτ := fun q =>
    Quotient.liftOn q.val (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) x)
      (fun x y hxy => Quotient.sound ((sameCycle_swap_mul_iff_of_not_sameCycle h x y).mpr (Or.inl
        hxy)))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          apply Subtype.ext
          have hxy := (sameCycle_swap_mul_iff_of_not_sameCycle h x y).mp (Quotient.exact heq)
          rcases hxy with hσxy | ⟨hx, hy⟩
          · exact Quotient.sound hσxy
          · have hxb : ¬ σ.SameCycle x b := fun hxb => hq₁ (Quotient.sound hxb)
            have hyb : ¬ σ.SameCycle y b := fun hyb => hq₂ (Quotient.sound hyb)
            have hxa : σ.SameCycle x a := hx.resolve_right hxb
            have hya : σ.SameCycle y a := hy.resolve_right hyb
            exact Quotient.sound (hxa.trans hya.symm)
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hxb : σ.SameCycle x b
        · refine ⟨⟨qa, hqab⟩, ?_⟩
          apply Quotient.sound
          exact (sameCycle_swap_mul_iff_of_not_sameCycle h a x).mpr
            (Or.inr ⟨Or.inl Equiv.Perm.SameCycle.rfl, Or.inr hxb⟩)
        · refine ⟨⟨Quotient.mk _ x, fun heq => hxb (Quotient.exact heq)⟩, rfl⟩
  have hcard : Fintype.card {q : Qσ // q ≠ qb} = Fintype.card Qτ :=
    Fintype.card_of_bijective hf_bij
  have hsub : Fintype.card {q : Qσ // q ≠ qb} + 1 = Fintype.card Qσ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card Qσ := Fintype.card_pos_iff.mpr ⟨qb⟩
    omega
  change Fintype.card Qτ + 1 = Fintype.card Qσ
  omega

theorem numCycles_swap_mul_of_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : σ.SameCycle a b) (hab : a ≠ b) : numCycles (Equiv.swap a b * σ) = numCycles σ + 1 := by
  classical
  have hnot : ¬ (Equiv.swap a b * σ).SameCycle a b :=
    swap_mul_not_sameCycle_of_sameCycle h hab
  have h1 := numCycles_swap_mul_of_not_sameCycle hnot
  have h2 : Equiv.swap a b * (Equiv.swap a b * σ) = σ := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [h2] at h1
  omega

theorem permLength_swap_mul_of_not_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : ¬ σ.SameCycle a b) : permLength (Equiv.swap a b * σ) = permLength σ + 1 := by
  classical
  have h1 := numCycles_swap_mul_of_not_sameCycle h
  have h2 := numCycles_le_card σ
  unfold permLength
  omega

theorem permLength_swap_mul_of_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : σ.SameCycle a b) (hab : a ≠ b) : permLength (Equiv.swap a b * σ) + 1 = permLength σ := by
  classical
  have h1 := numCycles_swap_mul_of_sameCycle h hab
  have h2 := numCycles_le_card (Equiv.swap a b * σ)
  unfold permLength
  omega

theorem permLength_swap_mul {σ : Equiv.Perm α} {a b : α} (hab : a ≠ b) :
    permLength (Equiv.swap a b * σ) =
      if σ.SameCycle a b then permLength σ - 1 else permLength σ + 1 := by
  classical
  split_ifs with h
  · have := permLength_swap_mul_of_sameCycle h hab
    omega
  · exact permLength_swap_mul_of_not_sameCycle h

theorem permLength_mul_swap_of_not_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : ¬ σ.SameCycle a b) : permLength (σ * Equiv.swap a b) = permLength σ + 1 := by
  classical
  rw [← permLength_inv, mul_inv_rev, Equiv.swap_inv]
  have hinv : ¬ σ⁻¹.SameCycle a b := by
    rwa [Equiv.Perm.sameCycle_inv]
  rw [permLength_swap_mul_of_not_sameCycle hinv, permLength_inv]

theorem permLength_mul_swap_of_sameCycle {σ : Equiv.Perm α} {a b : α}
    (h : σ.SameCycle a b) (hab : a ≠ b) : permLength (σ * Equiv.swap a b) + 1 = permLength σ := by
  classical
  rw [← permLength_inv, mul_inv_rev, Equiv.swap_inv]
  have hinv : σ⁻¹.SameCycle a b := Equiv.Perm.sameCycle_inv.mpr h
  rw [permLength_swap_mul_of_sameCycle hinv hab, permLength_inv]

theorem permLength_swap {a b : α} (hab : a ≠ b) : permLength (Equiv.swap a b) = 1 := by
  classical
  have h : ¬ (1 : Equiv.Perm α).SameCycle a b := by
    rwa [Equiv.Perm.sameCycle_one]
  simpa [permLength_one] using permLength_swap_mul_of_not_sameCycle h

theorem permLength_swap_mul_le (a b : α) (σ : Equiv.Perm α) :
    permLength (Equiv.swap a b * σ) ≤ permLength σ + 1 := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self]
    change permLength (1 * σ) ≤ permLength σ + 1
    rw [one_mul]
    omega
  · rw [permLength_swap_mul hab]
    split_ifs <;> omega

theorem permLength_mul_swap_le (σ : Equiv.Perm α) (a b : α) :
    permLength (σ * Equiv.swap a b) ≤ permLength σ + 1 := by
  classical
  rw [← permLength_inv, mul_inv_rev, Equiv.swap_inv, ← permLength_inv σ]
  exact permLength_swap_mul_le a b σ⁻¹

omit [DecidableEq α] in
theorem permLength_eq_zero_iff (σ : Equiv.Perm α) : permLength σ = 0 ↔ σ = 1 := by
  classical
  constructor
  · intro h0
    by_contra hne
    have hex : ∃ a, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.Perm.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hsc : σ.SameCycle a (σ a) :=
      Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have hdec := permLength_swap_mul_of_sameCycle hsc ha.symm
    omega
  · rintro rfl
    exact permLength_one

omit [DecidableEq α] in
theorem permLength_mul_le (σ τ : Equiv.Perm α) :
    permLength (σ * τ) ≤ permLength σ + permLength τ := by
  classical
  suffices h : ∀ k, ∀ σ : Equiv.Perm α, permLength σ = k →
      permLength (σ * τ) ≤ k + permLength τ from h (permLength σ) σ rfl
  intro k
  induction k with
  | zero =>
    intro σ h0
    rw [(permLength_eq_zero_iff σ).mp h0, one_mul, zero_add]
  | succ k ih =>
    intro σ hk
    have hne : σ ≠ 1 := fun h1 => by simp [h1, permLength_one] at hk
    have hex : ∃ a, σ a ≠ a := by
      by_contra hall; push Not at hall; exact hne (Equiv.Perm.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hsc : σ.SameCycle a (σ a) :=
      Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have hdec : permLength (Equiv.swap a (σ a) * σ) + 1 = permLength σ :=
      permLength_swap_mul_of_sameCycle hsc ha.symm
    have hlen : permLength (Equiv.swap a (σ a) * σ) = k := by omega
    have hdecomp : σ * τ = Equiv.swap a (σ a) * ((Equiv.swap a (σ a) * σ) * τ) := by
      simp [← mul_assoc]
    rw [hdecomp]
    have h1 := permLength_swap_mul_le a (σ a) ((Equiv.swap a (σ a) * σ) * τ)
    have h2 := ih (Equiv.swap a (σ a) * σ) hlen
    omega

omit [DecidableEq α] in
theorem numCycles_subtypePerm_add {p : α → Prop} [DecidablePred p]
    {σ : Equiv.Perm α} (hp : ∀ x, p (σ x) ↔ p x) :
    numCycles σ =
      numCycles (σ.subtypePerm hp) +
        numCycles (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x))) := by
  classical
  have hsc_iff : ∀ {x y : α}, σ.SameCycle x y → (p x ↔ p y) := fun hxy =>
    sameCycle_of_step (R := fun x y => p x ↔ p y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => (hp z).symm) hxy
  unfold numCycles
  rw [← Fintype.card_sum]
  refine Fintype.card_congr ?_
  let hnp : ∀ x, (fun y => ¬ p y) (σ x) ↔ (fun y => ¬ p y) x := fun x => not_congr (hp x)
  have hlift : ∀ x y : α, σ.SameCycle x y →
      (if hx : p x then Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ.subtypePerm hp)) ⟨x,
        hx⟩)
       else Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ.subtypePerm (p := fun y => ¬ p y)
         hnp)) ⟨x, hx⟩)) =
      (if hy : p y then Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ.subtypePerm hp)) ⟨y,
        hy⟩)
       else Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ.subtypePerm (p := fun y => ¬ p y)
         hnp)) ⟨y, hy⟩)) := by
    intro x y hxy
    have hpxy : p x ↔ p y := hsc_iff hxy
    by_cases hx : p x
    · have hy : p y := hpxy.mp hx
      simp only [hx, hy, dite_true]
      congr 1
      exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr hxy)
    · have hy : ¬ p y := fun hy => hx (hpxy.mpr hy)
      simp only [hx, hy, dite_false]
      congr 1
      exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr hxy)
  refine
    { toFun := Quotient.lift (fun x =>
        if hx : p x then Sum.inl (Quotient.mk _ ⟨x, hx⟩)
        else Sum.inr (Quotient.mk _ ⟨x, hx⟩)) hlift
      invFun := Sum.elim
        (Quotient.lift (fun x => Quotient.mk _ x.val)
          (fun _ _ hxy => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp hxy)))
        (Quotient.lift (fun x => Quotient.mk _ x.val)
          (fun _ _ hxy => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp hxy)))
      left_inv := fun q => Quotient.inductionOn q fun x => by
        by_cases hx : p x <;> simp [Quotient.lift_mk, hx]
      right_inv := fun s => by
        rcases s with q | q <;> induction q using Quotient.inductionOn with
        | h x => simp [Quotient.lift_mk, x.property] }

omit [DecidableEq α] in
theorem permLength_subtypePerm_add {p : α → Prop} [DecidablePred p]
    {σ : Equiv.Perm α} (hp : ∀ x, p (σ x) ↔ p x) :
    permLength σ =
      permLength (σ.subtypePerm hp) +
        permLength (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x))) := by
  classical
  have hnc := numCycles_subtypePerm_add hp
  have hcard : Fintype.card α = Fintype.card {x // p x} + Fintype.card {x // ¬ p x} := by
    simpa [Fintype.card_sum] using (Fintype.card_congr (Equiv.sumCompl p)).symm
  have h1 := numCycles_le_card (σ.subtypePerm hp)
  have h2 := numCycles_le_card (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x)))
  unfold permLength
  omega

end CycleLength

section OrbitReduction

variable {α : Type*} [Fintype α]

/-- Equivalence relation of joint orbits generated by `σ₁` and `σ₂`. -/
@[expose] def jointOrbitRel (σ₁ σ₂ : Equiv.Perm α) : Setoid α where
  r := Relation.EqvGen (fun x y => σ₁ x = y ∨ σ₂ x = y)
  iseqv := Relation.EqvGen.equivalence _

/-- Number of joint orbits of `⟨σ₁, σ₂⟩` on `α`. -/
@[expose] noncomputable def jointOrbits (σ₁ σ₂ : Equiv.Perm α) : ℕ := by
  classical
  exact Fintype.card (Quotient (jointOrbitRel σ₁ σ₂))

/-- Orbit excess `o(σ₁, σ₂) = |α| + orbits(σ₁, σ₂) - c(σ₁) - c(σ₂)`. -/
@[expose] noncomputable def excessO (σ₁ σ₂ : Equiv.Perm α) : ℕ :=
  Fintype.card α + jointOrbits σ₁ σ₂ - numCycles σ₁ - numCycles σ₂

omit [Fintype α] in
theorem sameCycle_left_imp_jointOrbitRel [Finite α] {σ₁ σ₂ : Equiv.Perm α} {x y : α}
    (h : σ₁.SameCycle x y) : (jointOrbitRel σ₁ σ₂).r x y :=
  sameCycle_of_step (jointOrbitRel σ₁ σ₂).iseqv
    (fun z => Relation.EqvGen.rel z (σ₁ z) (Or.inl rfl)) h

omit [Fintype α] in
theorem sameCycle_right_imp_jointOrbitRel [Finite α] {σ₁ σ₂ : Equiv.Perm α} {x y : α}
    (h : σ₂.SameCycle x y) : (jointOrbitRel σ₁ σ₂).r x y :=
  sameCycle_of_step (jointOrbitRel σ₁ σ₂).iseqv
    (fun z => Relation.EqvGen.rel z (σ₂ z) (Or.inr rfl)) h

omit [Fintype α] in
theorem sameCycle_mul_imp_jointOrbitRel [Finite α] {σ₁ σ₂ : Equiv.Perm α} {x y : α}
    (h : (σ₁ * σ₂).SameCycle x y) : (jointOrbitRel σ₁ σ₂).r x y := by
  classical
  refine sameCycle_of_step (jointOrbitRel σ₁ σ₂).iseqv ?_ h
  intro z
  exact (jointOrbitRel σ₁ σ₂).iseqv.trans
    (Relation.EqvGen.rel z (σ₂ z) (Or.inr rfl))
    (Relation.EqvGen.rel (σ₂ z) (σ₁ (σ₂ z)) (Or.inl rfl))

theorem jointOrbits_le_numCycles_mul (σ₁ σ₂ : Equiv.Perm α) :
    jointOrbits σ₁ σ₂ ≤ numCycles (σ₁ * σ₂) := by
  classical
  unfold jointOrbits numCycles
  refine Fintype.card_le_of_surjective
    (Quotient.lift (fun x => Quotient.mk (jointOrbitRel σ₁ σ₂) x)
      (fun _ _ h => Quotient.sound (sameCycle_mul_imp_jointOrbitRel h))) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact ⟨Quotient.mk _ x, rfl⟩

private theorem jointOrbits_eq_numCycles_of_cycle_subset {σ₁ σ₂ : Equiv.Perm α}
    (hsub : ∀ x y, σ₁.SameCycle x y → σ₂.SameCycle x y) :
    jointOrbits σ₁ σ₂ = numCycles σ₂ := by
  classical
  have hset : jointOrbitRel σ₁ σ₂ = Equiv.Perm.SameCycle.setoid σ₂ := by
    ext x y
    constructor
    · intro hxy
      induction hxy with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact hsub u (σ₁ u) (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
        · exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
      | refl u => exact Equiv.Perm.SameCycle.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · exact sameCycle_right_imp_jointOrbitRel
  unfold jointOrbits numCycles
  rw [hset]

variable [DecidableEq α]

omit [Fintype α] in
private theorem jointOrbitRel_swap_step [Finite α] {σ₁ σ₂ : Equiv.Perm α} {a b : α}
    (h1 : σ₁.SameCycle a b) (h2 : ¬ σ₂.SameCycle a b) :
    jointOrbitRel (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂) = jointOrbitRel σ₁ σ₂ := by
  classical
  ext x y
  have hR_swap : ∀ z, (jointOrbitRel σ₁ σ₂).r z (Equiv.swap a b z) := by
    intro z
    by_cases hza : z = a
    · subst hza
      rw [Equiv.swap_apply_left]
      exact sameCycle_left_imp_jointOrbitRel h1
    · by_cases hzb : z = b
      · subst hzb
        rw [Equiv.swap_apply_right]
        exact (jointOrbitRel σ₁ σ₂).iseqv.symm (sameCycle_left_imp_jointOrbitRel h1)
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hτ2ab : (Equiv.swap a b * σ₂).SameCycle a b :=
    swap_mul_sameCycle_of_not_sameCycle h2
  have hR'_swap : ∀ z,
      (jointOrbitRel (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂)).r z (Equiv.swap a b z) := by
    intro z
    by_cases hza : z = a
    · subst hza
      rw [Equiv.swap_apply_left]
      exact sameCycle_right_imp_jointOrbitRel hτ2ab
    · by_cases hzb : z = b
      · subst hzb
        rw [Equiv.swap_apply_right]
        exact (jointOrbitRel _ _).iseqv.symm (sameCycle_right_imp_jointOrbitRel hτ2ab)
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  constructor
  · intro hxy
    induction hxy with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (jointOrbitRel σ₁ σ₂).iseqv.trans (hR_swap u)
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
      · exact (jointOrbitRel σ₁ σ₂).iseqv.trans
          (Relation.EqvGen.rel u (σ₂ u) (Or.inr rfl)) (hR_swap (σ₂ u))
    | refl u => exact (jointOrbitRel σ₁ σ₂).iseqv.refl u
    | symm _ _ _ ih => exact (jointOrbitRel σ₁ σ₂).iseqv.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact (jointOrbitRel σ₁ σ₂).iseqv.trans ih1 ih2
  · intro hxy
    induction hxy with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · have hstep : (jointOrbitRel (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂)).r
            (Equiv.swap a b u) ((σ₁ * Equiv.swap a b) (Equiv.swap a b u)) :=
          Relation.EqvGen.rel _ _ (Or.inl rfl)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] at hstep
        exact (jointOrbitRel _ _).iseqv.trans (hR'_swap u) hstep
      · have hstep : (jointOrbitRel (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂)).r
            u ((Equiv.swap a b * σ₂) u) :=
          Relation.EqvGen.rel _ _ (Or.inr rfl)
        have hback := hR'_swap ((Equiv.swap a b * σ₂) u)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] at hback
        exact (jointOrbitRel _ _).iseqv.trans hstep hback
    | refl u => exact (jointOrbitRel _ _).iseqv.refl u
    | symm _ _ _ ih => exact (jointOrbitRel _ _).iseqv.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact (jointOrbitRel _ _).iseqv.trans ih1 ih2

omit [DecidableEq α] in
private theorem exists_orbit_reduction_aux (k : ℕ) :
    ∀ (σ₁ σ₂ : Equiv.Perm α), permLength σ₁ = k →
      ∃ σ₁' σ₂' : Equiv.Perm α,
        σ₁' * σ₂' = σ₁ * σ₂ ∧
        permLength σ₁' + permLength σ₂' = permLength σ₁ + permLength σ₂ ∧
        permLength σ₂' = permLength (σ₂' * σ₂⁻¹) + permLength σ₂ ∧
        jointOrbits σ₁' σ₂' = jointOrbits σ₁ σ₂ ∧
        (∀ x y, σ₁'.SameCycle x y → σ₂'.SameCycle x y) := by
  classical
  induction k with
  | zero =>
    intro σ₁ σ₂ hk
    refine ⟨σ₁, σ₂, rfl, rfl, by simp [permLength_one], rfl, ?_⟩
    intro x y hxy
    rw [(permLength_eq_zero_iff σ₁).mp hk, Equiv.Perm.sameCycle_one] at hxy
    rw [hxy]
  | succ k ih =>
    intro σ₁ σ₂ hk
    by_cases hall : ∀ x y, σ₁.SameCycle x y → σ₂.SameCycle x y
    · exact ⟨σ₁, σ₂, rfl, rfl, by simp [permLength_one], rfl, hall⟩
    · push Not at hall
      obtain ⟨a, b, h1, h2⟩ := hall
      have hab : a ≠ b := fun heq => h2 (heq ▸ Equiv.Perm.SameCycle.rfl)
      have hdec := permLength_mul_swap_of_sameCycle h1 hab
      have hτ1_len : permLength (σ₁ * Equiv.swap a b) = k := by omega
      have hτ2_len : permLength (Equiv.swap a b * σ₂) = permLength σ₂ + 1 :=
        permLength_swap_mul_of_not_sameCycle h2
      have hprod : (σ₁ * Equiv.swap a b) * (Equiv.swap a b * σ₂) = σ₁ * σ₂ := by
        simp [mul_assoc]
      have horb : jointOrbits (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂) = jointOrbits σ₁ σ₂ := by
        unfold jointOrbits
        rw [jointOrbitRel_swap_step h1 h2]
      obtain ⟨σ₁', σ₂', h1', h2', h3', h4', h5'⟩ :=
        ih (σ₁ * Equiv.swap a b) (Equiv.swap a b * σ₂) hτ1_len
      refine ⟨σ₁', σ₂', h1'.trans hprod, ?_, ?_, h4'.trans horb, h5'⟩
      · omega
      · have hle1 : permLength (σ₂' * σ₂⁻¹) ≤ permLength (σ₂' * (Equiv.swap a b * σ₂)⁻¹) + 1 := by
          have heq : σ₂' * σ₂⁻¹ = (σ₂' * (Equiv.swap a b * σ₂)⁻¹) * Equiv.swap a b := by
            simp [mul_inv_rev, mul_assoc]
          rw [heq]
          exact permLength_mul_swap_le _ a b
        have hle2 : permLength σ₂' ≤ permLength (σ₂' * σ₂⁻¹) + permLength σ₂ := by
          simpa using permLength_mul_le (σ₂' * σ₂⁻¹) σ₂
        omega

omit [DecidableEq α] in
/-- `numCycles σ₁ + numCycles σ₂ ≤ |α| + jointOrbits σ₁ σ₂` (non-negativity of `excessO`). -/
theorem numCycles_add_numCycles_le (σ₁ σ₂ : Equiv.Perm α) :
    numCycles σ₁ + numCycles σ₂ ≤ Fintype.card α + jointOrbits σ₁ σ₂ := by
  classical
  obtain ⟨σ₁', σ₂', _, hlen, _, horb, hsub⟩ :=
    exists_orbit_reduction_aux (permLength σ₁) σ₁ σ₂ rfl
  have hnc2' : numCycles σ₂' = jointOrbits σ₁ σ₂ := by
    rw [← jointOrbits_eq_numCycles_of_cycle_subset hsub, horb]
  have hle1 := numCycles_le_card σ₁
  have hle2 := numCycles_le_card σ₂
  have hle1' := numCycles_le_card σ₁'
  have hle2' := numCycles_le_card σ₂'
  unfold permLength at hlen
  omega

omit [DecidableEq α] in
/-- Lemma 2.4 (Orbit reduction): every `(σ₁, σ₂)` reduces to `(σ₁', σ₂')`
with `σ₁' * σ₂' = σ₁ * σ₂`, preserving `|σ₁| + |σ₂|`, geodesic to `σ₂`, with every
`σ₁'`-cycle inside a `σ₂'`-cycle and
`|σ₁'| = excessO σ₁ σ₂`. -/
theorem exists_orbit_reduction (σ₁ σ₂ : Equiv.Perm α) :
    ∃ σ₁' σ₂' : Equiv.Perm α,
      σ₁' * σ₂' = σ₁ * σ₂ ∧
      permLength σ₁' + permLength σ₂' = permLength σ₁ + permLength σ₂ ∧
      permLength σ₂' = permLength (σ₂' * σ₂⁻¹) + permLength σ₂ ∧
      (∀ x y, σ₁'.SameCycle x y → σ₂'.SameCycle x y) ∧
      permLength σ₁' = excessO σ₁ σ₂ := by
  classical
  obtain ⟨σ₁', σ₂', h1, h2, h3, h4, h5⟩ :=
    exists_orbit_reduction_aux (permLength σ₁) σ₁ σ₂ rfl
  refine ⟨σ₁', σ₂', h1, h2, h3, h5, ?_⟩
  have hnc2' : numCycles σ₂' = jointOrbits σ₁ σ₂ := by
    rw [← jointOrbits_eq_numCycles_of_cycle_subset h5, h4]
  have hle1 := numCycles_le_card σ₁
  have hle2 := numCycles_le_card σ₂
  have hle1' := numCycles_le_card σ₁'
  have hle2' := numCycles_le_card σ₂'
  unfold permLength at h2 ⊢
  unfold excessO
  omega

end OrbitReduction

section StarForest

/-- Number of compatible maps `f : Fin l → μ.cells` (`N_hat^λ(σ₁, σ₂)`), constant on columns along
`σ₁`-cycles and constant on rows along `σ₂`-cycles. -/
@[expose] noncomputable def compatCount (μ : YoungDiagram) {l : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin l)) : ℕ :=
  Fintype.card {f : Fin l → μ.cells //
    (∀ i, (f (σ₁ i)).val.2 = (f i).val.2) ∧ (∀ i, (f (σ₂ i)).val.1 = (f i).val.1)}

private lemma sum_rowLen_eq_card (μ : YoungDiagram) :
    ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r = μ.card := by
  classical
  have hdisj : (Finset.range (μ.colLen 0) : Set ℕ).PairwiseDisjoint (fun r => μ.row r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (μ.row r₁) (μ.row r₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne ((YoungDiagram.mem_row_iff.mp hc1).2.symm.trans (YoungDiagram.mem_row_iff.mp hc2).2)
  have hcells : μ.cells = (Finset.range (μ.colLen 0)).biUnion (fun r => μ.row r) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff]
    constructor
    · intro hrc
      refine ⟨r, ?_, hrc, rfl⟩
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hrc)
        (μ.colLen_anti 0 c (Nat.zero_le c))
    · rintro ⟨_, _, hrc, _⟩
      exact hrc
  calc
    ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r
        = ∑ r ∈ Finset.range (μ.colLen 0), (μ.row r).card := by
            congr 1; ext r; exact μ.rowLen_eq_card
    _ = ((Finset.range (μ.colLen 0)).biUnion (fun r => μ.row r)).card :=
            (Finset.card_biUnion hdisj).symm
    _ = μ.card := by rw [← hcells, YoungDiagram.card]

private lemma card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  classical
  unfold YoungDiagram.card
  refine Finset.card_bij (fun c _ => c.swap) ?_ ?_ ?_
  · intro c hc; simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc
  · intro c₁ _ c₂ _ h; exact Prod.swap_injective h
  · intro c hc
    exact ⟨c.swap, by simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc,
      Prod.swap_swap c⟩

private lemma card_le_rowLen_mul_colLen (μ : YoungDiagram) :
    μ.card ≤ μ.rowLen 0 * μ.colLen 0 := by
  classical
  rw [← sum_rowLen_eq_card]
  calc
    ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r
        ≤ ∑ _r ∈ Finset.range (μ.colLen 0), μ.rowLen 0 :=
          Finset.sum_le_sum fun r _ => μ.rowLen_anti 0 r (Nat.zero_le r)
    _ = μ.colLen 0 * μ.rowLen 0 := by simp
    _ = μ.rowLen 0 * μ.colLen 0 := Nat.mul_comm _ _

private lemma sum_rowLen_pow_le (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) {A : ℝ}
    (hrow : (μ.rowLen 0 : ℝ) ≤ A) (hA : 0 < A) :
    ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℝ) ^ k ≤
      A ^ (k + 1) * ((μ.card : ℝ) / A ^ 2) := by
  classical
  have hA0 : A ≠ 0 := ne_of_gt hA
  calc
    ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℝ) ^ k
        = ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℝ) ^ (k - 1) * (μ.rowLen r : ℝ) := by
            congr 1; ext r
            rw [← pow_succ, Nat.sub_add_cancel hk]
    _ ≤ ∑ r ∈ Finset.range (μ.colLen 0), A ^ (k - 1) * (μ.rowLen r : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hr : (μ.rowLen r : ℝ) ≤ A :=
              le_trans (Nat.cast_le.mpr (μ.rowLen_anti 0 r (Nat.zero_le r))) hrow
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)
              (Nat.cast_nonneg _)
    _ = A ^ (k - 1) * ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℝ) := by
            rw [← Finset.mul_sum]
    _ = A ^ (k - 1) * (μ.card : ℝ) := by
            rw [← Nat.cast_sum, sum_rowLen_eq_card]
    _ = A ^ (k + 1) * ((μ.card : ℝ) / A ^ 2) := by
            have hk' : k + 1 = (k - 1) + 2 := by omega
            rw [hk', pow_add]
            field_simp [hA0]

private def bipCompRel {U V : Type*} (E : Finset (U × V)) : Setoid (U ⊕ V) where
  r := Relation.EqvGen (fun x y => ∃ u v, (u, v) ∈ E ∧ x = Sum.inl u ∧ y = Sum.inr v)
  iseqv := Relation.EqvGen.equivalence _

private noncomputable def bipComps {U V : Type*} [Fintype U] [Fintype V]
    (E : Finset (U × V)) : ℕ := by
  classical
  exact Fintype.card (Quotient (bipCompRel E))

private noncomputable def bipCount {U V : Type*}
    (μ : YoungDiagram) (E : Finset (U × V)) : ℕ :=
  Nat.card {p : (U → Fin (μ.rowLen 0)) × (V → Fin (μ.colLen 0)) //
    ∀ e ∈ E, ((p.2 e.2).val, (p.1 e.1).val) ∈ μ}

private lemma bipCount_mono {U V : Type*} [Finite U] [Finite V]
    (μ : YoungDiagram) {E₁ E₂ : Finset (U × V)} (h : E₁ ⊆ E₂) :
    bipCount μ E₂ ≤ bipCount μ E₁ := by
  classical
  unfold bipCount
  exact Nat.card_le_card_of_injective
    (fun x => ⟨x.val, fun e he => x.property e (h he)⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ hxy => Subtype.ext (Subtype.mk.inj hxy))

private lemma bipComps_anti {U V : Type*} [Fintype U] [Fintype V]
    {E₁ E₂ : Finset (U × V)} (h : E₁ ⊆ E₂) :
    bipComps E₂ ≤ bipComps E₁ := by
  classical
  unfold bipComps
  refine Fintype.card_le_of_surjective
    (Quotient.lift (fun x => Quotient.mk (bipCompRel E₂) x) fun x y hxy => by
      apply Quotient.sound
      induction hxy with
      | rel a b hab =>
        rcases hab with ⟨u, v, huv, rfl, rfl⟩
        exact Relation.EqvGen.rel _ _ ⟨u, v, h huv, rfl, rfl⟩
      | refl a => exact (bipCompRel E₂).iseqv.refl a
      | symm _ _ _ ih => exact (bipCompRel E₂).iseqv.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact (bipCompRel E₂).iseqv.trans ih1 ih2) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact ⟨Quotient.mk _ x, rfl⟩

open scoped Classical in
private lemma bipCount_swap {U V : Type*}
    (μ : YoungDiagram) (E : Finset (U × V)) :
    bipCount μ.transpose (E.image Prod.swap) = bipCount μ E := by
  classical
  unfold bipCount
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨⟨f, g⟩, hfg⟩ =>
        ⟨⟨fun u => ⟨(g u).val, by simpa [YoungDiagram.colLen_transpose] using (g u).isLt⟩,
          fun v => ⟨(f v).val, by simpa [YoungDiagram.rowLen_transpose] using (f v).isLt⟩⟩,
         fun ⟨u, v⟩ huv => by
           have hm := hfg (v, u) (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩)
           exact YoungDiagram.mem_transpose.mp hm⟩
      invFun := fun ⟨⟨f, g⟩, hfg⟩ =>
        ⟨⟨fun v => ⟨(g v).val, by simp [YoungDiagram.rowLen_transpose]⟩,
          fun u => ⟨(f u).val, by simp [YoungDiagram.colLen_transpose]⟩⟩,
         fun ⟨v, u⟩ hvu => by
           obtain ⟨⟨u', v'⟩, huv', heq⟩ := Finset.mem_image.mp hvu
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
           exact YoungDiagram.mem_transpose.mpr (hfg (u', v') huv')⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

open scoped Classical in
private lemma bipComps_swap {U V : Type*} [Fintype U] [Fintype V]
    (E : Finset (U × V)) : bipComps (E.image Prod.swap) = bipComps E := by
  classical
  unfold bipComps
  refine Fintype.card_congr ?_
  let sw : V ⊕ U → U ⊕ V := Sum.swap
  let sw' : U ⊕ V → V ⊕ U := Sum.swap
  refine
    { toFun := Quotient.lift (fun x => Quotient.mk (bipCompRel E) (sw x)) (fun x y hxy => by
        apply Quotient.sound
        induction hxy with
        | rel a b hab =>
          rcases hab with ⟨v, u, hvu, rfl, rfl⟩
          obtain ⟨⟨u', v'⟩, huv', heq⟩ := Finset.mem_image.mp hvu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact (bipCompRel E).iseqv.symm (Relation.EqvGen.rel _ _ ⟨u', v', huv', rfl, rfl⟩)
        | refl _ => exact (bipCompRel E).iseqv.refl _
        | symm _ _ _ ih => exact (bipCompRel E).iseqv.symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact (bipCompRel E).iseqv.trans ih1 ih2)
      invFun := Quotient.lift (fun x => Quotient.mk (bipCompRel (E.image Prod.swap)) (sw' x)) (fun
        x y hxy => by
        apply Quotient.sound
        induction hxy with
        | rel a b hab =>
          rcases hab with ⟨u, v, huv, rfl, rfl⟩
          exact (bipCompRel _).iseqv.symm
            (Relation.EqvGen.rel _ _ ⟨v, u, Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩, rfl, rfl⟩)
        | refl _ => exact (bipCompRel _).iseqv.refl _
        | symm _ _ _ ih => exact (bipCompRel _).iseqv.symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact (bipCompRel _).iseqv.trans ih1 ih2)
      left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
      right_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl }

open scoped Classical in
private lemma bipComps_star_peel {U V : Type} [Fintype U] [Fintype V]
    (E : Finset (U × V)) (v₀ : V) (S : Finset U)
    (hS : ∀ u, u ∈ S ↔ (u, v₀) ∈ E)
    (hS_deg1 : ∀ u ∈ S, ∀ v', (u, v') ∈ E → v' = v₀) :
    bipComps E = bipComps (Finset.univ.filter (fun p : {u : U // u ∉ S} × {v : V // v ≠ v₀} =>
      (p.1.val, p.2.val) ∈ E)) + 1 := by
  classical
  let U' := {u : U // u ∉ S}
  let V' := {v : V // v ≠ v₀}
  let E' : Finset (U' × V') := Finset.univ.filter (fun p => (p.1.val, p.2.val) ∈ E)
  unfold bipComps
  rw [← Fintype.card_option]
  refine Fintype.card_congr ?_
  let toOpt : U ⊕ V → Option (Quotient (bipCompRel E')) := fun x =>
    match x with
    | Sum.inl u => if hu : u ∈ S then none else some (Quotient.mk _ (Sum.inl ⟨u, hu⟩))
    | Sum.inr v => if hv : v = v₀ then none else some (Quotient.mk _ (Sum.inr ⟨v, hv⟩))
  have htoOpt : ∀ x y, (bipCompRel E).r x y → toOpt x = toOpt y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with ⟨u, v, huv, rfl, rfl⟩
      by_cases hu : u ∈ S
      · have hv : v = v₀ := hS_deg1 u hu v huv
        simp [toOpt, hu, hv]
      · have hv : v ≠ v₀ := fun heq => hu ((hS u).mpr (heq ▸ huv))
        simp only [toOpt, hu, hv, dite_false]
        congr 1
        exact Quotient.sound (Relation.EqvGen.rel _ _
          ⟨⟨u, hu⟩, ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl, rfl⟩)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let liftUV : U' ⊕ V' → U ⊕ V := Sum.map Subtype.val Subtype.val
  let fromOpt : Option (Quotient (bipCompRel E')) → Quotient (bipCompRel E)
    | none => Quotient.mk _ (Sum.inr v₀)
    | some q => Quotient.liftOn q (fun x => Quotient.mk _ (liftUV x)) (fun x y hxy => by
        apply Quotient.sound
        induction hxy with
        | rel a b hab =>
          rcases hab with ⟨u, v, huv, rfl, rfl⟩
          exact Relation.EqvGen.rel _ _ ⟨u.val, v.val, (Finset.mem_filter.mp huv).2, rfl, rfl⟩
        | refl _ => exact (bipCompRel E).iseqv.refl _
        | symm _ _ _ ih => exact (bipCompRel E).iseqv.symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact (bipCompRel E).iseqv.trans ih1 ih2)
  refine
    { toFun := Quotient.lift toOpt htoOpt
      invFun := fromOpt
      left_inv := fun q => Quotient.inductionOn q fun x => by
        cases x with
        | inl u =>
          by_cases hu : u ∈ S
          · simp only [Quotient.lift_mk, toOpt, hu, dite_true, fromOpt]
            exact Quotient.sound
              ((bipCompRel E).iseqv.symm (Relation.EqvGen.rel _ _ ⟨u, v₀, (hS u).mp hu, rfl, rfl⟩))
          · simp [toOpt, hu, fromOpt, liftUV]
        | inr v =>
          by_cases hv : v = v₀
          · subst hv; simp [toOpt, fromOpt]
          · simp [toOpt, hv, fromOpt, liftUV]
      right_inv := by
        intro o
        change Quotient.lift toOpt htoOpt (fromOpt o) = o
        cases o with
        | none => simp [fromOpt, toOpt]
        | some q =>
          induction q using Quotient.inductionOn with
          | h x =>
            cases x with
            | inl u =>
              change toOpt (Sum.inl u.val) = some (Quotient.mk _ (Sum.inl u))
              simp [toOpt, u.property]
            | inr v =>
              change toOpt (Sum.inr v.val) = some (Quotient.mk _ (Sum.inr v))
              simp [toOpt, v.property] }

open scoped Classical in
private lemma bipCount_star_peel {U V : Type} [Fintype U] [Fintype V]
    (μ : YoungDiagram) (E : Finset (U × V)) (v₀ : V) (S : Finset U)
    (hS : ∀ u, u ∈ S ↔ (u, v₀) ∈ E)
    (hS_deg1 : ∀ u ∈ S, ∀ v', (u, v') ∈ E → v' = v₀) :
    bipCount μ E =
      (∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r ^ S.card) *
        bipCount μ (Finset.univ.filter (fun p : {u : U // u ∉ S} × {v : V // v ≠ v₀} =>
          (p.1.val, p.2.val) ∈ E)) := by
  classical
  let U' := {u : U // u ∉ S}
  let V' := {v : V // v ≠ v₀}
  let E' : Finset (U' × V') := Finset.univ.filter (fun p => (p.1.val, p.2.val) ∈ E)
  let StarType := Σ r : Fin (μ.colLen 0), ({u : U // u ∈ S} → Fin (μ.rowLen r.val))
  have hstar_card : Nat.card StarType =
      ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r ^ S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Fin.sum_univ_eq_sum_range (fun r => μ.rowLen r ^ S.card)]
  have hsigma_eq : ∀ (r₁ r₂ : Fin (μ.colLen 0))
      (f₁ : {u : U // u ∈ S} → Fin (μ.rowLen r₁.val))
      (f₂ : {u : U // u ∈ S} → Fin (μ.rowLen r₂.val)),
      r₁ = r₂ → (∀ u, (f₁ u).val = (f₂ u).val) → (⟨r₁, f₁⟩ : StarType) = ⟨r₂, f₂⟩ := by
    rintro r _ f₁ f₂ rfl hf
    congr 1
    funext u
    exact Fin.ext (hf u)
  let e :
      {p : (U → Fin (μ.rowLen 0)) × (V → Fin (μ.colLen 0)) //
        ∀ e ∈ E, ((p.2 e.2).val, (p.1 e.1).val) ∈ μ} ≃
      StarType ×
      {p : (U' → Fin (μ.rowLen 0)) × (V' → Fin (μ.colLen 0)) //
        ∀ e ∈ E', ((p.2 e.2).val, (p.1 e.1).val) ∈ μ} :=
    { toFun := fun ⟨⟨f, g⟩, hfg⟩ =>
        (⟨g v₀, fun u => ⟨(f u.val).val,
            YoungDiagram.mem_iff_lt_rowLen.mp (hfg (u.val, v₀) ((hS u.val).mp u.property))⟩⟩,
         ⟨⟨fun u => f u.val, fun v => g v.val⟩,
             fun e he => hfg (e.1.val, e.2.val) (Finset.mem_filter.mp
           he).2⟩)
      invFun := fun ⟨⟨r, hs⟩, ⟨⟨f', g'⟩, hfg'⟩⟩ =>
        ⟨⟨fun u => if hu : u ∈ S then
            ⟨(hs ⟨u, hu⟩).val, lt_of_lt_of_le (hs ⟨u,
                hu⟩).isLt (μ.rowLen_anti 0 r.val (Nat.zero_le _))⟩
          else f' ⟨u, hu⟩,
          fun v => if hv : v = v₀ then r else g' ⟨v, hv⟩⟩,
         fun ⟨u, v⟩ huv => by
          by_cases hu : u ∈ S
          · have hv : v = v₀ := hS_deg1 u hu v huv
            simp only [hu, hv, dite_true]
            exact YoungDiagram.mem_iff_lt_rowLen.mpr (hs ⟨u, hu⟩).isLt
          · have hv : v ≠ v₀ := fun heq => hu ((hS u).mpr (heq ▸ huv))
            simp only [hu, hv, dite_false]
            exact hfg' (⟨u, hu⟩, ⟨v, hv⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩
      left_inv := fun ⟨⟨f, g⟩, hfg⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext u
          by_cases hu : u ∈ S <;> simp [hu]
        · funext v
          by_cases hv : v = v₀
          · subst hv; simp
          · simp [hv]
      right_inv := fun ⟨⟨r, hs⟩, ⟨⟨f', g'⟩, hfg'⟩⟩ => by
        apply Prod.ext
        · exact hsigma_eq _ r _ hs (by simp) (fun u => by simp [u.property])
        · apply Subtype.ext
          apply Prod.ext
          · funext u; simp [u.property]
          · funext v; simp [v.property] }
  unfold bipCount
  rw [← hstar_card, ← Nat.card_prod]
  exact Nat.card_congr e

private lemma bipCount_star_forest_aux :
    ∀ m : ℕ, ∀ (μ : YoungDiagram) {A : ℝ},
      (μ.rowLen 0 : ℝ) ≤ A → (μ.colLen 0 : ℝ) ≤ A → 0 < A →
      ∀ {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V)),
      Fintype.card U + Fintype.card V = m →
      (∀ u : U, ∃ v : V, (u, v) ∈ E) →
      (∀ v : V, ∃ u : U, (u, v) ∈ E) →
      (∀ u v, (u, v) ∈ E → (∀ v', (u, v') ∈ E → v' = v) ∨ (∀ u', (u', v) ∈ E → u' = u)) →
      (bipCount μ E : ℝ) ≤
        A ^ (Fintype.card U + Fintype.card V) * ((μ.card : ℝ) / A ^ 2) ^ bipComps E := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro μ A hrow hcol hA U V _ _ E hm hU hV hstar
    by_cases hE : E = ∅
    · have : IsEmpty U := ⟨fun u => by obtain ⟨v, hv⟩ := hU u; simp [hE] at hv⟩
      have : IsEmpty V := ⟨fun v => by obtain ⟨u, hu⟩ := hV v; simp [hE] at hu⟩
      have hbc : bipCount μ E = 1 := by
        unfold bipCount
        have : Unique {p : (U → Fin (μ.rowLen 0)) × (V → Fin (μ.colLen 0)) //
            ∀ e ∈ E, ((p.2 e.2).val, (p.1 e.1).val) ∈ μ} :=
          { default := ⟨(isEmptyElim, isEmptyElim), fun e he => by simp [hE] at he⟩
            uniq := fun ⟨⟨_, _⟩, _⟩ =>
              Subtype.ext (Prod.ext (funext isEmptyElim) (funext isEmptyElim)) }
        exact Nat.card_unique
      have hcomp : bipComps E = 0 := by
        unfold bipComps
        have : IsEmpty (Quotient (bipCompRel E)) :=
          ⟨fun q => Quotient.inductionOn q (Sum.elim isEmptyElim isEmptyElim)⟩
        exact Fintype.card_eq_zero
      simp [hbc, hcomp]
    · obtain ⟨⟨u₀, v₀⟩, h0⟩ := Finset.ne_empty_iff_nonempty.mp hE
      -- Single star-peeling helper when u₀ has degree 1
      have hpeel : ∀ (ν : YoungDiagram) {U₁ V₁ : Type} [Fintype U₁] [Fintype V₁]
          (E₁ : Finset (U₁ × V₁)) (u₁ : U₁) (v₁ : V₁),
          (ν.rowLen 0 : ℝ) ≤ A → (ν.colLen 0 : ℝ) ≤ A →
          Fintype.card U₁ + Fintype.card V₁ = m →
          (∀ u : U₁, ∃ v : V₁, (u, v) ∈ E₁) →
          (∀ v : V₁, ∃ u : U₁, (u, v) ∈ E₁) →
          (∀ u v, (u, v) ∈ E₁ → (∀ v', (u, v') ∈ E₁ → v' = v) ∨ (∀ u', (u', v) ∈ E₁ → u' = u)) →
          (u₁, v₁) ∈ E₁ → (∀ v', (u₁, v') ∈ E₁ → v' = v₁) →
          (bipCount ν E₁ : ℝ) ≤
            A ^ (Fintype.card U₁ + Fintype.card V₁) * ((ν.card : ℝ) / A ^ 2) ^ bipComps E₁ := by
        intro ν U₁ V₁ _ _ E₁ u₁ v₁ hrow₁ hcol₁ hm₁ hU₁ hV₁ hstar₁ h0₁ hu₁_deg1
        let S : Finset U₁ := Finset.univ.filter (fun u => (u, v₁) ∈ E₁)
        have hS : ∀ u, u ∈ S ↔ (u, v₁) ∈ E₁ := fun u => by simp [S]
        have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u₁, (hS u₁).mpr h0₁⟩
        have hS_deg1 : ∀ u ∈ S, ∀ v', (u, v') ∈ E₁ → v' = v₁ := by
          intro u hu v' huv'
          rcases hstar₁ u v₁ ((hS u).mp hu) with h1 | h2
          · exact h1 v' huv'
          · rw [(h2 u₁ h0₁).symm] at huv'; exact hu₁_deg1 v' huv'
        let U' := {u : U₁ // u ∉ S}
        let V' := {v : V₁ // v ≠ v₁}
        let E' : Finset (U' × V') := Finset.univ.filter (fun p => (p.1.val, p.2.val) ∈ E₁)
        have hU'_deg : ∀ u : U', ∃ v : V', (u, v) ∈ E' := by
          intro ⟨u, hu⟩
          obtain ⟨v, huv⟩ := hU₁ u
          have hv : v ≠ v₁ := fun heq => hu ((hS u).mpr (heq ▸ huv))
          exact ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        have hV'_deg : ∀ v : V', ∃ u : U', (u, v) ∈ E' := by
          intro ⟨v, hv⟩
          obtain ⟨u, huv⟩ := hV₁ v
          have hu : u ∉ S := fun huS => hv (hS_deg1 u huS v huv)
          exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        have hstar' : ∀ u v, (u, v) ∈ E' →
            (∀ v', (u, v') ∈ E' → v' = v) ∨ (∀ u', (u', v) ∈ E' → u' = u) := by
          intro u v huv
          rcases hstar₁ u.val v.val (Finset.mem_filter.mp huv).2 with h1 | h2
          · left; intro v' huv'; exact Subtype.ext (h1 v'.val (Finset.mem_filter.mp huv').2)
          · right; intro u' hu'v; exact Subtype.ext (h2 u'.val (Finset.mem_filter.mp hu'v).2)
        have hcardU : Fintype.card U' + S.card = Fintype.card U₁ := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          have := Finset.card_le_univ S
          omega
        have hcardV : Fintype.card V' + 1 = Fintype.card V₁ := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v₁⟩
          omega
        have hm' : Fintype.card U' + Fintype.card V' < m := by omega
        have hcomp_eq := bipComps_star_peel E₁ v₁ S hS hS_deg1
        have hcount_eq := bipCount_star_peel ν E₁ v₁ S hS hS_deg1
        have hIH :=
          ih (Fintype.card U' + Fintype.card V') hm' ν hrow₁ hcol₁ hA E' rfl hU'_deg hV'_deg hstar'
        have hstar_le := sum_rowLen_pow_le ν hSpos hrow₁ hA
        calc
          (bipCount ν E₁ : ℝ)
              = (∑ r ∈ Finset.range (ν.colLen 0), (ν.rowLen r : ℝ) ^ S.card) *
                (bipCount ν E' : ℝ) := by
                  rw [hcount_eq, Nat.cast_mul, Nat.cast_sum]
                  congr 1; refine Finset.sum_congr rfl fun r _ => by rw [Nat.cast_pow]
          _ ≤ (A ^ (S.card + 1) * ((ν.card : ℝ) / A ^ 2)) *
                (A ^ (Fintype.card U' + Fintype.card V') * ((ν.card : ℝ) / A ^ 2) ^ bipComps E') :=
                  mul_le_mul hstar_le hIH (Nat.cast_nonneg _) (by positivity)
          _ = A ^ (Fintype.card U₁ + Fintype.card V₁) * ((ν.card : ℝ) / A ^ 2) ^ bipComps E₁ := by
                  rw [hcomp_eq, pow_succ', ← hcardU, ← hcardV]
                  have hexp : S.card + 1 + (Fintype.card U' + Fintype.card V') =
                      Fintype.card U' + S.card + (Fintype.card V' + 1) := by omega
                  rw [← hexp, pow_add]
                  ring
      rcases hstar u₀ v₀ h0 with hu₀_deg1 | hv₀_deg1
      · exact hpeel μ E u₀ v₀ hrow hcol hm hU hV hstar h0 hu₀_deg1
      · -- Apply `hpeel` to the transposed graph `(V, U, E.image Prod.swap, μ.transpose)`
        have hrow' : (μ.transpose.rowLen 0 : ℝ) ≤ A := by
          simpa [YoungDiagram.rowLen_transpose] using hcol
        have hcol' : (μ.transpose.colLen 0 : ℝ) ≤ A := by
          simpa [YoungDiagram.colLen_transpose] using hrow
        have hU' : ∀ v : V, ∃ u : U, (v, u) ∈ E.image Prod.swap := fun v => by
          obtain ⟨u, huv⟩ := hV v; exact ⟨u, Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩⟩
        have hV' : ∀ u : U, ∃ v : V, (v, u) ∈ E.image Prod.swap := fun u => by
          obtain ⟨v, huv⟩ := hU u; exact ⟨v, Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩⟩
        have hstar' : ∀ v u, (v, u) ∈ E.image Prod.swap →
            (∀ u', (v, u') ∈ E.image Prod.swap → u' = u) ∨
            (∀ v', (v', u) ∈ E.image Prod.swap → v' = v) := by
          intro v u hvu
          obtain ⟨⟨u', v'⟩, huv', heq⟩ := Finset.mem_image.mp hvu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rcases hstar u' v' huv' with h1 | h2
          · right; intro v₁ hv₁
            obtain ⟨⟨u₂, v₂⟩, h2', heq2⟩ := Finset.mem_image.mp hv₁
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
            exact h1 v₂ h2'
          · left; intro u₁ hu₁
            obtain ⟨⟨u₂, v₂⟩, h2', heq2⟩ := Finset.mem_image.mp hu₁
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
            exact h2 u₂ h2'
        have h0' : (v₀, u₀) ∈ E.image Prod.swap := Finset.mem_image.mpr ⟨(u₀, v₀), h0, rfl⟩
        have hv₀' : ∀ u', (v₀, u') ∈ E.image Prod.swap → u' = u₀ := by
          intro u' hu'
          obtain ⟨⟨u₂, v₂⟩, h2', heq2⟩ := Finset.mem_image.mp hu'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          exact hv₀_deg1 u₂ h2'
        have hres := hpeel μ.transpose (E.image Prod.swap) v₀ u₀ hrow' hcol'
          (by omega) hU' hV' hstar' h0' hv₀'
        rw [bipCount_swap, bipComps_swap, card_transpose, Nat.add_comm (Fintype.card V)] at hres
        exact hres

private lemma bipCount_le_star_forest {U V : Type} [Fintype U] [Fintype V]
    (μ : YoungDiagram) {A : ℝ}
    (hrow : (μ.rowLen 0 : ℝ) ≤ A) (hcol : (μ.colLen 0 : ℝ) ≤ A) (hA : 0 < A)
    (E : Finset (U × V))
    (hU : ∀ u : U, ∃ v : V, (u, v) ∈ E) (hV : ∀ v : V, ∃ u : U, (u, v) ∈ E) :
    (bipCount μ E : ℝ) ≤
      A ^ (Fintype.card U + Fintype.card V) * ((μ.card : ℝ) / A ^ 2) ^ bipComps E := by
  classical
  suffices h : ∀ k, ∀ E : Finset (U × V), E.card = k →
      (∀ u : U, ∃ v : V, (u, v) ∈ E) → (∀ v : V, ∃ u : U, (u, v) ∈ E) →
      (bipCount μ E : ℝ) ≤
        A ^ (Fintype.card U + Fintype.card V) * ((μ.card : ℝ) / A ^ 2) ^ bipComps E from
    h E.card E rfl hU hV
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro E hk hU hV
    by_cases hstar : ∀ u v, (u, v) ∈ E →
        (∀ v', (u, v') ∈ E → v' = v) ∨ (∀ u', (u', v) ∈ E → u' = u)
    · exact bipCount_star_forest_aux _ μ hrow hcol hA E rfl hU hV hstar
    · push Not at hstar
      obtain ⟨u₀, v₀, h0, ⟨v₁, hv₁, hv₁ne⟩, ⟨u₁, hu₁, hu₁ne⟩⟩ := hstar
      let E' := E.erase (u₀, v₀)
      have hsub : E' ⊆ E := Finset.erase_subset _ _
      have hlt : E'.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem h0
      have hU' : ∀ u : U, ∃ v : V, (u, v) ∈ E' := by
        intro u
        by_cases hu : u = u₀
        · subst hu
          exact ⟨v₁, Finset.mem_erase.mpr ⟨fun heq => hv₁ne (Prod.mk.inj heq).2, hv₁⟩⟩
        · obtain ⟨v, huv⟩ := hU u
          exact ⟨v, Finset.mem_erase.mpr ⟨fun heq => hu (Prod.mk.inj heq).1, huv⟩⟩
      have hV' : ∀ v : V, ∃ u : U, (u, v) ∈ E' := by
        intro v
        by_cases hv : v = v₀
        · subst hv
          exact ⟨u₁, Finset.mem_erase.mpr ⟨fun heq => hu₁ne (Prod.mk.inj heq).1, hu₁⟩⟩
        · obtain ⟨u, huv⟩ := hV v
          exact ⟨u, Finset.mem_erase.mpr ⟨fun heq => hv (Prod.mk.inj heq).2, huv⟩⟩
      have hratio_le : (μ.card : ℝ) / A ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hA)]
        have h1 : (μ.card : ℝ) ≤ (μ.rowLen 0 : ℝ) * (μ.colLen 0 : ℝ) := by
          exact_mod_cast card_le_rowLen_mul_colLen μ
        have h2 : (μ.rowLen 0 : ℝ) * (μ.colLen 0 : ℝ) ≤ A * A :=
          mul_le_mul hrow hcol (Nat.cast_nonneg _) (le_of_lt hA)
        linarith [sq A]
      have hratio_nonneg : 0 ≤ (μ.card : ℝ) / A ^ 2 := by positivity
      calc
        (bipCount μ E : ℝ) ≤ (bipCount μ E' : ℝ) := Nat.cast_le.mpr (bipCount_mono μ hsub)
        _ ≤ A ^ (Fintype.card U + Fintype.card V) * ((μ.card : ℝ) / A ^ 2) ^ bipComps E' :=
              ih E'.card hlt E' rfl hU' hV'
        _ ≤ A ^ (Fintype.card U + Fintype.card V) * ((μ.card : ℝ) / A ^ 2) ^ bipComps E := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_of_le_one hratio_nonneg hratio_le (bipComps_anti hsub)

open scoped Classical in
private lemma compatCount_eq_bipCount (μ : YoungDiagram) {l : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin l)) :
    compatCount μ σ₁ σ₂ =
      bipCount μ (Finset.univ.image (fun i : Fin l =>
        (Quotient.mk (Equiv.Perm.SameCycle.setoid σ₁) i,
         Quotient.mk (Equiv.Perm.SameCycle.setoid σ₂) i))) := by
  classical
  let q₁ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₁) := Quotient.mk _
  let q₂ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₂) := Quotient.mk _
  let E := Finset.univ.image (fun i : Fin l => (q₁ i, q₂ i))
  unfold compatCount bipCount
  let e :
      {f : Fin l → μ.cells //
        (∀ i, (f (σ₁ i)).val.2 = (f i).val.2) ∧ (∀ i, (f (σ₂ i)).val.1 = (f i).val.1)} ≃
      {p : (Quotient (Equiv.Perm.SameCycle.setoid σ₁) → Fin (μ.rowLen 0)) ×
           (Quotient (Equiv.Perm.SameCycle.setoid σ₂) → Fin (μ.colLen 0)) //
        ∀ e ∈ E, ((p.2 e.2).val, (p.1 e.1).val) ∈ μ} :=
    { toFun := fun ⟨f, hf1, hf2⟩ =>
        ⟨⟨Quotient.lift (fun i => ⟨(f i).val.2,
              lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp (f
                i).property))
                (μ.rowLen_anti 0 _ (Nat.zero_le _))⟩)
            (fun _ _ hij => Fin.ext (sameCycle_of_step (R := fun i j => (f i).val.2 = (f j).val.2)
              ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
              (fun k => (hf1 k).symm) hij)),
          Quotient.lift (fun i => ⟨(f i).val.1,
              lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp (f
                i).property))
                (μ.colLen_anti 0 _ (Nat.zero_le _))⟩)
            (fun _ _ hij => Fin.ext (sameCycle_of_step (R := fun i j => (f i).val.1 = (f j).val.1)
              ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
              (fun k => (hf2 k).symm) hij))⟩,
         fun e he => by
           obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
           exact (YoungDiagram.mem_cells _).mp (f i).property⟩
      invFun := fun ⟨⟨h₁, h₂⟩, hmem⟩ =>
        ⟨fun i => ⟨((h₂ (q₂ i)).val, (h₁ (q₁ i)).val),
            (YoungDiagram.mem_cells _).mpr
              (hmem (q₁ i, q₂ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩,
         fun i => by
           have hq : q₁ (σ₁ i) = q₁ i :=
             Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
           simp [hq],
         fun i => by
           have hq : q₂ (σ₂ i) = q₂ i :=
             Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
           simp [hq]⟩
      left_inv := fun ⟨_, _, _⟩ => by
        apply Subtype.ext; funext i; apply Subtype.ext; exact Prod.ext rfl rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext u; exact Quotient.inductionOn u (fun _ => rfl)
        · funext v; exact Quotient.inductionOn v (fun _ => rfl) }
  exact (Nat.card_eq_fintype_card (α := _)).symm.trans (Nat.card_congr e)

open scoped Classical in
private lemma bipComps_eq_jointOrbits {l : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin l)) :
    bipComps (Finset.univ.image (fun i : Fin l =>
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ₁) i,
       Quotient.mk (Equiv.Perm.SameCycle.setoid σ₂) i))) = jointOrbits σ₁ σ₂ := by
  classical
  let q₁ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₁) := Quotient.mk _
  let q₂ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₂) := Quotient.mk _
  let E := Finset.univ.image (fun i : Fin l => (q₁ i, q₂ i))
  unfold bipComps jointOrbits
  refine Fintype.card_congr ?_
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid σ₂) →
      Quotient (jointOrbitRel σ₁ σ₂) :=
    Sum.elim
      (Quotient.lift (fun i => Quotient.mk _ i)
        (fun _ _ h => Quotient.sound (sameCycle_left_imp_jointOrbitRel h)))
      (Quotient.lift (fun i => Quotient.mk _ i)
        (fun _ _ h => Quotient.sound (sameCycle_right_imp_jointOrbitRel h)))
  have hf : ∀ x y, (bipCompRel E).r x y → f x = f y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with ⟨u, v, huv, rfl, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let g : Fin l → Quotient (bipCompRel E) := fun i => Quotient.mk _ (Sum.inl (q₁ i))
  have hg : ∀ i j, (jointOrbitRel σ₁ σ₂).r i j → g i = g j := by
    intro i j hij
    induction hij with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · have hq : q₁ (σ₁ a) = q₁ a :=
          Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
        simp [g, hq]
      · have hq : q₂ (σ₂ a) = q₂ a :=
          Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
        have h1 : (bipCompRel E).r (Sum.inl (q₁ a)) (Sum.inr (q₂ a)) :=
          Relation.EqvGen.rel _ _ ⟨q₁ a, q₂ a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
            rfl, rfl⟩
        have h2 : (bipCompRel E).r (Sum.inl (q₁ (σ₂ a))) (Sum.inr (q₂ (σ₂ a))) :=
          Relation.EqvGen.rel _ _ ⟨q₁ (σ₂ a), q₂ (σ₂ a), Finset.mem_image.mpr ⟨σ₂ a,
            Finset.mem_univ _, rfl⟩, rfl, rfl⟩
        rw [hq] at h2
        exact Quotient.sound ((bipCompRel E).iseqv.trans h1 ((bipCompRel E).iseqv.symm h2))
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine
    { toFun := Quotient.lift f hf
      invFun := Quotient.lift g hg
      left_inv := fun q => Quotient.inductionOn q fun x => by
        cases x with
        | inl u => exact Quotient.inductionOn u (fun _ => rfl)
        | inr v =>
          exact Quotient.inductionOn v fun i =>
            Quotient.sound (Relation.EqvGen.rel _ _
              ⟨q₁ i, q₂ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl, rfl⟩)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

/-- First inequality of Lemma 2.3 (star-forest bound in terms of cycle counts and joint orbits). -/
theorem compatCount_le_cycle_orbit (μ : YoungDiagram) {l : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin l)) {A : ℝ}
    (hrow : (μ.rowLen 0 : ℝ) ≤ A) (hcol : (μ.colLen 0 : ℝ) ≤ A) (hA : 0 < A) :
    (compatCount μ σ₁ σ₂ : ℝ) ≤
      A ^ (numCycles σ₁ + numCycles σ₂) * ((μ.card : ℝ) / A ^ 2) ^ jointOrbits σ₁ σ₂ := by
  classical
  let q₁ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₁) := Quotient.mk _
  let q₂ : Fin l → Quotient (Equiv.Perm.SameCycle.setoid σ₂) := Quotient.mk _
  let E := Finset.univ.image (fun i : Fin l => (q₁ i, q₂ i))
  have hU : ∀ u, ∃ v, (u, v) ∈ E := fun u =>
    Quotient.inductionOn u fun i => ⟨q₂ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hV : ∀ v, ∃ u, (u, v) ∈ E := fun v =>
    Quotient.inductionOn v fun i => ⟨q₁ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  rw [compatCount_eq_bipCount μ σ₁ σ₂, ← bipComps_eq_jointOrbits σ₁ σ₂]
  exact bipCount_le_star_forest μ hrow hcol hA E hU hV

/-- Lemma 2.3 (Star-forest bound): for `max (μ.rowLen 0) (μ.colLen 0) ≤ A ≤ μ.card` with `0 < A`,
`(compatCount μ σ₁ σ₂ : ℝ) ≤ A ^ |σ₁ * σ₂| * (μ.card : ℝ) ^ (l - |σ₁ * σ₂|) * A ^ (-excessO σ₁
  σ₂)`. -/
theorem star_forest_bound (μ : YoungDiagram) {l : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin l)) {A : ℝ}
    (hmax : (max (μ.rowLen 0) (μ.colLen 0) : ℝ) ≤ A)
    (hAn : A ≤ (μ.card : ℝ)) (hA : 0 < A) :
    (compatCount μ σ₁ σ₂ : ℝ) ≤
      A ^ permLength (σ₁ * σ₂) * (μ.card : ℝ) ^ (l - permLength (σ₁ * σ₂)) *
        A ^ (-(excessO σ₁ σ₂ : ℤ)) := by
  classical
  have hrow : (μ.rowLen 0 : ℝ) ≤ A := le_trans (by exact_mod_cast le_max_left _ _) hmax
  have hcol : (μ.colLen 0 : ℝ) ≤ A := le_trans (by exact_mod_cast le_max_right _ _) hmax
  refine le_trans (compatCount_le_cycle_orbit μ σ₁ σ₂ hrow hcol hA) ?_
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hle_mul : jointOrbits σ₁ σ₂ ≤ numCycles (σ₁ * σ₂) := jointOrbits_le_numCycles_mul σ₁ σ₂
  have hnc_le : numCycles (σ₁ * σ₂) ≤ l := by simpa using numCycles_le_card (σ₁ * σ₂)
  have hsub : l - permLength (σ₁ * σ₂) = numCycles (σ₁ * σ₂) := by
    unfold permLength; simp only [Fintype.card_fin]; omega
  have hsum_le : numCycles σ₁ + numCycles σ₂ ≤ l + jointOrbits σ₁ σ₂ := by
    simpa using numCycles_add_numCycles_le σ₁ σ₂
  let δ : ℕ := numCycles (σ₁ * σ₂) - jointOrbits σ₁ σ₂
  have hratio : 1 ≤ ((μ.card : ℝ) / A) ^ δ :=
    one_le_pow₀ ((one_le_div hA).mpr hAn)
  have hmul : A ^ (numCycles σ₁ + numCycles σ₂) * ((μ.card : ℝ) / A ^ 2) ^ jointOrbits σ₁ σ₂ *
      ((μ.card : ℝ) / A) ^ δ =
      A ^ permLength (σ₁ * σ₂) * (μ.card : ℝ) ^ (l - permLength (σ₁ * σ₂)) *
        A ^ (-(excessO σ₁ σ₂ : ℤ)) := by
    rw [hsub]
    have hδ : jointOrbits σ₁ σ₂ + δ = numCycles (σ₁ * σ₂) := Nat.add_sub_of_le hle_mul
    have hexp : ((numCycles σ₁ + numCycles σ₂ : ℕ) : ℤ) - ((2 * jointOrbits σ₁ σ₂ : ℕ) : ℤ) - (δ :
      ℤ) =
        (permLength (σ₁ * σ₂) : ℤ) - (excessO σ₁ σ₂ : ℤ) := by
      unfold permLength excessO
      simp only [Fintype.card_fin]
      omega
    rw [div_pow, div_pow, ← pow_mul]
    calc
      A ^ (numCycles σ₁ + numCycles σ₂) *
          ((μ.card : ℝ) ^ jointOrbits σ₁ σ₂ / A ^ (2 * jointOrbits σ₁ σ₂)) *
          ((μ.card : ℝ) ^ δ / A ^ δ)
          = (μ.card : ℝ) ^ (jointOrbits σ₁ σ₂ + δ) *
              (A ^ ((numCycles σ₁ + numCycles σ₂ : ℕ) : ℤ) *
               A ^ (-((2 * jointOrbits σ₁ σ₂ : ℕ) : ℤ)) *
               A ^ (-(δ : ℤ))) := by
            simp only [zpow_neg, zpow_natCast]
            field_simp [hA0]
            rw [pow_add]
      _ = (μ.card : ℝ) ^ numCycles (σ₁ * σ₂) *
            A ^ (((numCycles σ₁ + numCycles σ₂ : ℕ) : ℤ) - ((2 * jointOrbits σ₁ σ₂ : ℕ) : ℤ) - (δ
              : ℤ)) := by
            rw [hδ, ← zpow_add₀ hA0, ← zpow_add₀ hA0]
            congr 2
      _ = (μ.card : ℝ) ^ numCycles (σ₁ * σ₂) *
            A ^ ((permLength (σ₁ * σ₂) : ℤ) - (excessO σ₁ σ₂ : ℤ)) := by
            rw [hexp]
      _ = A ^ permLength (σ₁ * σ₂) * (μ.card : ℝ) ^ numCycles (σ₁ * σ₂) *
            A ^ (-(excessO σ₁ σ₂ : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ hA0, zpow_natCast]
            ring
  rw [← hmul]
  exact le_mul_of_one_le_right (by positivity) hratio

end StarForest

section CatalanGeodesics

/-- Geodesic set `G(γ) = {τ | |γ * τ⁻¹| + |τ| = |γ|}`. -/
@[expose] noncomputable def geodesicSet {α : Type*} [Fintype α] [DecidableEq α]
    (γ : Equiv.Perm α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun τ => permLength (γ * τ⁻¹) + permLength τ = permLength γ

lemma mem_geodesicSet {α : Type*} [Fintype α] [DecidableEq α] {γ τ : Equiv.Perm α} :
    τ ∈ geodesicSet γ ↔ permLength (γ * τ⁻¹) + permLength τ = permLength γ := by
  classical
  simp [geodesicSet]

lemma mem_geodesicSet_iff_inv_mul {α : Type*} [Fintype α] [DecidableEq α] {γ τ : Equiv.Perm α} :
    τ ∈ geodesicSet γ ↔ permLength (τ⁻¹ * γ) + permLength τ = permLength γ := by
  classical
  rw [mem_geodesicSet, permLength_mul_comm]

private lemma permLength_le_mul_inv_add {α : Type*} [Fintype α]
    (σ τ : Equiv.Perm α) : permLength σ ≤ permLength (σ * τ⁻¹) + permLength τ := by
  classical
  conv_lhs => rw [← inv_mul_cancel_right σ τ]
  exact permLength_mul_le (σ * τ⁻¹) τ

/-- Claim 1 of Lemma 2.5: every `τ ∈ geodesicSet γ` preserves every cycle of `γ`. -/
theorem geodesic_preserves_cycles {α : Type*} [Fintype α] [DecidableEq α]
    {γ τ : Equiv.Perm α} (hτ : τ ∈ geodesicSet γ) :
    ∀ x, γ.SameCycle x (τ x) := by
  classical
  suffices h : ∀ k, ∀ (γ τ : Equiv.Perm α), permLength τ = k → τ ∈ geodesicSet γ →
      ∀ x, γ.SameCycle x (τ x) from h (permLength τ) γ τ rfl hτ
  intro k
  induction k with
  | zero =>
    intro γ τ h0 _ x
    rw [(permLength_eq_zero_iff τ).mp h0, Equiv.Perm.one_apply]
  | succ k ih =>
    intro γ τ hk hgeo x
    rw [mem_geodesicSet] at hgeo
    have hne : τ ≠ 1 := fun h1 => by simp [h1, permLength_one] at hk
    have hex : ∃ a, τ a ≠ a := by
      by_contra hall; push Not at hall; exact hne (Equiv.Perm.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hτ_sc : τ.SameCycle a (τ a) :=
      Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have hdec := permLength_mul_swap_of_sameCycle hτ_sc ha.symm
    have hτ'_len : permLength (τ * Equiv.swap a (τ a)) = k := by omega
    have hprod : γ * τ⁻¹ = (γ * Equiv.swap a (τ a)) * (τ * Equiv.swap a (τ a))⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    have hγt_le : permLength (γ * Equiv.swap a (τ a)) ≤
        permLength ((γ * Equiv.swap a (τ a)) * (τ * Equiv.swap a (τ a))⁻¹) +
          permLength (τ * Equiv.swap a (τ a)) :=
      permLength_le_mul_inv_add (γ * Equiv.swap a (τ a)) (τ * Equiv.swap a (τ a))
    have hγ_le : permLength γ ≤ permLength (γ * Equiv.swap a (τ a)) + 1 := by
      have heq : γ = (γ * Equiv.swap a (τ a)) * Equiv.swap a (τ a) := by simp [mul_assoc]
      conv_lhs => rw [heq]
      exact permLength_mul_swap_le (γ * Equiv.swap a (τ a)) a (τ a)
    have hγt_eq : permLength (γ * Equiv.swap a (τ a)) + 1 = permLength γ := by
      rw [hprod] at hgeo; omega
    have hτ'_geo : τ * Equiv.swap a (τ a) ∈ geodesicSet (γ * Equiv.swap a (τ a)) := by
      rw [mem_geodesicSet]; rw [hprod] at hgeo; omega
    have hγ_sc : γ.SameCycle a (τ a) := by
      by_contra hnot
      have := permLength_mul_swap_of_not_sameCycle hnot
      omega
    have hγ_t : ∀ z, γ.SameCycle z (Equiv.swap a (τ a) z) := by
      intro z
      by_cases hza : z = a
      · subst hza; simpa using hγ_sc
      · by_cases hzb : z = τ a
        · subst hzb; simpa using hγ_sc.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
    have hγt_to_γ : ∀ u v, (γ * Equiv.swap a (τ a)).SameCycle u v → γ.SameCycle u v := fun u v huv
      =>
      sameCycle_of_step (σ := γ * Equiv.swap a (τ a)) (R := γ.SameCycle)
        (Equiv.Perm.SameCycle.equivalence γ)
        (fun z => (hγ_t z).trans (by
          rw [Equiv.Perm.mul_apply]
          exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)) huv
    have hstep := ih (γ * Equiv.swap a (τ a)) (τ * Equiv.swap a (τ a)) hτ'_len hτ'_geo (Equiv.swap
      a (τ a) x)
    have hτx : (τ * Equiv.swap a (τ a)) (Equiv.swap a (τ a) x) = τ x := by simp
      [Equiv.Perm.mul_apply]
    rw [hτx] at hstep
    exact (hγ_t x).trans (hγt_to_γ _ _ hstep)

lemma card_geodesic_equiv_conj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (γ : Equiv.Perm α) :
    (geodesicSet (e.permCongr γ)).card = (geodesicSet γ).card := by
  classical
  refine Finset.card_bij (fun τ _ => e.symm.permCongr τ) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_geodesicSet] at hτ ⊢
    have hmul : γ * (e.symm.permCongr τ)⁻¹ = e.symm.permCongr (e.permCongr γ * τ⁻¹) := by
      rw [permCongr_mul, permCongr_inv]
      congr 1
      ext x
      simp [Equiv.permCongr_apply]
    rw [hmul, permLength_equiv_conj, permLength_equiv_conj, ← permLength_equiv_conj e γ]
    exact hτ
  · intro τ₁ _ τ₂ _ h
    exact e.symm.permCongr.injective h
  · intro τ hτ
    refine ⟨e.permCongr τ, ?_, ?_⟩
    · rw [mem_geodesicSet] at hτ ⊢
      have hmul : e.permCongr γ * (e.permCongr τ)⁻¹ = e.permCongr (γ * τ⁻¹) := by
        rw [permCongr_mul, permCongr_inv]
      rw [hmul, permLength_equiv_conj, permLength_equiv_conj, permLength_equiv_conj]
      exact hτ
    · ext x
      simp [Equiv.permCongr_apply]

/-- Claim 2 of Lemma 2.5: factorization of `geodesicSet γ` across any `γ`-invariant predicate `p`.
-/
theorem card_geodesic_subtypePerm_mul {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p] {γ : Equiv.Perm α} (hp : ∀ x, p (γ x) ↔ p x) :
    (geodesicSet γ).card =
      (geodesicSet (γ.subtypePerm hp)).card *
        (geodesicSet (γ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x)))).card := by
  classical
  let hnp : ∀ x, (fun y => ¬ p y) (γ x) ↔ (fun y => ¬ p y) x := fun x => not_congr (hp x)
  let γ₁ := γ.subtypePerm hp
  let γ₂ := γ.subtypePerm (p := fun y => ¬ p y) hnp
  have hsc_p : ∀ {x y : α}, γ.SameCycle x y → (p x ↔ p y) := fun hxy =>
    sameCycle_of_step (R := fun x y => p x ↔ p y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => (hp z).symm) hxy
  rw [← Finset.card_product]
  refine Finset.card_bij (fun τ hτ =>
    let hτp : ∀ x, p (τ x) ↔ p x := fun x => (hsc_p (geodesic_preserves_cycles hτ x)).symm
    (τ.subtypePerm hτp, τ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hτp x)))) ?_ ?_ ?_
  · intro τ hτ
    dsimp only
    have hτp : ∀ x, p (τ x) ↔ p x := fun x => (hsc_p (geodesic_preserves_cycles hτ x)).symm
    have hτnp : ∀ x, (fun y => ¬ p y) (τ x) ↔ (fun y => ¬ p y) x := fun x => not_congr (hτp x)
    have hmul_p : ∀ x, p ((γ * τ⁻¹) x) ↔ p x := fun x => by
      rw [Equiv.Perm.mul_apply, hp]
      simpa using (hτp (τ⁻¹ x)).symm
    have hγ_split := permLength_subtypePerm_add hp
    have hτ_split := permLength_subtypePerm_add hτp
    have hmul_split := permLength_subtypePerm_add hmul_p
    have hsub1 : (γ * τ⁻¹).subtypePerm hmul_p = γ₁ * (τ.subtypePerm hτp)⁻¹ := by ext x; rfl
    have hsub2 : (γ * τ⁻¹).subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hmul_p x)) =
        γ₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹ := by ext x; rfl
    rw [hsub1, hsub2] at hmul_split
    have hle1 : permLength γ₁ ≤ permLength (γ₁ * (τ.subtypePerm hτp)⁻¹) + permLength
      (τ.subtypePerm hτp) :=
      permLength_le_mul_inv_add γ₁ (τ.subtypePerm hτp)
    have hle2 : permLength γ₂ ≤ permLength (γ₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) :=
      permLength_le_mul_inv_add γ₂ (τ.subtypePerm (p := fun y => ¬ p y) hτnp)
    rw [mem_geodesicSet] at hτ
    rw [Finset.mem_product, mem_geodesicSet, mem_geodesicSet]
    dsimp only
    change permLength (γ₁ * (τ.subtypePerm hτp)⁻¹) + permLength (τ.subtypePerm hτp) = permLength
      γ₁ ∧
      permLength (γ₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) = permLength γ₂
    have hγ_s : permLength γ = permLength γ₁ + permLength γ₂ := hγ_split
    have hτ_s : permLength τ = permLength (τ.subtypePerm hτp) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) := hτ_split
    omega
  · intro τ₁ _ τ₂ _ heq
    dsimp only at heq
    obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
    ext x
    by_cases hx : p x
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun heq1 ⟨x, hx⟩)
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun heq2 ⟨x, hx⟩)
  · rintro ⟨τ₁, τ₂⟩ hmem
    rw [Finset.mem_product, mem_geodesicSet, mem_geodesicSet] at hmem
    dsimp only at hmem
    obtain ⟨hgeo1, hgeo2⟩ := hmem
    change permLength (γ₁ * τ₁⁻¹) + permLength τ₁ = permLength γ₁ at hgeo1
    change permLength (γ₂ * τ₂⁻¹) + permLength τ₂ = permLength γ₂ at hgeo2
    let e := Equiv.sumCompl p
    let τ : Equiv.Perm α := e.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)
    have hτp : ∀ x, p (τ x) ↔ p x := by
      intro x
      by_cases hx : p x
      · have h1 : τ x = (τ₁ ⟨x, hx⟩).val := by
          simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos hx]
        rw [h1]
        exact ⟨fun _ => hx, fun _ => (τ₁ ⟨x, hx⟩).property⟩
      · have h1 : τ x = (τ₂ ⟨x, hx⟩).val := by
          simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg hx]
        rw [h1]
        exact ⟨fun h => absurd h (τ₂ ⟨x, hx⟩).property, fun h => absurd h hx⟩
    have hsub1 : τ.subtypePerm hτp = τ₁ := by
      ext ⟨x, hx⟩
      simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    have hsub2 : τ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hτp x)) = τ₂ := by
      ext ⟨x, hx⟩
      simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg hx]
    have hmul_p : ∀ x, p ((γ * τ⁻¹) x) ↔ p x := fun x => by
      rw [Equiv.Perm.mul_apply, hp]
      simpa using (hτp (τ⁻¹ x)).symm
    have hτ_mem : τ ∈ geodesicSet γ := by
      rw [mem_geodesicSet]
      have hγ_split : permLength γ = permLength γ₁ + permLength γ₂ := permLength_subtypePerm_add hp
      have hτ_split := permLength_subtypePerm_add hτp
      have hmul_split := permLength_subtypePerm_add hmul_p
      have hm1 : (γ * τ⁻¹).subtypePerm hmul_p = γ₁ * τ₁⁻¹ := by
        ext ⟨x, hx⟩
        change γ (τ⁻¹ x) = γ (τ₁⁻¹ ⟨x, hx⟩).val
        congr 1; rw [← hsub1]; rfl
      have hm2 : (γ * τ⁻¹).subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hmul_p x)) =
          γ₂ * τ₂⁻¹ := by
        ext ⟨x, hx⟩
        change γ (τ⁻¹ x) = γ (τ₂⁻¹ ⟨x, hx⟩).val
        congr 1; rw [← hsub2]; rfl
      rw [hsub1, hsub2] at hτ_split
      rw [hm1, hm2] at hmul_split
      omega
    exact ⟨τ, hτ_mem, Prod.ext hsub1 hsub2⟩

/-- Helper: extend a permutation of `Fin m` to `Fin (m + 1)` by fixing `Fin.last m`. -/
private def extendLast {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.viaFintypeEmbedding σ Fin.castSuccEmb

private lemma extendLast_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendLast σ i.castSucc = (σ i).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb i

private lemma extendLast_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    extendLast σ (Fin.last m) = Fin.last m := by
  classical
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma extendLast_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    extendLast (σ * τ) = extendLast σ * extendLast τ := by
  classical
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [extendLast_last]
  · simp [extendLast_castSucc]

private lemma extendLast_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    extendLast σ⁻¹ = (extendLast σ)⁻¹ := by
  classical
  apply eq_inv_of_mul_eq_one_left
  rw [← extendLast_mul, inv_mul_cancel]
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [extendLast_last]
  · simp [extendLast_castSucc]

private lemma permLength_extendLast {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permLength (extendLast σ) = permLength σ := by
  classical
  let p : Fin (m + 1) → Prop := fun x => x ≠ Fin.last m
  have hp : ∀ x, p (extendLast σ x) ↔ p x := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [p, extendLast_last]
    · simp [p, extendLast_castSucc, Fin.castSucc_ne_last]
  rw [permLength_subtypePerm_add hp]
  have h1 : permLength ((extendLast σ).subtypePerm hp) = permLength σ := by
    let e : Fin m ≃ {x : Fin (m + 1) // p x} :=
      { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x => x.val.castPred x.property
        left_inv := fun _ => Fin.castPred_castSucc
        right_inv := fun x => Subtype.ext (Fin.castSucc_castPred x.val x.property) }
    rw [← permLength_equiv_conj e σ]
    congr 1
    ext ⟨x, hx⟩
    have hx' : (e.symm ⟨x, hx⟩).castSucc = x := Fin.castSucc_castPred x hx
    change (extendLast σ x).val = ((σ (e.symm ⟨x, hx⟩)).castSucc : Fin (m + 1)).val
    rw [← extendLast_castSucc, hx']
  have h2 : permLength ((extendLast σ).subtypePerm (p := fun x => ¬ p x)
      (fun x => not_congr (hp x))) = 0 := by
    rw [permLength_eq_zero_iff]
    ext ⟨x, hx⟩
    have hxeq : x = Fin.last m := by simpa [p] using hx
    subst hxeq
    simp [extendLast_last]
  omega

private lemma finRotate_apply_of_lt {n : ℕ} (x : Fin (n + 1)) (hx : x.val < n) :
    finRotate (n + 1) x = ⟨x.val + 1, by omega⟩ := by
  classical
  cases x
  exact finRotate_of_lt hx

private lemma finRotate_apply_val {m : ℕ} (i : Fin m) :
    (finRotate m i).val = if i.val + 1 = m then 0 else i.val + 1 := by
  classical
  cases m with
  | zero => exact isEmptyElim i
  | succ m =>
    by_cases hi : i.val + 1 = m + 1
    · have hlast : i = Fin.last m := Fin.ext (by simp; omega)
      rw [ite_eq_left hi, hlast, finRotate_last]
      rfl
    · have hlt : i.val < m := by omega
      rw [finRotate_apply_of_lt i hlt, ite_eq_right hi]

private lemma finRotate_succ_eq_swap_mul_extendLast {m : ℕ} (hm : 1 ≤ m) :
    finRotate (m + 1) =
      Equiv.swap (0 : Fin (m + 1)) (Fin.last m) * extendLast (finRotate m) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [finRotate_last, Equiv.Perm.mul_apply, extendLast_last, Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, extendLast_castSucc]
    by_cases hi : i = Fin.last m
    · subst hi
      rw [finRotate_last]
      have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      rw [h0, Equiv.swap_apply_left]
      have hlt : (Fin.last m).castSucc.val < m + 1 := by simp
      rw [finRotate_apply_of_lt _ hlt]
      simp [Fin.last]
    · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext
      h))
      have hlt1 : i.castSucc.val < m + 1 := by simp; omega
      rw [finRotate_apply_of_lt i hlt, finRotate_apply_of_lt i.castSucc hlt1]
      have hne0 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)).castSucc ≠ (0 : Fin (m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hnel : (⟨i.val + 1, by omega⟩ : Fin (m + 1)).castSucc ≠ Fin.last (m + 1) :=
        Fin.castSucc_ne_last _
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hnel]
      rfl

private lemma sameCycle_finRotate (m : ℕ) (x y : Fin m) : (finRotate m).SameCycle x y := by
  classical
  cases m with
  | zero => exact isEmptyElim x
  | succ m =>
    have h0 : ∀ z : Fin (m + 1), (finRotate (m + 1)).SameCycle 0 z := by
      intro ⟨z, hz⟩
      induction z with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ z ih =>
        have hstep : finRotate (m + 1) ⟨z, Nat.lt_of_succ_lt hz⟩ = ⟨z + 1, hz⟩ :=
          finRotate_of_lt (by omega)
        exact (ih (Nat.lt_of_succ_lt hz)).trans
          (by rw [← hstep]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    exact (h0 x).symm.trans (h0 y)

private lemma permLength_finRotate (m : ℕ) : permLength (finRotate m) = m - 1 := by
  classical
  cases m with
  | zero =>
    unfold permLength numCycles
    have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (finRotate 0))) :=
      ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
    simp
  | succ m =>
    have hnc : numCycles (finRotate (m + 1)) = 1 := by
      unfold numCycles
      have : Unique (Quotient (Equiv.Perm.SameCycle.setoid (finRotate (m + 1)))) :=
        { default := Quotient.mk _ 0
          uniq := fun q => Quotient.inductionOn q fun x =>
            Quotient.sound (sameCycle_finRotate (m + 1) x 0) }
      exact Fintype.card_unique
    unfold permLength
    simp [hnc]

private lemma inv_mul_swap_mul {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (a b : α) :
    τ⁻¹ * Equiv.swap a b * τ = Equiv.swap (τ⁻¹ a) (τ⁻¹ b) := by
  classical
  ext y
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hya : τ y = a
  · have hy : y = τ⁻¹ a := by rw [← hya, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hya, hy, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hyb : τ y = b
    · have hy : y = τ⁻¹ b := by rw [← hyb, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [hyb, hy, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hne1 : y ≠ τ⁻¹ a := fun h => hya (by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      have hne2 : y ≠ τ⁻¹ b := fun h => hyb (by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Helper: restrict a permutation of `Fin (m + 1)` fixing `Fin.last m` to `Fin m`. -/
private noncomputable def restrictLast {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hfix : τ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun i : Fin m => (τ i.castSucc).castPred (fun heq =>
      Fin.castSucc_ne_last i (τ.injective (heq.trans hfix.symm))))
    ⟨fun i j hij => by
       have := congrArg Fin.castSucc hij
       rw [Fin.castSucc_castPred, Fin.castSucc_castPred] at this
       exact Fin.castSucc_injective _ (τ.injective this),
     fun j => by
       have hne : τ⁻¹ j.castSucc ≠ Fin.last m := fun heq =>
         Fin.castSucc_ne_last j (by
           rw [← Equiv.apply_symm_apply τ j.castSucc, ← Equiv.Perm.inv_def, heq, hfix])
       refine ⟨(τ⁻¹ j.castSucc).castPred hne, ?_⟩
       apply Fin.castSucc_injective
       rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.Perm.inv_def]
       exact Equiv.apply_symm_apply τ j.castSucc⟩

private lemma extendLast_restrictLast {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hfix : τ (Fin.last m) = Fin.last m) :
    extendLast (restrictLast τ hfix) = τ := by
  classical
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [extendLast_last, hfix]
  · rw [extendLast_castSucc]
    have hne : τ i.castSucc ≠ Fin.last m := fun heq =>
      Fin.castSucc_ne_last i (τ.injective (heq.trans hfix.symm))
    exact congrArg Fin.val (Fin.castSucc_castPred (τ i.castSucc) hne)

private lemma restrictLast_extendLast {m : ℕ} (τ' : Equiv.Perm (Fin m)) :
    restrictLast (extendLast τ') (extendLast_last τ') = τ' := by
  classical
  ext i
  have h1 : ((restrictLast (extendLast τ') (extendLast_last τ') i).castSucc) = (τ' i).castSucc := by
    rw [← extendLast_castSucc, extendLast_restrictLast, extendLast_castSucc]
  exact congrArg Fin.val (Fin.castSucc_injective m h1)

/-- Case `k = last` of Lemma 2.5: geodesics of `finRotate (m + 1)` fixing `Fin.last m` biject with
geodesics of `finRotate m`. -/
private lemma card_geodesic_finRotate_fix_last (m : ℕ) :
    ((geodesicSet (finRotate (m + 1))).filter (fun τ => τ (Fin.last m) = Fin.last m)).card =
      (geodesicSet (finRotate m)).card := by
  classical
  cases m with
  | zero =>
    have h1 : ((geodesicSet (finRotate 1)).filter (fun τ => τ (Fin.last 0) = Fin.last 0)) = {1} :=
      by
      ext τ
      have hτ : τ = 1 := Subsingleton.elim τ 1
      subst hτ
      simp [mem_geodesicSet, permLength_one]
    have h2 : geodesicSet (finRotate 0) = {1} := by
      ext τ
      have hτ : τ = 1 := Subsingleton.elim τ 1
      subst hτ
      simp [mem_geodesicSet, permLength_one]
    rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
  | succ m =>
    have hrot := finRotate_succ_eq_swap_mul_extendLast (Nat.succ_pos m)
    have hlen_rel : ∀ (τ' : Equiv.Perm (Fin (m + 1))),
        permLength ((extendLast τ')⁻¹ * finRotate (m + 2)) =
          permLength (τ'⁻¹ * finRotate (m + 1)) + 1 := by
      intro τ'
      let τ := extendLast τ'
      have hfix : τ (Fin.last (m + 1)) = Fin.last (m + 1) := extendLast_last τ'
      have hinv_last : τ⁻¹ (Fin.last (m + 1)) = Fin.last (m + 1) := by
        rw [← extendLast_inv, extendLast_last]
      have hconj : τ⁻¹ * finRotate (m + 2) =
          Equiv.swap (τ⁻¹ 0) (Fin.last (m + 1)) * extendLast (τ'⁻¹ * finRotate (m + 1)) := by
        calc
          τ⁻¹ * finRotate (m + 2)
              = (τ⁻¹ * Equiv.swap 0 (Fin.last (m + 1)) * τ) *
                  (τ⁻¹ * extendLast (finRotate (m + 1))) := by rw [hrot]; group
          _ = Equiv.swap (τ⁻¹ 0) (Fin.last (m + 1)) * extendLast (τ'⁻¹ * finRotate (m + 1)) := by
                rw [inv_mul_swap_mul, hinv_last, extendLast_mul, extendLast_inv]
      have hnot_sc : ¬ (extendLast (τ'⁻¹ * finRotate (m + 1))).SameCycle (τ⁻¹ 0) (Fin.last (m +
        1)) := by
        intro hsc
        have heq := hsc.eq_of_right (extendLast_last _)
        have h0 : (0 : Fin (m + 2)) = Fin.last (m + 1) := by
          have := congrArg τ heq
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hfix] at this
          exact this
        have hval := congrArg Fin.val h0
        simp at hval
      rw [hconj, permLength_swap_mul_of_not_sameCycle hnot_sc, permLength_extendLast]
    refine Finset.card_bij (fun τ hτ => restrictLast τ (Finset.mem_filter.mp hτ).2) ?_ ?_ ?_
    · intro τ hτ
      have hfix : τ (Fin.last (m + 1)) = Fin.last (m + 1) := (Finset.mem_filter.mp hτ).2
      have hgeo : τ ∈ geodesicSet (finRotate (m + 2)) := (Finset.mem_filter.mp hτ).1
      rw [mem_geodesicSet_iff_inv_mul] at hgeo ⊢
      rw [← extendLast_restrictLast τ hfix, hlen_rel, permLength_extendLast, permLength_finRotate]
        at hgeo
      rw [permLength_finRotate]
      omega
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [← extendLast_restrictLast τ₁ (Finset.mem_filter.mp hτ₁).2,
        ← extendLast_restrictLast τ₂ (Finset.mem_filter.mp hτ₂).2, heq]
    · intro τ' hτ'
      refine ⟨extendLast τ', ?_, restrictLast_extendLast τ'⟩
      rw [Finset.mem_filter, mem_geodesicSet_iff_inv_mul]
      rw [mem_geodesicSet_iff_inv_mul] at hτ'
      refine ⟨?_, extendLast_last τ'⟩
      rw [hlen_rel, permLength_extendLast, permLength_finRotate]
      rw [permLength_finRotate] at hτ'
      omega

private def splitRotate {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap k (Fin.last n) * finRotate (n + 1)

private def splitRotateLeft {n : ℕ} (k x : Fin (n + 1)) : Prop :=
  x.val < k.val ∨ x = Fin.last n

private theorem splitRotate_apply {n : ℕ} (k : Fin (n + 1)) :
    let last := Fin.last n
    ∀ x : Fin (n + 1),
      splitRotate k x = if hx : x = last then (if k.val = 0 then last else ⟨0, Nat.succ_pos n⟩)
    else if _h1 : x.val + 1 = k.val then last
    else if _h2 : x.val + 1 = n then k
    else ⟨x.val + 1, by
      have hxn : x.val < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => hx (Fin.ext h))
      omega⟩ := by
  let last := Fin.last n
  let α := splitRotate k
  have hα_apply : ∀ x : Fin (n + 1),
      α x = if hx : x = last then (if k.val = 0 then last else ⟨0, Nat.succ_pos n⟩)
            else if _h1 : x.val + 1 = k.val then last
            else if _h2 : x.val + 1 = n then k
            else ⟨x.val + 1, by
              have hxn : x.val < n :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => hx (Fin.ext h))
              omega⟩ := by
    intro x
    change Equiv.swap k last (finRotate (n + 1) x) = _
    by_cases hx : x = last
    · subst hx
      rw [dite_eq_left rfl, finRotate_last]
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        rw [ite_eq_left hk0, hk_eq, Equiv.swap_apply_left]
      · have hk_ne : (0 : Fin (n + 1)) ≠ k := fun h => hk0 (congrArg Fin.val h).symm
        have h0_ne : (0 : Fin (n + 1)) ≠ last := fun h => by
          have := congrArg Fin.val h; simp [last] at this; omega
        rw [ite_eq_right hk0, Equiv.swap_apply_of_ne_of_ne hk_ne h0_ne]
        rfl
    · have hxn : x.val < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => hx (Fin.ext h))
      rw [dite_eq_right hx, finRotate_apply_of_lt x hxn]
      by_cases h1 : x.val + 1 = k.val
      · have heq : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext h1
        rw [dite_eq_left h1, heq, Equiv.swap_apply_left]
      · rw [dite_eq_right h1]
        by_cases h2 : x.val + 1 = n
        · have heq : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) = last := Fin.ext h2
          rw [dite_eq_left h2, heq, Equiv.swap_apply_right]
        · have hnek : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ≠ k := fun h => h1 (congrArg Fin.val h)
          have hnel : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ≠ last :=
          fun h => h2 (congrArg Fin.val h)
          rw [dite_eq_right h2, Equiv.swap_apply_of_ne_of_ne hnek hnel]
  exact hα_apply

private theorem splitRotate_preserves_left {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ Fin.last n) :
    ∀ x, splitRotateLeft k (splitRotate k x) ↔ splitRotateLeft k x := by
  intro x
  unfold splitRotateLeft
  rw [splitRotate_apply k x]
  by_cases hx : x = Fin.last n
  · subst hx
    rw [dite_eq_left rfl]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, or_true, iff_true]
      exact Or.inl (Nat.pos_of_ne_zero hk0)
  · have hxn : x.val < n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => hx (Fin.ext h))
    rw [dite_eq_right hx]
    by_cases h1 : x.val + 1 = k.val
    · rw [dite_eq_left h1]
      simp only [or_true, true_iff]
      exact Or.inl (by omega)
    · rw [dite_eq_right h1]
      by_cases h2 : x.val + 1 = n
      · rw [dite_eq_left h2]
        simp only [lt_self_iff_false, hk, or_self, false_iff, not_or]
        exact ⟨by omega, hx⟩
      · rw [dite_eq_right h2]
        have hne : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n :=
          fun h => h2 (congrArg Fin.val h)
        simp only [hne, hx, or_false]
        omega

private theorem card_geodesic_filter_subtypePerm_mul {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → Prop} [DecidablePred p] {α : Equiv.Perm X}
    (hp : ∀ x, p (α x) ↔ p x) (last1 : {x // p x}) :
    ((geodesicSet α).filter (fun τ => τ last1.val = last1.val)).card =
      ((geodesicSet (α.subtypePerm hp)).filter (fun τ => τ last1 = last1)).card *
        (geodesicSet (α.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x)))).card := by
  classical
  let last := last1.val
  let α₁ := α.subtypePerm hp
  let α₂ := α.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x))
  have hsc_p : ∀ {x y}, α.SameCycle x y → (p x ↔ p y) := fun hxy =>
    sameCycle_of_step (R := fun x y => p x ↔ p y)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => (hp z).symm) hxy
  rw [← Finset.card_product]
  refine Finset.card_bij (fun τ hτ =>
    let hgeo : τ ∈ geodesicSet α := (Finset.mem_filter.mp hτ).1
    let hτp : ∀ x, p (τ x) ↔ p x := fun x => (hsc_p (geodesic_preserves_cycles hgeo x)).symm
    (τ.subtypePerm hτp, τ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hτp x)))) ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨hgeo, hfix⟩ := Finset.mem_filter.mp hτ
    dsimp only
    have hτp : ∀ x, p (τ x) ↔ p x := fun x => (hsc_p (geodesic_preserves_cycles hgeo x)).symm
    have hτnp : ∀ x, (fun y => ¬ p y) (τ x) ↔ (fun y => ¬ p y) x := fun x => not_congr (hτp x)
    have hmul_p : ∀ x, p ((α * τ⁻¹) x) ↔ p x := fun x => by
      rw [Equiv.Perm.mul_apply, hp]; simpa using (hτp (τ⁻¹ x)).symm
    have hα_split := permLength_subtypePerm_add hp
    have hτ_split := permLength_subtypePerm_add hτp
    have hmul_split := permLength_subtypePerm_add hmul_p
    have hsub1 : (α * τ⁻¹).subtypePerm hmul_p = α₁ * (τ.subtypePerm hτp)⁻¹ := by ext x; rfl
    have hsub2 : (α * τ⁻¹).subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hmul_p x)) =
        α₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹ := by ext x; rfl
    rw [hsub1, hsub2] at hmul_split
    have hle1 : permLength α₁ ≤
        permLength (α₁ * (τ.subtypePerm hτp)⁻¹) + permLength (τ.subtypePerm hτp) :=
      permLength_le_mul_inv_add α₁ (τ.subtypePerm hτp)
    have hle2 : permLength α₂ ≤ permLength (α₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) :=
      permLength_le_mul_inv_add α₂ (τ.subtypePerm (p := fun y => ¬ p y) hτnp)
    have hgeo' : permLength (α * τ⁻¹) + permLength τ = permLength α :=
      mem_geodesicSet.mp hgeo
    rw [Finset.mem_product, Finset.mem_filter]
    dsimp only
    have hα_s : permLength α = permLength α₁ + permLength α₂ := hα_split
    have hτ_s : permLength τ = permLength (τ.subtypePerm hτp) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) := hτ_split
    refine ⟨⟨mem_geodesicSet.mpr ?_, Subtype.ext hfix⟩, mem_geodesicSet.mpr ?_⟩
    · change permLength (α₁ * (τ.subtypePerm hτp)⁻¹) +
          permLength (τ.subtypePerm hτp) = permLength α₁
      omega
    · change permLength (α₂ * (τ.subtypePerm (p := fun y => ¬ p y) hτnp)⁻¹) +
        permLength (τ.subtypePerm (p := fun y => ¬ p y) hτnp) = permLength α₂
      omega
  · intro τ₁ _ τ₂ _ heq
    dsimp only at heq
    obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
    refine Equiv.Perm.ext fun x => ?_
    by_cases hx : p x
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun heq1 ⟨x, hx⟩)
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun heq2 ⟨x, hx⟩)
  · rintro ⟨τ₁, τ₂⟩ hmem
    rw [Finset.mem_product, Finset.mem_filter, mem_geodesicSet, mem_geodesicSet] at hmem
    dsimp only at hmem
    obtain ⟨⟨hgeo1, hfix1⟩, hgeo2⟩ := hmem
    let e := Equiv.sumCompl p
    let τ : Equiv.Perm X := e.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)
    have hτp : ∀ x, p (τ x) ↔ p x := by
      intro x
      by_cases hx : p x
      · have h1 : τ x = (τ₁ ⟨x, hx⟩).val := by
          simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos hx]
        rw [h1]; exact ⟨fun _ => hx, fun _ => (τ₁ ⟨x, hx⟩).property⟩
      · have h1 : τ x = (τ₂ ⟨x, hx⟩).val := by
          simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg hx]
        rw [h1]; exact ⟨fun h => absurd h (τ₂ ⟨x, hx⟩).property, fun h => absurd h hx⟩
    have hsub1 : τ.subtypePerm hτp = τ₁ := by
      refine Equiv.Perm.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    have hsub2 : τ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hτp x)) = τ₂ := by
      refine Equiv.Perm.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      simp [τ, e, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg hx]
    have hmul_p : ∀ x, p ((α * τ⁻¹) x) ↔ p x := fun x => by
      rw [Equiv.Perm.mul_apply, hp]; simpa using (hτp (τ⁻¹ x)).symm
    have hτ_fix : τ last = last := by
      have h1 : τ last = (τ₁ last1).val := by
        change e (Equiv.Perm.sumCongr τ₁ τ₂ (e.symm last)) = (τ₁ last1).val
        rw [show e.symm last = Sum.inl last1 from Equiv.sumCompl_symm_apply_of_pos last1.property]
        rfl
      rw [h1, hfix1]
    have hτ_geo : τ ∈ geodesicSet α := by
      rw [mem_geodesicSet]
      have hα_split : permLength α = permLength α₁ + permLength α₂ := permLength_subtypePerm_add hp
      have hτ_split := permLength_subtypePerm_add hτp
      have hmul_split := permLength_subtypePerm_add hmul_p
      have hm1 : (α * τ⁻¹).subtypePerm hmul_p = α₁ * τ₁⁻¹ := by
        refine Equiv.Perm.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        change α (τ⁻¹ x) = α (τ₁⁻¹ ⟨x, hx⟩).val
        congr 1; rw [← hsub1]; rfl
      have hm2 : (α * τ⁻¹).subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hmul_p x)) =
          α₂ * τ₂⁻¹ := by
        refine Equiv.Perm.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        change α (τ⁻¹ x) = α (τ₂⁻¹ ⟨x, hx⟩).val
        congr 1; rw [← hsub2]; rfl
      rw [hsub1, hsub2] at hτ_split
      rw [hm1, hm2] at hmul_split
      change permLength (α₁ * τ₁⁻¹) + permLength τ₁ = permLength α₁ at hgeo1
      change permLength (α₂ * τ₂⁻¹) + permLength τ₂ = permLength α₂ at hgeo2
      omega
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτ_geo, hτ_fix⟩, Prod.ext hsub1 hsub2⟩

open scoped Classical in
private theorem geodesic_splitRotate_component_counts {n : ℕ}
    (k : Fin (n + 1)) (hkn : k.val < n)
    (ih : ∀ m < n + 1, (geodesicSet (finRotate m)).card = catalan m) :
    let α := splitRotate k
    let p := splitRotateLeft k
    let hp := splitRotate_preserves_left k (fun h => (Nat.ne_of_lt hkn) (congrArg Fin.val h))
    let α₁ := α.subtypePerm hp
    let α₂ := α.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x))
    let last1 : {x // p x} := ⟨Fin.last n, Or.inr rfl⟩
    ((geodesicSet α₁).filter (fun τ => τ last1 = last1)).card = catalan k.val ∧
      (geodesicSet α₂).card = catalan (n - k.val) := by
  let last := Fin.last n
  let α := splitRotate k
  let p := splitRotateLeft k
  let hp := splitRotate_preserves_left k (fun h => (Nat.ne_of_lt hkn) (congrArg Fin.val h))
  let α₁ := α.subtypePerm hp
  let α₂ := α.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hp x))
  let last1 : {x // p x} := ⟨last, Or.inr rfl⟩
  have hα_apply := splitRotate_apply k
  -- Identify α₁ with finRotate (k.val + 1) sending last1 ↦ Fin.last k.val
  let e₁ : {x : Fin (n + 1) // p x} ≃ Fin (k.val + 1) :=
    { toFun := fun ⟨x, _⟩ =>
        if h : x.val < k.val then ⟨x.val, by omega⟩ else Fin.last k.val
      invFun := fun i =>
        if h : i.val < k.val then ⟨⟨i.val, by omega⟩, Or.inl h⟩ else last1
      left_inv := fun ⟨x, hx⟩ => by
        by_cases h : x.val < k.val
        · simp [h]
        · have hxl : x = last := hx.resolve_left h
          subst hxl; simp [h, last1]
      right_inv := fun i => by
        by_cases h : i.val < k.val
        · simp [h]
        · have hil : i = Fin.last k.val := Fin.ext (by simp; omega)
          subst hil
          have hnot : ¬ last.val < k.val := by simp [last]; omega
          dsimp only
          rw [dite_eq_right h, dite_eq_right hnot] }
  have he₁_last : e₁ last1 = Fin.last k.val := by
    have hnot : ¬ last.val < k.val := by simp [last]; omega
    dsimp only [e₁, last1]
    exact dite_eq_right hnot
  have he₁_conj : e₁.permCongr α₁ = finRotate (k.val + 1) := by
    ext i
    rw [Equiv.permCongr_apply]
    by_cases hi : i.val < k.val
    · have hinv : (e₁.symm i).val = ⟨i.val, by omega⟩ := by
        change (if h : i.val < k.val then
        (⟨⟨i.val, by omega⟩, Or.inl h⟩ : {x // p x}) else last1).val = _
        rw [dite_eq_left hi]
      have hne_last : (e₁.symm i).val ≠ last := by
        rw [hinv]; intro h; have := congrArg Fin.val h; simp [last] at this; omega
      have hαi := hα_apply (e₁.symm i).val
      rw [dite_eq_right hne_last] at hαi
      rw [finRotate_apply_of_lt i hi]
      by_cases hi1 : i.val + 1 = k.val
      · have hαi' : (α₁ (e₁.symm i)).val = last := by
          change α (e₁.symm i).val = last
          rw [hαi, dite_eq_left (by rw [hinv]; exact hi1)]
        have hnot : ¬ (α₁ (e₁.symm i)).val.val < k.val := by rw [hαi']; simp [last]; omega
        change (if h : (α₁ (e₁.symm i)).val.val < k.val then _ else Fin.last k.val).val = _
        rw [dite_eq_right hnot]; simp [hi1]
      · have hne_n : i.val + 1 ≠ n := by omega
        have hαi' : (α₁ (e₁.symm i)).val = ⟨i.val + 1, by omega⟩ := by
          change α (e₁.symm i).val = _
          rw [hαi, dite_eq_right (by rw [hinv]; exact hi1),
          dite_eq_right (by rw [hinv]; exact hne_n)]
          exact Fin.ext (by dsimp only; rw [hinv])
        have hlt' : (α₁ (e₁.symm i)).val.val < k.val := by
          have hv : (α₁ (e₁.symm i)).val.val = i.val + 1 := congrArg Fin.val hαi'
          omega
        change (if h : (α₁ (e₁.symm i)).val.val < k.val then _ else Fin.last k.val).val = _
        rw [dite_eq_left hlt']
        dsimp only
        exact congrArg Fin.val hαi'
    · have hil : i = Fin.last k.val := Fin.ext (by simp; omega)
      subst hil
      have hinv : e₁.symm (Fin.last k.val) = last1 := by
        change (if h : (Fin.last k.val).val < k.val then _ else last1) = last1
        exact dite_eq_right (by simp)
      rw [hinv, finRotate_last]
      have hαl : (α₁ last1).val = if k.val = 0 then last else ⟨0, Nat.succ_pos n⟩ := by
        change α last = _
        rw [hα_apply last, dite_eq_left rfl]
      by_cases hk0 : k.val = 0
      · have hnot : ¬ (α₁ last1).val.val < k.val := by omega
        change (if h : (α₁ last1).val.val < k.val then _ else Fin.last k.val).val = _
        rw [dite_eq_right hnot]; simp [hk0]
      · have hαl0 : (α₁ last1).val.val = 0 := by
          have := congrArg Fin.val hαl
          rw [ite_eq_right hk0] at this
          exact this
        have hlt' : (α₁ last1).val.val < k.val := by omega
        change (if h : (α₁ last1).val.val < k.val then _ else Fin.last k.val).val = _
        rw [dite_eq_left hlt']
        exact hαl0
  have hcard1 : ((geodesicSet α₁).filter (fun τ₁ => τ₁ last1 = last1)).card = catalan k.val := by
    have hbij :
        ((geodesicSet α₁).filter (fun τ₁ => τ₁ last1 = last1)).card =
        ((geodesicSet (finRotate (k.val + 1))).filter
          (fun τ₁ => τ₁ (Fin.last k.val) = Fin.last k.val)).card := by
      refine Finset.card_bij (fun τ₁ _ => e₁.permCongr τ₁) ?_ ?_ ?_
      · intro τ₁ hτ₁
        obtain ⟨hgeo, hfix⟩ := Finset.mem_filter.mp hτ₁
        rw [Finset.mem_filter, mem_geodesicSet]
        rw [mem_geodesicSet] at hgeo
        refine ⟨?_, ?_⟩
        · rw [← he₁_conj, ← permCongr_inv, ← permCongr_mul, permLength_equiv_conj,
            permLength_equiv_conj, permLength_equiv_conj]
          exact hgeo
        · rw [← he₁_last, Equiv.permCongr_apply, e₁.symm_apply_apply, hfix]
      · intro τ₁ _ τ₂ _ h; exact e₁.permCongr.injective h
      · intro τ₁ hτ₁
        obtain ⟨hgeo, hfix⟩ := Finset.mem_filter.mp hτ₁
        refine ⟨e₁.symm.permCongr τ₁, ?_, by ext x; simp [Equiv.permCongr_apply]⟩
        rw [Finset.mem_filter, mem_geodesicSet]
        rw [mem_geodesicSet] at hgeo
        refine ⟨?_, ?_⟩
        · have hm : α₁ * (e₁.symm.permCongr τ₁)⁻¹ =
            e₁.symm.permCongr (finRotate (k.val + 1) * τ₁⁻¹) := by
            rw [permCongr_mul, permCongr_inv, ← he₁_conj]
            congr 1; ext x; simp [Equiv.permCongr_apply]
          rw [hm, permLength_equiv_conj, permLength_equiv_conj,
          ← permLength_equiv_conj e₁ α₁, he₁_conj]
          exact hgeo
        · rw [Equiv.permCongr_apply, Equiv.symm_symm, he₁_last, hfix,
          ← he₁_last, e₁.symm_apply_apply]
    rw [hbij, card_geodesic_finRotate_fix_last, ih k.val (by omega)]
  -- Identify α₂ with finRotate (n - k.val)
  let e₂ : {x : Fin (n + 1) // ¬ p x} ≃ Fin (n - k.val) :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨x.val - k.val, by
          have h1 : ¬ x.val < k.val := fun h => hx (Or.inl h)
          have h2 : x ≠ last := fun h => hx (Or.inr h)
          have h3 : x.val < n :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => h2 (Fin.ext h))
          omega⟩
      invFun := fun i =>
        ⟨⟨i.val + k.val, by omega⟩, by
          intro h
          rcases h with hlt | heq
          · dsimp only at hlt; omega
          · have hval : i.val + k.val = n := by simpa [last] using congrArg Fin.val heq
            have hi := i.isLt
            omega⟩
      left_inv := fun ⟨x, hx⟩ => by
        have h1 : ¬ x.val < k.val := fun h => hx (Or.inl h)
        ext; dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  have he₂_conj : e₂.permCongr α₂ = finRotate (n - k.val) := by
    ext i
    rw [Equiv.permCongr_apply, finRotate_apply_val]
    have hinv : (e₂.symm i).val = ⟨i.val + k.val, by omega⟩ := rfl
    have hne_last : (e₂.symm i).val ≠ last := fun h => (e₂.symm i).property (Or.inr h)
    have hαi := hα_apply (e₂.symm i).val
    rw [dite_eq_right hne_last] at hαi
    have hne_k : (e₂.symm i).val.val + 1 ≠ k.val := by rw [hinv]; dsimp; omega
    rw [dite_eq_right hne_k] at hαi
    by_cases hin : (i.val + k.val) + 1 = n
    · have hαi' : (α₂ (e₂.symm i)).val = k := by
        change α (e₂.symm i).val = k
        rw [hαi, dite_eq_left (by rw [hinv]; exact hin)]
      have hlhs : (e₂ (α₂ (e₂.symm i))).val = 0 := by
        change (α₂ (e₂.symm i)).val.val - k.val = 0
        rw [hαi']; omega
      have hi_eq : i.val + 1 = n - k.val := by omega
      rw [hlhs, ite_eq_left hi_eq]
    · have hαi' : (α₂ (e₂.symm i)).val = ⟨(i.val + k.val) + 1, by omega⟩ := by
        change α (e₂.symm i).val = _
        rw [hαi, dite_eq_right (by rw [hinv]; exact hin)]
        exact Fin.ext (by dsimp only; rw [hinv])
      have hlhs : (e₂ (α₂ (e₂.symm i))).val = i.val + 1 := by
        change (α₂ (e₂.symm i)).val.val - k.val = i.val + 1
        rw [hαi']; dsimp only; omega
      have hi_ne : i.val + 1 ≠ n - k.val := by omega
      rw [hlhs, ite_eq_right hi_ne]
  have hcard2 : (geodesicSet α₂).card = catalan (n - k.val) := by
    rw [← card_geodesic_equiv_conj e₂ α₂, he₂_conj, ih (n - k.val) (by omega)]
  exact ⟨hcard1, hcard2⟩

/-- Exact Catalan count for a single `m`-cycle `finRotate m`. -/
theorem card_geodesic_finRotate (m : ℕ) :
    (geodesicSet (finRotate m)).card = catalan m := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [catalan_zero]
      have h : geodesicSet (finRotate 0) = {1} := by
        ext τ
        have hτ : τ = 1 := Subsingleton.elim τ 1
        subst hτ
        simp [mem_geodesicSet, permLength_one]
      rw [h, Finset.card_singleton]
    | succ n =>
      rw [catalan_succ]
      let last : Fin (n + 1) := Fin.last n
      have hpart : (geodesicSet (finRotate (n + 1))).card =
          ∑ k : Fin (n + 1),
            ((geodesicSet (finRotate (n + 1))).filter (fun τ => τ last = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext τ
          simp
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro τ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = last
      · subst hk
        rw [card_geodesic_finRotate_fix_last n, ih n (Nat.lt_succ_self n)]
        simp [last, catalan_zero]
      · have hkn : k.val < n :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hk (Fin.ext h))
        let α := splitRotate k
        let p := splitRotateLeft k
        have hp := splitRotate_preserves_left k hk
        -- Biject {τ ∈ G(finRotate (n+1)) | τ last = k} with {τ0 ∈ G(α) | τ0 last = last}
        have hlen_α : permLength α + 1 = permLength (finRotate (n + 1)) :=
          permLength_swap_mul_of_sameCycle (sameCycle_finRotate (n + 1) k last) hk
        have hstep_bij :
            ((geodesicSet (finRotate (n + 1))).filter (fun τ => τ last = k)).card =
            ((geodesicSet α).filter (fun τ0 => τ0 last = last)).card := by
          refine Finset.card_bij (fun τ _ => Equiv.swap k last * τ) ?_ ?_ ?_
          · intro τ hτ
            obtain ⟨hgeo, hτlast⟩ := Finset.mem_filter.mp hτ
            rw [Finset.mem_filter, mem_geodesicSet_iff_inv_mul]
            rw [mem_geodesicSet_iff_inv_mul] at hgeo
            have hsc : τ.SameCycle k last := by
              rw [← hτlast]
              exact (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl).symm
            have hlen_τ : permLength (Equiv.swap k last * τ) + 1 = permLength τ :=
              permLength_swap_mul_of_sameCycle hsc hk
            have hmul_eq : (Equiv.swap k last * τ)⁻¹ * α = τ⁻¹ * finRotate (n + 1) := by
              simp [α, splitRotate, last, mul_inv_rev, mul_assoc]
            refine ⟨?_, ?_⟩
            · rw [hmul_eq]; omega
            · simp [Equiv.Perm.mul_apply, hτlast]
          · intro τ₁ _ τ₂ _ h
            exact mul_left_cancel h
          · intro τ0 hτ0
            obtain ⟨hgeo, hfix⟩ := Finset.mem_filter.mp hτ0
            let τ := Equiv.swap k last * τ0
            have hα_not_sc : ¬ α.SameCycle k last := by
              intro hsc
              have hp_eq : p k ↔ p last :=
                sameCycle_of_step (R := fun x y => p x ↔ p y)
                  ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
                  (fun z => (hp z).symm) hsc
              have hpk : p k := hp_eq.mpr (Or.inr rfl)
              rcases hpk with hlt | heq
              · exact lt_irrefl _ hlt
              · exact hk heq
            have hτ0_not_sc : ¬ τ0.SameCycle k last := by
              intro hsc
              have hto_α : ∀ u v, τ0.SameCycle u v → α.SameCycle u v := fun u v huv =>
                sameCycle_of_step (Equiv.Perm.SameCycle.equivalence α)
                  (geodesic_preserves_cycles hgeo) huv
              exact hα_not_sc (hto_α k last hsc)
            have hlen_τ : permLength τ = permLength τ0 + 1 :=
              permLength_swap_mul_of_not_sameCycle hτ0_not_sc
            have hmul_eq : τ⁻¹ * finRotate (n + 1) = τ0⁻¹ * α := by
              simp [τ, α, splitRotate, last, mul_inv_rev, mul_assoc]
            refine ⟨τ, ?_, by simp [τ, ← mul_assoc]⟩
            rw [Finset.mem_filter, mem_geodesicSet_iff_inv_mul]
            rw [mem_geodesicSet_iff_inv_mul] at hgeo
            refine ⟨?_, ?_⟩
            · rw [hmul_eq]; omega
            · simp [τ, Equiv.Perm.mul_apply, hfix]
        let last1 : {x : Fin (n + 1) // p x} := ⟨last, Or.inr rfl⟩
        have hfactor := card_geodesic_filter_subtypePerm_mul (p := p) (α := α) hp last1
        obtain ⟨hcard1, hcard2⟩ := geodesic_splitRotate_component_counts k hkn ih
        rw [hstep_bij, hfactor, hcard1, hcard2]

/-- Any single-cycle permutation on a finite type `α` has `(geodesicSet γ).card = catalan |α|`. -/
theorem card_geodesic_of_single_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {γ : Equiv.Perm α} (hγ : ∀ x y : α, γ.SameCycle x y) :
    (geodesicSet γ).card = catalan (Fintype.card α) := by
  classical
  by_cases hempty : IsEmpty α
  · have hcard : Fintype.card α = 0 := Fintype.card_eq_zero
    rw [hcard, catalan_zero]
    have h : geodesicSet γ = {1} := by
      ext τ
      have hτ : τ = 1 := Subsingleton.elim τ 1
      have hγ1 : γ = 1 := Subsingleton.elim γ 1
      subst hτ; subst hγ1
      simp [mem_geodesicSet, permLength_one]
    rw [h, Finset.card_singleton]
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨x₀⟩ := hempty
    have hex : ∃ k : ℕ, 0 < k ∧ (γ ^ k) x₀ = x₀ :=
      ⟨orderOf γ, orderOf_pos γ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
    obtain ⟨m, hmpos, hm_eq, hm_min⟩ := exists_min_pow_eq hex
    have hinj : Function.Injective (fun i : Fin m => (γ ^ i.val) x₀) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hdiff : (γ ^ (j.val - i.val)) x₀ = x₀ := by
          apply (γ ^ i.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact hij.symm
        exact hm_min (j.val - i.val) (Nat.sub_pos_of_lt hlt) (by omega) hdiff
      · have hdiff : (γ ^ (i.val - j.val)) x₀ = x₀ := by
          apply (γ ^ j.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact hij
        exact hm_min (i.val - j.val) (Nat.sub_pos_of_lt hgt) (by omega) hdiff
    have hmod : ∀ n : ℕ, (γ ^ n) x₀ = (γ ^ (n % m)) x₀ := by
      intro n
      have hq : ∀ q : ℕ, (γ ^ (m * q)) x₀ = x₀ := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
      conv_lhs => rw [← Nat.div_add_mod n m, Nat.add_comm]
      rw [pow_add, Equiv.Perm.mul_apply, hq]
    have hsurj : Function.Surjective (fun i : Fin m => (γ ^ i.val) x₀) := by
      intro y
      obtain ⟨k, rfl⟩ := (hγ x₀ y).exists_nat_pow_eq
      exact ⟨⟨k % m, Nat.mod_lt k hmpos⟩, (hmod k).symm⟩
    let e : Fin m ≃ α := Equiv.ofBijective (fun i : Fin m => (γ ^ i.val) x₀) ⟨hinj, hsurj⟩
    have hcard : Fintype.card α = m := by simpa using (Fintype.card_congr e).symm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
    have hconj : e.permCongr (finRotate (m' + 1)) = γ := by
      ext y
      obtain ⟨i, rfl⟩ := e.surjective y
      rw [Equiv.permCongr_apply, e.symm_apply_apply]
      change (γ ^ (finRotate (m' + 1) i).val) x₀ = γ ((γ ^ i.val) x₀)
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      by_cases hi : i = Fin.last m'
      · subst hi
        rw [finRotate_last]
        simpa [Fin.last] using hm_eq.symm
      · have hlt : i.val < m' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi
        (Fin.ext h))
        rw [finRotate_apply_of_lt i hlt]
    rw [hcard, ← hconj, card_geodesic_equiv_conj, card_geodesic_finRotate]

open scoped Classical in
/-- Lemma 2.5 (Exact Catalan geodesic count):
`|G(γ)| = ∏_{C ∈ C(γ)} C_{|C|}`. -/
theorem card_geodesic_eq_prod_catalan.{u} {α : Type u} [Fintype α] [DecidableEq α]
    (γ : Equiv.Perm α) :
    (geodesicSet γ).card =
      ∏ c : Quotient (Equiv.Perm.SameCycle.setoid γ),
        catalan (Fintype.card {x : α // Quotient.mk (Equiv.Perm.SameCycle.setoid γ) x = c}) := by
  classical
  suffices h : ∀ k, ∀ {β : Type u} [Fintype β] [DecidableEq β] (γ : Equiv.Perm β),
      Fintype.card β = k →
      (geodesicSet γ).card =
        ∏ c : Quotient (Equiv.Perm.SameCycle.setoid γ),
          catalan (Fintype.card {x : β // Quotient.mk (Equiv.Perm.SameCycle.setoid γ) x = c}) from
    h (Fintype.card α) γ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β _ _ γ hk
    by_cases hsingle : ∀ x y : β, γ.SameCycle x y
    · rw [card_geodesic_of_single_cycle hsingle]
      by_cases hempty : IsEmpty β
      · have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid γ)) :=
          ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
        simp [catalan_zero]
      · rw [not_isEmpty_iff] at hempty
        obtain ⟨x₀⟩ := hempty
        let c₀ : Quotient (Equiv.Perm.SameCycle.setoid γ) := Quotient.mk _ x₀
        have : Unique (Quotient (Equiv.Perm.SameCycle.setoid γ)) :=
          { default := c₀
            uniq := fun q => Quotient.inductionOn q fun x => Quotient.sound (hsingle x x₀) }
        rw [Fintype.prod_unique]
        congr 1
        refine Fintype.card_congr ?_
        exact { toFun := fun x => ⟨x, Subsingleton.elim _ _⟩
                invFun := Subtype.val
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
    · push Not at hsingle
      obtain ⟨x₀, y₀, hnot⟩ := hsingle
      let p : β → Prop := fun x => γ.SameCycle x₀ x
      have hp : ∀ x, p (γ x) ↔ p x := fun _ => Equiv.Perm.sameCycle_apply_right
      let hnp : ∀ x, (fun y => ¬ p y) (γ x) ↔ (fun y => ¬ p y) x := fun x => not_congr (hp x)
      let γ₁ := γ.subtypePerm hp
      let γ₂ := γ.subtypePerm (p := fun y => ¬ p y) hnp
      rw [card_geodesic_subtypePerm_mul hp]
      have hsum : Fintype.card {x // p x} + Fintype.card {x // ¬ p x} = Fintype.card β := by
        simpa [Fintype.card_sum] using (Fintype.card_congr (Equiv.sumCompl p))
      have hcard1 : Fintype.card {x : β // p x} < k := by
        have hpos2 : 0 < Fintype.card {x // ¬ p x} := Fintype.card_pos_iff.mpr ⟨⟨y₀, hnot⟩⟩
        omega
      have hcard2 : Fintype.card {x : β // ¬ p x} < k := by
        have hpos1 : 0 < Fintype.card {x // p x} :=
          Fintype.card_pos_iff.mpr ⟨⟨x₀, Equiv.Perm.SameCycle.rfl⟩⟩
        omega
      rw [ih _ hcard1 γ₁ rfl, ih _ hcard2 γ₂ rfl]
      let eQ : Quotient (Equiv.Perm.SameCycle.setoid γ₁) ⊕
               Quotient (Equiv.Perm.SameCycle.setoid γ₂) ≃
               Quotient (Equiv.Perm.SameCycle.setoid γ) :=
        { toFun := Sum.elim
            (Quotient.lift (fun x => Quotient.mk _ x.val)
              (fun _ _ h => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp h)))
            (Quotient.lift (fun x => Quotient.mk _ x.val)
              (fun _ _ h => Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp h)))
          invFun := Quotient.lift (fun x =>
              if hx : p x then Sum.inl (Quotient.mk _ ⟨x, hx⟩)
              else Sum.inr (Quotient.mk _ ⟨x, hx⟩)) (fun x y hxy => by
                have hpxy : p x ↔ p y := ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
                by_cases hx : p x
                · have hy : p y := hpxy.mp hx
                  simp only [hx, hy, dite_true]
                  congr 1; exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr hxy)
                · have hy : ¬ p y := fun hy => hx (hpxy.mpr hy)
                  simp only [hx, hy, dite_false]
                  congr 1; exact Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr hxy))
          left_inv := fun s => by
            rcases s with q | q <;> induction q using Quotient.inductionOn with
            | h x => simp [x.property]
          right_inv := fun q => by
            induction q using Quotient.inductionOn with
            | h x => by_cases hx : p x <;> simp [hx] }
      let fSum : Quotient (Equiv.Perm.SameCycle.setoid γ₁) ⊕
                 Quotient (Equiv.Perm.SameCycle.setoid γ₂) → ℕ :=
        Sum.elim
          (fun c => catalan (Fintype.card
            {x : {y : β // p y} // Quotient.mk (Equiv.Perm.SameCycle.setoid γ₁) x = c}))
          (fun c => catalan (Fintype.card
            {x : {y : β // ¬ p y} // Quotient.mk (Equiv.Perm.SameCycle.setoid γ₂) x = c}))
      have hprod_eq := Fintype.prod_equiv eQ fSum
        (fun c => catalan (Fintype.card
          {x : β // Quotient.mk (Equiv.Perm.SameCycle.setoid γ) x = c}))
        (fun s => by
          rcases s with q | q
          · induction q using Quotient.inductionOn with
            | h a =>
              dsimp only [fSum, Sum.elim_inl]
              congr 1
              refine Fintype.card_congr ?_
              exact
                { toFun := fun ⟨x, hx⟩ =>
                    ⟨x.val, Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp
                        (Quotient.exact hx))⟩
                  invFun := fun ⟨x, hx⟩ =>
                    ⟨⟨x, a.property.trans (Quotient.exact hx).symm⟩,
                     Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr (Quotient.exact hx))⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
          · induction q using Quotient.inductionOn with
            | h a =>
              dsimp only [fSum, Sum.elim_inr]
              congr 1
              refine Fintype.card_congr ?_
              exact
                { toFun := fun ⟨x, hx⟩ =>
                    ⟨x.val, Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp
                        (Quotient.exact hx))⟩
                  invFun := fun ⟨x, hx⟩ =>
                    ⟨⟨x, fun hpx => a.property (hpx.trans (Quotient.exact hx))⟩,
                     Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr (Quotient.exact hx))⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl })
      rw [← hprod_eq, Fintype.prod_sum_type]
      rfl

theorem catalan_le_four_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : catalan m ≤ 4 ^ (m - 1) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [catalan_one]
    | succ m =>
      have hrec : (m + 2 + 1) * catalan (m + 2) = 2 * (2 * (m + 1) + 1) * catalan (m + 1) := by
        have h1 := succ_mul_catalan_eq_centralBinom (m + 2)
        have h2 := succ_mul_catalan_eq_centralBinom (m + 1)
        have h3 := Nat.succ_mul_centralBinom_succ (m + 1)
        have h4 : (m + 2) * ((m + 3) * catalan (m + 2)) =
            (m + 2) * (2 * (2 * (m + 1) + 1) * catalan (m + 1)) := by
          calc
            (m + 2) * ((m + 3) * catalan (m + 2))
                = (m + 2) * (m + 2).centralBinom := by rw [h1]
            _ = 2 * (2 * (m + 1) + 1) * (m + 1).centralBinom := h3
            _ = 2 * (2 * (m + 1) + 1) * ((m + 2) * catalan (m + 1)) := by rw [h2]
            _ = (m + 2) * (2 * (2 * (m + 1) + 1) * catalan (m + 1)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h4
      have hstep : catalan (m + 2) ≤ 4 * catalan (m + 1) := by
        have hle : (m + 3) * catalan (m + 2) ≤ (m + 3) * (4 * catalan (m + 1)) := by
          rw [hrec]
          have : 2 * (2 * (m + 1) + 1) ≤ (m + 3) * 4 := by omega
          calc
            2 * (2 * (m + 1) + 1) * catalan (m + 1)
                ≤ ((m + 3) * 4) * catalan (m + 1) := Nat.mul_le_mul_right _ this
            _ = (m + 3) * (4 * catalan (m + 1)) := by ring
        exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos _)
      have hIH := ih (Nat.succ_pos m)
      calc
        catalan (m + 2) ≤ 4 * catalan (m + 1) := hstep
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 hIH
        _ = 4 ^ (m + 1) := by rw [pow_succ']

/-- Lemma 2.5 (Exponential bound): `|G(γ)| ≤ 4 ^ |γ|`. -/
theorem card_geodesic_le_four_pow {α : Type*} [Fintype α] [DecidableEq α]
    (γ : Equiv.Perm α) : (geodesicSet γ).card ≤ 4 ^ permLength γ := by
  classical
  rw [card_geodesic_eq_prod_catalan]
  let sz : Quotient (Equiv.Perm.SameCycle.setoid γ) → ℕ :=
    fun c => Fintype.card {x : α // Quotient.mk (Equiv.Perm.SameCycle.setoid γ) x = c}
  have hpos : ∀ c, 1 ≤ sz c := fun c => by
    induction c using Quotient.inductionOn with
    | h x => exact Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩
  have hsum : ∑ c, sz c = Fintype.card α := by
    simpa [sz] using Fintype.card_sigma.symm.trans
      (Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid γ))))
  have hsum_sub : ∑ c, (sz c - 1) = permLength γ := by
    have h1 : ∑ c, (sz c - 1) + numCycles γ = ∑ c, sz c := by
      unfold numCycles
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Nat.sub_add_cancel (hpos c)
    unfold permLength
    omega
  calc
    ∏ c, catalan (sz c)
        ≤ ∏ c, 4 ^ (sz c - 1) :=
          Finset.prod_le_prod fun c _ => catalan_le_four_pow_sub_one (hpos c)
    _ = 4 ^ ∑ c, (sz c - 1) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 4 ^ permLength γ := by rw [hsum_sub]

/-- Corollary of Lemma 2.5: for nonempty `α`, `|G(γ)| ≤ 4 ^ (|α| - 1)`. -/
theorem card_geodesic_le_four_pow_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (γ : Equiv.Perm α) :
    (geodesicSet γ).card ≤ 4 ^ (Fintype.card α - 1) :=
  le_trans (card_geodesic_le_four_pow γ)
    (Nat.pow_le_pow_right (by norm_num) (permLength_le_card_sub_one γ))

end CatalanGeodesics

section StirlingAndAssembly

/-- Lemma 2.6 (Exact Stirling generating product):
`∑ σ ∈ S_l, x ^ |σ| = ∏_{j=0}^{l-1} (1 + j * x)`. -/
theorem sum_pow_permLength (l : ℕ) (x : ℝ) :
    ∑ σ : Equiv.Perm (Fin l), x ^ permLength σ =
      ∏ j ∈ Finset.range l, (1 + (j : ℝ) * x) := by
  classical
  induction l with
  | zero =>
    have : Unique (Equiv.Perm (Fin 0)) :=
      { default := 1, uniq := fun σ => Subsingleton.elim σ 1 }
    rw [Fintype.sum_unique]
    change x ^ permLength (1 : Equiv.Perm (Fin 0)) = ∏ j ∈ Finset.range 0, (1 + (j : ℝ) * x)
    simp [permLength_one]
  | succ l ih =>
    let e : Fin (l + 1) × Equiv.Perm (Fin l) ≃ Equiv.Perm (Fin (l + 1)) :=
      { toFun := fun p => Equiv.swap p.1 (Fin.last l) * extendLast p.2
        invFun := fun σ =>
          let j := σ (Fin.last l)
          let τ := Equiv.swap j (Fin.last l) * σ
          have hfix : τ (Fin.last l) = Fin.last l := by simp [τ, j, Equiv.Perm.mul_apply]
          (j, restrictLast τ hfix)
        left_inv := fun ⟨j, σ'⟩ => by
          have hj : (Equiv.swap j (Fin.last l) * extendLast σ') (Fin.last l) = j := by
            simp [Equiv.Perm.mul_apply, extendLast_last]
          apply Prod.ext
          · exact hj
          · dsimp only
            set τ := Equiv.swap ((Equiv.swap j (Fin.last l) * extendLast σ') (Fin.last l))
              (Fin.last l) *
                (Equiv.swap j (Fin.last l) * extendLast σ')
            have hτ : τ = extendLast σ' := by
              simp only [τ, hj, ← mul_assoc, Equiv.swap_mul_self, one_mul]
            ext i
            have h1 : (restrictLast τ (by simp [τ, Equiv.Perm.mul_apply]) i).castSucc = (σ'
              i).castSucc := by
              rw [← extendLast_castSucc, extendLast_restrictLast, hτ, extendLast_castSucc]
            exact congrArg Fin.val (Fin.castSucc_injective l h1)
        right_inv := fun σ => by
          dsimp only
          rw [extendLast_restrictLast]
          simp [← mul_assoc] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ j : Fin (l + 1), ∀ σ' : Equiv.Perm (Fin l),
        x ^ permLength (e (j, σ')) =
          (if j = Fin.last l then (1 : ℝ) else x) * x ^ permLength σ' := by
      intro j σ'
      change x ^ permLength (Equiv.swap j (Fin.last l) * extendLast σ') = _
      by_cases hj : j = Fin.last l
      · subst hj
        rw [Equiv.swap_self]
        change x ^ permLength (1 * extendLast σ') = _
        simp [permLength_extendLast]
      · have hnot : ¬ (extendLast σ').SameCycle j (Fin.last l) := fun hsc =>
          hj (hsc.eq_of_right (extendLast_last σ'))
        rw [ite_eq_right hj, permLength_swap_mul_of_not_sameCycle hnot, permLength_extendLast,
          pow_succ']
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    rw [Finset.prod_range_succ, mul_comm (∏ _ ∈ _, _)]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Lemma 2.6 (Exponential upper bound on the Stirling sum):
for `0 < A`, `∑ σ ∈ S_l, A⁻¹ ^ |σ| ≤ exp (l * (l - 1) / (2 * A))`. -/
theorem sum_inv_pow_permLength {l : ℕ} {A : ℝ} (hA : 0 < A) :
    ∑ σ : Equiv.Perm (Fin l), A⁻¹ ^ permLength σ ≤
      Real.exp (((l : ℝ) * ((l : ℝ) - 1)) / (2 * A)) := by
  classical
  rw [sum_pow_permLength]
  have h1 : ∀ m : ℕ, ∏ j ∈ Finset.range m, (1 + (j : ℝ) * A⁻¹) ≤
      ∏ j ∈ Finset.range m, Real.exp ((j : ℝ) * A⁻¹) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ih (by linarith [Real.add_one_le_exp ((m : ℝ) * A⁻¹)])
        (by positivity) (by positivity)
  refine le_trans (h1 l) ?_
  rw [← Real.exp_sum]
  apply le_of_eq
  congr 1
  rw [← Finset.sum_mul]
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum l]
  ring

/-- Combined Lemmas 2.3–2.6: for any `π ∈ S_l` with `l ≥ 1`, `max (μ.rowLen 0) (μ.colLen 0) ≤ A`,
`l ≤ A`, and `A ≤ μ.card`,
`∑_{σ₁ * σ₂ = π} N_hat^μ(σ₁, σ₂) ≤ 4^(l - 1) * exp(l*(l - 1)/(2*A)) * A^|π| * n^(l - |π|)`. -/
theorem sum_compatCount_le (μ : YoungDiagram) {l : ℕ} (hl : 1 ≤ l)
    (π : Equiv.Perm (Fin l)) {A : ℝ}
    (hmax : (max (μ.rowLen 0) (μ.colLen 0) : ℝ) ≤ A)
    (hlA : (l : ℝ) ≤ A) (hAn : A ≤ (μ.card : ℝ)) :
    ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => p.1 * p.2 = π),
      (compatCount μ p.1 p.2 : ℝ) ≤
      (4 : ℝ) ^ (l - 1) * Real.exp (((l : ℝ) * ((l : ℝ) - 1)) / (2 * A)) *
        A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) := by
  classical
  have hA : 0 < A := lt_of_lt_of_le (by exact_mod_cast hl) hlA
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let S := Finset.univ.filter (fun p : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => p.1 * p.2 = π)
  have hstep1 : ∑ p ∈ S, (compatCount μ p.1 p.2 : ℝ) ≤
      A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) *
        ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmul : p.1 * p.2 = π := (Finset.mem_filter.mp hp).2
    have hbd := star_forest_bound μ p.1 p.2 hmax hAn hA
    rw [hmul, zpow_neg, zpow_natCast, ← inv_pow] at hbd
    exact hbd
  let φ : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) → Equiv.Perm (Fin l) := fun p =>
    (exists_orbit_reduction p.1 p.2).choose
  have hφ_spec : ∀ p ∈ S,
      let σ₁' := φ p
      let σ₂' := σ₁'⁻¹ * π
      permLength σ₂' = permLength (σ₂' * p.2⁻¹) + permLength p.2 ∧
      permLength σ₁' = excessO p.1 p.2 := by
    intro p hp
    have hmul : p.1 * p.2 = π := (Finset.mem_filter.mp hp).2
    obtain ⟨σ₂', h1, _, h3, _, h5⟩ := (exists_orbit_reduction p.1 p.2).choose_spec
    have hσ2' : σ₂' = (φ p)⁻¹ * π := by
      apply mul_left_cancel (a := φ p)
      rw [h1, hmul, mul_inv_cancel_left]
    dsimp only
    rw [← hσ2']
    exact ⟨h3, h5⟩
  have hstep2 : ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 ≤
      (4 : ℝ) ^ (l - 1) * ∑ σ₁' : Equiv.Perm (Fin l), A⁻¹ ^ permLength σ₁' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ
      _)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₁' _ => ?_
    have hconst : ∑ p ∈ S.filter (fun p => φ p = σ₁'), A⁻¹ ^ excessO p.1 p.2 =
        ((S.filter (fun p => φ p = σ₁')).card : ℝ) * A⁻¹ ^ permLength σ₁' := by
      have hterm : ∀ p ∈ S.filter (fun p => φ p = σ₁'),
          A⁻¹ ^ excessO p.1 p.2 = A⁻¹ ^ permLength σ₁' := by
        intro p hp
        obtain ⟨hpS, hφp⟩ := Finset.mem_filter.mp hp
        rw [← hφp, (hφ_spec p hpS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard_le : (S.filter (fun p => φ p = σ₁')).card ≤ (geodesicSet (σ₁'⁻¹ * π)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpS, hφp⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_coe, mem_geodesicSet]
        have hspec := (hφ_spec p hpS).1
        rw [hφp] at hspec
        exact hspec.symm
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 * p₁.2 = π := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have h2 : p₂.1 * p₂.2 = π := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        apply Prod.ext
        · exact mul_right_cancel (b := p₁.2) (by rw [h1, ← h2, heq])
        · exact heq
    have hgeo_le := card_geodesic_le_four_pow_card_sub_one (σ₁'⁻¹ * π)
    simp only [Fintype.card_fin] at hgeo_le
    exact_mod_cast le_trans hcard_le hgeo_le
  have hstep3 := sum_inv_pow_permLength (l := l) hA
  calc
    ∑ p ∈ S, (compatCount μ p.1 p.2 : ℝ)
        ≤ A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) *
            ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 := hstep1
    _ ≤ A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) *
            ((4 : ℝ) ^ (l - 1) * Real.exp (((l : ℝ) * ((l : ℝ) - 1)) / (2 * A))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans hstep2 (mul_le_mul_of_nonneg_left hstep3 (by positivity))
    _ = (4 : ℝ) ^ (l - 1) * Real.exp (((l : ℝ) * ((l : ℝ) - 1)) / (2 * A)) *
          A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) := by ring

end StirlingAndAssembly

end Lieb

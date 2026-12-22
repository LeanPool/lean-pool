/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153BlockWords
/-! # The exact two conditioning levels of the reset-word construction -/

@[expose] public section

open scoped BigOperators

namespace C153.FastSmoothing

open CXS61Lean3.TV

/-- The conditional mass of each free count after keeping the other middle
bits. This is an exact vector-valued mixture. -/
theorem conditional_center_mix {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] (p : ℝ) (S : ι → Prop) [DecidablePred S]
    (F : ({i // ¬S i} → Bool) → ℕ → E) :
    (∑ w : ι → Bool, independentWeight p w •
      F (fun i : {x // ¬S x} ↦ w i) (occupied (fun i : {x // S x} ↦ w i)).card) =
      ∑ r : {x // ¬S x} → Bool, independentWeight p r •
        ∑ k ∈ Finset.range (Fintype.card {x // S x} + 1),
          binMass (Fintype.card {x // S x}) p k • F r k := by
  classical
  let e := Equiv.piEquivPiSubtypeProd S (fun _ ↦ Bool)
  let g (ω : ({x // S x} → Bool) × ({x // ¬S x} → Bool)) : E :=
    (independentWeight p ω.1 * independentWeight p ω.2) • F ω.2 (occupied ω.1).card
  calc
    _ = ∑ w : ι → Bool, g (e w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [independentWeight_split p S w]
      rfl
    _ = ∑ ω, g ω := e.sum_comp g
    _ = ∑ r : {x // ¬S x} → Bool, ∑ f : {x // S x} → Bool, g (f, r) :=
      Fintype.sum_prod_type_right g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← independent_count_mix, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro f _
      dsimp [g]
      rw [smul_smul, mul_comm]

theorem endpointWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (e : ι → Bool × Bool) : 0 ≤ endpointWeight p e :=
  Finset.prod_nonneg fun _i _ ↦ mul_nonneg (bitWeight_nonneg hp hp₁ _) (bitWeight_nonneg hp hp₁ _)

theorem sum_endpointWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ e : ι → Bool × Bool, endpointWeight p e) = 1 := by
  classical
  let w (_ : ι) (x : Bool × Bool) := bitWeight p x.1 * bitWeight p x.2
  change (∑ e : ι → Bool × Bool, ∏ i, w i (e i)) = _
  rw [← Fintype.prod_sum w]
  have hx (i : ι) : (∑ x : Bool × Bool, w i x) = 1 := by
    simp [w, Fintype.sum_prod_type, bitWeight]
    ring
  simp [hx]

private theorem freeBit_weight_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (w : ι → Bool) :
    (∑ e : ι → Bool × Bool, if freeBit e = w then endpointWeight p e else 0) =
      independentWeight ((1 - p) ^ 2) w := by
  classical
  rw [independentWeight, ← eligible_vector_weight p w]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : freeBit e = w
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    exact (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    have hne : ¬∀ i, freeBit e i = w i := fun h' ↦ h (funext h')
    obtain ⟨i, hi⟩ := not_forall.mp hne
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Before the middle bits are conditioned, the count of eligible centers is
binomial with success weight ((1-p)^2). -/
theorem eligible_count_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (g : ℕ → ℝ) :
    (∑ e : ι → Bool × Bool, endpointWeight p e * g (occupied (freeBit e)).card) =
      binExpect (Fintype.card ι) ((1 - p) ^ 2) g := by
  classical
  calc
    _ = ∑ e : ι → Bool × Bool,
      ∑ w : ι → Bool,
        (if freeBit e = w then endpointWeight p e else 0) * g (occupied w).card := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ w : ι → Bool, independentWeight ((1 - p) ^ 2) w * g (occupied w).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_mul, freeBit_weight_fiber]
    _ = _ := by
      simpa only [smul_eq_mul, binExpect] using independent_count_mix ((1 - p) ^ 2) g

end C153.FastSmoothing

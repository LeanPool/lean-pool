/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Stationary block marginals

Finite observables retain their joint one-letter mean under shifts.
-/

@[expose] public section



namespace Agafonov.Algthermo

open scoped BigOperators

/-- Summing over words with a prescribed letter at one site gives the same
one-letter law at every site, under the two stationary block marginals. -/
theorem stationary_letter_marginal
    {C V : Type*} [Fintype C] [DecidableEq C] [AddCommMonoid V]
    (law : (n : ℕ) → (Fin n → C) → V)
    (right : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.snoc w c)) = law n w)
    (left : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.cons c w)) = law n w)
    (a : C) (n : ℕ) (i : Fin (n + 1)) :
    (∑ w : Fin (n + 1) → C, if w i = a then law (n + 1) w else 0) =
      law 1 (fun _ => a) := by
  classical
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
    · simp
    · intro w _ hn
      apply ite_eq_right
      intro he
      apply hn
      funext j
      rw [show j = i from Subsingleton.elim j i]
      exact he
    · simp
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · let j : Fin (n + 1) := 0
      have hj : j.castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
      rw [← hj]
      calc
        _ = ∑ cv : C × (Fin (n + 1) → C),
            if cv.2 j = a then law (n + 2) (Fin.snoc cv.2 cv.1) else 0 := by
          simpa only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc] using
            ((Fin.snocEquiv (fun _ : Fin (n + 2) => C)).sum_comp
              (fun w => if w j.castSucc = a then law (n + 2) w else 0)).symm
        _ = ∑ v : Fin (n + 1) → C, if v j = a then law (n + 1) v else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          split
          · exact right _ _
          · simp
        _ = _ := ih j
    · calc
        _ = ∑ cv : C × (Fin (n + 1) → C),
            if cv.2 j = a then law (n + 2) (Fin.cons cv.1 cv.2) else 0 := by
          simpa only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ] using
            ((Fin.consEquiv (fun _ : Fin (n + 2) => C)).sum_comp
              (fun w => if w j.succ = a then law (n + 2) w else 0)).symm
        _ = ∑ v : Fin (n + 1) → C, if v j = a then law (n + 1) v else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          split
          · exact left _ _
          · simp
        _ = _ := ih j

/-- Every finite observable of the letter has the same expectation at every
site of a stationary block law. -/
theorem stationary_letter_expectation
    {C V : Type*} [Fintype C] [Semiring V]
    (law : (n : ℕ) → (Fin n → C) → V)
    (right : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.snoc w c)) = law n w)
    (left : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.cons c w)) = law n w)
    (g : C → V) (n : ℕ) (i : Fin (n + 1)) :
    (∑ w : Fin (n + 1) → C, g (w i) * law (n + 1) w) =
      ∑ a : C, g a * law 1 (fun _ => a) := by
  classical
  calc
    _ = ∑ w : Fin (n + 1) → C, ∑ a : C,
          g a * (if w i = a then law (n + 1) w else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single (w i)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = ∑ a : C, g a * ∑ w : Fin (n + 1) → C,
          if w i = a then law (n + 1) w else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp only [stationary_letter_marginal law right left]

open Filter Topology

/-- Pointwise convergence of a finite law implies convergence of its
correlation with any fixed observable on that alphabet. -/
theorem tendsto_finite_correlation {C X V : Type*} [Fintype C]
    [Semiring V] [TopologicalSpace V] [ContinuousAdd V] [SeparatelyContinuousMul V]
    {l : Filter X} {p : X → C → V} {q : C → V} (g : C → V)
    (converges : ∀ c, Tendsto (fun x => p x c) l (𝓝 (q c))) :
    Tendsto (fun x => ∑ c, g c * p x c) l (𝓝 (∑ c, g c * q c)) := by
  apply tendsto_finsetSum
  intro c _
  exact (converges c).const_mul (g c)

/-- To prove convergence, it suffices that every infinite set of cutoffs
contains an infinite subset on which the same candidate limit holds. -/
theorem tendsto_of_infinite_refinement {V : Type*} [TopologicalSpace V]
    (f : ℕ → V) (a : V)
    (refineLimit : ∀ S : Set ℕ, S.Infinite →
      ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧
        Tendsto f (atTop ⊓ Filter.principal T) (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  rw [Filter.tendsto_def]
  intro U hU
  by_cases hgood : f ⁻¹' U ∈ atTop
  · exact hgood
  · let S : Set ℕ := (f ⁻¹' U)ᶜ
    have hS : S.Infinite := Set.not_finite.mp fun hf =>
      hgood (Nat.cofinite_eq_atTop ▸ Filter.mem_cofinite.mpr hf)
    obtain ⟨T, hTS, hT, hlim⟩ := refineLimit S hS
    let : NeBot (atTop ⊓ Filter.principal T) :=
      Nat.cofinite_eq_atTop ▸ hT.cofinite_inf_principal_neBot
    have hp : ∀ᶠ n in atTop ⊓ Filter.principal T, n ∈ T :=
      mem_inf_of_right (Filter.mem_principal_self T)
    obtain ⟨n, hn, ht⟩ := ((hlim.eventually hU).and hp).exists
    exact False.elim (hTS ht hn)

end Agafonov.Algthermo

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Subgroup
public import LeanPool.OrdinaryChowla.Minimax.Dichotomy
public import LeanPool.OrdinaryChowla.Minimax.Rebase
public import LeanPool.OrdinaryChowla.Charges.Charging

/-! # Positive-kernel induction for the native lift comparison

For a fixed ambient trajectory, the induction creates at most one
central quotient child and a finite family of children indexed by
small rational subgroups, projected pairs and lattice refinements.
Their exceptional sets are fixed before any row or test is specified.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap)
open Law (primes)
open Minimax (subgroupBudget subgroup_step)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q C t : ℕ} {p q T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {hs : 1 ≤ s} {g : Paths B.filtration}

theorem adapted_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k + 1) b.u)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hne : v ≠ 0) (hv : π v = 0) (hz : ∀ y : L, ⁅v, y⁆ = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ b.u)
    (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ exp b.u) (hT : 1 ≤ T) (ht : T ≤ exp b.u)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2 * T * (m + 1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P * H) Q).Step
        (primes P) (P * H) (1 / (2 * T)) (1 / (2 * T)) m (Ranked s k P H q) := by
  let := D.metricSpace
  have hu := sc.ge.trans b.start
  have hu₀ : 0 ≤ b.u := by linarith
  have hj := hu₀.trans ((Table.uz b).trans b.zj)
  have hx := hu₀.trans (Table.ux b)
  have hsmall : (verticalSize b.u + C) ^ C = b.w := b.small
  have hroom : exp ((verticalSize b.u + C) ^ C) ≤ H := by
    rw [hsmall]
    exact ((exp_le_exp.mpr (Table.wq b)).trans hr).trans (Nat.cast_le.mpr sc.length)
  obtain ⟨hH, _, _⟩ := Table.scales b sc hr
  obtain ⟨t, ht₀, he, hbound, hcount⟩ :=
    charging (c := moveExponent hs) (w := b.w) hu₀ hj hx hT ht
  refine ⟨_, hcount.trans (exp_le_exp.mpr b.count), ?_⟩
  have hT' := zero_lt_one.trans_le hT
  have hT₀ : 0 ≤ 1 / (2 * T) := by positivity
  have hmean := A.mean_branch (P := P) (H := H) (ε := 1 / (2 * T)) (T := t) hu₀
    hz hne hv hsize hQ hq hg b.mean
  let R (K : LieSubalgebra ℚ L) :=
    A.orbit.factors (progression B.filtration.realification) g (P * H) Q
      (subgroupPaths D K) (Quality D.filtration D.basis H ⌈exp b.w⌉₊)
  have hall := Minimax.dichotomy (P := P) crit A w hw v hz hu hsize hq hT ht hroom hH g
  dsimp only at hall
  rw [hsmall] at hall
  exact subgroup_step D v (hu.trans b.uw) (A.source.1.trans b.uw) R hmean
    (fun K hK hvK => subgroup_branch b sc hr A hQ hq
      (hbound.trans (exp_le_exp.mpr b.prime)) hT₀ g K hK hvK hv)
    hT' ht₀ he hall

theorem positive_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k + 1) p) (hinj : ¬Function.Injective π)
    (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ exp p) (hT : 1 ≤ T) (ht : T ≤ exp p)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2 * T * (m + 1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P * H) Q).Step
        (primes P) (P * H) (1 / (2 * T)) (1 / (2 * T)) m (Ranked s k P H q) := by
  obtain ⟨D', w, hw, A', Q', hQ', hq', hg', hstep⟩ := Minimax.rebase A sc.ge hg hQ hq P H
  have hp : 0 ≤ p := by linarith [sc.ge]
  obtain ⟨v, hne, hv, hz, hsize⟩ := A'.central (by positivity) hinj
  obtain ⟨m, hm, hm'⟩ := adapted_node crit b sc hr (A'.mono le_rfl b.basis)
    w hw v hne hv hz (fun i => (hsize i).trans b.line) hQ'
    (hq'.trans (exp_le_exp.mpr b.basis)) hT (ht.trans (exp_le_exp.mpr b.start)) hg'
  exact ⟨m, hm, hstep _ _ _ _ hm'⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.rank_zero (A : Data D B π k p) (hi : Function.Injective π) :
    Data D B π 0 p := by
  refine ⟨A.source, A.target, A.height, A.layers, ?_⟩
  rw [LinearMap.ker_eq_bot.mpr (show Function.Injective π.toLinearMap from hi)]
  simp

theorem reduction (hs : 1 ≤ s) (hC : 2 ≤ C) (crit : StepDrop.Criterion.{0} s C)
    (k : ℕ) : ∃ m, 2 ≤ m ∧ Reduces s k m := by
  obtain ⟨t, ht, hzero⟩ := Comparison.zero s
  obtain ⟨m, hm, hbudget⟩ := limits s t C (moveExponent hs) (affineExponent s)
    (latticeExponent s) ht hC (moveExponent_two hs) (affineExponent_two s)
    (latticeExponent_two s)
  refine ⟨m, hm, ?_⟩
  intro P H₀ H p T sc hT hT' hr E hE
  obtain ⟨hle, ⟨b⟩⟩ := hbudget p sc.ge
  cases hE with
  | @native L M _ _ _ _ _ _ _ _ d e D B π A Q hQ hq g hg =>
    by_cases hi : Function.Injective π
    · exact Or.inl (Ranked.holds (.native (A.rank_zero hi) hQ hq hg) hzero sc hT hT'
        ((exp_le_exp.mpr hle).trans hr))
    exact Or.inr (positive_node crit b sc hr A hi hQ hq hT hT' hg)

theorem comparison_degree_zero (k : ℕ) :
    ∃ m, 2 ≤ m ∧ Comparison 0 k m := by
  obtain ⟨m, hm, h⟩ := Comparison.zero 0
  refine ⟨m, hm, ?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  have hzero (x : L) : x = 0 := by
    have hx : x ∈ D.filtration.layer 1 := by rw [D.filtration.one_eq_top]; exact Submodule.mem_top
    rw [show D.filtration.layer 1 = ⊥ from D.filtration.terminal] at hx
    simpa using hx
  have hπ : Function.Injective π := fun x y _ => (hzero x).trans (hzero y).symm
  exact h D B π p hp (A.rank_zero hπ) P H₀ H Q T hP hH hQ hT hq ht hi lo hroom g hg

theorem comparison_of_criterion (s k : ℕ)
    (h : ∃ C, 2 ≤ C ∧ StepDrop.Criterion.{0} s C) :
    ∃ m, 2 ≤ m ∧ Comparison s k m := by
  obtain ⟨C, hC, crit⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact comparison_degree_zero k
  exact kernel_induction s (reduction hs hC crit) k

end Chowla.LocalLift

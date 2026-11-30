/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.FockThetaFunctions
public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.FormalGroup.FormalHeight
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Green.LabelIdempotents
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Formula.ZeroTermHeight
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.HeckeCharacter.LevelModulus
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.TestRings

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Class sums stay integral after clearing automorphism orders; triangle inequality for
their norms. -/

@[expose] public section

namespace GRH

open NumberField GRH.HasFiniteType Nat
variable {E V} [Field E] [CMType E] [Fintype V] {p} [Fact (Nat.Prime p)] {κ : InfinitePlace E → _}
  {G} [Group G] [TopologicalSpace G] {Γ K} [@HasFiniteType G _ Γ K _] {B} {f : G →
  WeylIndex V κ → ℂ}

lemma weylGauge_classSum_le_one g {e A} [PadicPlace p] (hA : ∀ x,
  Nat.card (classAut Γ K x) ∣ A) {c : ℂ} (h : ∀ x, weylGauge κ e g (c • f x) ≤ 1) : weylGauge κ e g
  ((A * c) • classSum Γ K f) ≤ 1 := by simpa [mul_smul,
  cast_smul_eq_nsmul] using! smul_classSum_mem (AddSubmonoid.mk ⟨{x | weylGauge .. ≤ 1},
  by simp_all [weylGauge, (IsUltrametricDist.norm_add_le_max ..).trans]⟩ (by simp [weylGauge])) hA h

lemma sqrt_weylNormSq_classSum_le (σ : ℂ ≃+* ℂ) (h : ∀ x, √(weylNormSq (σ ∘ f x)) ≤
  B) : √(weylNormSq (σ ∘ classSum Γ K f)) ≤ Nat.card (DoubleCosets Γ K) * B := by
  simp only [classSum, ↓finsum_eq_sum_of_fintype, mem_classAut, card_eq_fintype_card]
  grw [sqrt_weylNormSq_sum_le]
  simp only [← algebraMap_smul ℂ, map_inv₀, map_natCast, Algebra.algebraMap_self,
    weylNormSq_comp_smul, norm_inv, RCLike.norm_natCast, inv_pow, inv_nonneg, cast_nonneg,
    pow_succ_nonneg, Real.sqrt_mul, Real.sqrt_inv, Real.sqrt_sq]; grw [cast_inv_le_one, h]; simp

end GRH

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.AffineChart
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Valuations and the place theory of curve function fields
-/


public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open IsDedekindDomain WithZero

variable {F : Type} [Field F] [Algebra K F]

section

variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]

/-- The place obtained from the integer order of the valuation at a height-one prime. -/
def atPrime (m : HeightOneSpectrum A) : Place F where
  ord x := -log (m.valuation F x)
  ord_zero := by simp
  ord_mul hx hy := by
    rw [map_mul, log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy), neg_add]
  min_ord_le {x y} h := by
    have le {a b : ℤᵐ⁰} (hne : a ≠ 0) (hab : a ≤ b) : - log b ≤ - log a :=
      neg_le_neg ((log_le_log hne (ne_zero_of_lt
        (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hab))).mpr hab)
    have hne := (map_ne_zero (m.valuation F)).mpr h
    rcases le_max_iff.mp ((m.valuation F).map_add x y) with h' | h'
    · exact min_le_of_left_le (le hne h')
    · exact min_le_of_right_le (le hne h')
  ord_algebraMap a := by
    by_cases ha : a = 0
    · simp [ha]
    have h : algebraMap K A a ∉ m.asIdeal :=
      m.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [IsScalarTower.algebraMap_apply K A F,
      m.valuation_eq_one_iff_notMem.mpr h, log_one, neg_zero]
  exists_ord_one := by
    obtain ⟨π, hπ⟩ := m.valuation_exists_uniformizer F
    exact ⟨π, by rw [hπ, log_exp, neg_neg]⟩

variable (m : HeightOneSpectrum A)

theorem ord_at (x : F) :
    (atPrime m).ord x = -log (m.valuation F x) := by rfl

theorem reg_at {x : F} : (atPrime m).Reg x ↔ m.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Place.Reg, ord_at, neg_nonneg, ← log_one,
    log_le_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem van_at {x : F} : (atPrime m).Van x ↔ m.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(atPrime m).van_iff hx, ord_at, Left.neg_pos_iff, ← log_one,
    log_lt_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem reg_in (x : A) : (atPrime m).Reg (x : F) :=
  (reg_at m).mpr (m.valuation_le_one _)

theorem van_in (x : A) : (atPrime m).Van (x : F) ↔ x ∈ m.asIdeal :=
  (van_at m).trans (m.valuation_lt_one_iff_mem x)

theorem atPrime_inj {m n : HeightOneSpectrum A} (h : atPrime m = atPrime n) : m = n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [← van_in, ← van_in, h]

theorem surj_val (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∃ m : HeightOneSpectrum A, ∀ x, (atPrime m).Reg x ↔ x ∈ V := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  suffices he : n.valuationSubringAtPrime F = V by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
    exact ⟨n, fun x => by rw [reg_at, ← he]; rfl⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  intro x hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (i d.val) := by
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
  exact (V.valuation_le_one_iff _).mpr (h z.property)

theorem Chart.surj {x : F} (ha : Chart x A) {P : Place F} (hx : P.Reg x) :
    ∃ m : HeightOneSpectrum A, atPrime m = P := by
  obtain ⟨m, hm⟩ := surj_val ha.not_field P.valSub P.valSub_ne_top (ha.le_O hx)
  exact ⟨m, Place.ext_of_reg_imp fun z => (hm z).mp⟩

theorem Chart.mem_of_reg {x : F} (ha : Chart x A) {y : F}
    (hy : ∀ P : Place F, P.Reg x → P.Reg y) : y ∈ A := by
  obtain ⟨z, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F y
    (fun n : HeightOneSpectrum A => (reg_at n).mp (hy _ (reg_in n ⟨x, ha.mem⟩)))
  exact z.property

end

-- Nullstellensatz pattern, cf. Transcendence/Curves/Patching.lean.
open scoped RingTheory

theorem constants_surj {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] :
    Function.Surjective (algebraMap K (A ⧸ m)) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private theorem sub_mem {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (x : A) : ∃ a : K, x - algebraMap K A a ∈ m := by
  obtain ⟨a, ha⟩ := constants_surj m (Ideal.Quotient.mk m x)
  exact ⟨a, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact ha.symm⟩

public instance placeTheory : PlaceTheory where
  residue {F} _ _ _ P x hx := by
    by_cases hn : Nonconstant x
    · obtain ⟨A, _, _, _, ha⟩ := chart hn
      obtain ⟨m, rfl⟩ := ha.surj hx
      obtain ⟨a, h⟩ := sub_mem m.asIdeal ⟨x, ha.mem⟩
      exact ⟨a, (van_in m _).mpr h⟩
    · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hn
      exact ⟨a, by simp⟩
  place_of_not_top {F} _ _ _ V hne h := by
    obtain ⟨x, hn, hx⟩ : ∃ x : F, Nonconstant x ∧ x ∈ V := by
      obtain ⟨y, hy⟩ := exists_nonconstant F
      rcases V.mem_or_inv_mem y with h | h
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy.inv, h⟩
    obtain ⟨A, _, _, _, ha⟩ := chart hn
    obtain ⟨m, hm⟩ := surj_val ha.not_field V hne (ha.le_val h hx)
    exact ⟨_, hm⟩

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TotallySplit
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.Base

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `nullstellensatz_exists_le_ker` adapts `finite_of_algHom_finiteType_of_isJacobsonRing`,
-- `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal` from
-- `Mathlib/RingTheory/Jacobson/Ring.lean`, `Mathlib/RingTheory/Nullstellensatz.lean`.

/-! General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families. -/

@[expose] public section

namespace GRH

open Ideal Set ENNReal Fintype Function MeasureTheory Module NumberField MeasureTheory.Measure

open scoped _root_.Algebra Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

lemma differentIdeal_eq_span_of_dvd K {A} [Field K] [NumberField K] [Algebra K L] [CommRing A]
  [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞
  L)] [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L} (hx :
  K[x.val] = ⊤) (f : A[X]) (hf : Polynomial.aeval x f = 0) (e : Polynomial.aeval x f.derivative =
  y) (h : span {y} ∣ differentIdeal A _) : differentIdeal A _ = span {y} ∧ A[x] = ⊤ := by
  obtain ⟨⟨⟩, C⟩ := minpoly.isIntegrallyClosed_dvd (.of_finite ..) hf,
    (conductor_mul_differentIdeal A K L x hx).dvd
  have t H := ((C.trans H).trans h).antisymm
  rw [h.antisymm] <;>
    simp_all [← conductor_eq_top_iff_adjoin_eq_top, differentIdeal_ne_bot, ← e, mul_mem_right]

/-- If x generates the different of the ring of integers of a number field L over ℤ, then x ≠ 0. -/
lemma ne_zero_of_differentIdeal_eq_span : differentIdeal ℤ _ = span {x} →
  x ≠ 0 := by aesop (add simp differentIdeal_ne_bot)

/-- The number of infinite places of the number field K. -/
noncomputable abbrev numInfPlaces := card (InfinitePlace K)

/-- The degree over ℚ of a totally complex number field is twice its number of infinite places. -/
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K := by simp +arith [← InfinitePlace.sum_mult_eq]

omit [IsTotallyComplex K] in
lemma rootDiscr_pos : 0 < rootDiscr K := by
  rw [NumberField.rootDiscr_def]
  exact Real.rpow_pos_of_pos (Int.cast_pos.mpr (abs_pos.mpr (discr_ne_zero K))) _

lemma abs_discr_eq_rootDiscr_pow : (|discr K| : ℝ) = (rootDiscr K ^ numInfPlaces K) ^ 2 := by
  simp [← pow_mul', finrank_eq_two_mul_card_infinitePlace, NumberField.rootDiscr_def,
    Real.rpow_inv_natCast_pow, -Nat.cast_mul]

/-- An ideal P of the integers of a number field L whose square contains a rational prime
divides the different of L over ℚ. -/
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p} [Fact (Nat.Prime p)] (h : ↑p ∈ P ^ 2) :
  P ∣ differentIdeal
  ℤ _ := by simpa [NeZero.ne, h] using pow_sub_one_dvd_differentIdeal ℤ (p := span {↑p}) P 2

/-- One-dimensional Sobolev trace inequality: for g differentiable at every point of [0, ε], 0 <
ε ≤ 1, with values in a real inner product space, ‖g(0)‖² ≤ (2/ε) ∫₀^ε (‖g‖² + ‖g'‖²). -/
lemma sobolev_trace {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E} {b : ℝ → _} {ε}
    (hε : 0 < ε) (hε' : ε ≤ 1) (h : ∀ t ∈ Icc 0 ε, ∃ c, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t in Icc 0 ε, .ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  choose! g' h k using h; let := HasDerivAt.continuousOn h
  have bound (x : ℝ) (hx : x ∈ Icc 0 ε) :
      |2 * inner ℝ (g x) (g' x) * (x - ε) + ‖g x‖ ^ 2| ≤
        2 * (‖g x‖ ^ 2 + b x ^ 2) := by
    obtain ⟨hx₀, hxε⟩ := hx
    have hk := k x ⟨hx₀, hxε⟩
    have hb := (norm_nonneg _).trans hk
    have hInner := abs_real_inner_le_norm (g x) (g' x)
    have hDiff : |x - ε| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxε)]
      linarith
    grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by positivity),
      hInner, hk, hDiff]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖g x‖ - b x)]
  grw [← setLIntegral_mono', ← addHaar_image_le_lintegral_abs_det_fderiv _ _ (h · · |>.norm_sq.mul
    ((hasDerivAt_id _).sub_const ε) |>.hasDerivWithinAt.mul_const ε⁻¹), ← intermediate_value_Icc
    hε.le (by fun_prop)]
  case hfg =>
    simpa (disch := positivity) [↓ofReal_le_ofReal_iff', abs_of_pos hε, field, *] using
      (fun x hx₀ hxε ↦ Or.inl (bound x ⟨hx₀, hxε⟩) :
        ∀ x, 0 ≤ x → x ≤ ε →
          |2 * inner ℝ (g x) (g' x) * (x - ε) + ‖g x‖ ^ 2| ≤
            2 * (‖g x‖ ^ 2 + b x ^ 2) ∨
            2 * inner ℝ (g x) (g' x) * (x - ε) + ‖g x‖ ^ 2 = 0)
  all_goals simp (disch := positivity) [field, *]

local instance {I : Type*} [Finite I] : ContinuousSMul ℝ (EuclideanSpace ℂ I) := by
  let := Fintype.ofFinite I
  exact IsBoundedSMul.continuousSMul

/-- Let measurable f_i(x, ω), i words in L, have ‖∂_d f_i‖ ≤ Λ∑_l ‖f_{li}‖ on the cube [0, ε]^D,
0 < ε ≤ 1, for almost all ω. If ∫∫‖f_i‖² ≤ K on the cube for |i| ≤ |D|, then ∫‖f_∅(0, ω)‖² ≤
(2(1+(|L|Λ)²)/ε)^{|D|}K. -/
lemma sobolev_chain {Ω I L D} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ] [Fintype L] [Fintype
    I] [Fintype D] (f : _ → (D → ℝ) → Ω → EuclideanSpace ℂ I) (hm : ∀ i, Measurable ↿(f i)) {ε Λ K}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : ∀ᵐ ω ∂σ, ∀ i d x t, update x d t ∈ Icc 0 (fun _ ↦ ε) → ∃ c,
    HasDerivAt (update x d · |> f i <| ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖) :
    (∀ i, i.length ≤ card D → ∫⁻ x in Icc 0 fun _ ↦ ε, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) → ∫⁻ ω, ‖f [] 0
    ω‖ₑ ^ 2 ∂σ ≤ .ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  simp_rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0, card]
  let coefficient : ℝ := 2 / ε * (1 + (Fintype.card L * Λ) ^ 2)
  have coefficient_nonneg : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  let B := ENNReal.ofReal coefficient
  refine Finset.univ.induction (by simp) (fun d s e ih K h ↦
    (ih (B * K) fun i _ ↦ ?_).trans_eq ?_) K
  · let ν : Measure (s → ℝ) := Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) ε)
    let integral (j : List L) := ∫⁻ (y : s → ℝ), (∫⁻ x in Icc 0 ε, ∫⁻ ω,
      ‖f j (update (updateFinset 0 s y) d x) ω‖ₑ ^ 2 ∂σ) ∂ν
    have estimate (j : List L) (hj : j.length ≤ (insert d s).card) : integral j ≤ K := by
      have hjBound := h j hj
      rw [lmarginal_insert' _ (by fun_prop) e] at hjBound
      simpa [integral, ν, lmarginal] using hjBound
    have powCast : ENNReal.ofReal ((Fintype.card L * Λ) ^ 2) =
        (Fintype.card L : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Λ ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have finish : ENNReal.ofReal (2 / ε) *
        (K + (Fintype.card L : ℝ≥0∞) * ∑ _ : L, ENNReal.ofReal (Λ ^ 2) * K) = B * K := by
      dsimp [B, coefficient]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ENNReal.ofReal_one, powCast]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    have bound : ENNReal.ofReal (2 / ε) * (integral i +
        (Fintype.card L : ℝ≥0∞) * ∑ l : L, ENNReal.ofReal (Λ ^ 2) * integral (l :: i)) ≤ B * K := by
      grw [estimate, estimate]
      · exact finish.le
      all_goals grind
    grw [lmarginal, ← restrict_pi_pi, setLIntegral_mono' _ fun y hy ↦
      (lintegral_mono_ae (hd.mono fun ω hd ↦
        (sobolev_trace hε hε' (hd i d (updateFinset 0 _ y) · ∘ by
          simp_all only [mem_Icc, and_imp]
          intro ht0 htε
          constructor
          · intro a
            by_cases had : a = d
            · simpa [had] using ht0
            · rw [Function.update_of_ne had]
              by_cases has : a ∈ s
              · simpa [updateFinset, has] using (hy ⟨a, has⟩ (by simp)).1
              · simp [updateFinset, has]
          · intro a
            by_cases had : a = d
            · simpa [had] using htε
            · rw [Function.update_of_ne had]
              by_cases has : a ∈ s
              · simpa [updateFinset, has] using (hy ⟨a, has⟩ (by simp)).2
              · simpa [updateFinset, has] using hε.le)).trans_eq'
          (by congr; simp [e, updateFinset]))).trans_eq
        (lintegral_lintegral_swap (by fun_prop)), restrict_pi_pi, sq_sum_le_card_mul_sum_sq]
    all_goals first
      | (solve | simp (disch := intros; with_unfolding_all first | positivity | fun_prop)
          [mul_pow, lintegral_finsetSum, ofReal_add, ofReal_sum_of_nonneg])
      | simpa (disch := intros; with_unfolding_all first | positivity | fun_prop)
          [integral, ν, mul_pow, lintegral_finsetSum, ofReal_add, ofReal_sum_of_nonneg] using bound
  · simp only [Finset.card_insert_of_notMem e]
    change ENNReal.ofReal (coefficient ^ s.card) * (B * K) =
      ENNReal.ofReal (coefficient ^ (s.card + 1)) * K
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg coefficient_nonneg _), mul_assoc]


/-- Weak Nullstellensatz: a proper ideal J of a finitely generated algebra A over an
algebraically closed field k lies in the kernel of some k-algebra homomorphism A → k. -/
lemma nullstellensatz_exists_le_ker {k A} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [f : Algebra.FiniteType k A] {J} (n : J ≠ ⊤)
    : ∃ o : A →ₐ[k] k, J ≤ RingHom.ker (o : A →+* k) := have ⟨m, _, j⟩ := J.exists_le_maximal n
  have := @finite_of_finite_type_of_isJacobsonRing k _ _ (Quotient.field m) _ _ _
  ⟨IsAlgClosed.lift.comp (Quotient.mkₐ k m), (by simp [Quotient.eq_zero_iff_mem.2, @j · ·])⟩

lemma zpow_sum_of_ne_zero {ι K} [Field K] {s : K} (hs : s ≠ 0) t (f : ι → ℤ) :
    s ^ ∑ i ∈ t, f i = t.prod (s ^ f ·) := t.induction (by simp) (by simp_all [zpow_add₀])

end GRH

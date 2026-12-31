/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.SimpleRing.Principal
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.Base

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `rootCoeffEval_map` adapts `WittVector.IsPoly.map` from
-- `Mathlib/RingTheory/WittVector/IsPoly.lean`.

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries. -/

@[expose] public section

namespace GRH

open Finset Real Nat Prime Matrix Polynomial Fin Lagrange MeasureTheory Function

lemma le_totient_mul_log {n} (h : 0 < n) : n ≤ φ n * (2 * Real.log n + 1) := by
  have A (S : Finset ℕ) : ∀ a, (∀ p ∈ S, a < p) → a / (a + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) :=
    S.induction_on_min (by
      simp only [notMem_empty, IsEmpty.forall_iff, implies_true, card_empty, CharP.cast_eq_zero,
        add_zero, prod_empty, forall_const]
      bound) fun b S m i a h ↦ by
    obtain ⟨_, rfl⟩ := (h b (by simp)).dest
    grw [prod_insert, ← i _ m] <;> simp [field, (m _).mt] <;> nlinarith
  grw [← (pow_card_le_prod _ _ 2 _).trans (le_of_dvd h n.prod_primeFactors_dvd), ← Rat.cast_natCast
    (φ _), totient_eq_mul_prod_factors, ← A _ 1] <;> simp +contextual [field, one_lt, two_le]
  nlinarith [log_two_gt_d9]

variable {a} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

/-- For l in ℕ^a, the determinant of the coefficients of the X^(l j) modulo the generic monic
polynomial of degree a: an integer polynomial in the generic coefficients. -/
noncomputable def genericSchur := (of fun k j ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.val).det

/-- The ring homomorphism from integer polynomials in a variables to R sending the i-th variable
to the coefficient of X^i in ∏ (X − r), r running over the multiset s. -/
noncomputable def rootCoeffEval := MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦
  (s.map (X - C ·)).prod.coeff i

lemma rootCoeffEval_map (f : R →+* S) q : @rootCoeffEval a _ _ (s.map f) q = f (rootCoeffEval s
  q) := by
  unfold rootCoeffEval
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  have mapInt : f.comp (algebraMap ℤ R) = algebraMap ℤ S := Subsingleton.elim _ _
  rw [mapInt]
  congr 2
  funext i
  rw [← coeff_map, Polynomial.map_multiset_prod]
  simp

lemma rootCoeffEval_genericSchur_mul_det [IsDomain R] :
  rootCoeffEval (univ.val.map r) (genericSchur l) * (vandermonde r).det = (of (r · ^ l ·)).det := by
  erw [mul_comm, rootCoeffEval, AlgHom.map_det, ← det_mul]; rcongr i
  simpa [mul_comm, -univ_val_map, eval₂_finsetSum] using! (sum_modByMonic_coeff
    (monic_freeMonic ..) (degree_freeMonic ℤ a).le ▸ eval₂_modByMonic_eq_self_of_root
    ((eval₂_eq_eval_map _).trans (congr($((MvPolynomial.mapEquivMonic ..).right_inv
    (.mk _ nodal_monic
    (by simp))).val.eval (r i)).trans (eval_nodal_at_node (mem_univ i)))) (p := X ^ _) :)

/-- The subgroup U of G is an open subset of G. -/
@[to_additive /-- The additive subgroup U of G is an open subset of G. -/]
protected abbrev _root_.Subgroup.IsOpen {G} [Group G] [TopologicalSpace G]
  (U : Subgroup G) := @IsOpen G _ U

/-- Tube lemma for a jointly continuous f: if W is a neighbourhood of f(x₀, y) for each y in a
compact set K, then f(x, y) ∈ W for all y in K and all x near x₀. -/
lemma _root_.IsCompact.eventually_forall_mem {X Y Z} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {K x₀} (hK : IsCompact K) (f : X → Y → Z) W (h : ∀ y ∈ K, W ∈ nhds (f x₀ y))
    (hf : Continuous f.uncurry := by fun_prop) : ∀ᶠ x in nhds x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_of_forall_eventually (hf.continuousAt <| h · ·)

lemma _root_.Ideal.mk_span_eq_iff_dvd_sub {R} [CommRing R] {a x y : R} :
    Ideal.Quotient.mk (Ideal.span {a}) x = Ideal.Quotient.mk _ y ↔ a ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (μ : Measure Y) (F : Y → X →L[ℂ] Z)

/-- The strong integral of a family F of bounded operators: the bounded operator x ↦ ∫ F(y)x
dμ(y) if this map is one, an unspecified operator otherwise. -/
noncomputable def strongIntegral : X →L[ℂ] Z := invFun (⇑) (∫ y, F y · ∂μ)

/-- For a monoid homomorphism ρ from G to the bounded operators on X, ρ(g)(ρ(h)v) = ρ(gh)v. -/
lemma rep_apply_apply {G} [Monoid G] (ρ : G →* X →L[ℂ] X) g h v : ρ g (ρ h v) =
  ρ (g * h) v := by simp

lemma HasDerivAt.map_clm {f f'} {t : ℝ} (h : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (L <| f ·) (L f') t := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- For Banach spaces X, Z and a family F of bounded operators with y ↦ F(y)x integrable for
every x, the strong integral of F sends x to the integral of F(y)x. -/
lemma strongIntegral_apply [CompleteSpace X] [CompleteSpace Z] (h : ∀ x, Integrable (F · x) μ) x :
    strongIntegral μ F x = ∫ y, F y x ∂μ := congrFun (invFun_eq ⟨_ ∘L .ofSeqClosedGraph (g :=
  ⟨⟨(h · |>.toL1), by aesop⟩, by aesop⟩) fun _ x _ hu hg ↦ have ⟨_, a, b⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hg).congr_left fun _ ↦ (h _).coeFn_toL1).exists_seq_tendsto_ae'
  Lp.ext (.symm ((h x).coeFn_toL1.trans (b.mono fun y ↦ tendsto_nhds_unique
  ((F y).cont.seqContinuous (hu.comp a))))), by
    funext argument
    rw [MeasureTheory.integral_eq _ (h argument), L1.integral_eq' ℂ]
    rfl⟩) x

open Norms.L2Operator ComplexOrder Fintype
variable {m n} [Fintype m] [Fintype n] {A : Matrix m n ℂ}

lemma l2_opNorm_single {i : m} {j : n} {c : ℂ} : ‖single i j c‖ = ‖c‖ := by
  simp [← _root_.mul_self_inj, ← l2_opNorm_conjTranspose_mul_self, ← diagonal_single,
    Pi.norm_single]

lemma l2_opNorm_le_of_apply {M} (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤
  Fintype.card m * Fintype.card n * M := by
  grw [A.matrix_eq_sum_single, norm_sum_le, norm_sum_le, l2_opNorm_single.le, h]; simp [field]

lemma norm_apply_le_l2_opNorm i j : ‖A i j‖ ≤ ‖A‖ := by
  exact Matrix.norm_apply_le_l2_opNorm A i j

/-- Ostrowski–Taussky inequality: if H is a positive semidefinite complex n × n matrix and
Θ + Θ* − H is positive semidefinite, then |det H| ≤ 2^n |det Θ|. -/
lemma ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ Fintype.card n * ‖Θ.det‖ := by
  by_cases zero : H.det = 0
  · simp [zero]
  let M := H⁻¹ * (2 : ℂ) • Θ
  have detBound : 1 ≤ ‖M.det‖ := by
    rw [det_eq_prod_roots_charpoly]
    refine M.charpoly.roots.prod_induction (1 ≤ ‖·‖) ?_ (by simp) ?_
    · intro a b ha hb
      rw [norm_mul]
      exact one_le_mul_of_one_le_of_one_le ha hb
    · intro l hl
      have root := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hl
      have detZero : (Matrix.scalar n l - M).det = 0 := by
        simpa only [Polynomial.IsRoot.def, eval_charpoly] using root
      obtain ⟨v, nonzero, eigenvector⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr detZero
      have e : M *ᵥ v = l • v := by
        rw [sub_mulVec, sub_eq_zero] at eigenvector
        ext i
        rw [← eigenvector]
        simp [Matrix.scalar, Matrix.mulVec_diagonal]
      suffices 1 ≤ l.re by exact this.trans l.re_le_norm
      apply_fun (star v ⬝ᵥ H *ᵥ · |>.re) at e
      have hr := (hH.posDef_iff_det_ne_zero.2 ‹_›).re_dotProduct_pos nonzero
      have hp := h.dotProduct_mulVec_nonneg v
      have equality : 2 * (star v ⬝ᵥ Θ *ᵥ v).re =
          l.re * (star v ⬝ᵥ H *ᵥ v).re - l.im * (star v ⬝ᵥ H *ᵥ v).im := by
        simpa [M, ← star_mulVec_dotProduct, *] using e
      have comparison : star v ⬝ᵥ H *ᵥ v ≤
          star v ⬝ᵥ Θ *ᵥ v + star (star v ⬝ᵥ Θ *ᵥ v) := by
        simpa [← star_mulVec_dotProduct, star_dotProduct (Θ *ᵥ v)] using hp
      have realForm : (star v ⬝ᵥ H *ᵥ v).im = 0 := by
        simpa using (Complex.le_def.mp (hH.dotProduct_mulVec_nonneg v)).2.symm
      simp only [realForm, mul_zero, sub_zero] at equality
      have reBound : (star v ⬝ᵥ H *ᵥ v).re ≤ 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
        simpa [two_mul] using (Complex.le_def.mp comparison).1
      change 0 < (star v ⬝ᵥ H *ᵥ v).re at hr
      by_contra! hlt
      have scaled := mul_lt_mul_of_pos_right hlt hr
      rw [one_mul, ← equality] at scaled
      exact (not_lt_of_ge reBound) scaled
  simpa [M, field] using detBound

end GRH

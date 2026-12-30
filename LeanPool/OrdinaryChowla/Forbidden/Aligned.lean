/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Forbidden.Statement
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LinearBCHAbelian
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
public import LeanPool.OrdinaryChowla.Subdirect.RealForm
public import LeanPool.OrdinaryChowla.Terminal.Coordinate

/-! # Scalar slow bounds and common integral coefficients after projection -/

@[expose] public section
noncomputable section

/-! ## A horizontal functional on slow and rational coefficient arrays -/

section

open Finset Module OAI.Erdos3 Real Chowla.Subdirect
open scoped TensorProduct
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ} {p r W B : ℝ}
  (e : Basis (Fin d) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L)

theorem repr_form :
    realForm χ x = ∑ j, (e.baseChange ℝ).repr x j * (χ (e j) : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.baseChange_apply, realForm_tmul, one_mul]

theorem denominator (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r) :
    (arrayDenominator (fun j => χ (e j)) : ℝ) ≤ exp (d * r) := by
  rw [arrayDenominator, Nat.cast_prod, Real.exp_natCast_mul]
  calc
    _ ≤ ∏ _j : Fin d, exp r := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
      ((rationalLogHeight_le_iff _ _).mp (hr j)).2
    _ = _ := by simp

theorem form_grid (hm : 0 < m)
    (hx : ∀ j, ∃ a : ℤ, (e.baseChange ℝ).repr x j = (a : ℝ) / m) :
    ∃ a : ℤ, ((m * arrayDenominator (fun j => χ (e j)) : ℕ) : ℝ) * realForm χ x = a := by
  choose z hz using hx
  let v (j : Fin d) := χ (e j)
  refine ⟨∑ j, z j * clearedArray v j, ?_⟩
  rw [repr_form e, Nat.cast_mul, mul_sum, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (clearedArray v j : ℝ) = (arrayDenominator v : ℝ) * (v j : ℝ) := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (clearedArray_cast v j)
  rw [Int.cast_mul, he, hz]
  dsimp only [v]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem form_slow (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r)
    (hw : 0 ≤ W)
    (hx : ∀ j, |(e.baseChange ℝ).repr x j| * W ≤ exp p) :
    |realForm χ x| * W ≤ d * (exp p * exp r) := by
  rw [repr_form e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin d, exp p * exp r := by
      refine sum_le_sum fun j _ => ?_
      have hc : |(χ (e j) : ℝ)| ≤ exp r := by
        let q := χ (e j)
        have hden : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
        have hnum : |(q.num : ℝ)| ≤ exp r := by
          simpa using ((rationalLogHeight_le_iff _ _).mp (hr j)).1
        change |(q : ℝ)| ≤ exp r
        rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
        exact (div_le_self (abs_nonneg _) hden).trans hnum
      rw [abs_mul, mul_right_comm]
      exact mul_le_mul (hx j) hc (abs_nonneg _) (exp_nonneg _)
    _ = _ := by simp

/-- Bound used when summing coefficient estimates at step `s`. -/
def terms (s : ℕ) : ℕ := (s + 1) * 2 ^ s

/-- Complexity allowance for comparing the two aligned orbits. -/
def loss (s : ℕ) (p : ℝ) : ℝ :=
  (p + p * (p + 2) ^ 30) + (terms s + p + p + (p + 2) ^ 30)

theorem loss_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → loss s p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + Polynomial.C 2) ^ 30
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    ((X + X * R) + (Polynomial.C (terms s) + X + X + R))
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [loss, X, R, Polynomial.eval₂_pow] using h p hp

lemma loss_controls {p : ℝ} {d : ℕ} {M : ℝ} (s : ℕ) (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p)
    (hm : M ≤ exp p * exp (d * (p + 2) ^ 30)) :
    M ≤ exp (loss s p) ∧
    M * (terms s * (d * (exp p * exp ((p + 2) ^ 30)))) ≤ exp (loss s p) := by
  have hr : 0 ≤ (p + 2) ^ 30 := by positivity
  have hM' : M ≤ exp (p + p * (p + 2) ^ 30) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd hr)) (exp_nonneg _))
  have ht : (terms s : ℝ) ≤ exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hd' : (d : ℝ) ≤ exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  constructor
  · exact hM'.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  rw [loss, exp_add]
  refine mul_le_mul hM' ?_ (by positivity) (exp_nonneg _)
  calc
    _ ≤ exp (terms s) * (exp p * (exp p * exp ((p + 2) ^ 30))) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity) (exp_nonneg _)
    _ = _ := by simp only [exp_add, mul_assoc]

lemma doubled {Q t : ℝ} {q b u h : ℕ} (hQ : 0 < Q) (hq : Q ≤ (q : ℝ))
    (hb : u ≤ q * b) (hu : q * b < u + h)
    (ht : |t - (u : ℝ) / q| ≤ (h : ℝ) / Q) : |t - b| ≤ 2 * ((h : ℝ) / Q) := by
  have hq' : 0 < (q : ℝ) := hQ.trans_le hq
  have hb' : (u : ℝ) ≤ (q : ℝ) * b := by exact_mod_cast hb
  have hu' : (q : ℝ) * b < (u : ℝ) + h := by exact_mod_cast hu
  have hs : |(u : ℝ) / q - b| ≤ (h : ℝ) / Q := by
    rw [show (u : ℝ) / q - b = ((u : ℝ) - (q : ℝ) * b) / q by field_simp,
      abs_div, abs_of_pos hq', abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (div_le_div_of_nonneg_right (by linarith : -((u : ℝ) - (q : ℝ) * b) ≤ h) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hq)
  rw [two_mul]
  exact (abs_sub_le t ((u : ℝ) / q) b).trans (add_le_add ht hs)

end Chowla.Forbidden

end

/-! ## The projected polynomial identity in a horizontal direction -/

section

open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair Subdirect
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

private lemma substitute_real {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (a b : ℚ) (t : ℝ) (P : VectorPolynomial Unit ℚ V) :
    eval₂ (fun _ => t) (substitute (lin a b) P) =
      eval₂ (fun _ => (a : ℝ) + (b : ℝ) * t) P := by
  have he :
      (fun i => MvPolynomial.aeval (fun _ : Unit => t) (lin a b i)) =
      (fun _ : Unit => (a : ℝ) + (b : ℝ) * t) := by
    funext i
    simp [lin]
  rw [← he]
  induction P using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul, eval₂_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

variable {s d b q : ℕ} {G : Geometry s d} {i : Bool}
  {χ : G.L →ₗ[ℚ] ℚ} {g E B V : JointPath G} {T : Nil G}
  {K : LieSubalgebra ℚ (Bool → G.L)}

/-- Real linear form acting on a single component of the product Lie algebra. -/
def component {L : Type*} [LieRing L] [LieAlgebra ℚ L] (i : Bool)
    (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] (Bool → L)) →ₗ[ℝ] ℝ :=
  (realForm χ).comp (realificationLieHom (liePiEval (M:=fun _ : Bool => L) i)).toLinearMap

/-- Value of one component form on the polynomial evaluated at `t`. -/
def value (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) : ℝ :=
  component i χ (eval₂ (fun _ => t) g.coord.val)

lemma aligned_value (a : Aligned G g i b q T) (χ : G.L →ₗ[ℚ] ℚ) (t : ℝ) :
    value i χ g (t - b) = orbit χ T (q * t) := by
  unfold value component
  rw [LinearMap.comp_apply, ← eval₂_map]
  unfold Aligned at a
  rw [a]
  rw [pull_log, substitute_real]
  push_cast
  rw [show (q : ℝ) * b + q * (t - b) = q * t by ring]
  rfl

lemma value_mul (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (i : Bool) (g g' : JointPath G) (t : ℝ) :
    value i χ (g * g') t = value i χ g t + value i χ g' t := by
  let F := (square G).filtration.realification
  let φ := (F.polynomialOrbitRealEval wt (fun _ : Unit => t)).comp
    (F.polynomialOrbitCoordinates wt).symm.toMonoidHom
  have hl : ∀ x y : ℝ ⊗[ℚ] (Bool → G.L), (component i χ).restrictScalars ℚ ⁅x, y⁆ = 0 := by
    intro x y
    change realForm χ (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) ⁅x, y⁆) = 0
    rw [LieHom.map_lie, realForm_lie hχ]
  change component i χ (φ (g * g')).coord =
    component i χ (φ g).coord + component i χ (φ g').coord
  rw [map_mul]
  exact linearMap_lieBCH_eq_add _ hl hs _ _

lemma vanishes (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
    (realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) x) = 0)
    (hb : Inside (square G) K B) (t : ℝ) : value i χ B t = 0 :=
  hk _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
    B.coord.val hb (fun _ : Unit => t))

/-- Moving the grid by an arbitrary integer leaves its denominator unchanged. -/
lemma translate_grid {m : ℕ}
    (hg : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (b : ℕ) (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) :
    ∃ V' : JointPath G, (square G).filtration.PolynomialRationalGrid (square G).basis wt m V' ∧
      ∀ t : ℝ, value i χ V (t - b) = value i χ V' t := by
  refine ⟨pull (square G).filtration.realification (-(b : ℚ)) 1 V, ?_, ?_⟩
  · simpa using back_grid (square G).filtration (square G).basis (b : ℤ) 1 one_pos m V hg
  intro t
  rw [value, value, pull_log, substitute_real]
  simp only [Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, one_mul, sub_eq_add_neg,
    add_comm (-(b : ℝ)) t]

/-- The projected comparison is the sum of a local slow term and a rational
polynomial on the global cofactor coordinate. -/
theorem decomposition (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) x) = 0)
    (he : E * B * V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g i b q T) (t : ℝ) :
    orbit χ T (q * t) = value i χ E (t - b) + value i χ V (t - b) := by
  rw [← aligned_value ha, ← he, value_mul hs hχ, value_mul hs hχ, vanishes hk hB, add_zero]

lemma value_sum (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) :
    value i χ g t =
      ∑ n ∈ range (s + 1), component i χ
        (coefficients g.coord.val (Finsupp.single () n)) * t ^ n := by
  have hg : DegreeLE wt s g.coord.val :=
    (((square G).filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE
  conv_lhs => rw [value, OrbitNet.univariate_sum _ hg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum, eval₂_monomial, map_smul, smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp), mul_comm]

end Chowla.Forbidden

end

open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair PrimeTwist.Spectrum
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
  {E V : JointPath G} {p r H : ℝ}

theorem value_grid (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)) : ℕ) : ℝ) * value i χ V t =
        rightEval s D t := by
  have hc (n : ℕ) : ∃ a : ℤ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)) : ℕ) : ℝ) *
        component i χ (coefficients V.coord.val (Finsupp.single () n)) = a :=
    form_grid G.model.basis χ _ hm (fun j => proj_grid hm hV i j n)
  choose D hD using hc
  refine ⟨D, fun t => ?_⟩
  rw [value_sum, rightEval, coeffEval, mul_sum]
  exact sum_congr rfl fun n _ => by rw [← mul_assoc, hD]

theorem value_slow (i : Bool) (hH : 0 < H)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ r)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) {t : ℝ} (ht : |t| ≤ 2 * H) :
    |value i χ E t| ≤ terms s * (d * (exp p * exp r)) := by
  let c (n : ℕ) := component i χ (coefficients E.coord.val (Finsupp.single () n))
  have hc (n : ℕ) : |c n| * H ^ n ≤ d * (exp p * exp r) :=
    form_slow G.model.basis χ _ hr (by positivity) (fun j => proj_slow hH hE i j n)
  rw [value_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ range (s + 1), d * (exp p * exp r) * 2 ^ s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      have hpow : |t|^n ≤ H ^ n * 2 ^ s := by
        calc
          _ ≤ (2 * H) ^ n := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = H ^ n * 2 ^ n := by rw [mul_pow, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg (c n))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, terms]; push_cast; ring

/-- On a projected edge with a horizontal annihilator, the cofactor
approximation has a common denominator. The bounds on its size and on
the error are independent of the edge scale and the position. -/
theorem aligned (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧ AlignedBound s C := by
  obtain ⟨C, hC, hcost⟩ := loss_bound s
  refine ⟨C, hC, ?_⟩
  intro d G u h b q Q p i T χ K g hp hd hQ hq hh hb hu hχ hr hk hS ha
  obtain ⟨E, B, V, m, he, hE, hm, hm', hV, hB⟩ := hS
  obtain ⟨V', hV', hv⟩ := translate_grid hV b i χ
  obtain ⟨D, hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M : ℝ) ≤ exp p * exp (d * (p + 2) ^ 30) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := loss_controls s hp hd hM'
  have ht := exp_le_exp.mpr (hcost p hp)
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D, M, hM, hL.1.trans ht, ?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M : ℝ) * orbit χ T ((q : ℝ) * t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M : ℝ) * value i χ V' t := (hD t).symm
  rw [ha', hv t, hD', mul_add, add_sub_cancel_right, abs_mul, abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (hL.2.trans ht)

end Chowla.Forbidden

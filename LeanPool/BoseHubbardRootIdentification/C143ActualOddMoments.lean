/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualIntegralWeights

/-!
# C143: actual odd-power recipes and the first n squared-weight moments

O_0=R, O_(k+1)=(2U)^(-1)[[O_k,-drift R],reverse R],
M_k=[O_k,reverse R]. These are literal existing Recipes with graph-independent
coefficients. General helpers take an exhibited evaluation of R. The actual
final wrappers derive that evaluation from the accepted n-1 iteration itself.

All operators act on the unrestricted actual polynomial core. Reversal uses
the accepted factorial Pair, with real known nonzero J,U; no global adjoint
is assigned. Connectedness is on the full Option V graph and is needed only
for the positive-integer/singleton conclusions, not for the moment identities.
The data have exactly Fin n entries p_1,...,p_n, retaining repeated weights.
Vacuum/exposure are algebraic identities, with exposure sign minus. They do
not assert physical finite jets, d_cal, optimized word costs, reconstruction,
normalization, an occupation/shell theorem or global graph identification.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualOddMoments

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualFullSupportIteration
open AbPhLean.C143ActualIntegralWeights
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Actual CCR, with its finite dot product collected into a scalar identity. -/
theorem weighted_ccr (u v : V → ℝ) :
    comm (bWeight u) (bWeightPlus v) =
      ((∑ i, u i * v i : ℝ) : ℂ) • (1 : Op V) := by
  change comm (weighted u siteA) (weighted v siteC) = _
  rw [weighted_comm_diagonal u v siteA siteC (fun _ => 1) site_ac]
  unfold weighted
  rw [← Finset.sum_smul]
  congr 1
  push_cast
  rfl

/-- The odd powers use only the existing syntax, U, and the same input Recipe. -/
def oddRecipe (U : ℝ) (R : Recipe) : ℕ → Recipe
  | 0 => R
  | k + 1 => .smul (2 * (U : ℂ))⁻¹
      (commRecipe (commRecipe (oddRecipe U R k) (FRecipe R)) (reverseRecipe R))

/-- Obtain an even weight moment by commuting the odd recipe with the reverse recipe. -/
def momentRecipe (U : ℝ) (R : Recipe) (k : ℕ) : Recipe :=
  commRecipe (oddRecipe U R k) (reverseRecipe R)

theorem oddRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (oddRecipe U R k) =
      bWeight (fun i => w i ^ (2 * k + 1)) := by
  have hUc : (U : ℂ) ≠ 0 := by exact_mod_cast hU
  have h2U : 2 * (U : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hUc
  induction k with
  | zero => simpa only [oddRecipe, Nat.mul_zero, Nat.zero_add, pow_one] using hR
  | succ k ih =>
    change (2 * (U : ℂ))⁻¹ • Recipe.eval G (J : ℂ) (U : ℂ)
      (commRecipe (commRecipe (oddRecipe U R k) (FRecipe R)) (reverseRecipe R)) = _
    rw [eval_commRecipe, eval_commRecipe, ih, FRecipe_eval G J U R w hR,
      reverse_collective_eval G J U R w hR, F,
      actual_hadamard, smul_smul, inv_mul_cancel₀ h2U, one_smul]
    congr 1

theorem momentRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (momentRecipe U R k) =
      ((∑ i, w i ^ (2 * (k + 1)) : ℝ) : ℂ) • (1 : Op V) := by
  rw [momentRecipe, eval_commRecipe, oddRecipe_eval G J U hU R w hR,
    reverse_collective_eval G J U R w hR, weighted_ccr]
  apply congrArg (fun s : ℝ => (s : ℂ) • (1 : Op V))
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_succ]
  congr 1

/-! Integer, rational and real moments of the actual accepted weights, at every stage. -/

/-- Integer power sum of the squared interior weights at step `s`. -/
def momentZ (G : SimpleGraph (Option V)) (s q : ℕ) : ℤ :=
  ∑ i, weightsZ G s i ^ (2 * q)

/-- Rational power sum of the squared interior weights at step `s`. -/
def momentQ (G : SimpleGraph (Option V)) (s q : ℕ) : ℚ :=
  ∑ i, (weightsZ G s i : ℚ) ^ (2 * q)

/-- Real power sum of the squared interior weights at step `s`. -/
def momentR (G : SimpleGraph (Option V)) (s q : ℕ) : ℝ :=
  ∑ i, weights G s i ^ (2 * q)

theorem momentZ_cast_Q (G : SimpleGraph (Option V)) (s q : ℕ) :
    (momentZ G s q : ℚ) = momentQ G s q := by
  simp only [momentZ, momentQ, Int.cast_sum, Int.cast_pow]

theorem momentZ_cast_R (G : SimpleGraph (Option V)) (s q : ℕ) :
    (momentZ G s q : ℝ) = momentR G s q := by
  simp only [momentZ, momentR, Int.cast_sum, Int.cast_pow, weightsZ_cast]

theorem momentQ_cast_R (G : SimpleGraph (Option V)) (s q : ℕ) :
    (momentQ G s q : ℝ) = momentR G s q := by
  rw [← momentZ_cast_Q]
  simpa using momentZ_cast_R G s q

theorem momentZ_cast_C (G : SimpleGraph (Option V)) (s q : ℕ) :
    (momentZ G s q : ℂ) = (momentR G s q : ℂ) := by
  calc
    (momentZ G s q : ℂ) = ((momentZ G s q : ℝ) : ℂ) := by norm_cast
    _ = (momentR G s q : ℂ) := congrArg Complex.ofReal (momentZ_cast_R G s q)

theorem momentQ_cast_C (G : SimpleGraph (Option V)) (s q : ℕ) :
    (momentQ G s q : ℂ) = (momentR G s q : ℂ) := by
  calc
    (momentQ G s q : ℂ) = ((momentQ G s q : ℝ) : ℂ) := by norm_cast
    _ = (momentR G s q : ℂ) := congrArg Complex.ofReal (momentQ_cast_R G s q)

/-- Literal final syntax depends only on n,J,U,k, with Nat subtraction n-1. -/
def actualOddRecipe (n : ℕ) (J U : ℝ) (k : ℕ) : Recipe :=
  oddRecipe U (recipe n J U (n - 1)) k

/-- Moment recipe evaluated at the final transfer step for `n` interior sites. -/
def actualMomentRecipe (n : ℕ) (J U : ℝ) (k : ℕ) : Recipe :=
  momentRecipe U (recipe n J U (n - 1)) k

/-- Actual final evaluation, reversal, factorial Pair, and both Access orientations. -/
theorem actual_odd_paired_access (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    let X := bWeight (fun i => weights G (Fintype.card V - 1) i ^ (2 * k + 1))
    let Y := bWeightPlus (fun i => weights G (Fintype.card V - 1) i ^ (2 * k + 1))
    Recipe.eval G (J : ℂ) (U : ℂ) (actualOddRecipe (Fintype.card V) J U k) = X ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (actualOddRecipe (Fintype.card V) J U k)) = Y ∧
    Pair X Y ∧ Access G (J : ℂ) (U : ℂ) X ∧ Access G (J : ℂ) (U : ℂ) Y := by
  dsimp only
  have he := oddRecipe_eval G J U hU _ _
    (recipe_eval G J U hJ hU (Fintype.card V - 1)) k
  change Recipe.eval G (J : ℂ) (U : ℂ)
    (actualOddRecipe (Fintype.card V) J U k) = _ at he
  have hr := reverse_collective_eval G J U _ _ he
  have ha := paired_recipe_accessibility G J U hJ hU
    (actualOddRecipe (Fintype.card V) J U k)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- Actual integer/rational scalar identity, with no supplied moment or access premise. -/
theorem actual_moment_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (actualMomentRecipe (Fintype.card V) J U k) =
        (momentZ G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Op V) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (actualMomentRecipe (Fintype.card V) J U k) =
        (momentQ G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Op V) := by
  have he := momentRecipe_eval G J U hU _ _
    (recipe_eval G J U hJ hU (Fintype.card V - 1)) k
  change Recipe.eval G (J : ℂ) (U : ℂ)
    (actualMomentRecipe (Fintype.card V) J U k) =
      (momentR G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Op V) at he
  exact ⟨by rw [momentZ_cast_C]; exact he, by rw [momentQ_cast_C]; exact he⟩

theorem actual_moment_paired_access (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    let S : Op V := (momentQ G (Fintype.card V - 1) (k + 1) : ℂ) • 1
    Recipe.eval G (J : ℂ) (U : ℂ) (actualMomentRecipe (Fintype.card V) J U k) = S ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (actualMomentRecipe (Fintype.card V) J U k)) = S ∧
    Pair S S ∧ Access G (J : ℂ) (U : ℂ) S ∧ Access G (J : ℂ) (U : ℂ) S := by
  dsimp only
  have he := (actual_moment_eval G J U hJ hU k).2
  have hp : Pair
      ((momentQ G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Op V))
      ((momentQ G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Op V)) := by
    rw [momentQ_cast_C]
    simpa using pair_smul (momentR G (Fintype.card V - 1) (k + 1) : ℂ)
      (pair_one (V := V))
  have hr := reverse_eval_of_pair G J U _ he hp
  have ha := paired_recipe_accessibility G J U hJ hU
    (actualMomentRecipe (Fintype.card V) J U k)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

omit [Fintype V] in
/-- The coefficient vacuum evaluates a scalar identity to its scalar. -/
theorem vacuum_scalar (z : ℂ) : vacuum (z • (1 : Op V)) = z := by
  change (z • (1 : Poly V)).coeff 0 = z
  simp

theorem actual_moment_vacuum_exposure (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    let X := Recipe.eval G (J : ℂ) (U : ℂ) (actualMomentRecipe (Fintype.card V) J U k)
    let p : ℂ := momentQ G (Fintype.card V - 1) (k + 1)
    vacuum X = p ∧
    AbPhLean.C143ActualRootAlgebra.c * X ∈ generated G (J : ℂ) (U : ℂ) ∧
    comm (AbPhLean.C143ActualRootAlgebra.c * X) a = -(p • (1 : Op V)) ∧
    vacuum (comm (AbPhLean.C143ActualRootAlgebra.c * X) a) = -p := by
  dsimp only
  have he := (actual_moment_eval G J U hJ hU k).2
  have ha := (paired_recipe_accessibility G J U hJ hU
    (actualMomentRecipe (Fintype.card V) J U k)).2.1
  have hx := ha.2.2.2.2.2.1
  refine ⟨by rw [he, vacuum_scalar], ha.2.2.2.1, ?_, ?_⟩
  · rw [hx, he]
  · rw [hx, he, vacuum_eq_form]
    change form (1 : Poly V)
      (-((momentQ G (Fintype.card V - 1) (k + 1) : ℂ) • (1 : Poly V))) = _
    rw [form_neg_right, form_smul_right, form_vacuum, mul_one]

/-- Exactly n actual squared-weight moments, with positive exponents 1,...,n. -/
def actualMomentData (G : SimpleGraph (Option V)) : Fin (Fintype.card V) → ℚ :=
  fun k => ∑ i, ((weightsZ G (Fintype.card V - 1) i : ℚ) ^ 2) ^ (k.val + 1)

theorem actualMomentData_eq (G : SimpleGraph (Option V)) (k : Fin (Fintype.card V)) :
    actualMomentData G k = momentQ G (Fintype.card V - 1) (k.val + 1) := by
  simp only [actualMomentData, momentQ, pow_mul]

/-- Full-graph connectedness supplies positivity, never interior connectedness. -/
theorem actual_first_n_data (G : SimpleGraph (Option V)) (hG : G.Connected)
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    (∀ i, 1 ≤ weightsZ G (Fintype.card V - 1) i) ∧
    ∀ k : Fin (Fintype.card V),
      let X := Recipe.eval G (J : ℂ) (U : ℂ)
        (actualMomentRecipe (Fintype.card V) J U k.val)
      X = (actualMomentData G k : ℂ) • (1 : Op V) ∧
      vacuum X = (actualMomentData G k : ℂ) ∧
      vacuum (comm (AbPhLean.C143ActualRootAlgebra.c * X) a) =
        -(actualMomentData G k : ℂ) := by
  refine ⟨fun i => weightsZ_one_le_of_pos G _ i
    (weights_pos_at_card_sub_one G hG i), ?_⟩
  intro k
  dsimp only
  rw [actualMomentData_eq]
  exact ⟨(actual_moment_eval G J U hJ hU k.val).2,
    (actual_moment_vacuum_exposure G J U hJ hU k.val).1,
    (actual_moment_vacuum_exposure G J U hJ hU k.val).2.2.2⟩

theorem actual_empty_data (G : SimpleGraph (Option V)) (hcard : Fintype.card V = 0) :
    (∀ q, momentZ G (Fintype.card V - 1) q = 0 ∧
      momentQ G (Fintype.card V - 1) q = 0 ∧
      momentR G (Fintype.card V - 1) q = 0) ∧ IsEmpty (Fin (Fintype.card V)) := by
  have : IsEmpty V := ⟨fun i => by
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega⟩
  refine ⟨fun q => by simp [momentZ, momentQ, momentR], ⟨?_⟩⟩
  intro k
  have hk := k.isLt
  omega

theorem actual_singleton_data (G : SimpleGraph (Option V)) (hG : G.Connected)
    (hcard : Fintype.card V = 1) :
    (∀ i, weightsZ G (Fintype.card V - 1) i = 1) ∧
    ∀ k : Fin (Fintype.card V), k.val = 0 ∧ actualMomentData G k = 1 := by
  have hzero : Fintype.card V - 1 = 0 := by omega
  have hw : ∀ i, weightsZ G (Fintype.card V - 1) i = 1 := by
    intro i
    have hp := weightsZ_one_le_of_pos G _ i (weights_pos_at_card_sub_one G hG i)
    have hi : G.Adj none (some i) := by
      by_contra hn
      simp [hzero, weightsZ, hn] at hp
    simp [hzero, weightsZ, hi]
  refine ⟨hw, fun k => ⟨?_, ?_⟩⟩
  · have hk := k.isLt
    omega
  · simp only [actualMomentData, hw, Int.cast_one, one_pow]
    simp [hcard]

end AbPhLean.C143ActualOddMoments

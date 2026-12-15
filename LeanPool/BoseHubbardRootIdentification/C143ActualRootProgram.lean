/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualGeneratedLie

/-!
# C143: one explicit actual root Lie program for every interior Recipe

The syntax has exactly zero,H,a,c,addition,complex scaling and commutator.
Every extraction is a literal acyclic tree. The recursive compiler uses the
unchanged actual Recipe and preserves ordered noncommuting multiplication.
Root commutation is derived from the actual recipe constructors. No associative
product node, Lie-span witness selection or desired evaluation premise occurs.

For fixed nonzero J,U and literal R, the SAME tree works in arbitrary finite
hosts, even of different vertex types and sizes. Semantics is on the actual
unrestricted polynomial core; no root-occupation cap or Nonempty V occurs.
Literal reverseRecipe inputs can be compiled without identifying reversal with
an adjoint or with the original Recipe. No Booleanity above the accepted shell
bound, physical response/jet/data equality, cutoff, Dyson, calibration, global
identification or marked-leaf optimization theorem is asserted.

The final two statements count the unsimplified maximum expanded word degree.
They do not count AST duplication, scalar bit size, pulses or model usage, and
do not establish DRE3's sharper marked-leaf 3^R recurrence. This bounded source
ends at those two equalities.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualRootProgram

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie

universe u v
variable {V : Type u} [Fintype V]

/-- A graph-independent finite Lie tree with only the actual root primitives. -/
inductive RootProgram where
  | zero
  | ham
  | ann
  | cre
  | add (P Q : RootProgram)
  | smul (z : ℂ) (P : RootProgram)
  | bracket (P Q : RootProgram)

/-- Products in the actual target endomorphism algebra act right to left. -/
def RootProgram.eval {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) : RootProgram → Op V
  | .zero => 0
  | .ham => hamiltonian G J U
  | .ann => a
  | .cre => c
  | .add P Q => RootProgram.eval G J U P + RootProgram.eval G J U Q
  | .smul z P => z • RootProgram.eval G J U P
  | .bracket P Q => comm (RootProgram.eval G J U P) (RootProgram.eval G J U Q)

/-- Negation of a root program by scalar multiplication. -/
def negP (P : RootProgram) : RootProgram := .smul (-1) P

/-- Subtraction of one root program from another. -/
def subP (P Q : RootProgram) : RootProgram := .add P (negP Q)

/-! Literal acyclic primitive extraction, with no host or witness input. -/

/-- The root-number extraction tree at nonzero onsite coupling. -/
def numberP (U : ℂ) : RootProgram :=
  .smul ((-2 * U)⁻¹) (.bracket .cre (.bracket .ann .ham))

/-- The double root-number commutator tree for weighted root-edge hopping. -/
def hopP (U : ℂ) : RootProgram :=
  .bracket (numberP U) (.bracket (numberP U) .ham)

/-- Subtract the extracted root hopping from the Hamiltonian tree. -/
def remainderP (U : ℂ) : RootProgram := subP .ham (hopP U)

/-- The tree extracting the root cubic operator with two annihilators. -/
def cubicP (U : ℂ) : RootProgram :=
  .smul U⁻¹ (.bracket .ann (remainderP U))

/-- The tree extracting the reversed root cubic operator. -/
def cubicReverseP (U : ℂ) : RootProgram :=
  .smul ((-U)⁻¹) (.bracket .cre (remainderP U))

/-- The tree for the square of the root annihilator. -/
def aSqP (U : ℂ) : RootProgram := .bracket .ann (cubicP U)

/-- The tree for the square of the root creator. -/
def cSqP (U : ℂ) : RootProgram :=
  .smul (-1) (.bracket .cre (cubicReverseP U))

/-- Extract the root onsite operator from the two cubic orientations and root number. -/
def kerrP (U : ℂ) : RootProgram :=
  .smul ((6 : ℂ)⁻¹)
    (subP (.bracket (cubicP U) (cubicReverseP U)) (.smul 2 (numberP U)))

/-- Subtract the weighted root onsite and hopping terms from the drift tree. -/
def interiorDriftP (_J U : ℂ) : RootProgram :=
  subP (subP .ham (.smul U (kerrP U))) (hopP U)

private def bP (J U : ℂ) : RootProgram :=
  .smul J⁻¹ (.bracket .ann (hopP U))

private def bReverseP (J U : ℂ) : RootProgram :=
  .smul ((-J)⁻¹) (.bracket .cre (hopP U))

/-- The tree for the root creator times the neighbor annihilation sum. -/
def cbP (J U : ℂ) : RootProgram :=
  .smul ((2 * J)⁻¹) (.add (hopP U) (.bracket (numberP U) (hopP U)))

/-- The tree for the root annihilator times the neighbor creation sum. -/
def abReverseP (J U : ℂ) : RootProgram :=
  .smul ((2 * J)⁻¹) (subP (hopP U) (.bracket (numberP U) (hopP U)))

/-- The tree for the root annihilator times the neighbor annihilation sum. -/
def abP (J U : ℂ) : RootProgram :=
  .smul ((2 : ℂ)⁻¹) (.bracket (aSqP U) (cbP J U))

/-- Convert a root annihilator tag to a squared annihilator tag by a cubic bracket. -/
def liftASq (U : ℂ) (P : RootProgram) : RootProgram :=
  .smul (-1) (.bracket (cubicP U) P)

/-- Convert a root annihilator tag to a creator tag by a squared-creator bracket. -/
def liftC (U : ℂ) (P : RootProgram) : RootProgram :=
  .smul ((-2 : ℂ)⁻¹) (.bracket (cSqP U) P)

/-- Convert a root annihilator tag to a number tag by a reversed-cubic bracket. -/
def liftNumber (U : ℂ) (P : RootProgram) : RootProgram :=
  .smul ((-2 : ℂ)⁻¹) (.bracket (cubicReverseP U) P)

/-- Build the annihilator tag of an ordered product using only root Lie operations. -/
def mulTag (U : ℂ) (P Q : RootProgram) : RootProgram :=
  subP (.bracket (liftASq U P) (liftC U Q)) (.bracket P (liftNumber U Q))

/-- Bracket an annihilator tag with the extracted interior drift. -/
def driftTag (J U : ℂ) (P : RootProgram) : RootProgram :=
  .bracket (interiorDriftP J U) P

/-- Every actual Recipe constructor compiles to one explicit a-tag tree. -/
def compileA (J U : ℂ) : Recipe → RootProgram
  | .one => .ann
  | .neighbor => abP J U
  | .neighborReverse => abReverseP J U
  | .add R S => .add (compileA J U R) (compileA J U S)
  | .smul z R => .smul z (compileA J U R)
  | .mul R S => mulTag U (compileA J U R) (compileA J U S)
  | .drift R => driftTag J U (compileA J U R)

/-- Compile a recipe with the squared root annihilator tag. -/
def compileASq (J U : ℂ) (R : Recipe) : RootProgram := liftASq U (compileA J U R)

/-- Compile a recipe with the root creator tag. -/
def compileC (J U : ℂ) (R : Recipe) : RootProgram := liftC U (compileA J U R)

/-- Compile a recipe with the root number tag. -/
def compileNumber (J U : ℂ) (R : Recipe) : RootProgram := liftNumber U (compileA J U R)

/-- Expose the negative interior recipe by bracketing its creator tag with the root annihilator. -/
def compileExposure (J U : ℂ) (R : Recipe) : RootProgram :=
  .bracket (compileC J U R) .ann

/-- Compile the untagged interior operator by negating its exposure tree. -/
def compileInterior (J U : ℂ) (R : Recipe) : RootProgram :=
  .smul (-1) (compileExposure J U R)

/-- Maximum expanded word degree before cancellation, including scalar-zero terms. -/
def RootProgram.wordDegree : RootProgram → ℕ
  | .zero => 0
  | .ham => 1
  | .ann => 1
  | .cre => 1
  | .add P Q => max P.wordDegree Q.wordDegree
  | .smul _ P => P.wordDegree
  | .bracket P Q => P.wordDegree + Q.wordDegree

/-- Exact degree recurrence for this literal, unsimplified recursive compiler. -/
def aDegree : Recipe → ℕ
  | .one => 1
  | .neighbor => 19
  | .neighborReverse => 10
  | .add R S => max (aDegree R) (aDegree S)
  | .smul _ R => aDegree R
  | .mul R S => aDegree R + aDegree S + 17
  | .drift R => aDegree R + 16

private theorem eval_negP (G : SimpleGraph (Option V)) (J U : ℂ)
    (P : RootProgram) :
    RootProgram.eval G J U (negP P) = -RootProgram.eval G J U P := by
  change (-1 : ℂ) • RootProgram.eval G J U P = -RootProgram.eval G J U P
  exact neg_one_smul ℂ (RootProgram.eval G J U P)

private theorem eval_subP (G : SimpleGraph (Option V)) (J U : ℂ)
    (P Q : RootProgram) :
    RootProgram.eval G J U (subP P Q) =
      RootProgram.eval G J U P - RootProgram.eval G J U Q := by
  change RootProgram.eval G J U P + RootProgram.eval G J U (negP Q) = _
  rw [eval_negP, sub_eq_add_neg]

private theorem numberP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (numberP U) = number := by
  exact extract_number G J U hU

private theorem hopP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (hopP U) = extractedV G J U := by
  change comm (RootProgram.eval G J U (numberP U))
    (comm (RootProgram.eval G J U (numberP U)) (hamiltonian G J U)) =
      comm number (comm number (hamiltonian G J U))
  simp only [numberP_eval G J U hU]

private theorem remainderP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (remainderP U) = hamiltonian G J U - extractedV G J U := by
  change RootProgram.eval G J U (subP .ham (hopP U)) = _
  rw [eval_subP]
  change hamiltonian G J U - RootProgram.eval G J U (hopP U) = _
  rw [hopP_eval G J U hU]

private theorem cubicP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (cubicP U) = cubic := by
  change U⁻¹ • comm a (RootProgram.eval G J U (remainderP U)) = _
  rw [remainderP_eval G J U hU, a_root_remainder, inv_smul_smul₀ hU]

private theorem cubicReverseP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (cubicReverseP U) = cubicReverse := by
  change (-U)⁻¹ • comm c (RootProgram.eval G J U (remainderP U)) = _
  rw [remainderP_eval G J U hU, c_root_remainder,
    inv_smul_smul₀ (neg_ne_zero.mpr hU)]

private theorem aSqP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (aSqP U) = a ^ 2 := by
  change comm a (RootProgram.eval G J U (cubicP U)) = _
  rw [cubicP_eval G J U hU, root_a_cubic]

private theorem cSqP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (cSqP U) = c ^ 2 := by
  have hsmul (z : ℂ) (P : RootProgram) :
      RootProgram.eval G J U (.smul z P) = z • RootProgram.eval G J U P := rfl
  have hbracket (P Q : RootProgram) :
      RootProgram.eval G J U (.bracket P Q) =
        comm (RootProgram.eval G J U P) (RootProgram.eval G J U Q) := rfl
  have hcre : RootProgram.eval G J U .cre = (c : Op V) := rfl
  unfold cSqP
  rw [hsmul, hbracket, hcre, cubicReverseP_eval G J U hU,
    root_c_cubicReverse]
  exact (neg_one_smul ℂ (-((c : Op V) ^ 2))).trans
    (neg_neg ((c : Op V) ^ 2))

private theorem kerrP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (kerrP U) = rootKerr := by
  change (6 : ℂ)⁻¹ • RootProgram.eval G J U
    (subP (.bracket (cubicP U) (cubicReverseP U)) (.smul 2 (numberP U))) = _
  rw [eval_subP]
  change (6 : ℂ)⁻¹ • (comm (RootProgram.eval G J U (cubicP U))
    (RootProgram.eval G J U (cubicReverseP U)) -
      (2 : ℂ) • RootProgram.eval G J U (numberP U)) = _
  rw [cubicP_eval G J U hU, cubicReverseP_eval G J U hU, numberP_eval G J U hU]
  exact extract_rootKerr

private theorem interiorDriftP_eval (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    RootProgram.eval G J U (interiorDriftP J U) = interiorDrift G J U := by
  change RootProgram.eval G J U
    (subP (subP .ham (.smul U (kerrP U))) (hopP U)) = _
  rw [eval_subP, eval_subP]
  change hamiltonian G J U - U • RootProgram.eval G J U (kerrP U) -
    RootProgram.eval G J U (hopP U) = _
  rw [kerrP_eval G J U hU, hopP_eval G J U hU]
  exact extract_interiorDrift G J U

private theorem bP_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    RootProgram.eval G J U (bP J U) = b G := by
  change J⁻¹ • comm a (RootProgram.eval G J U (hopP U)) = _
  rw [hopP_eval G J U hU]
  exact extract_b G J U hJ

private theorem bReverseP_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    RootProgram.eval G J U (bReverseP J U) = bReverse G := by
  change (-J)⁻¹ • comm c (RootProgram.eval G J U (hopP U)) = _
  rw [hopP_eval G J U hU, c_extractedV, inv_smul_smul₀ (neg_ne_zero.mpr hJ)]

private theorem cbP_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    RootProgram.eval G J U (cbP J U) = c * b G := by
  change (2 * J)⁻¹ • (RootProgram.eval G J U (hopP U) +
    comm (RootProgram.eval G J U (numberP U))
      (RootProgram.eval G J U (hopP U))) = _
  simp only [hopP_eval G J U hU, numberP_eval G J U hU]
  rw [cb_extraction_identity,
    inv_smul_smul₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hJ)]

private theorem abReverseP_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    RootProgram.eval G J U (abReverseP J U) = a * bReverse G := by
  change (2 * J)⁻¹ • RootProgram.eval G J U
    (subP (hopP U) (.bracket (numberP U) (hopP U))) = _
  rw [eval_subP]
  change (2 * J)⁻¹ • (RootProgram.eval G J U (hopP U) -
    comm (RootProgram.eval G J U (numberP U))
      (RootProgram.eval G J U (hopP U))) = _
  simp only [hopP_eval G J U hU, numberP_eval G J U hU]
  rw [abReverse_extraction_identity,
    inv_smul_smul₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hJ)]

private theorem abP_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    RootProgram.eval G J U (abP J U) = a * b G := by
  change (2 : ℂ)⁻¹ • comm (RootProgram.eval G J U (aSqP U))
    (RootProgram.eval G J U (cbP J U)) = _
  rw [aSqP_eval G J U hU, cbP_eval G J U hJ hU,
    aSq_c_tag_identity (b_rootCommutes G),
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- Actual root commutation is derived with no coupling or evaluation premise. -/
theorem recipe_rootCommutes (G : SimpleGraph (Option V)) (J U : ℂ) (R : Recipe) :
    RootCommutes (Recipe.eval G J U R) := by
  induction R with
  | one => exact rootCommutes_one
  | neighbor => exact b_rootCommutes G
  | neighborReverse => exact bReverse_rootCommutes G
  | add R S hR hS => exact rootCommutes_add hR hS
  | smul z R hR => exact rootCommutes_smul z hR
  | mul R S hR hS => exact rootCommutes_mul hR hS
  | drift R hR =>
    exact rootCommutes_comm_local (interiorDrift_rootCommutes G J U) hR

/-- Structural exact semantics, retaining both orders of noncommuting factors. -/
theorem compileA_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileA J U R) = a * Recipe.eval G J U R := by
  induction R with
  | one =>
    change (a : Op V) = a * 1
    exact (mul_one _).symm
  | neighbor => exact abP_eval G J U hJ hU
  | neighborReverse => exact abReverseP_eval G J U hJ hU
  | add R S hR hS =>
    change RootProgram.eval G J U (compileA J U R) +
      RootProgram.eval G J U (compileA J U S) =
        a * (Recipe.eval G J U R + Recipe.eval G J U S)
    rw [hR, hS, mul_add]
  | smul z R hR =>
    change z • RootProgram.eval G J U (compileA J U R) =
      a * (z • Recipe.eval G J U R)
    rw [hR, mul_smul_comm]
  | mul R S hR hS =>
    have hsq : RootProgram.eval G J U (liftASq U (compileA J U R)) =
        a ^ 2 * Recipe.eval G J U R := by
      change (-1 : ℂ) • comm (RootProgram.eval G J U (cubicP U))
        (RootProgram.eval G J U (compileA J U R)) = _
      rw [cubicP_eval G J U hU, hR,
        cubic_a_tag_identity (recipe_rootCommutes G J U R)]
      exact
        (neg_one_smul ℂ ((-1 : ℂ) • ((a : Op V) ^ 2 * Recipe.eval G J U R))).trans
          ((congrArg (fun T : Op V => -T)
            (neg_one_smul ℂ ((a : Op V) ^ 2 * Recipe.eval G J U R))).trans
              (neg_neg ((a : Op V) ^ 2 * Recipe.eval G J U R)))
    have hc : RootProgram.eval G J U (liftC U (compileA J U S)) =
        c * Recipe.eval G J U S := by
      change (-2 : ℂ)⁻¹ • comm (RootProgram.eval G J U (cSqP U))
        (RootProgram.eval G J U (compileA J U S)) = _
      rw [cSqP_eval G J U hU, hS,
        cSq_a_tag_identity (recipe_rootCommutes G J U S),
        inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]
    have hn : RootProgram.eval G J U (liftNumber U (compileA J U S)) =
        number * Recipe.eval G J U S := by
      change (-2 : ℂ)⁻¹ • comm (RootProgram.eval G J U (cubicReverseP U))
        (RootProgram.eval G J U (compileA J U S)) = _
      rw [cubicReverseP_eval G J U hU, hS,
        cubicReverse_a_tag_identity (recipe_rootCommutes G J U S),
        inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]
    change RootProgram.eval G J U
      (subP (.bracket (liftASq U (compileA J U R)) (liftC U (compileA J U S)))
        (.bracket (compileA J U R) (liftNumber U (compileA J U S)))) =
          a * (Recipe.eval G J U R * Recipe.eval G J U S)
    rw [eval_subP]
    change comm (RootProgram.eval G J U (liftASq U (compileA J U R)))
      (RootProgram.eval G J U (liftC U (compileA J U S))) -
      comm (RootProgram.eval G J U (compileA J U R))
        (RootProgram.eval G J U (liftNumber U (compileA J U S))) = _
    rw [hsq, hc, hn, hR]
    exact tagged_multiplication (recipe_rootCommutes G J U R)
      (recipe_rootCommutes G J U S)
  | drift R hR =>
    change comm (RootProgram.eval G J U (interiorDriftP J U))
      (RootProgram.eval G J U (compileA J U R)) =
        a * comm (interiorDrift G J U) (Recipe.eval G J U R)
    rw [interiorDriftP_eval G J U hU, hR,
      drift_a_tag_identity (interiorDrift_rootCommutes G J U)]

theorem compileASq_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileASq J U R) = a ^ 2 * Recipe.eval G J U R := by
  change (-1 : ℂ) • comm (RootProgram.eval G J U (cubicP U))
    (RootProgram.eval G J U (compileA J U R)) = _
  rw [cubicP_eval G J U hU, compileA_eval G J U hJ hU R,
    cubic_a_tag_identity (recipe_rootCommutes G J U R)]
  exact
    (neg_one_smul ℂ ((-1 : ℂ) • ((a : Op V) ^ 2 * Recipe.eval G J U R))).trans
      ((congrArg (fun T : Op V => -T)
        (neg_one_smul ℂ ((a : Op V) ^ 2 * Recipe.eval G J U R))).trans
          (neg_neg ((a : Op V) ^ 2 * Recipe.eval G J U R)))

theorem compileC_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileC J U R) = c * Recipe.eval G J U R := by
  change (-2 : ℂ)⁻¹ • comm (RootProgram.eval G J U (cSqP U))
    (RootProgram.eval G J U (compileA J U R)) = _
  rw [cSqP_eval G J U hU, compileA_eval G J U hJ hU R,
    cSq_a_tag_identity (recipe_rootCommutes G J U R),
    inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]

theorem compileNumber_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileNumber J U R) = number * Recipe.eval G J U R := by
  change (-2 : ℂ)⁻¹ • comm (RootProgram.eval G J U (cubicReverseP U))
    (RootProgram.eval G J U (compileA J U R)) = _
  rw [cubicReverseP_eval G J U hU, compileA_eval G J U hJ hU R,
    cubicReverse_a_tag_identity (recipe_rootCommutes G J U R),
    inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]

theorem compileExposure_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileExposure J U R) = -Recipe.eval G J U R := by
  change comm (RootProgram.eval G J U (compileC J U R)) (a : Op V) = _
  rw [compileC_eval G J U hJ hU R]
  exact expose_interior (recipe_rootCommutes G J U R)

theorem compileInterior_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootProgram.eval G J U (compileInterior J U R) = Recipe.eval G J U R := by
  change (-1 : ℂ) • RootProgram.eval G J U (compileExposure J U R) = _
  rw [compileExposure_eval G J U hJ hU R]
  exact (neg_one_smul ℂ (-(Recipe.eval G J U R : Op V))).trans
    (neg_neg (Recipe.eval G J U R : Op V))

/-- One literal c-program has the indicated semantics in both arbitrary hosts. -/
theorem same_c_program_both_hosts {W : Type v} [Fintype W]
    (G : SimpleGraph (Option V)) (G' : SimpleGraph (Option W)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    let P := compileC J U R
    RootProgram.eval G J U P = (c : Op V) * Recipe.eval G J U R ∧
    RootProgram.eval G' J U P = (c : Op W) * Recipe.eval G' J U R ∧
    comm (RootProgram.eval G J U P) (a : Op V) = -Recipe.eval G J U R ∧
    comm (RootProgram.eval G' J U P) (a : Op W) = -Recipe.eval G' J U R := by
  dsimp only
  exact ⟨compileC_eval G J U hJ hU R, compileC_eval G' J U hJ hU R,
    compileExposure_eval G J U hJ hU R, compileExposure_eval G' J U hJ hU R⟩

/-- Raw syntactic degree; no coupling-nonzero premise is needed. -/
theorem compileA_wordDegree_eq (J U : ℂ) (R : Recipe) :
    RootProgram.wordDegree (compileA J U R) = aDegree R := by
  have hcubic : RootProgram.wordDegree (cubicP U) = 8 := by rfl
  have hcSq : RootProgram.wordDegree (cSqP U) = 9 := by rfl
  have hcubicReverse : RootProgram.wordDegree (cubicReverseP U) = 8 := by rfl
  have hB : RootProgram.wordDegree (interiorDriftP J U) = 16 := by rfl
  induction R with
  | one => rfl
  | neighbor => rfl
  | neighborReverse => rfl
  | add R S hR hS =>
    change max (RootProgram.wordDegree (compileA J U R))
      (RootProgram.wordDegree (compileA J U S)) = max (aDegree R) (aDegree S)
    rw [hR, hS]
  | smul z R hR => exact hR
  | mul R S hR hS =>
    change max
      ((RootProgram.wordDegree (cubicP U) + RootProgram.wordDegree (compileA J U R)) +
        (RootProgram.wordDegree (cSqP U) + RootProgram.wordDegree (compileA J U S)))
      (RootProgram.wordDegree (compileA J U R) +
        (RootProgram.wordDegree (cubicReverseP U) +
          RootProgram.wordDegree (compileA J U S))) = aDegree R + aDegree S + 17
    rw [hcubic, hcSq, hcubicReverse, hR, hS]
    omega
  | drift R hR =>
    change RootProgram.wordDegree (interiorDriftP J U) +
      RootProgram.wordDegree (compileA J U R) = aDegree R + 16
    rw [hB, hR]
    omega

theorem compileC_wordDegree_eq (J U : ℂ) (R : Recipe) :
    RootProgram.wordDegree (compileC J U R) = aDegree R + 9 := by
  have hcSq : RootProgram.wordDegree (cSqP U) = 9 := by rfl
  change RootProgram.wordDegree (cSqP U) +
    RootProgram.wordDegree (compileA J U R) = aDegree R + 9
  rw [hcSq, compileA_wordDegree_eq]
  omega

end AbPhLean.C143ActualRootProgram

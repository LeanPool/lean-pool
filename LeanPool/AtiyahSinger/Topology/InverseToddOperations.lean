/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.InverseTodd

/-!
# Naturality and root reconstruction of the original inverse Todd class

Public module ID: M1913.

The inverse normalized Todd series defines a multiplicative sequence on the
actual original integral Chern classes. Its components are invariant under
actual bundle isomorphisms, natural under pullback, and multiplicative for the
actual direct sum. On the original rank flag they are the finite coefficients
of the product of that same inverse series over the specified range-line roots.

These identities use the original cup products and canonical degree transports.
They impose no global rank bound, dimension bound, or Euler cancellation.
Source: SG III.11, multiplicative sequences, and III.12, the inverse Todd factor.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle CategoryTheory

universe u v w

variable {X : Type u} [TopologicalSpace X]
  (E : X → Type v) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E)

attribute [local instance] sumTopology isFiniteRank_sum

variable (F : X → Type w) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (hF : ContinuousHermitianMetric F)

/-- An actual continuous complex bundle isomorphism preserves inverse Todd components. -/
theorem inverseToddClassComponent_eq_of_iso (e : Iso E F) (k : ℕ) :
    inverseToddClassComponent E h k = inverseToddClassComponent F hF k := by
  -- The same finite universal polynomial receives equal original integral Chern classes.
  unfold inverseToddClassComponent
  simp_rw [globalChernClass_eq_of_iso E h F hF e]

/-- The actual direct sum gives a finite inverse Todd convolution in each degree. -/
theorem inverseToddClassComponent_sum (k : ℕ) :
    inverseToddClassComponent (E ×ᵇ F) (h.sum hF) k =
      ∑ i : Fin (k + 1),
        (eqToIso (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]) :
          singularCohomology ℚ X (2 * (i.val + (k - i.val))) ≅
            singularCohomology ℚ X (2 * k)).hom
          (singularCohomologyEvenCup ℚ X i.val (k - i.val)
            (inverseToddClassComponent E h i.val)
            (inverseToddClassComponent F hF (k - i.val))) := by
  /- Stage 1: the original Whitney formula identifies the Chern sequence
  of the actual sum with the Cauchy product of the two original sequences.
  Rationalization preserves these cups and the unit.
  Stage 2: apply the universal multiplicative-sequence polynomial identity
  for the normalized inverse Todd series. Weighted homogeneity permits its evaluation
  in the original even cohomology degree by degree: the explicit finite
  monomial evaluator uses the same cups. Degree k gives precisely the finite
  displayed convolution. Empty or varying local ranks require no truncation. -/
  classical
  have hseries : (toddCharacteristicSeries⁻¹).constantCoeff = 1 := by
    simp [characteristicSeries_normalization.1]
  let b := rationalizedChernSeries (globalChernClass E h)
  let c := rationalizedChernSeries (globalChernClass F hF)
  let d := rationalizedChernSeries (globalChernClass (E ×ᵇ F) (h.sum hF))
  have hd : d = b * c :=
    rationalizedChernSeries_mul _ _ _ (globalChernClass_sum E h F hF
      (E ×ᵇ F) (h.sum hF) (Iso.refl _))
  -- Both input series have the original unit coefficient, including on empty bases.
  have hb : b.constantCoeff = 1 := by
    change singularEvenCohomologyOf ℚ X 0
      (singularCohomologyRationalization X 0 (globalChernClass E h 0)) = 1
    rw [globalChernClass_zero]
    exact (congrArg (singularEvenCohomologyOf ℚ X 0)
      (singularCohomologyRationalization_one X)).trans (singularEvenCohomologyOf_one ℚ X)
  have hc : c.constantCoeff = 1 := by
    change singularEvenCohomologyOf ℚ X 0
      (singularCohomologyRationalization X 0 (globalChernClass F hF 0)) = 1
    rw [globalChernClass_zero]
    exact (congrArg (singularEvenCohomologyOf ℚ X 0)
      (singularCohomologyRationalization_one X)).trans (singularEvenCohomologyOf_one ℚ X)
  -- Weighted homogeneity identifies each transformed coefficient with its inverse Todd class.
  have hEvalE (j : ℕ) : singularEvenCohomologyOf ℚ X j (inverseToddClassComponent E h j) =
      PowerSeries.coeff j (MultiplicativeSequence.transform (toddCharacteristicSeries⁻¹) b) := by
    simp only [inverseToddClassComponent, MultiplicativeSequence.transform, PowerSeries.coeff_mk,
      b, rationalizedChernSeries]
    exact singularEvenCohomologyOf_weightedPolynomial X _ _ _ j
      (MultiplicativeSequence.polynomial_isWeightedHomogeneous (toddCharacteristicSeries⁻¹) j)
  have hEvalF (j : ℕ) : singularEvenCohomologyOf ℚ X j (inverseToddClassComponent F hF j) =
      PowerSeries.coeff j (MultiplicativeSequence.transform (toddCharacteristicSeries⁻¹) c) := by
    simp only [inverseToddClassComponent, MultiplicativeSequence.transform, PowerSeries.coeff_mk,
      c, rationalizedChernSeries]
    exact singularEvenCohomologyOf_weightedPolynomial X _ _ _ j
      (MultiplicativeSequence.polynomial_isWeightedHomogeneous (toddCharacteristicSeries⁻¹) j)
  have hSum (j : ℕ) :
      singularEvenCohomologyOf ℚ X j (inverseToddClassComponent (E ×ᵇ F) (h.sum hF) j) =
      PowerSeries.coeff j (MultiplicativeSequence.transform (toddCharacteristicSeries⁻¹) d) := by
    simp only [inverseToddClassComponent, MultiplicativeSequence.transform, PowerSeries.coeff_mk,
      d, rationalizedChernSeries]
    exact singularEvenCohomologyOf_weightedPolynomial X _ _ _ j
      (MultiplicativeSequence.polynomial_isWeightedHomogeneous (toddCharacteristicSeries⁻¹) j)
  -- The universal multiplication identity now applies to the actual Chern coefficient series.
  apply singularEvenCohomologyOf_injective ℚ X k
  rw [hSum, hd, MultiplicativeSequence.transform_mul (toddCharacteristicSeries⁻¹)
    hseries b c hb hc, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [singularEvenCohomologyOf_eqToIso ℚ X
    (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)), singularEvenCohomologyOf_cup, hEvalE, hEvalF]

attribute [local instance] isFiniteRank_pullback

/-- Pullback preserves the actual inverse Todd component on the original pulled-back bundle. -/
theorem inverseToddClassComponent_pullback {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, X)) (k : ℕ) :
    singularCohomologyPullback ℚ f (2 * k) (inverseToddClassComponent E h k) =
      inverseToddClassComponent ((f : Y → X) *ᵖ E) (h.pullback f) k := by
  /- Naturality of the original integral Chern classes and rationalization
  identifies all polynomial inputs. Naturality of the explicit finite
  weighted evaluator then gives this equality. The target is the same
  original pullback family, total topology and pulled-back metric. -/
  unfold inverseToddClassComponent
  rw [singularCohomologyWeightedPolynomial_pullback X f
    (fun i : Fin k ↦ i.val + 1) (fun i ↦
      singularCohomologyRationalization X (2 * (i.val + 1))
        (globalChernClass E h (i.val + 1)))
    (MultiplicativeSequence.polynomial (toddCharacteristicSeries⁻¹) k) k]
  congr 1
  funext i
  rw [← singularCohomologyRationalization_naturality]
  congr 1
  exact (globalChernClass_pullback E h f ((f : Y → X) *ᵖ E) (h.pullback f)
    (Iso.refl _) (i.val + 1)).symm

section OriginalFlags

variable (V : X → Type u) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace Unit V)] [IsFiniteRank V]
  (hV : ContinuousHermitianMetric V)

attribute [local instance] rankFlagTopology

/-- Each original rank flag reconstructs the inverse Todd class from its actual line roots. -/
theorem inverseToddClassComponent_rankFlag_pullback (r k : ℕ) :
    singularCohomologyPullback ℚ
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(rankStratum V r, X)).comp
          (rankFlagProjection V hV r)) (2 * k) (inverseToddClassComponent V hV k) =
      singularCohomologyWeightedPolynomial (RankFlagBundle V hV r)
        (fun _ : Fin r ↦ 1)
        (fun i ↦ singularCohomologyRationalization (RankFlagBundle V hV r) 2
          (rankFlagChernRoot V hV r i))
        (PowerSeries.coeff k (MultiplicativeSequence.rootProduct (toddCharacteristicSeries⁻¹) r))
        k :=
  weightedChernComponent_rankFlag_pullback V hV (toddCharacteristicSeries⁻¹)
    (by simp [characteristicSeries_normalization.1]) r k

end OriginalFlags

end AtiyahSinger.ComplexBundle

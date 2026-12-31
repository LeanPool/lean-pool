/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Dynamics.MarkedEvaluationHeightBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.CommonMarkedMultidegree
public import LeanPool.OrdinaryChowla.Progressions.Estimates.MultidegreeIntegralModel

/-! # Common Marked Frequency Model -/

@[expose] public section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

theorem exists_bounded_integral_model_with_frequency
    {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
    (e : Basis (Fin d) ℚ L)
    (b : ∀ a, Basis (Fin (finrank ℚ (F.layer a))) ℚ (F.layer a))
    {H : ℕ} (hb : ∀ a i j, RationalHeightLE (e.repr ((b a) i).val j) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (ξ : L →ₗ[ℚ] ℚ) (hξ : ∀ i, RationalHeightLE (ξ (e i)) H)
    (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (d ^ 3) * (l * H ^ d) ∧
      ∃ D : RationalFilteredNilmanifold L s d, ∃ M : D.MultidegreeStructure bound,
        M.filtration = F ∧ D.basis = e ∧ D.grid = B ∧
        bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
        (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
        ∀ p : ℝ, (d : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p → (H : ℝ) ≤ Real.exp p → M.ComplexityLE p := by
  classical
  let k := arrayDenominator (fun i => ξ (e i))
  have hk : 0 < k := arrayDenominator_pos _
  have hkH : k ≤ H ^ d := by
    simpa only [Fintype.card_fin] using arrayDenominator_le (fun i => ξ (e i)) (fun i => (hξ i).2)
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, hDe, hDB, hcoords, hcomplex⟩ :=
    F.exists_bounded_integral_model e b hb hc (l * k) (Nat.mul_pos hl hk)
  refine ⟨B, hB, (dvd_mul_right l k).trans hdiv,
    hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left l hkH)),
    D, M, hMF, hDe, hDB, hcoords, ?_, hcomplex⟩
  intro z hz
  have hgrid : D.basis.equivFun z.coord ∈ scaledIntegerGrid B := by
    rw [← hcoords]
    change (⟨D.basis.equivFun.symm (D.basis.equivFun z.coord)⟩ : D.filtration.Group) ∈ D.lattice
    simpa only [LinearEquiv.symm_apply_apply] using hz
  rw [hDe] at hgrid
  apply coordinateGrid_functional_integral e ξ k B ((dvd_mul_left k l).trans hdiv)
    (fun i => ⟨clearedArray (fun j => ξ (e j)) i, (clearedArray_cast _ i).symm⟩) hgrid

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

theorem markedPolynomialValueHeight_le_exp (s n T K A : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hs : (s : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    ((A ^ s * ((n + 1) * (T * K) ^ n) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  have hpower : ((A ^ s : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hA _
      _ = Real.exp ((s : ℝ) * p) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hs, hp, sq_nonneg p])
  have hproduct : ((T * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hT hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (p + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hp, sq_nonneg p])
  have hsum := rational_sum_cost_le_exp n (T * K) hp 2 1 hproduct
    (by simpa only [pow_one] using hn.trans (by linarith only [hp] : p ≤ p + 2))
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp ((p + 2) ^ 2) * Real.exp ((p + 2) ^ 4) :=
      mul_le_mul hpower hsum (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((p + 2) ^ 2 + (p + 2) ^ 4) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hpow : (p + 2) ^ 2 ≤ (p + 2) ^ 4 :=
        pow_le_pow_right₀ (by linarith only [hp]) (by decide)
      calc
        _ ≤ 2 * (p + 2) ^ 4 := by linarith only [hpow]
        _ ≤ (p + 2) * (p + 2) ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
        _ = (p + 2) ^ 5 := by ring

theorem markedQuotientFrequencyHeight_le_exp (s n a d m u H K A : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hs : (s + 1 : ℕ) ≤ p)
    (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ p) (hu : (u : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    (markedQuotientFrequencyHeight s n a d m u H K A : ℝ) ≤
      Real.exp ((p + 2) ^ ((5082 * s + 3566) * 8)) := by
  let g := 5082 * s + 3564
  let R := (p + 2) ^ g
  let T := lieTreeHeight n H s
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let Q := rationalKernelHeight m B
  let E := (d + 1) * (B * Q) ^ d
  let V := A ^ s * ((n + 1) * (T * K) ^ n)
  have hpR : p ≤ R := le_power_budget hp (by dsimp [g]; omega)
  have hR : 0 ≤ R := hp.trans hpR
  have hE : (E : ℝ) ≤ Real.exp R := by
    have he : E ≤ markedQuotientHeight s n a d m 0 H := Nat.le_max_right _ _
    exact (Nat.cast_le.mpr he).trans
      (markedQuotientHeight_le_exp s n a d m 0 H hp hs hn ha hd hm (by simpa using hp) hH)
  let z := 6 * s + 2
  let S := (p + 2) ^ z
  have hpS : p ≤ S := le_power_budget hp (by dsimp [z]; omega)
  have hS : 0 ≤ S := hp.trans hpS
  have hsS : (s : ℝ) ≤ S := by
    have hss : (s : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.le_succ s
    exact hss.trans (hs.trans hpS)
  have hV₀ := markedPolynomialValueHeight_le_exp s n T K A hS hsS (hn.trans hpS)
    (lieTreeHeight_le_exp n H s hp hn hH)
    (hK.trans (Real.exp_le_exp.mpr hpS)) (hA.trans (Real.exp_le_exp.mpr hpS))
  have hV : (V : ℝ) ≤ Real.exp R := by
    have hb := exponential_budget_comp hp hS z 5 le_rfl hV₀
    apply hb.trans (Real.exp_le_exp.mpr ?_)
    exact pow_le_pow_right₀ (by linarith only [hp]) (by dsimp [g, z]; omega)
  have hfreq := embedding_coordinate_height_budget u u E V hR (hu.trans hpR) (hu.trans hpR) hE hV
  have hout := exponential_budget_comp hp hR g 8 le_rfl hfreq
  exact hout

theorem markedQuotientJointHeight_le_exp (s n a d m q u H K A : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hs : (s + 1 : ℕ) ≤ p)
    (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p) (hu : (u : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    ((max (markedQuotientHeight s n a d m q H)
      (markedQuotientFrequencyHeight s n a d m u H K A) : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ ((5082 * s + 3566) * 8)) := by
  rw [Nat.cast_max]
  apply max_le
  · apply (markedQuotientHeight_le_exp s n a d m q H hp hs hn ha hd hm hq hH).trans
      (Real.exp_le_exp.mpr ?_)
    exact pow_le_pow_right₀ (by linarith only [hp]) (by omega)
  · exact markedQuotientFrequencyHeight_le_exp s n a d m u H K A hp hs hn ha hd hm hu hH hK hA

end Erdos3

end

section

namespace Erdos3

open Module

/-- Common height bound for the marked quotient and its frequency. -/
def markedQuotientJointHeight (s n a d m q u H K A : ℕ) : ℕ :=
  max (markedQuotientHeight s n a d m q H) (markedQuotientFrequencyHeight s n a d m u H K A)

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

end Erdos3

end

section

namespace Erdos3

theorem integral_frequency_grid_allowance_le_exp (K d H l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((K * H ^ (d ^ 3) * (l * H ^ d) : ℕ) : ℝ) ≤
      Real.exp (((p + 2) ^ 2 + (K + 5 : ℕ)) ^ (K + 5)) := by
  have hpQ : p ≤ (p + 2) ^ 2 := le_power_budget hp (by decide)
  have hlQ : ((l * H ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ Real.exp p * Real.exp p ^ d :=
        mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _)
          (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (p + (d : ℝ) * p) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hp, hd, sq_nonneg p])
  exact integral_grid_allowance_le_exp K d H (l * H ^ d) (hp.trans hpQ) (hd.trans hpQ)
    (hH.trans (Real.exp_le_exp.mpr hpQ)) hlQ

/-- Height budget for the marked frequency in terms of the shift input bound. -/
noncomputable def markedFrequencyHeightBudget (s : ℕ) (p : ℝ) : ℝ :=
  (markedShiftInputBudget s p + 2) ^ ((5082 * s + 3566) * 8)

/-- Complexity budget for the marked frequency model including BCH denominators. -/
noncomputable def markedFrequencyModelBudget (s : ℕ) (p : ℝ) : ℝ :=
  markedFrequencyHeightBudget s p +
    ((markedFrequencyHeightBudget s p + 2) ^ 2 + (bchIntegralDenominatorBound (s + 1) + 5 : ℕ)) ^
      (bchIntegralDenominatorBound (s + 1) + 5)

theorem markedShiftInputBudget_le_frequencyHeight (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedShiftInputBudget s p ≤ markedFrequencyHeightBudget s p :=
  le_power_budget (markedShiftInputBudget_nonneg s hp) (by omega)

theorem markedFrequencyHeightBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ markedFrequencyHeightBudget s p :=
  (markedShiftInputBudget_nonneg s hp).trans (markedShiftInputBudget_le_frequencyHeight s hp)

theorem markedFrequencyHeightBudget_le_model (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedFrequencyHeightBudget s p ≤ markedFrequencyModelBudget s p := by
  have hQ := markedFrequencyHeightBudget_nonneg s hp
  exact le_add_of_nonneg_right (by positivity)

theorem exists_markedFrequencyModel_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → markedFrequencyModelBudget s p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X * Polynomial.C (s + 1) * (Polynomial.X + 1) ^ s +
    Polynomial.X + Polynomial.C (s + 1)
  let U : Polynomial ℕ := (Q + 2) ^ ((5082 * s + 3566) * 8)
  let K := bchIntegralDenominatorBound (s + 1) + 5
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget (U + ((U + 2) ^ 2 + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa only [markedFrequencyModelBudget, markedFrequencyHeightBudget, markedShiftInputBudget,
    Q, U, K, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
    Nat.coe_castRingHom] using h p hp

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

end Erdos3.NativeRankRelation.CommonData

end

end OAI

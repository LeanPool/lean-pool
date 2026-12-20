/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStoppedTaylorGrid

/-! # Finite adapted L² sums with the original driver's exact time budget
The field grows across cells. Previous increments and left-node coefficients
are observed in the available past. Tested cancellation uses that field,
not independence of already weighted stochastic cells. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- One whole original driver cell with its time-frozen coefficients. -/
def nativeAdaptedCell {Ω ι : Type*} [Fintype ι] (a dW : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, a i ω * dW i ω

/-- Actual finite step sum on the same driver, through the given date. -/
def nativeAdaptedCurrent {Ω ι : Type*} [Fintype ι] (a dW : ℕ → ι → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  ∑ k ∈ range n, nativeAdaptedCell (a k) (dW k) ω

private theorem integrable_signed_product_of_coeff_cap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T a : Ω → ℝ) (Tm : Measurable T) (am : Measurable a)
    (Ti : Integrable T P) (C : ℝ) (b : ∀ ω, ‖a ω‖ ≤ C) : Integrable (fun ω => T ω * a ω) P := by
  refine (Ti.norm.const_mul C).mono' (Tm.mul am).aestronglyMeasurable ?_
  exact
    Filter.Eventually.of_forall fun ω => by
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (b ω) (norm_nonneg _)

/-- Tested orthogonality of the actual full fresh cell to any integrable
signed past expression. The random past expression may be the preceding
partial stochastic sum or a stopped past indicator. -/
theorem native_adapted_cell_test_zero {Ω ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (F : MeasurableSpace Ω) (sub : F ≤ M)
    (a dW : ι → Ω → ℝ) (T : Ω → ℝ) (C : ℝ) (pa : ∀ j, @Measurable Ω ℝ F _ (a j))
    (tm : @Measurable Ω ℝ F _ T) (Ti : Integrable T P) (cap : ∀ j ω, ‖a j ω‖ ≤ C)
    (dm : ∀ j, @Measurable Ω ℝ M _ (dW j))
    (fresh : Indep F ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => dW j ω)) P)
    (dInt : ∀ j, Integrable (dW j) P) (dZero : ∀ j, (∫ ω, dW j ω ∂P) = 0) :
    Integrable (fun ω => T ω * nativeAdaptedCell a dW ω) P ∧
      (∫ ω, T ω * nativeAdaptedCell a dW ω ∂P) = 0 := by
  let : MeasurableSpace Ω := M
  let f (j : ι) (ω : Ω) := (T ω * a j ω) * dW j ω
  have term (j : ι) : Integrable (f j) P ∧ (∫ ω, f j ω ∂P) = 0 :=
    native_adapted_driver_linear_zero P F sub dW j (fun ω => T ω * a j ω) fresh (dm j)
      (tm.mul (pa j))
      (integrable_signed_product_of_coeff_cap P T (a j) (tm.mono sub le_rfl)
        ((pa j).mono sub le_rfl) Ti C (cap j))
      (dInt j) (dZero j)
  have eq : (fun ω => T ω * nativeAdaptedCell a dW ω) = fun ω => ∑ j, f j ω := by
    funext ω
    simp only [nativeAdaptedCell, mul_sum, f, mul_assoc]
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun j _ => (term j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (term j).1)]
  exact sum_eq_zero fun j _ => (term j).2

/-- The original coordinate-axis payment gives the exact whole-step
square identity; no independent physical rows are introduced. -/
theorem native_adapted_cell_square {Ω ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (F : MeasurableSpace Ω) (sub : F ≤ M)
    (a dW : ι → Ω → ℝ) (C h : ℝ) (Cp : 0 ≤ C) (pa : ∀ j, @Measurable Ω ℝ F _ (a j))
    (cap : ∀ j ω, ‖a j ω‖ ≤ C) (dm : ∀ j, @Measurable Ω ℝ M _ (dW j))
    (fresh : Indep F ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => dW j ω)) P)
    (axes : iIndepFun dW P) (dInt : ∀ j, Integrable (dW j) P)
    (dZero : ∀ j, (∫ ω, dW j ω ∂P) = 0) (dsInt : ∀ j, Integrable (fun ω => (dW j ω) ^ 2) P)
    (dsEq : ∀ j, (∫ ω, (dW j ω) ^ 2 ∂P) = h) :
    Integrable (fun ω => (nativeAdaptedCell a dW ω) ^ 2) P ∧
      (∫ ω, (nativeAdaptedCell a dW ω) ^ 2 ∂P) = h * ∫ ω, ∑ j, (a j ω) ^ 2 ∂P := by
  classical
  let : MeasurableSpace Ω := M
  let b (i j : ι) (ω : Ω) := a i ω * a j ω
  let f (i j : ι) (ω : Ω) := b i j ω * (dW i ω * dW j ω)
  have bm (i j : ι) : @Measurable Ω ℝ F _ (b i j) := (pa i).mul (pa j)
  have bi (i j : ι) : Integrable (b i j) P := by
    refine (integrable_const (C * C)).mono' ((bm i j).mono sub le_rfl).aestronglyMeasurable ?_
    exact
      Filter.Eventually.of_forall fun ω => by
        change ‖a i ω * a j ω‖ ≤ C * C
        rw [norm_mul]
        exact mul_le_mul (cap i ω) (cap j ω) (norm_nonneg _) Cp
  have test (i j : ι) :=
    native_signed_adapted_driver_pair P F sub dW h dm fresh axes dInt dsInt dZero dsEq i j
      (b i j) (bm i j) (bi i j)
  have fs (i : ι) : Integrable (fun ω => ∑ j, f i j ω) P :=
    integrable_finsetSum _ fun j _ => (test i j).1
  have eq : (fun ω => (nativeAdaptedCell a dW ω) ^ 2) = fun ω => ∑ i, ∑ j, f i j ω := by
    funext ω
    simp only [nativeAdaptedCell, pow_two]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [f, b]
    ring
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => fs i), ?_⟩
  have diag (i : ι) : (∫ ω, ∑ j, f i j ω ∂P) = h * ∫ ω, (a i ω) ^ 2 ∂P := by
    rw [integral_finsetSum _ (fun j _ => (test i j).1), sum_eq_single i]
    · simpa only [b, pow_two, ite_true] using (test i i).2
    · intro j _ hj
      simpa only [ite_eq_right (Ne.symm hj)] using (test i j).2
    · simp
  have asq (j : ι) : Integrable (fun ω => (a j ω) ^ 2) P := by
    simpa only [pow_two] using bi j j
  rw [integral_finsetSum _ (fun i _ => fs i), integral_finsetSum _ (fun j _ => asq j),
    mul_sum]
  exact sum_congr rfl fun i _ => diag i

/-- Real L² isometry of the exact whole adapted finite current. Distinct
time cells cancel via a tested product with the actual earlier partial
sum, and each live cell pays its own physical duration h_k. -/
theorem native_adapted_grid_isometry {Ω ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (F : ℕ → MeasurableSpace Ω)
    (fmono : Monotone F) (sub : ∀ k, F k ≤ M) (a dW : ℕ → ι → Ω → ℝ) (C : ℝ) (h : ℕ → ℝ)
    (Cp : 0 ≤ C) (pa : ∀ k j, @Measurable Ω ℝ (F k) _ (a k j)) (cap : ∀ k j ω, ‖a k j ω‖ ≤ C)
    (next : ∀ k j, @Measurable Ω ℝ (F (k + 1)) _ (dW k j))
    (fresh :
      ∀ k,
        Indep (F k) ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => dW k j ω)) P)
    (axes : ∀ k, iIndepFun (dW k) P) (dInt : ∀ k j, Integrable (dW k j) P)
    (dZero : ∀ k j, (∫ ω, dW k j ω ∂P) = 0)
    (dsInt : ∀ k j, Integrable (fun ω => (dW k j ω) ^ 2) P)
    (dsEq : ∀ k j, (∫ ω, (dW k j ω) ^ 2 ∂P) = h k) (n : ℕ) :
    Integrable (nativeAdaptedCurrent a dW n) P ∧
      Integrable (fun ω => (nativeAdaptedCurrent a dW n ω) ^ 2) P ∧
        (∫ ω, (nativeAdaptedCurrent a dW n ω) ^ 2 ∂P) =
          ∑ k ∈ range n, h k * ∫ ω, ∑ j, (a k j ω) ^ 2 ∂P := by
  classical
  let S := nativeAdaptedCurrent a dW
  let Y k := nativeAdaptedCell (a k) (dW k)
  have dn (k : ℕ) (j : ι) : Measurable (dW k j) := (next k j).mono (sub (k + 1)) le_rfl
  have Sc (k : ℕ) : S (k + 1) = fun ω => S k ω + Y k ω := by
    funext ω
    exact sum_range_succ _ _
  have Sm (k : ℕ) : @Measurable Ω ℝ (F k) _ (S k) := by
    let : MeasurableSpace Ω := F k
    exact
      measurable_fun_sum _ fun j hj =>
        measurable_fun_sum _ fun i _ =>
          ((pa j i).mono (fmono (Nat.le_of_lt (mem_range.mp hj))) le_rfl).mul
            ((next j i).mono (fmono (mem_range.mp hj)) le_rfl)
  have Yi (k : ℕ) : Integrable (Y k) P := by
    have p :=
      native_adapted_cell_test_zero P (F k) (sub k) (a k) (dW k) (fun _ => 1) C (pa k)
        measurable_const (integrable_const 1) (cap k) (dn k) (fresh k) (dInt k) (dZero k)
    simpa only [one_mul] using p.1
  induction n with
  |
    zero =>
    have eq : nativeAdaptedCurrent a dW 0 = (fun _ => 0) := by
      funext ω
      simp [nativeAdaptedCurrent]
    rw [eq]
    simp
  | succ k
    hk =>
    have test :=
      native_adapted_cell_test_zero P (F k) (sub k) (a k) (dW k) (S k) C (pa k) (Sm k) hk.1
        (cap k) (dn k) (fresh k) (dInt k) (dZero k)
    have q :=
      native_adapted_cell_square P (F k) (sub k) (a k) (dW k) C (h k) Cp (pa k) (cap k) (dn k)
        (fresh k) (axes k) (dInt k) (dZero k) (dsInt k) (dsEq k)
    have sq_id :
      (fun ω => (S (k + 1) ω) ^ 2) = fun ω =>
        ((S k ω) ^ 2 + 2 * (S k ω * Y k ω)) + (Y k ω) ^ 2 := by
      funext ω
      rw [Sc]
      ring
    have Ii : Integrable (fun ω => 2 * (S k ω * Y k ω)) P := test.1.const_mul 2
    have mid : (∫ ω, 2 * (S k ω * Y k ω) ∂P) = 0 := by
      rw [integral_const_mul, test.2, mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · change Integrable (S (k + 1)) P
      rw [Sc]
      exact hk.1.add (Yi k)
    · change Integrable (fun ω => (S (k + 1) ω) ^ 2) P
      rw [sq_id]
      exact (hk.2.1.add Ii).add q.1
    · change (∫ ω, (S (k + 1) ω) ^ 2 ∂P) = _
      have e1 :
        (∫ ω, ((S k ω) ^ 2 + 2 * (S k ω * Y k ω)) + (Y k ω) ^ 2 ∂P) =
          (∫ ω, (S k ω) ^ 2 + 2 * (S k ω * Y k ω) ∂P) + (∫ ω, (Y k ω) ^ 2 ∂P) :=
        integral_add (hk.2.1.add Ii) q.1
      have e2 :
        (∫ ω, (S k ω) ^ 2 + 2 * (S k ω * Y k ω) ∂P) =
          (∫ ω, (S k ω) ^ 2 ∂P) + (∫ ω, 2 * (S k ω * Y k ω) ∂P) :=
        integral_add hk.2.1 Ii
      rw [sq_id, e1, e2, mid, add_zero]
      change
        (∫ ω, (nativeAdaptedCurrent a dW k ω) ^ 2 ∂P) +
            (∫ ω, (nativeAdaptedCell (a k) (dW k) ω) ^ 2 ∂P) =
          _
      rw [hk.2.2, q.2, sum_range_succ]

/-- Exact same-driver L² freezing error for two left coefficients read on
one common physical refinement. Neither sample nor Brownian increments are
changed by the subtraction. This is the estimate to which original
coefficient continuity and completion can be applied. -/
theorem native_adapted_same_driver_difference {Ω ι : Type*} [M : MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (F : ℕ → MeasurableSpace Ω) (fmono : Monotone F) (sub : ∀ k, F k ≤ M)
    (a b dW : ℕ → ι → Ω → ℝ) (Ca Cb : ℝ) (h : ℕ → ℝ) (Cap : 0 ≤ Ca) (Cbp : 0 ≤ Cb)
    (pa : ∀ k j, @Measurable Ω ℝ (F k) _ (a k j))
    (pb : ∀ k j, @Measurable Ω ℝ (F k) _ (b k j)) (capa : ∀ k j ω, ‖a k j ω‖ ≤ Ca)
    (capb : ∀ k j ω, ‖b k j ω‖ ≤ Cb) (next : ∀ k j, @Measurable Ω ℝ (F (k + 1)) _ (dW k j))
    (fresh :
      ∀ k,
        Indep (F k) ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => dW k j ω)) P)
    (axes : ∀ k, iIndepFun (dW k) P) (dInt : ∀ k j, Integrable (dW k j) P)
    (dZero : ∀ k j, (∫ ω, dW k j ω ∂P) = 0)
    (dsInt : ∀ k j, Integrable (fun ω => (dW k j ω) ^ 2) P)
    (dsEq : ∀ k j, (∫ ω, (dW k j ω) ^ 2 ∂P) = h k) (n : ℕ) :
    Integrable (fun ω => (nativeAdaptedCurrent a dW n ω - nativeAdaptedCurrent b dW n ω) ^ 2)
        P ∧
      (∫ ω, (nativeAdaptedCurrent a dW n ω - nativeAdaptedCurrent b dW n ω) ^ 2 ∂P) =
        ∑ k ∈ range n, h k * ∫ ω, ∑ j, (a k j ω - b k j ω) ^ 2 ∂P := by
  classical
  let c k j ω := a k j ω - b k j ω
  have cm (k : ℕ) (j : ι) : @Measurable Ω ℝ (F k) _ (c k j) := (pa k j).sub (pb k j)
  have bc (k : ℕ) (j : ι) (ω : Ω) : ‖c k j ω‖ ≤ Ca + Cb :=
    (norm_sub_le _ _).trans (add_le_add (capa k j ω) (capb k j ω))
  have iso :=
    (native_adapted_grid_isometry P F fmono sub c dW (Ca + Cb) h (add_nonneg Cap Cbp) cm bc
        next fresh axes dInt dZero dsInt dsEq n).2
  have eq (ω : Ω) :
    nativeAdaptedCurrent a dW n ω - nativeAdaptedCurrent b dW n ω =
      nativeAdaptedCurrent c dW n ω :=
    by simp only [nativeAdaptedCurrent, nativeAdaptedCell, c, sub_mul, sum_sub_distrib]
  simp_rw [eq]
  exact iso

end C201.AppendixB.Path

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeAdaptedGridL2

/-! # Weak-square maximal bound for the original adapted discrete current
Stopping is a predictable coefficient mask on the same driver. No Doob
input or independence of weighted cells is assumed. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- A first-hit predictable mask proves a weak square maximal inequality for
all dates simultaneously and charges only the original coefficient energy. -/
theorem native_adapted_grid_weak_max {Ω ι : Type*}
    [M : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (F : ℕ → MeasurableSpace Ω)
    (mono : Monotone F) (sub : ∀ k, F k ≤ M)
    (a dW : ℕ → ι → Ω → ℝ) (C : ℝ) (h : ℕ → ℝ) (Cp : 0 ≤ C)
    (hp : ∀ k, 0 ≤ h k)
    (pa : ∀ k j, @Measurable Ω ℝ (F k) _ (a k j))
    (cap : ∀ k j ω, ‖a k j ω‖ ≤ C)
    (next : ∀ k j, @Measurable Ω ℝ (F (k + 1)) _ (dW k j))
    (fresh : ∀ k, Indep (F k) ((inferInstance : MeasurableSpace (ι → ℝ)).comap
      (fun ω j => dW k j ω)) P)
    (axes : ∀ k, iIndepFun (dW k) P)
    (dInt : ∀ k j, Integrable (dW k j) P) (dZero : ∀ k j, (∫ ω, dW k j ω ∂P) = 0)
    (dsInt : ∀ k j, Integrable (fun ω => (dW k j ω) ^ 2) P)
    (dsEq : ∀ k j, (∫ ω, (dW k j ω) ^ 2 ∂P) = h k) (n : ℕ) (e : ℝ) (ep : 0 < e) :
    e * P.real {ω | ∃ k ≤ n, e ≤ (nativeAdaptedCurrent a dW k ω)^2} ≤
        ∑ k ∈ range n, h k * ∫ ω, ∑ j, (a k j ω)^2 ∂P := by
  classical
  classical
  let S := nativeAdaptedCurrent a dW
  let alive (k : ℕ) (ω : Ω) := ∀ l ≤ k, (S l ω)^2 < e
  let c (k : ℕ) (j : ι) (ω : Ω) := if alive k ω then a k j ω else 0
  let U := nativeAdaptedCurrent c dW
  have sm (k : ℕ) : @Measurable Ω ℝ (F k) _ (S k) := by
    let : MeasurableSpace Ω := F k
    exact measurable_fun_sum _ fun j hj => measurable_fun_sum _ fun i _ =>
      ((pa j i).mono (mono (Nat.le_of_lt (mem_range.mp hj))) le_rfl).mul
        ((next j i).mono (mono (mem_range.mp hj)) le_rfl)
  have alm (k : ℕ) : @MeasurableSet Ω (F k) {ω | alive k ω} := by
    let : MeasurableSpace Ω := F k
    have H := MeasurableSet.iInter (fun i : Fin (k+1) =>
      measurableSet_lt (((sm i).mono (mono (Nat.le_of_lt_succ i.isLt)) le_rfl).pow_const 2)
        (measurable_const (a := e)))
    convert H using 1
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,alive]
    exact ⟨fun h i => h i (Nat.le_of_lt_succ i.isLt),fun h j hj => h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  have cm (k : ℕ) (j : ι) : @Measurable Ω ℝ (F k) _ (c k j) :=
    Measurable.ite (alm k) (pa k j) measurable_const
  have cb (k : ℕ) (j : ι) (ω : Ω) : ‖c k j ω‖ ≤ C := by
    dsimp only [c]; split_ifs
    · exact cap k j ω
    · simpa using Cp
  have Ui := native_adapted_grid_isometry P F mono sub c dW C h Cp cm cb next
    fresh axes dInt dZero dsInt dsEq n
  have stop (k : ℕ) (ω : Ω) :
      (alive k ω → U k ω = S k ω) ∧ (¬alive k ω → e ≤ (U k ω)^2) := by
    induction k with
    | zero =>
      have az : alive 0 ω := by
        intro l hl
        have lz : l = 0 := Nat.eq_zero_of_le_zero hl
        simpa [lz,S,nativeAdaptedCurrent] using ep
      exact ⟨fun _ => by simp [U,S,nativeAdaptedCurrent],fun h => (h az).elim⟩
    | succ k ih =>
      have lower : alive (k+1) ω → alive k ω :=
        fun a0 j hj => a0 j (Nat.le_trans hj (Nat.le_succ k))
      by_cases ak : alive k ω
      · have eq : U (k+1) ω = S (k+1) ω := by
          change (∑ j ∈ range (k+1), nativeAdaptedCell (c j) (dW j) ω) =
            ∑ j ∈ range (k+1), nativeAdaptedCell (a j) (dW j) ω
          rw [sum_range_succ,sum_range_succ]
          exact congrArg₂ (·+·) (ih.1 ak) (by simp [nativeAdaptedCell,c,ak])
        refine ⟨fun _ => eq, fun bad => ?_⟩
        rw [eq]
        apply le_of_not_gt
        intro small
        apply bad
        intro l hl
        rcases lt_or_eq_of_le hl with h | rfl
        · exact ak l (Nat.le_of_lt_succ h)
        · exact small
      · refine ⟨fun z => (ak (lower z)).elim, fun _ => ?_⟩
        have eq : U (k+1) ω = U k ω := by
          change (∑ j ∈ range (k+1), nativeAdaptedCell (c j) (dW j) ω) = _
          rw [sum_range_succ]
          simp only [nativeAdaptedCell,c,ite_eq_right ak,zero_mul,sum_const_zero,add_zero]
          rfl
        rw [eq]; exact ih.2 ak
  have UM : Measurable (U n) := by
    exact measurable_fun_sum _ fun j _ => measurable_fun_sum _ fun i _ =>
      ((cm j i).mono (sub j) le_rfl).mul ((next j i).mono (sub (j+1)) le_rfl)
  let B := {ω | e ≤ (U n ω)^2}
  have Bm : MeasurableSet B := measurableSet_le measurable_const (UM.pow_const 2)
  have incl : {ω | ∃ k ≤ n, e ≤ (S k ω)^2} ⊆ B := by
    intro ω hit
    rcases hit with ⟨k,hk,hi⟩
    exact (stop n ω).2 (fun z => (not_lt_of_ge hi) (z k hk))
  have charge (b : ι → Ω → ℝ) (bm : ∀ j, Measurable (b j))
      (bb : ∀ j ω, ‖b j ω‖ ≤ C) :
      Integrable (fun ω => ∑ j, (b j ω)^2) P := by
    apply integrable_finsetSum
    intro j _
    refine (integrable_const (C^2)).mono' ((bm j).pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bb j ω) 2
  have comp (k : ℕ) : (∫ ω, ∑ j, (c k j ω)^2 ∂P) ≤ (∫ ω, ∑ j, (a k j ω)^2 ∂P) := by
    apply integral_mono (charge (c k) (fun j => (cm k j).mono (sub k) le_rfl) (cb k))
      (charge (a k) (fun j => (pa k j).mono (sub k) le_rfl) (cap k))
    intro ω
    apply sum_le_sum
    intro j _
    dsimp only [c]
    split_ifs
    · exact le_rfl
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg (a k j ω)
  calc
    _ ≤ e * P.real B := mul_le_mul_of_nonneg_left (measureReal_mono incl) ep.le
    _ ≤ ∫ ω in B, (U n ω)^2 ∂P :=
      setIntegral_ge_of_const_le_real Bm (measure_ne_top _ _) (fun _ z => z) Ui.2.1.integrableOn
    _ ≤ ∫ ω, (U n ω)^2 ∂P := setIntegral_le_integral Ui.2.1
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    _ = _ := Ui.2.2
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (comp k) (hp k)

/-- The exact drift-plus-martingale difference obeys a single maximal
bound independent of the number of observation dates. Drift costs elapsed
time times integrated squared coefficient and noise costs only its trace. -/
theorem native_adapted_drift_noise_weak_max {Ω ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (F : ℕ → MeasurableSpace Ω)
    (mono : Monotone F) (sub : ∀ k, F k ≤ M) (a dW : ℕ → ι → Ω → ℝ) (C : ℝ) (h : ℕ → ℝ)
    (Cp : 0 ≤ C) (hp : ∀ k, 0 ≤ h k) (pa : ∀ k j, @Measurable Ω ℝ (F k) _ (a k j))
    (cap : ∀ k j ω, ‖a k j ω‖ ≤ C) (next : ∀ k j, @Measurable Ω ℝ (F (k + 1)) _ (dW k j))
    (fresh :
      ∀ k,
        Indep (F k) ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => dW k j ω)) P)
    (axes : ∀ k, iIndepFun (dW k) P) (dInt : ∀ k j, Integrable (dW k j) P)
    (dZero : ∀ k j, (∫ ω, dW k j ω ∂P) = 0)
    (dsInt : ∀ k j, Integrable (fun ω => (dW k j ω) ^ 2) P)
    (dsEq : ∀ k j, (∫ ω, (dW k j ω) ^ 2 ∂P) = h k) (n : ℕ) (e : ℝ) (ep : 0 < e)
    (D : ℕ → Ω → ℝ) (dm : ∀ k, Measurable (D k))
    (di : ∀ k, Integrable (fun ω => (D k ω) ^ 2) P) :
    e *
        P.real
          {ω |
            ∃ k ≤ n, e ≤ ((∑ l ∈ range k, h l * D l ω) + nativeAdaptedCurrent a dW k ω) ^ 2} ≤
      4 *
        ((∑ l ∈ range n, h l) * (∑ l ∈ range n, h l * ∫ ω, (D l ω) ^ 2 ∂P) +
          ∑ l ∈ range n, h l * ∫ ω, ∑ j, (a l j ω) ^ 2 ∂P) := by
  classical
  classical
  let H := ∑ l ∈ range n, h l
  let V (ω : Ω) := H * ∑ l ∈ range n, h l * (D l ω) ^ 2
  let A := {ω | e / 4 ≤ V ω}
  let B := {ω | ∃ k ≤ n, e / 4 ≤ (nativeAdaptedCurrent a dW k ω) ^ 2}
  have H0 : 0 ≤ H := sum_nonneg fun k _ => hp k
  have V0 (ω : Ω) : 0 ≤ V ω :=
    mul_nonneg H0 (sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _))
  have Vm : Measurable V :=
    (measurable_fun_sum _ fun k _ => ((dm k).pow_const 2).const_mul (h k)).const_mul H
  have Vi : Integrable V P :=
    (integrable_finsetSum _ fun k _ => (di k).const_mul (h k)).const_mul H
  have Am : MeasurableSet A := measurableSet_le measurable_const Vm
  have va : e / 4 * P.real A ≤ ∫ ω, V ω ∂P :=
    (setIntegral_ge_of_const_le_real Am (measure_ne_top _ _) (fun _ z => z)
          Vi.integrableOn).trans
      (setIntegral_le_integral Vi (Filter.Eventually.of_forall V0))
  have vi : (∫ ω, V ω ∂P) = H * ∑ l ∈ range n, h l * ∫ ω, (D l ω) ^ 2 ∂P := by
    dsimp only [V]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => (di k).const_mul (h k))]
    simp only [integral_const_mul]
  rw [vi] at va
  have vb :=
    native_adapted_grid_weak_max P F mono sub a dW C h Cp hp pa cap next fresh axes dInt dZero
      dsInt dsEq n (e / 4) (by positivity)
  change e / 4 * P.real B ≤ _ at vb
  have drift_bound (k : ℕ) (kn : k ≤ n) (ω : Ω) : (∑ l ∈ range k, h l * D l ω) ^ 2 ≤ V ω := by
    have main :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul (range k) (f := h) (g := fun l => h l * (D l ω) ^ 2)
        (r := fun l => h l * D l ω) (fun l _ => hp l)
        (fun l _ => mul_nonneg (hp l) (sq_nonneg _)) (fun l _ => le_of_eq (by ring))
    apply main.trans
    have ks : range k ⊆ range n := range_mono kn
    exact
      mul_le_mul (sum_le_sum_of_subset_of_nonneg ks (fun l _ _ => hp l))
        (sum_le_sum_of_subset_of_nonneg ks (fun l _ _ => mul_nonneg (hp l) (sq_nonneg _)))
        (sum_nonneg fun l _ => mul_nonneg (hp l) (sq_nonneg _)) H0
  have event :
    {ω | ∃ k ≤ n, e ≤ ((∑ l ∈ range k, h l * D l ω) + nativeAdaptedCurrent a dW k ω) ^ 2} ⊆
      A ∪ B := by
    intro ω hh
    obtain ⟨k, kn, big⟩ := hh
    by_cases aa : e / 4 ≤ V ω
    · exact Or.inl aa
    right
    refine ⟨k, kn, ?_⟩
    have one := drift_bound k kn ω
    have two := sq_nonneg ((∑ l ∈ range k, h l * D l ω) - nativeAdaptedCurrent a dW k ω)
    nlinarith
  have mass := (measureReal_mono event (μ := P)).trans (measureReal_union_le A B)
  have x := mul_le_mul_of_nonneg_left mass ep.le
  calc
    _ ≤ e * (P.real A + P.real B) := x
    _ = 4 * (e / 4 * P.real A + e / 4 * P.real B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add va vb) (by norm_num)

/-- If the finite physical clocks are nested and their union is dense,
the exact first-exit estimate passes to every physical time. Only strict
crossings are used, so a maximum attained only at an unsampled point is
not silently identified with an attained discrete maximum. -/
theorem native_continuous_weak_max_of_physical_grids {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] (P : Measure Ω) [IsFiniteMeasure P] (count : ℕ → ℕ)
    (date : (n : ℕ) → Fin (count n + 1) → T) (nested : ∀ n i, ∃ j, date (n + 1) j = date n i)
    (dense : DenseRange (fun p : (n : ℕ) × Fin (count n + 1) => date p.1 p.2)) (A : T → Ω → ℝ)
    (cont : ∀ ω, Continuous (fun t => A t ω)) (e B : ℝ) (ep : 0 < e)
    (grid : ∀ n, e * P.real {ω | ∃ i, e ≤ A (date n i) ω} ≤ B) :
    e * P.real {ω | ∃ t, e < A t ω} ≤ B := by
  let H (n : ℕ) := {ω | ∃ i, e ≤ A (date n i) ω}
  have mono : Monotone H := by
    apply monotone_nat_of_le_succ
    intro n ω hω
    rcases hω with ⟨i, hi⟩
    obtain ⟨j, hj⟩ := nested n i
    exact ⟨j, hj ▸ hi⟩
  have cover : {ω | ∃ t, e < A t ω} ⊆ ⋃ n, H n := by
    intro ω hω
    rcases hω with ⟨t, ht⟩
    have op : IsOpen {u | e < A u ω} := isOpen_lt continuous_const (cont ω)
    obtain ⟨⟨n, i⟩, hit⟩ := dense.exists_mem_open op ⟨t, ht⟩
    exact mem_iUnion.mpr ⟨n, i, le_of_lt hit⟩
  have bd (n : ℕ) : P (H n) ≤ ENNReal.ofReal (B / e) := by
    rw [← ofReal_measureReal (μ := P) (s := H n)]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ ep).mpr (by simpa only [mul_comm] using grid n)
  have mass :=
    (measure_mono cover (μ := P)).trans ((mono.measure_iUnion (μ := P)).le.trans (iSup_le bd))
  have B0 : 0 ≤ B := (mul_nonneg ep.le measureReal_nonneg).trans (grid 0)
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  rw [ENNReal.toReal_ofReal (div_nonneg B0 ep.le)] at real
  exact (mul_comm _ _).trans_le ((le_div_iff₀ ep).mp real)

end C201.AppendixB.Path

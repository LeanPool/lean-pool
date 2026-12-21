/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier2
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
public import LeanPool.KPZDirectedLandscape.Fredholm.FiniteSupport.Counting
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalProbability

/-! The sampled minors on the forbidden half-lines are supported on the finite gap window. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem biorthogonalKernel_eq_zero_of_below {N : ℕ} (t : ℝ) (y : Config N)
    {L : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    (p q : Fin N × ℤ) (hp : p.2 < L) (hpq : p.2 ≤ q.2) :
    biorthogonalKernel t y p q = 0 := by
  have htransfer : (if p.1 < q.1 then qPower (q.1.val - p.1.val) p.2 q.2 else 0) = 0 := by
    by_cases h : p.1 < q.1
    · rw [ite_eq_left h, qPower, ite_eq_right, ite_eq_right]
      · have : 0 < q.1.val - p.1.val := Nat.sub_pos_of_lt h
        omega
      · exact Nat.ne_of_gt (Nat.sub_pos_of_lt h)
    · rw [ite_eq_right h]
  rw [biorthogonalKernel, htransfer, neg_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hb := hL j.val
  have hpN := p.1.isLt
  rw [psiMode_eq_zero_of_lt _ _ _ _ (by omega), zero_mul]

open Classical in
theorem gap_minor_eq_zero_of_repeat {m k : ℕ} (K : (Fin m × ℤ) → (Fin m × ℤ) → ℝ)
    (z : Fin k → Fin m × ℤ) {i j : Fin k} (hij : i ≠ j) (hz : z i = z j) :
    Fredholm.minor K z = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext l
  exact congrArg (fun u => K u (z l)) hz

open Classical in
/-- Extend the kernel on the finite gap window by zero in both arguments. -/
noncomputable def gapWindowKernel {m : ℕ} (a : Fin m → ℝ) (L : ℤ)
    (K : (Fin m × ℤ) → (Fin m × ℤ) → ℝ) (u v : Fin m × ℤ) : ℝ :=
  if u ∈ gapWindow a L ∧ v ∈ gapWindow a L then K u v else 0

open Classical in
theorem gapWindowKernel_support {m : ℕ} (a : Fin m → ℝ) (L : ℤ)
    (K : (Fin m × ℤ) → (Fin m × ℤ) → ℝ) (u v : Fin m × ℤ)
    (h : u ∉ gapWindow a L ∨ v ∉ gapWindow a L) :
    gapWindowKernel a L K u v = 0 := by
  rw [gapWindowKernel, ite_eq_right (fun hc => h.elim (fun hu => hu hc.1) (fun hv => hv hc.2))]

open Classical in
private theorem gap_minor_eq_zero_of_below {N m k : ℕ} (t : ℝ) (y : Config N)
    (labels : Fin m ↪ Fin N) {L : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    (z : Fin k → Fin m × ℤ) (hz : ∃ i, (z i).2 < L) :
    Fredholm.minor
      (fun u v : Fin m × ℤ => biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)) z = 0
        := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, _, hj⟩ := Set.exists_min_image (Set.univ : Set (Fin k)) (fun l => (z l).2)
    Set.finite_univ ⟨i, Set.mem_univ _⟩
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro l
  exact biorthogonalKernel_eq_zero_of_below t y hL _ _
    ((hj i (Set.mem_univ _)).trans_lt hi) (hj l (Set.mem_univ _))

open Classical in
private theorem gap_window_minor_indicator {N m k : ℕ} (t : ℝ) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) {L : ℤ}
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    let K := fun u v : Fin m × ℤ =>
      biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)
    let S := Set.univ.pi fun _ : Fin k => {z : Fin m × ℤ | (z.2 : ℝ) ≤ a z.1}
    S.indicator (Fredholm.minor K) = Fredholm.minor (gapWindowKernel a L K) := by
  dsimp only
  funext z
  by_cases hw : ∀ i, z i ∈ gapWindow a L
  · have hs : z ∈ Set.univ.pi (fun _ : Fin k => {p : Fin m × ℤ | (p.2 : ℝ) ≤ a p.1}) :=
      fun i _ => (mem_gapWindow.mp (hw i)).2
    rw [Set.indicator_of_mem hs]
    unfold Fredholm.minor
    congr 1
    ext i j
    simp only [Matrix.of_apply, gapWindowKernel, ite_eq_left (And.intro (hw i) (hw j))]
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have hzero : Fredholm.minor (gapWindowKernel a L
        (fun u v : Fin m × ℤ => biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2))) z = 0
          := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      rw [Matrix.of_apply]
      exact gapWindowKernel_support a L _ _ _ (Or.inl hi)
    rw [hzero]
    by_cases hs : z ∈ Set.univ.pi (fun _ : Fin k => {p : Fin m × ℤ | (p.2 : ℝ) ≤ a p.1})
    · rw [Set.indicator_of_mem hs]
      exact gap_minor_eq_zero_of_below t y labels hL z
        ⟨i, lt_of_not_ge (fun h => hi (mem_gapWindow.mpr ⟨h, hs i (Set.mem_univ _)⟩))⟩
    · exact Set.indicator_of_notMem hs _

open Classical in
theorem fredholm_gap_eq_window {N m : ℕ} (t : ℝ) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    let K := fun u v : Fin m × ℤ =>
      biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)
    ∃ h : Fredholm.IsAdmissible (gapMeasure a) K,
      Fredholm.detOneSub (⟨K, h⟩ : Fredholm.Kernel ℝ (gapMeasure a)) =
        (1 - Matrix.of (fun i j : ↥(gapWindow a L) => K i.val j.val)).det := by
  dsimp only
  let X := Fin m × ℤ
  let K := fun u v : X => biorthogonalKernel t y (labels u.1, u.2) (labels v.1, v.2)
  let K₀ := gapWindowKernel a L K
  let S (k : ℕ) := Set.univ.pi fun _ : Fin k => {p : X | (p.2 : ℝ) ≤ a p.1}
  have hm (k : ℕ) : MeasurableSet (S k) :=
    MeasurableSet.univ_pi (fun _ => Set.Countable.measurableSet (Set.to_countable _))
  have hi (k : ℕ) : (S k).indicator (Fredholm.minor K) = Fredholm.minor K₀ :=
    gap_window_minor_indicator t y labels a hL
  have hin (k : ℕ) : (S k).indicator (fun z => ‖Fredholm.minor K z‖) =
      fun z => ‖Fredholm.minor K₀ z‖ := by
    funext z
    have he := congrFun (hi k) z
    by_cases hz : z ∈ S k
    · rw [Set.indicator_of_mem hz] at he ⊢
      rw [he]
    · rw [Set.indicator_of_notMem hz] at he ⊢
      rw [← he, norm_zero]
  have hK₀ := Fredholm.isAdmissible_of_finite_support (gapWindow a L) K₀
    (gapWindowKernel_support a L K)
  have hnorm (k : ℕ) :
      (∫ z, ‖Fredholm.minor K z‖ ∂Fredholm.tupleMeasure (gapMeasure a) k) =
        ∫ z, ‖Fredholm.minor K₀ z‖ ∂Fredholm.tupleMeasure Measure.count k := by
    rw [tupleMeasure_gapMeasure, ← integral_indicator (hm k), hin k]
  have hK : Fredholm.IsAdmissible (gapMeasure a) K := by
    constructor
    · intro k
      rw [tupleMeasure_gapMeasure]
      change IntegrableOn (Fredholm.minor K) (S k) (Fredholm.tupleMeasure Measure.count k)
      rw [← integrable_indicator_iff (hm k), hi k]
      exact hK₀.integrable_minor k
    · simpa only [hnorm] using hK₀.summable_abs_integrals
  refine ⟨hK, ?_⟩
  have hdet : Fredholm.detOneSub (⟨K, hK⟩ : Fredholm.Kernel ℝ (gapMeasure a)) =
      Fredholm.detOneSub (⟨K₀, hK₀⟩ : Fredholm.Kernel ℝ (Measure.count : Measure X)) := by
    unfold Fredholm.detOneSub
    apply tsum_congr
    intro k
    simp only [Fredholm.term]
    rw [tupleMeasure_gapMeasure, ← integral_indicator (hm k), hi k]
  rw [hdet, Fredholm.detOneSub_count_eq_det_of_finite_support (gapWindow a L) K₀
    (gapWindowKernel_support a L K)]
  congr 2
  ext i j
  simp only [K₀, Matrix.of_apply, gapWindowKernel, ite_eq_left (And.intro i.property j.property), K]

end KPZDirectedLandscape.TASEP

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeGridLawComparison
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! # C173 Native Grid Arrays -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace C173

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

omit [MeasurableSpace Ω] in
/-- The initial state and all corrected increments, in the same finite
array without selecting any non-measurable Brownian path version. -/
def gridArray (S : Ω → (ι → ℝ)) (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ)
    (w : Ω) : Fin (n + 1) → (ι → ℝ) :=
  Fin.cons (S w) (fun j ↦ Call01.correct (v j) (a j w) (Y j w))

omit [Fintype ι] [MeasurableSpace Ω] in
private theorem gridEvent_iff (A : Set Ω) (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ))
    (B : ℕ → Set (ι → ℝ)) (n : ℕ) (w : Ω) :
    w ∈ Call01.gridEvent A v a Y B n ↔ w ∈ A ∧ ∀ j < n, Call01.correct (v j) (a j w) (Y j w)
      ∈ B j := by
  induction n with
  | zero => simp [Call01.gridEvent]
  | succ n ih =>
    rw [Call01.gridEvent, Set.mem_inter_iff, ih, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hA, hB⟩, hn⟩
      refine ⟨hA, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hB j hj'
      · exact hn
    · rintro ⟨hA, hB⟩
      exact ⟨⟨hA, fun j hj ↦ hB j (hj.trans (Nat.lt_succ_self _))⟩, hB n (Nat.lt_succ_self _)⟩

omit [Fintype ι] [MeasurableSpace Ω] in
private theorem gridArray_preimage (S : Ω → (ι → ℝ)) (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ))
    {n : ℕ} (s : Fin (n + 1) → Set (ι → ℝ)) :
    gridArray S v a Y n ⁻¹' Set.pi univ s =
      Call01.gridEvent (S ⁻¹' s 0) v a Y
        (fun j ↦ if hj : j < n then s (Fin.succ ⟨j, hj⟩) else univ) n := by
  ext w
  rw [Set.mem_preimage, Set.mem_univ_pi, gridEvent_iff]
  rw [Fin.forall_fin_succ]
  simp only [gridArray, Fin.cons_zero, Fin.cons_succ, Set.mem_preimage]
  constructor
  · rintro ⟨h0, hs⟩
    exact ⟨h0, fun j hj ↦ by simpa only [dite_eq_left hj] using hs ⟨j, hj⟩⟩
  · rintro ⟨h0, hs⟩
    exact ⟨h0, fun j ↦ by simpa only [dite_eq_left j.isLt] using hs j j.isLt⟩

private theorem finite_array_measure_eq {I V : Type*} [Finite I] [MeasurableSpace V]
    {μ ν : Measure (I → V)} [IsFiniteMeasure μ]
    (h : ∀ s : I → Set V, (∀ i, MeasurableSet (s i)) → μ (Set.pi univ s) = ν (Set.pi univ s)) :
    μ = ν := by
  let : Fintype I := Fintype.ofFinite I
  let C : Set (Set (I → V)) :=
    Set.pi univ '' Set.pi univ (fun _ : I ↦ {s : Set V | MeasurableSet s})
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ univ)
    generateFrom_pi.symm isPiSystem_pi (by ext x; simp) ?_ (fun _ ↦ measure_ne_top _ _) ?_
  · intro _
    exact ⟨fun _ ↦ univ, by simp, Set.pi_univ _⟩
  · rintro s ⟨B, hB, rfl⟩
    exact h B (Set.mem_univ_pi.mp hB)

/-- Measurability of the native array follows from the individually
measurable native driver values and predictable heights. -/
theorem gridArray_aemeasurable (path : GibbsQuarticPath P K g h T)
    {t : ℕ → ℝ≥0} {a : ℕ → Ω → (ι → ℝ)} (ha : ∀ j, AEMeasurable (a j) P) (n : ℕ) :
    AEMeasurable (gridArray (path.state 0) (fun j ↦ t (j + 1)-t j) a
      (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n) P := by
  apply AEMeasurable.of_eval
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact (path.state_measurable 0 le_rfl).aemeasurable
  · have hB : AEMeasurable (Call01.rawIncrement path (t i) (t (i + 1))) P := by
      apply AEMeasurable.of_eval
      intro k
      exact ((path.brownian k).aemeasurable (t (i + 1))).sub ((path.brownian k).aemeasurable (t i))
    change AEMeasurable (fun w ↦ Call01.correct (t (i + 1)-t i) (a i w)
      (Call01.rawIncrement path (t i) (t (i + 1)) w)) P
    exact (Call01.measCorrect _).comp_aemeasurable ((ha i).prodMk hB)

/-- The two native processes have exactly the same joint array law after
the reference grid tilt and correction, including its physical Gibbs start. -/
theorem stopped_grid_array_law_eq_target [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (path : GibbsQuarticPath P K 0 0 T) {a u R H : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : 0 ≤ u) (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    (target : GibbsQuarticPath P' K (fun _ ↦ u) 0 T)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (h0 : t 0 = 0) (n : ℕ) :
    let r := Call11.initialWeight path u
    let θ := fun j ↦ Call11.stoppedHeight path u R H (t j : ℝ) (t j).coe_nonneg
    let v := fun j ↦ t (j + 1) - t j
    let Y := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
    let Y' := fun j ↦ Call01.rawIncrement target (t j) (t (j + 1))
    (P.withDensity (Call01.gridWeight r v θ Y n)).map (gridArray (path.state 0) v θ Y n) =
      P'.map (gridArray (target.state 0) v (fun _ _ ↦ 0) Y' n) := by
  dsimp only
  let r := Call11.initialWeight path u
  let θ := fun j ↦ Call11.stoppedHeight path u R H (t j : ℝ) (t j).coe_nonneg
  let v := fun j ↦ t (j + 1) - t j
  let Y := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
  let Y' := fun j ↦ Call01.rawIncrement target (t j) (t (j + 1))
  let Q := P.withDensity (Call01.gridWeight r v θ Y n)
  change Q.map (gridArray (path.state 0) v θ Y n) = P'.map (gridArray (target.state 0) v
    (fun _ _ ↦ 0) Y' n)
  let : IsProbabilityMeasure Q :=
    ⟨(Call11.stopped_grid_with_doubled path (R := R) (τ := H) ha hT hu hco ht h0 n).1.1⟩
  have hθ (j : ℕ) : AEMeasurable (θ j) P :=
    ((Call11.measurable_stoppedHeight path (t j).coe_nonneg).mono (path.past_le _ (t
      j).coe_nonneg) le_rfl).aemeasurable
  have hQ : Q ≪ P := withDensity_absolutelyContinuous P _
  have hm := (gridArray_aemeasurable path (t := t) hθ n).mono_ac hQ
  have hm' := gridArray_aemeasurable target (t := t) (a := fun _ _ ↦ 0)
    (fun _ ↦ aemeasurable_const) n
  apply finite_array_measure_eq
  intro s hs
  have hS : MeasurableSet (Set.pi univ s) := MeasurableSet.pi Set.countable_univ (fun i _ ↦ hs i)
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply_of_aemeasurable hm' hS,
    gridArray_preimage, gridArray_preimage]
  exact stopped_grid_rectangles_eq_native_target path ha hT hu hco target ht h0 n (s 0) _
    (hs 0) (fun j ↦ by
      split
      · exact hs _
      · exact MeasurableSet.univ)

end
end C173

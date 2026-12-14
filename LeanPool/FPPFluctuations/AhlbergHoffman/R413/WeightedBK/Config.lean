/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.WeightedBK.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import Mathlib.Probability.ProductMeasure

/-!
# Weighted BK for edge weights of the grid

The weighted BK inequality of `R413/WeightedBK/Basic`, transferred to i.i.d. edge weights
`P` on `Config` with an atomless law: for finite families `Ps k` of witnesses `(W, β)` (finite edge
sets with thresholds), the probability that there are witnesses with pairwise disjoint edge sets
and `∑_{e ∈ W_k} ω e < β_k` for every `k` is at most `∏ₖ P(some witness of Ps k holds)`
(`measure_disjPathEvent_le`). This is the exact BK form: the events may repeat and their
test regions may overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.R413.WeightedBK

/-- A path event on configurations: some witness `(W, β) ∈ Ps` has `∑_{e ∈ W} ω e < β`. -/
def pathEvent (Ps : Set (Finset Edge × ℝ)) : Set Config :=
  {ω | ∃ p ∈ Ps, ∑ e ∈ p.1, (ω e : ℝ) < p.2}

/-- Disjoint occurrence of the path events `Ps k`: witnesses with pairwise disjoint edge sets. -/
def disjPathEvent {q : ℕ} (Ps : Fin q → Set (Finset Edge × ℝ)) : Set Config :=
  {ω | ∃ w : Fin q → Finset Edge × ℝ, (∀ k, w k ∈ Ps k) ∧
    Pairwise (fun k l => Disjoint (w k).1 (w l).1) ∧ ∀ k, ∑ e ∈ (w k).1, (ω e : ℝ) < (w k).2}

theorem pathEvent_mono {Ps Qs : Set (Finset Edge × ℝ)} (h : Ps ⊆ Qs) : pathEvent Ps ⊆ pathEvent Qs
  :=
  fun _ ⟨p, hp, hs⟩ => ⟨p, h hp, hs⟩

section Transfer

variable {T : Finset Edge}

/-- A finite edge set inside `T`, as a finset of `T`. -/
noncomputable def toSub (T : Finset Edge) (W : Finset Edge) : Finset T :=
  open Classical in Finset.univ.filter fun e : T => (e : Edge) ∈ W

theorem sum_toSub {W : Finset Edge} (hW : W ⊆ T) (ω : Config) :
    ∑ e ∈ toSub T W, (ω e : ℝ) = ∑ e ∈ W, (ω e : ℝ) := by
  classical
  rw [toSub]
  refine Finset.sum_bij (fun e _ => (e : Edge)) (fun e he => by simpa using he)
    (fun e _ e' _ h => Subtype.ext h) (fun e he => ⟨⟨e, hW he⟩, by simpa using he, rfl⟩)
    fun _ _ => rfl

theorem disjoint_toSub {W W' : Finset Edge} (h : Disjoint W W') :
    Disjoint (toSub T W) (toSub T W') := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  exact Finset.disjoint_left.1 h he he'

/-- The finite family on `T`. -/
noncomputable def subFamily (T : Finset Edge) (Ps : Set (Finset Edge × ℝ)) (hPs : Ps.Finite) :
    Finset (Finset T × ℝ) :=
  open Classical in hPs.toFinset.image fun p => (toSub T p.1, p.2)

theorem preimage_pathEv {Ps : Set (Finset Edge × ℝ)} (hPs : Ps.Finite) (hT : ∀ p ∈ Ps, p.1 ⊆ T) :
    (fun ω : Config => T.restrict ω) ⁻¹' pathEv (subFamily T Ps hPs) = pathEvent Ps := by
  classical
  ext ω
  simp only [mem_preimage, pathEv, subFamily, Finset.mem_image, Set.Finite.mem_toFinset,
    mem_ofPred_eq, pathEvent]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hs⟩
    refine ⟨p, hp, ?_⟩
    rw [← sum_toSub (hT p hp) ω]
    exact hs
  · rintro ⟨p, hp, hs⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [← sum_toSub (hT p hp) ω] at hs
    exact hs

theorem preimage_disjEv_supset {q : ℕ} {Ps : Fin q → Set (Finset Edge × ℝ)}
    (hPs : ∀ k, (Ps k).Finite) (hT : ∀ k, ∀ p ∈ Ps k, p.1 ⊆ T) :
    disjPathEvent Ps ⊆
      (fun ω : Config => T.restrict ω) ⁻¹' disjEv (fun k => subFamily T (Ps k) (hPs k)) := by
  classical
  rintro ω ⟨w, hw, hdisj, hs⟩
  refine ⟨fun k => (toSub T (w k).1, (w k).2), fun k => ?_, fun k l hkl => ?_, fun k => ?_⟩
  · simp only [subFamily, Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨w k, hw k, rfl⟩
  · exact disjoint_toSub (hdisj hkl)
  · change ∑ e ∈ toSub T (w k).1, (ω e : ℝ) < (w k).2
    rw [sum_toSub (hT k _ (hw k))]
    exact hs k

end Transfer

theorem measurableSet_pathEv {ι : Type*} (Wt : Finset (Finset ι × ℝ)) :
    MeasurableSet (pathEv Wt) := by
  have : pathEv Wt = ⋃ p ∈ Wt, {ω : ι → ℝ≥0 | ∑ e ∈ p.1, (ω e : ℝ) < p.2} := by
    ext ω; simp [pathEv]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun p _ => measurableSet_lt ?_ measurable_const
  exact Finset.measurable_sum _ fun e _ => (measurable_coe_nnreal_real.comp (measurable_pi_apply e))

/-- **Weighted BK for i.i.d. edge weights with an atomless law.** -/
theorem measure_disjPathEvent_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0) {q : ℕ} (Ps : Fin q → Set (Finset Edge × ℝ))
    (hPs : ∀ k, (Ps k).Finite) :
    P (disjPathEvent Ps) ≤ ∏ k, P (pathEvent (Ps k)) := by
  classical
  -- all edges used by some witness
  set T : Finset Edge := Finset.univ.biUnion fun k : Fin q => (hPs k).toFinset.biUnion Prod.fst
    with hTdef
  have hT : ∀ k, ∀ p ∈ Ps k, p.1 ⊆ T := by
    intro k p hp e he
    rw [hTdef, Finset.mem_biUnion]
    exact ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨p, (hPs k).mem_toFinset.2 hp, he⟩⟩
  have hPeq : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hP.1 hP.2
  have hmap : P.map (fun ω : Config => T.restrict ω) = Measure.pi fun _ : T => F := by
    rw [hPeq]
    exact Measure.infinitePi_map_restrict _
  have hmeas : Measurable fun ω : Config => T.restrict ω := Finset.measurable_restrict _
  calc P (disjPathEvent Ps)
      ≤ P ((fun ω : Config => T.restrict ω) ⁻¹'
          disjEv (fun k => subFamily T (Ps k) (hPs k))) :=
        measure_mono (preimage_disjEv_supset hPs hT)
    _ ≤ P.map (fun ω : Config => T.restrict ω) (disjEv (fun k => subFamily T (Ps k) (hPs k))) :=
        Measure.le_map_apply hmeas.aemeasurable _
    _ ≤ ∏ k, Measure.pi (fun _ : T => F) (pathEv (subFamily T (Ps k) (hPs k))) := by
        rw [hmap]
        exact measure_disjEv_le hF _
    _ = ∏ k, P (pathEvent (Ps k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← hmap, Measure.map_apply hmeas (measurableSet_pathEv _),
          preimage_pathEv (hPs k) (hT k)]

end AhlbergHoffman.R413

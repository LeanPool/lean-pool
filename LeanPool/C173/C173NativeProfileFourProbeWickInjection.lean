/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourProbeAnnihilation

/-! # Exact covariance-weighted occurrence injections for the original Gaussian probes -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace C173.Call47

open C173.SpringBridge

private theorem chooseOne_mem {J : Type} (xs : List J) (p : J × List J)
    (hp : p ∈ C173.Call17.chooseOne xs) : p.1 ∈ xs := by
  induction xs generalizing p with
  | nil => simp [C173.Call17.chooseOne] at hp
  | cons i xs ih =>
    simp only [C173.Call17.chooseOne,List.mem_cons,List.mem_map] at hp
    rcases hp with hp | ⟨q,hq,rfl⟩
    · rw [hp]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q hq)

private theorem chooseOne_append {J : Type} (x y : List J) :
    C173.Call17.chooseOne (x++y) =
      (C173.Call17.chooseOne x).map (fun q ↦ (q.1,q.2++y)) ++
        (C173.Call17.chooseOne y).map (fun q ↦ (q.1,x++q.2)) := by
  induction x with
  | nil => simp [C173.Call17.chooseOne]
  | cons i x ih => simp [C173.Call17.chooseOne,ih,List.map_map,Function.comp_def]

/-- Wick contraction with each original probe attached to a distinct
observation occurrence; after all probe images are selected, evaluate
the residual Gaussian observation moment. The list choices preserve
multiplicity even when two observation labels are identical. -/
def nativeProfileProbeInjection {J : Type} [Fintype J] [DecidableEq J] (C : Matrix J J ℝ) :
    List J → List J → ℝ
  | [], y => C173.gaussianOccurrenceMoment 0 C y
  | i::xs, y => ((C173.Call17.chooseOne y).map
      (fun q ↦ C i q.1 * nativeProfileProbeInjection C xs q.2)).sum

/-- Exact finite Wick injection for pairwise orthogonal centered probes.
This keeps the actual PSD covariance matrix, even on repeated or
singular physical labels. The remaining arbitrary observation moments
use that same covariance. -/
theorem nativeProfile_Wick_probe_injection {J : Type} [Fintype J] [DecidableEq J]
    (C : Matrix J J ℝ) (hC : C.PosSemidef) (x y : List J)
    (hOrth : x.Pairwise (fun i j ↦ C i j = 0)) :
    C173.gaussianOccurrenceMoment 0 C (x++y) = nativeProfileProbeInjection C x y := by
  induction x generalizing y with
  | nil => rfl
  | cons i x ih =>
    obtain ⟨hOne,hTail⟩ := List.pairwise_cons.mp hOrth
    rw [List.cons_append,C173.gaussian_occurrence_moment_recurrence 0 hC i (x++y)]
    simp only [PiLp.zero_apply,zero_mul,zero_add,chooseOne_append,List.map_append,
      List.map_map,List.sum_append,Function.comp_def,nativeProfileProbeInjection]
    have hzero : ((C173.Call17.chooseOne x).map
        (fun q ↦ C i q.1 * C173.gaussianOccurrenceMoment 0 C (q.2++y))).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      rw [hOne p.1 (chooseOne_mem x p hp),zero_mul]
    rw [hzero,zero_add]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [ih p.2 hTail]

/-- Actual path samples (rather than a formal moment functional) obey
the exact covariance-weighted probe injection under the original
finite native Gaussian block. -/
theorem nativeProfile_measured_probe_injection {Ω : Type*} {J : Type}
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ J} {C : Matrix J J ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (x y : List J)
    (hOrth : x.Pairwise (fun i j ↦ C i j = 0)) :
    Integrable (fun w ↦ C173.Call29.occurrenceProduct (fun j ↦ X w j) (x++y)) P ∧
    (∫ w, C173.Call29.occurrenceProduct (fun j ↦ X w j) (x++y) ∂P) =
      nativeProfileProbeInjection C x y := by
  obtain ⟨hi,he⟩ := actual_spring_gaussian_occurrence hC hX (x++y)
  exact ⟨hi,he.trans (nativeProfile_Wick_probe_injection C hC x y hOrth)⟩

end C173.Call47

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringMeasuredWick
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange

/-! # Measured four-probe annihilation of any cylinder supported on at most three time slots -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace C173.Call47

open C173.SpringBridge

private theorem first_choice_in {I : Type} (l : List I) (p : I × List I)
    (hp : p ∈ C173.Call17.chooseOne l) : p.1 ∈ l := by
  induction l generalizing p with
  | nil => simp [C173.Call17.chooseOne] at hp
  | cons i l ih =>
    simp only [C173.Call17.chooseOne,List.mem_cons,List.mem_map] at hp
    rcases hp with hp | ⟨q,hq,rfl⟩
    · rw [hp]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q hq)

private theorem occurrenceProduct_append {I : Type} (V : I → ℝ) (a b : List I) :
    C173.Call29.occurrenceProduct V (a++b) =
      C173.Call29.occurrenceProduct V a*C173.Call29.occurrenceProduct V b := by
  induction a with
  | nil => simp [C173.Call29.occurrenceProduct]
  | cons i a ih =>
    simp only [List.cons_append,C173.Call29.occurrenceProduct,ih,mul_assoc]

/-- A single centered Gaussian probe occurring once and orthogonal to all
remaining occurrences kills the actual measured moment. Other coordinates
and repeated labels are unrestricted, including singular covariance. -/
theorem nativeProfile_single_absent_probe {Ω : Type*} {J : Type} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ J} {C : Matrix J J ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P) (u : J) (l : List J)
    (hZ : ∀ j ∈ l, C u j = 0) :
    (∫ w, X w u*C173.Call29.occurrenceProduct (fun j ↦ X w j) l ∂P) = 0 := by
  have h := (actual_spring_gaussian_occurrence hC hX (u::l)).2
  change (∫ w, X w u*C173.Call29.occurrenceProduct (fun j ↦ X w j) l ∂P) =
    C173.gaussianOccurrenceMoment 0 C (u::l) at h
  rw [h,C173.gaussian_occurrence_moment_recurrence 0 hC u l]
  simp only [PiLp.zero_apply,zero_mul,zero_add]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  rw [hZ p.1 (first_choice_in l p hp),zero_mul]

/-- If finitely many disjoint probe kernels outnumber the occupied time
slots, some probe has zero covariance with every occupied slot. This
argument is insensitive to the number of repetitions in a slot. -/
theorem nativeProfile_disjoint_probes_absent_slot {I D : Type*} [Fintype I] [Fintype D]
    (K : I → D → ℝ) (hN : Fintype.card D < Fintype.card I)
    (hK : ∀ i j d, i ≠ j → K i d * K j d = 0) :
    ∃ i : I, ∀ d : D, K i d = 0 := by
  classical
  by_contra! h
  choose F hF using h
  have hInj : Function.Injective F := by
    intro i j hEq
    by_contra hij
    have hz := hK i j (F i) hij
    have hj : K j (F i) ≠ 0 := hEq.symm ▸ hF j
    exact (mul_ne_zero (hF i) hj) hz
  exact (not_le_of_gt hN) (Fintype.card_le_of_injective F hInj)

/-- The four-probe product annihilates every actual Gaussian evaluation
monomial living on at most three original slots. Multiplicity within
each time slot is entirely unrestricted. The probe labels occur once;
two distinct probes have exactly zero measured covariance. -/
theorem nativeProfile_four_probe_annihilates_slots
    {Ω : Type*} {J : Type} {D : Type*}
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J] [Fintype D] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ J} {C : Matrix J J ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (p : Fin 4 → J) (s : D → J) (w : List D)
    (hN : Fintype.card D < 4) (hP : ∀ i j, i ≠ j → C (p i) (p j) = 0)
    (hS : ∀ i j d, i ≠ j → C (p i) (s d) * C (p j) (s d) = 0) :
    (∫ ω, C173.Call29.occurrenceProduct (fun j ↦ X ω j)
      ((List.ofFn p)++w.map s) ∂P) = 0 := by
  obtain ⟨i,hi⟩ := nativeProfile_disjoint_probes_absent_slot
    (fun i d ↦ C (p i) (s d)) (by simpa using hN) hS
  let r := (List.finRange 4).erase i
  have hperm : (List.finRange 4).Perm (i::r) :=
    List.perm_cons_erase (List.mem_finRange i)
  have hr (j : Fin 4) (hj : j ∈ r) : i ≠ j := by
    intro hij
    subst j
    exact (List.Nodup.not_mem_erase (List.nodup_finRange 4)) hj
  let l := r.map p ++ w.map s
  have hZ (j : J) (hj : j ∈ l) : C (p i) j = 0 := by
    rcases List.mem_append.mp hj with hx | hx
    · obtain ⟨k,hkr,hkj⟩ := List.mem_map.mp hx
      rw [← hkj]
      exact hP i k (hr k hkr)
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      exact hi d
  have hproduct (V : J → ℝ) {a b : List J} (h : a.Perm b) :
      C173.Call29.occurrenceProduct V a = C173.Call29.occurrenceProduct V b := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [C173.Call29.occurrenceProduct,ih]
    | swap i j l => simp only [C173.Call29.occurrenceProduct]; ring
    | trans _ _ ha hb => exact ha.trans hb
  have hList : (List.ofFn p).Perm ((p i)::r.map p) := by
    rw [List.ofFn_eq_map]
    exact hperm.map p
  have he (ω : Ω) : C173.Call29.occurrenceProduct (fun j ↦ X ω j) (List.ofFn p++w.map s) =
      X ω (p i)*C173.Call29.occurrenceProduct (fun j ↦ X ω j) l := by
    exact hproduct _ (hList.append_right _)
  simp_rw [he]
  exact nativeProfile_single_absent_probe hC hX (p i) l hZ

end C173.Call47

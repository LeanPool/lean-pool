/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Refill.Measured

/-! Exact Poisson splitting among equally rated placements, including rate
zero. This is the native B70 occupancy law with no ordinary bucket. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set C185Poisson
open scoped NNReal
namespace C185Interior
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Common allocation weight, the reciprocal of the number of positions. -/
def allocation (I : Type*) [Fintype I] : I→ℝ := fun _ => (Fintype.card I : ℝ)⁻¹

theorem allocation_sum : C185Poisson.q (allocation I) = 1 := by
  classical
  simp [C185Poisson.q,allocation,Fintype.card_ne_zero]

/-- Occupancy mass for allocating `n` counts uniformly among the positions. -/
def splitMass (n : ℕ) (k : I → ℕ) : ℝ := occ n (allocation I) k

theorem split_nonnegative (n : ℕ) (k : I → ℕ) : 0 ≤ splitMass n k :=
  occ_nonneg (fun _ => by unfold allocation; positivity)
    (le_of_eq allocation_sum) k

omit [Nonempty I] in
theorem split_normalized (n : ℕ) : HasSum (splitMass n (I:=I)) 1 :=
  occ_hasSum n (allocation I)

theorem split_support (n : ℕ) (k : I → ℕ) (h : total k ≠ n) : splitMass n k = 0 := by
  rcases lt_or_gt_of_ne h with l|g
  · simp [splitMass,occ,allocation_sum,zero_pow (Nat.sub_ne_zero_of_lt l)]
  · simp [splitMass,occ,Nat.choose_eq_zero_of_lt g]

/-- Mass at `n` of the scalar Poisson law with rate `r`. -/
def scalar (r : ℝ≥0) (n : ℕ) : ℝ := (poissonMeasure r).real {n}

/-- Conditional on the observed sum, the literal placement counts have
the same multinomial law under any common intensity. -/
theorem equal_poisson_factor (lam : ℝ≥0) (k : I → ℕ) :
    pois (fun _=>lam) k = scalar ((Fintype.card I : ℝ≥0)*lam) (total k) * splitMass (total k) k
      := by
  classical
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : (∏ i : I, ((k i).factorial : ℝ)) ≠ 0 := by positivity
  have hm : (∏ i : I, ((k i).factorial : ℝ)) * (Nat.multinomial univ k : ℝ) =
      (total k).factorial := by
    exact_mod_cast Nat.multinomial_spec univ k
  have hf : ((total k).factorial : ℝ) ≠ 0 := by positivity
  rw [pois_formula,scalar,poissonMeasure_real_singleton]
  simp only [NNReal.coe_mul,NNReal.coe_natCast,sum_const,card_univ,nsmul_eq_mul,splitMass,occ,
    Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,mul_one,allocation,
      prod_pow_eq_pow_sum,
    total, mul_pow, inv_pow, prod_inv_distrib]
  change Real.exp (-((Fintype.card I : ℝ)*(lam:ℝ)))*((lam:ℝ)^total k) /
    (∏ i : I, ((k i).factorial : ℝ)) =
    Real.exp (-((Fintype.card I : ℝ)*(lam:ℝ))) *
      ((Fintype.card I : ℝ)^total k*(lam:ℝ)^total k) / ((total k).factorial:ℝ) *
      ((Nat.multinomial univ k : ℝ)*((Fintype.card I : ℝ)^total k)⁻¹)
  rw [← hm]
  have hN : (Nat.multinomial univ k : ℝ) ≠ 0 := by
    intro z
    rw [z,mul_zero] at hm
    exact hf hm.symm
  field_simp

theorem input_atoms (lam : ℝ≥0) (n : ℕ) :
    HasSum (fun k : I→ℕ => if total k=n then pois (fun _ => lam) k else 0)
      (scalar ((Fintype.card I : ℝ≥0)*lam) n) := by
  have h := (split_normalized (I:=I) n).mul_left (scalar ((Fintype.card I : ℝ≥0)*lam) n)
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  by_cases e : total k=n
  · rw [ite_eq_left e,equal_poisson_factor,e]
  · simp [e,split_support n k e]

/-- Pushforward of the actual finite product of Poisson measures through
integer addition, not merely a formula for its first moments. -/
theorem equal_poisson_push (lam : ℝ≥0) :
    MeasurePreserving (total (ι:=I)) (C185Refill.poissonLaw (fun _=>lam))
      (poissonMeasure ((Fintype.card I : ℝ≥0)*lam)) := by
  classical
  let : IsProbabilityMeasure (C185Refill.poissonLaw (I:=I) (fun _=>lam)) := by
    unfold C185Refill.poissonLaw
    infer_instance
  have hmeas : Measurable (total (ι:=I)) := Measurable.of_discrete
  refine ⟨hmeas,?_⟩
  apply Measure.ext_of_singleton
  intro n
  have E : MeasurableSet (total (ι:=I) ⁻¹' ({n} : Set ℕ)) :=
    hmeas (measurableSet_singleton _)
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  rw [← ENNReal.ofReal_toReal
    (measure_ne_top (C185Refill.poissonLaw (I:=I) (fun _=>lam)) (total (ι:=I) ⁻¹' ({n}:Set ℕ))),
    ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure ((Fintype.card I : ℝ≥0)*lam))
      ({n}:Set ℕ))]
  congr 1
  have H := Measure.tsum_indicator_apply_singleton (C185Refill.poissonLaw (I:=I) (fun _=>lam)) _ E
  rw [← H,ENNReal.tsum_toReal_eq (fun k => ?_)]
  · change _ = scalar _ n
    rw [← (input_atoms (I:=I) lam n).tsum_eq]
    apply tsum_congr
    intro k
    by_cases h : total k=n
    · simp [h,Set.indicator,pois,measureReal_def,C185Refill.poissonLaw]
    · simp [h,Set.indicator]
  · by_cases h : k∈total (ι:=I) ⁻¹' ({n} : Set ℕ)
    · simp [Set.indicator_of_mem h,measure_ne_top]
    · simp [Set.indicator_of_notMem h]

theorem equal_poisson_refill (lam : ℝ≥0) (k : I → ℕ) :
    (∑' n, scalar ((Fintype.card I : ℝ≥0)*lam) n * splitMass n k) = pois (fun _=>lam) k := by
  rw [tsum_eq_single (total k)]
  · exact (equal_poisson_factor lam k).symm
  · intro n hn
    simp [split_support n k hn.symm]

end C185Interior

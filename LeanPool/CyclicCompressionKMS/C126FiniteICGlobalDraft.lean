/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteICMeasurementDraft

/-!
# Outcome counts and completeness of the finite measurement

The explicit effects determine the finite ordered-entry partition,
outcome count, incidence count, and global completeness.
-/

@[expose] public section

noncomputable section
namespace C126FiniteICGlobalDraft
open C126HaarChoiCoreDraft C126FiniteICMeasurementDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- False is the upper orientation; true is the lower orientation.
Diagonal entries are represented once, and every upper pair twice. -/
def entryEquiv (d : ℕ) : Fin d ⊕ (Pair d × Bool) ≃ Fin d × Fin d where
  toFun
    | .inl i => (i,i)
    | .inr (q,false) => (q.val.1,q.val.2)
    | .inr (q,true) => (q.val.2,q.val.1)
  invFun ij := if hij : ij.1 < ij.2 then .inr (⟨ij,hij⟩,false)
    else if hji : ij.2 < ij.1 then .inr (⟨(ij.2,ij.1),hji⟩,true)
    else .inl ij.1
  left_inv := by
    intro x
    cases x with
    | inl i => simp
    | inr qb =>
        rcases qb with ⟨⟨⟨i,j⟩,hij⟩,b⟩
        cases b <;> simp [hij, not_lt_of_ge hij.le]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases hij : i < j
    · simp [hij]
    · by_cases hji : j < i
      · simp [hij,hji]
      · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst j
        simp

/-- Actual diagonal/upper/lower finite partition for any additive weights. -/
theorem entry_partition {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin d → Fin d → M) :
    (∑ i, ∑ j, g i j) = (∑ i, g i i) +
      ∑ q : Pair d, (g q.val.1 q.val.2 + g q.val.2 q.val.1) := by
  have h := (entryEquiv d).sum_comp (fun ij : Fin d × Fin d => g ij.1 ij.2)
  simpa [entryEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm] using h.symm

theorem pair_card_double (d : ℕ) :
    d + Fintype.card (Pair d) * 2 = d * d := by
  have h := Fintype.card_congr (entryEquiv d)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] using h

/-- The cardinal is that of the existing Outcome type, not a new surrogate. -/
theorem outcome_card {d : ℕ} (hd : 0 < d) :
    Fintype.card (Outcome d) = d * (2*d-1) := by
  have hp := pair_card_double d
  have hc : (2*d-1)+1 = 2*d := by omega
  have hleft : (d + Fintype.card (Pair d) * 4) + d = 2*(d*d) := by
    nlinarith [hp]
  have hright : d*(2*d-1)+d = 2*(d*d) := by
    calc
      d*(2*d-1)+d = d*((2*d-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = d*(2*d) := by rw [hc]
      _ = 2*(d*d) := by ring
  have he : d + Fintype.card (Pair d) * 4 = d*(2*d-1) := by omega
  simpa only [Outcome, Phase, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] using he

theorem outcome_card_real {d : ℕ} (hd : 0 < d) :
    (Fintype.card (Outcome d) : ℝ) = (d : ℝ) * c d := by
  rw [outcome_card hd]
  have hd2 : 1 ≤ 2*d := by omega
  simp only [Nat.cast_mul, Nat.cast_sub hd2, Nat.cast_one, Nat.cast_ofNat, c]

/-- Every coordinate has exactly d-1 upper-pair endpoint incidences.
This follows from the actual entry partition, without dimension enumeration. -/
theorem incidence_count {d : ℕ} (i : Fin d) :
    (∑ q : Pair d, ((if q.val.1 = i then 1 else 0) +
      (if q.val.2 = i then 1 else 0) : ℕ)) = d-1 := by
  have h := entry_partition (M := ℕ) (fun k (_ : Fin d) => if k = i then 1 else 0)
  have he : d = 1 + (∑ q : Pair d,
      ((if q.val.1 = i then 1 else 0) + (if q.val.2 = i then 1 else 0) : ℕ)) := by
    simpa [mul_ite, nsmul_eq_mul] using h
  omega

/-- Equivalent literal cardinal statement: each pair is incident at most once. -/
theorem incident_pair_card {d : ℕ} (i : Fin d) :
    Fintype.card {q : Pair d // q.val.1 = i ∨ q.val.2 = i} = d-1 := by
  have hb (q : Pair d) :
      (if q.val.1 = i ∨ q.val.2 = i then 1 else 0 : ℕ) =
        (if q.val.1 = i then 1 else 0) + (if q.val.2 = i then 1 else 0) := by
    by_cases ha : q.val.1 = i
    · have hc : q.val.2 ≠ i := by
        intro hc
        exact (ne_of_lt q.property) (ha.trans hc.symm)
      simp [ha,hc]
    · by_cases hc : q.val.2 = i <;> simp [ha,hc]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
  simp_rw [Finset.sum_filter, hb]
  exact incidence_count i

theorem unit_outer_offdiag {d : ℕ} (i k l : Fin d) (hkl : k ≠ l) :
    outer (unit i) k l = 0 := by
  by_cases hki : k = i
  · have hli : l ≠ i := by intro hli; exact hkl (hki.trans hli.symm)
    simp [outer, Matrix.vecMulVec_apply, unit, Pi.star_apply, hki, hli]
  · simp [outer, Matrix.vecMulVec_apply, unit, Pi.star_apply, hki]

theorem unit_outer_diag {d : ℕ} (i k : Fin d) :
    outer (unit i) k k = (if i = k then 1 else 0 : ℂ) := by
  by_cases h : i = k
  · subst i
    simp [outer, Matrix.vecMulVec_apply, unit, Pi.star_apply]
  · simp [outer, Matrix.vecMulVec_apply, unit, Pi.star_apply, h, Ne.symm h]

theorem unit_projector_sum (d : ℕ) :
    (∑ i : Fin d, outer (unit i)) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext k l
  by_cases hkl : k = l
  · subst l
    simp [Matrix.sum_apply, outer, Matrix.vecMulVec_apply, unit, Pi.star_apply]
  · simp [Matrix.sum_apply, unit_outer_offdiag, hkl]

/-- Actual weighted incidence matrix identity, not an assumed normalization. -/
theorem pair_projector_sum (d : ℕ) :
    (∑ q : Pair d, (outer (unit q.val.1) + outer (unit q.val.2))) =
      ((d-1 : ℕ) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext k l
  by_cases hkl : k = l
  · subst l
    have hi : (∑ q : Pair d, ((if q.val.1 = k then 1 else 0) +
        (if q.val.2 = k then 1 else 0) : ℂ)) = ((d-1 : ℕ) : ℂ) := by
      exact_mod_cast incidence_count k
    simpa [Matrix.sum_apply, Matrix.add_apply, unit_outer_diag,
      Matrix.smul_apply, Complex.real_smul, eq_comm] using hi
  · simp [Matrix.sum_apply, Matrix.add_apply, unit_outer_offdiag,
      Matrix.smul_apply, hkl]

theorem four_effects {d : ℕ} (hd : 0 < d) (q : Pair d) :
    (∑ s : Phase, effect d (.inr (q,s))) = (2 / c d : ℝ) •
      (outer (unit q.val.1) + outer (unit q.val.2)) := by
  change (∑ s : Phase, ((2*c d)⁻¹ : ℝ) •
    outer (ray q.val.1 q.val.2 (phase s))) = _
  rw [← Finset.smul_sum, four_rays, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hc : c d ≠ 0 := ne_of_gt (c_pos hd)
  have hs : (2*c d)⁻¹ * (4 : ℝ) = 2 / c d := by field_simp [hc]; ring
  simp only [Nat.cast_ofNat]
  rw [hs]

/-- GLOBAL COMPLETENESS of the existing actual finite effects. -/
theorem effect_complete {d : ℕ} (hd : 0 < d) :
    (∑ y : Outcome d, effect d y) = 1 := by
  have hc : c d ≠ 0 := ne_of_gt (c_pos hd)
  have hs : (c d)⁻¹ + (2 / c d) * ((d-1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (Nat.succ_le_iff.mpr hd)]
    simp only [Nat.cast_one]
    field_simp [hc]
    simp [c]
    ring
  calc
    (∑ y : Outcome d, effect d y) =
        (c d)⁻¹ • (∑ i : Fin d, outer (unit i)) +
        (2 / c d : ℝ) • (∑ q : Pair d,
          (outer (unit q.val.1) + outer (unit q.val.2))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp_rw [four_effects hd]
      change (∑ i : Fin d, (c d)⁻¹ • outer (unit i)) + _ = _
      rw [← Finset.smul_sum, ← Finset.smul_sum]
    _ = (c d)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (2 / c d : ℝ) • (((d-1 : ℕ) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [unit_projector_sum, pair_projector_sum]
    _ = 1 := by rw [smul_smul, ← add_smul, hs, one_smul]

/-- Actual Born coefficients sum to one, including zero Born probabilities.
PSD is needed for nonnegativity, not for this linear sum identity. -/
theorem probability_sum {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : Matrix.trace X = 1) :
    (∑ y : Outcome d, probability X y) = 1 := by
  have h : (∑ y : Outcome d, pair (effect d y) X) = 1 := by
    rw [← pair_sum, effect_complete hd, pair_one, hX]
  have hr := congrArg Complex.reCLM h
  simpa only [map_sum, Complex.reCLM_apply, probability, Complex.one_re] using hr

end C126FiniteICGlobalDraft

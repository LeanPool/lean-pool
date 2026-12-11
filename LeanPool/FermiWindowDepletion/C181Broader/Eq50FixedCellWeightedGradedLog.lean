/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedMonicLog
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedMonic
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Eq50 Fixed Cell Weighted Graded Log -/

public section
noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the two-level weighted grade. -/
local instance eq50WeightedGradeHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The original polynomial evaluated in exactly the two-level Haar measure. -/
@[expose] def eq50FixedCellWeightedEnergy {d : ℕ} (I : Set (UnitAddTorus (Fin d)))
    (τ : ℝ) (p : LaurentCoeffs d) : ℝ :=
  ∫ z, ‖fixedCellLaurentAt z p‖^2 ∂((volume : Measure (UnitAddTorus (Fin d))).restrict I +
    ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ)

/-- All legal leading-coefficient-one values in the unchanged lattice grade. -/
@[expose] def eq50FixedCellWeightedEnergyValues {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (n : ℕ) (τ : ℝ) (k : LaurentModes d) : Set ℝ :=
  {z | ∃ p, fixedCellMonic F n k p ∧ eq50FixedCellWeightedEnergy I τ p = z}

/-- The infimum of two-level weighted energies of the prescribed monic polynomials. -/
@[expose] def eq50FixedCellWeightedOptimalSq {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (n : ℕ) (τ : ℝ) (k : LaurentModes d) : ℝ :=
  sInf (eq50FixedCellWeightedEnergyValues F I n τ k)

/-- Evaluate a Laurent polynomial in the L² space for the two-level weighted measure. -/
def eq50FixedCellWeightedSynthesis {d : ℕ} (I : Set (UnitAddTorus (Fin d))) (τ : ℝ) :
    (LaurentModes d →₀ ℂ) →ₗ[ℂ] Lp ℂ 2
      ((volume : Measure (UnitAddTorus (Fin d))).restrict I +
        ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ) :=
  Finsupp.linearCombination ℂ (eq50FixedCellWeightedMode I τ)

private theorem eq50_weighted_normSq_of_rep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) {g : X → ℂ} (h : ⇑v =ᵐ[μ] g) :
    ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have energy : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_self_eq_norm_sq_to_K]
    change ((Complex.ofReal ‖v x‖) ^ 2).re = ‖v x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [energy]
  exact integral_congr_ae (h.mono (fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx))

/-- Exact old Laurent evaluation readback, now in the literal weighted Haar. -/
theorem eq50_fixed_cell_weighted_synthesis_energy {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (τ : ℝ) (p : LaurentCoeffs d) :
    ‖eq50FixedCellWeightedSynthesis I τ p.coeff‖^2 = eq50FixedCellWeightedEnergy I τ p := by
  unfold eq50FixedCellWeightedEnergy
  apply eq50_weighted_normSq_of_rep
  rw [eq50FixedCellWeightedSynthesis]
  refine (Lp.coeFn_linearCombination p.coeff (eq50FixedCellWeightedMode I τ)).trans ?_
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hd (k : LaurentModes d) :
      (p.coeff k • ⇑(eq50FixedCellWeightedMode I τ k)) =ᵐ[
        (volume : Measure (UnitAddTorus (Fin d))).restrict I +
          ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ]
        (fun z => p.coeff k * UnitAddTorus.mFourier k z) := by
    filter_upwards [eq50_weighted_mode_ae I τ k] with z hz
    change p.coeff k * eq50FixedCellWeightedMode I τ k z = _
    rw [hz]
  refine (eventuallyEq_sum fun k (_ : k ∈ p.coeff.support) => hd k).trans ?_
  apply Eventually.of_forall
  intro z
  rw [Finset.sum_apply]
  change (∑ k ∈ p.coeff.support, p.coeff k * UnitAddTorus.mFourier k z) = fixedCellLaurentAt z p
  rw [fixedCellLaurentAt_readback, Finsupp.sum]

/-- The unchanged Laurent monics of the exact grade correspond to precisely
the earlier modes of the original increasing additive-lex enumeration. -/
theorem eq50_fixed_cell_weighted_synthesis_monic_iff {d n : ℕ}
    (F : Set (Fin d → ℝ)) (I : Set (UnitAddTorus (Fin d))) (τ : ℝ)
    {K : Finset (LaurentModes d)} (e : Fin K.card ≃ K)
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    (he : ∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j)
    (j : Fin K.card)
    (v : Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict I +
      ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ)) :
    (∃ p, fixedCellMonic F n (e j).val p ∧ eq50FixedCellWeightedSynthesis I τ p.coeff = v) ↔
      ∃ w ∈ Submodule.span ℂ ((fun i => eq50FixedCellWeightedMode I τ (e i).val) '' Iio j),
        v = eq50FixedCellWeightedMode I τ (e j).val + w := by
  classical
  let k := (e j).val
  let T := eq50FixedCellWeightedSynthesis I τ
  let V := fun i => eq50FixedCellWeightedMode I τ (e i).val
  let W := Submodule.span ℂ (V '' Iio j)
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hk : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by simp [k, hp.1])
    let w := ∑ r ∈ p.coeff.support.erase k, p.coeff r • eq50FixedCellWeightedMode I τ r
    have hw : w ∈ W := by
      refine Submodule.sum_mem _ (fun r hr => ?_)
      obtain ⟨hne, hr'⟩ := Finset.mem_erase.mp hr
      obtain ⟨grade, le⟩ := hp.2 r hr'
      let i := e.symm ⟨r, (hK r).2 grade⟩
      have ei : (e i).val = r := congrArg Subtype.val (e.apply_symm_apply ⟨r, (hK r).2 grade⟩)
      have ij : i ≤ j := (he i j).mp (by simpa only [ei, k] using le)
      have il : i < j := lt_of_le_of_ne ij (fun h => hne (by simpa only [h, k] using ei.symm))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, il, by simp only [V, ei]⟩)
    refine ⟨w, hw, ?_⟩
    change T p.coeff = eq50FixedCellWeightedMode I τ k + w
    rw [add_comm (eq50FixedCellWeightedMode I τ k) w]
    simpa only
      [T, eq50FixedCellWeightedSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, w, k, hp.1,
        one_smul] using
      (p.coeff.support.sum_erase_add (fun r => p.coeff r • eq50FixedCellWeightedMode I τ r)
        hk).symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, hae⟩ := (Finsupp.mem_span_image_iff_linearCombination (R := ℂ)).mp hw
    let f : Fin K.card ↪ LaurentModes d := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let q := a.embDomain f
    let c := Finsupp.single k (1 : ℂ) + q
    let p : LaurentCoeffs d := AddMonoidAlgebra.ofCoeff c
    have sup : (↑a.support : Set (Fin K.card)) ⊆ Iio j := (Finsupp.mem_supported ℂ a).mp ha
    have az : a j = 0 := (Finsupp.support_subset_iff.mp sup) j (lt_irrefl j)
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · change c k = 1
      simp only [c, Finsupp.add_apply, Finsupp.single_eq_same, q, show k = f j from rfl,
        Finsupp.embDomain_apply_self, az, add_zero]
    · intro r hr
      change r ∈ c.support at hr
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with hS|hQ
      · rw [Finsupp.support_single k one_ne_zero, Finset.mem_singleton] at hS
        subst r
        exact ⟨(hK k).1 (e j).property, le_rfl⟩
      · change r ∈ (a.embDomain f).support at hQ
        rw [Finsupp.support_embDomain, Finset.mem_map] at hQ
        obtain ⟨i, hi, rfl⟩ := hQ
        exact ⟨(hK _).1 (e i).property, (he i j).2 (le_of_lt (sup hi))⟩
    · change T (Finsupp.single k 1 + a.embDomain f) = eq50FixedCellWeightedMode I τ k + w
      rw [map_add]
      change Finsupp.linearCombination ℂ (eq50FixedCellWeightedMode I τ) (Finsupp.single k 1) +
        Finsupp.linearCombination ℂ (eq50FixedCellWeightedMode I τ) (a.embDomain f) = _
      rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_embDomain]
      exact congrArg (eq50FixedCellWeightedMode I τ k + ·) hae

/-- The finite native tilted log determinant is the sum of the attained analytic
weighted Laurent minima of the actual ordered grade, minus |K| log τ. -/
theorem eq50_fixed_cell_weighted_graded_log {d n : ℕ}
    (F : Set (Fin d → ℝ)) (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I)
    (K : Finset (LaurentModes d)) (e : Fin K.card ≃ K)
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    (he : ∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j)
    {τ : ℝ} (hτ : 0 < τ) :
    let P := Matrix.of (fun i j : Fin K.card => ∫ z in I,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z)
    let T := (1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((τ : ℂ)⁻¹ - 1) • P
    (∀ j, ∃ p, fixedCellMonic F n (e j).val p ∧
      eq50FixedCellWeightedEnergy I τ p = eq50FixedCellWeightedOptimalSq F I n τ (e j).val ∧
      0 < eq50FixedCellWeightedOptimalSq F I n τ (e j).val) ∧
    0 < T.det.re ∧ Real.log T.det.re =
      (∑ j, Real.log (eq50FixedCellWeightedOptimalSq F I n τ (e j).val)) -
        (K.card : ℝ) * Real.log τ := by
  classical
  intro P T
  obtain ⟨q, hq, hmin, hpos, _, hTpos, _, hlog⟩ :=
    eq50_fixed_cell_weighted_monic_log I hI K e hτ
  have ident (p : LaurentCoeffs d) :
      eq50FixedCellWeightedEnergy I τ p = ‖eq50FixedCellWeightedSynthesis I τ p.coeff‖^2 :=
    (eq50_fixed_cell_weighted_synthesis_energy I τ p).symm
  have opt (j : Fin K.card) : ∃ p, fixedCellMonic F n (e j).val p ∧
      eq50FixedCellWeightedEnergy I τ p = ‖q j‖^2 ∧
      eq50FixedCellWeightedOptimalSq F I n τ (e j).val = ‖q j‖^2 := by
    obtain ⟨p, mp, rep⟩ :=
      (eq50_fixed_cell_weighted_synthesis_monic_iff F I τ e hK he j (q j)).2 (hq j)
    have val : eq50FixedCellWeightedEnergy I τ p = ‖q j‖^2 := by rw [ident, rep]
    let S := eq50FixedCellWeightedEnergyValues F I n τ (e j).val
    have mem : ‖q j‖^2 ∈ S := ⟨p, mp, val⟩
    have low : ∀ x ∈ S, ‖q j‖^2 ≤ x := by
      rintro _ ⟨p', mp', rfl⟩
      obtain ⟨w, hw, rw'⟩ :=
        (eq50_fixed_cell_weighted_synthesis_monic_iff F I τ e hK he j _).1 ⟨p', mp', rfl⟩
      rw [ident, rw']
      exact hmin j w hw
    refine ⟨p, mp, val, ?_⟩
    exact le_antisymm (csInf_le ⟨_, low⟩ mem) (le_csInf ⟨_, mem⟩ low)
  choose p mp hp hopt using opt
  refine ⟨fun j => ⟨p j, mp j, (hp j).trans (hopt j).symm, ?_⟩, hTpos, ?_⟩
  · rw [hopt j]
    exact hpos j
  · rw [show (∑ j, Real.log (eq50FixedCellWeightedOptimalSq F I n τ (e j).val)) =
      (∑ j, Real.log (‖q j‖^2)) from Finset.sum_congr rfl (fun j _ => congrArg Real.log (hopt j))]
    exact hlog

end C181Broader

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! # Same-degree, mixed-body and mixed-field multiplication for frozen C181 (23) -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace C181Broader
/-- Normalized Haar measure on the unit circle for the negative-field weighted Laurent
calculations. -/
local instance cor3Haar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance cor3HaarProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The physical finite-field norm in (23). E is the literal exterior of
the scaled spatial hole. It is undiscounted on E and the full-torus
amplitude is discounted by half of the squared-energy exponent u·n·s. -/
def cor3NegativeWeightedSup {d : ℕ} (E : Set (UnitAddTorus (Fin d)))
    (s u : ℝ) (n : ℕ) (p : LaurentCoeffs d) : ℝ :=
  max (fixedCellHardSup E p) (Real.exp (-(u * s * (n : ℝ)) / 2) * fixedCellHardSup univ p)

private theorem add_mem_minkowski_laurent_grade {d n : ℕ} {F G : Set (Fin d → ℝ)}
    {i j : LaurentModes d}
    (hi : i ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade G n) :
    i + j ∈ fixedCellLaurentGrade (F + G) n := by
  change (fun l ↦ ((i + j) l : ℝ)) ∈ (n : ℝ) • (F + G)
  have h : (fun l ↦ (i l : ℝ)) + (fun l ↦ (j l : ℝ)) ∈
      (n : ℝ) • F + (n : ℝ) • G := add_mem_add hi hj
  have he : (fun l ↦ ((i + j) l : ℝ)) =
      (fun l ↦ (i l : ℝ)) + (fun l ↦ (j l : ℝ)) := by
    funext l
    simp only [Pi.add_apply, Int.cast_add]
  rw [smul_add, he]
  exact h

/-- Exact monic competitors from two different momentum bodies at the
same grade multiply to a competitor for the Minkowski sum, still at that
grade; no doubling of the degree or freezing the second field. -/
theorem cor3_monic_mul_same_grade {d n : ℕ} {F G : Set (Fin d → ℝ)}
    {k j : LaurentModes d} {p q : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) (hq : fixedCellMonic G n j q) :
    fixedCellMonic (F + G) n (k + j) (p * q) := by
  classical
  obtain ⟨hpk, hp⟩ := hp
  obtain ⟨hqj, hq⟩ := hq
  have hk : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by simp [hpk])
  have hj : j ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by simp [hqj])
  have off (a b : LaurentModes d) (ha : a ∈ p.coeff.support) (hb : b ∈ q.coeff.support)
      (h : a ≠ k ∨ b ≠ j) : a + b ≠ k + j := by
    have h₁ := (hp a ha).2
    have h₂ := (hq b hb).2
    have lt : toLex (a + b) < toLex (k + j) := by
      change (toLex a + toLex b : Lex (LaurentModes d)) < toLex k + toLex j
      rcases h with h | h
      · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne h₁ (fun e => h (congrArg ofLex e))) h₂
      · exact add_lt_add_of_le_of_lt h₁ (lt_of_le_of_ne h₂ (fun e => h (congrArg ofLex e)))
    exact fun e => (ne_of_lt lt) (congrArg toLex e)
  constructor
  · simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp [hpk, hqj]
      · intro b hb hbj
        rw [ite_eq_right (off k b hk hb (Or.inr hbj))]
      · exact fun h => (h hj).elim
    · intro a ha hak
      exact Finset.sum_eq_zero fun b hb => ite_eq_right (off a b ha hb (Or.inl hak))
    · exact fun h => (h hk).elim
  · intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
      ((AddMonoidAlgebra.support_coeff_mul_subset p q) hw)
    exact ⟨add_mem_minkowski_laurent_grade (hp a ha).1 (hq b hb).1,
      add_le_add (hp a ha).2 (hq b hb).2⟩

private theorem hardSup_nonneg {d : ℕ} (E : Set (UnitAddTorus (Fin d)))
    (p : LaurentCoeffs d) : 0 ≤ fixedCellHardSup E p := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact norm_nonneg _

private theorem hardSup_bdd {d : ℕ} (E : Set (UnitAddTorus (Fin d)))
    (p : LaurentCoeffs d) : BddAbove ((fun x ↦ ‖fixedCellLaurentAt x p‖) '' E) := by
  have hc : Continuous (fun x ↦ fixedCellLaurentAt x p) := by
    simp_rw [fixedCellLaurentAt_readback, Finsupp.sum]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (UnitAddTorus.mFourier
      k).continuous
  exact (isCompact_univ.image hc.norm).bddAbove.mono (image_mono (subset_univ E))

private theorem hardSup_mul {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p q : LaurentCoeffs d) :
    fixedCellHardSup E (p * q) ≤ fixedCellHardSup E p * fixedCellHardSup E q := by
  by_cases hE : E.Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨x, hx, rfl⟩
    change ‖fixedCellLaurentAt x (p * q)‖ ≤ _
    rw [map_mul (fixedCellLaurentAt x), norm_mul]
    exact mul_le_mul (le_csSup (hardSup_bdd E p) ⟨x, hx, rfl⟩)
      (le_csSup (hardSup_bdd E q) ⟨x, hx, rfl⟩) (norm_nonneg _) (hardSup_nonneg E p)
  · rw [not_nonempty_iff_eq_empty.mp hE]
    simp only [fixedCellHardSup, image_empty, Real.sSup_empty, mul_zero, le_rfl]

/-- Exact weighted common-exterior product inequality for the same degree;
the discount multiplies because the two negative-tilt strengths add. -/
theorem cor3_negative_weighted_sup_mul {d n : ℕ} (E : Set (UnitAddTorus (Fin d)))
    (s u v : ℝ) (p q : LaurentCoeffs d) :
    cor3NegativeWeightedSup E s (u + v) n (p * q) ≤
      cor3NegativeWeightedSup E s u n p * cor3NegativeWeightedSup E s v n q := by
  let a (w : ℝ) := Real.exp (-(w * s * (n : ℝ)) / 2)
  have ha (w : ℝ) : 0 ≤ a w := (Real.exp_pos _).le
  have hAdd : a (u + v) = a u * a v := by
    dsimp only [a]
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : 0 ≤ cor3NegativeWeightedSup E s u n p :=
    (hardSup_nonneg E p).trans (le_max_left _ _)
  apply max_le
  · exact (hardSup_mul E p q).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (hardSup_nonneg E q) hp)
  · calc
      a (u + v) * fixedCellHardSup univ (p * q) ≤
        a (u + v) * (fixedCellHardSup univ p * fixedCellHardSup univ q) :=
          mul_le_mul_of_nonneg_left (hardSup_mul univ p q) (ha _)
      _ = (a u * fixedCellHardSup univ p) * (a v * fixedCellHardSup univ q) := by rw [hAdd]; ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (mul_nonneg (ha _) (hardSup_nonneg univ q)) hp

/-- The exact finite rooftop multiplication input for (23): no pressure
limit, decompactification or strictness is inferred from it. -/
theorem cor3_negative_weighted_monic_mul {d n : ℕ} {F G : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u v : ℝ)
    {k j : LaurentModes d} {p q : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) (hq : fixedCellMonic G n j q) :
    fixedCellMonic (F + G) n (k + j) (p * q) ∧
      cor3NegativeWeightedSup E s (u + v) n (p * q) ≤
        cor3NegativeWeightedSup E s u n p * cor3NegativeWeightedSup E s v n q :=
  ⟨cor3_monic_mul_same_grade hp hq, cor3_negative_weighted_sup_mul E s u v p q⟩

/-- Full-torus coefficient extraction for a monic polynomial, with the
same normalized Haar measure as the fixed cell. -/
private theorem one_le_full_torus_monic {d : ℕ} {k : LaurentModes d} {p : LaurentCoeffs d}
    (hpk : p.coeff k = 1) : 1 ≤ fixedCellHardSup univ p := by
  let U := UnitAddTorus (Fin d)
  let μ : Measure U := volume
  let v := fun i : LaurentModes d ↦ UnitAddTorus.mFourierLp (d := Fin d) 2 i
  let f := Finsupp.linearCombination ℂ v p.coeff
  have hv : Orthonormal ℂ v := UnitAddTorus.orthonormal_mFourier
  have hcoeff : inner ℂ (v k) f = 1 := (hv.inner_right_finsupp p.coeff k).trans hpk
  have hf1 : 1 ≤ ‖f‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (v k) f
    rw [hcoeff, norm_one, hv.norm_eq_one, one_mul] at h
    exact h
  have hae : ⇑f =ᵐ[μ] fun x ↦ fixedCellLaurentAt x p := by
    refine (Lp.coeFn_linearCombination p.coeff v).trans ?_
    simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hterm (i : LaurentModes d) :
        (p.coeff i • ⇑(v i)) =ᵐ[μ] (fun z ↦ p.coeff i * UnitAddTorus.mFourier i z) := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 i] with z hz
      change p.coeff i * v i z = _
      rw [hz]
    refine (eventuallyEq_sum fun i (_ : i ∈ p.coeff.support) => hterm i).trans ?_
    apply Eventually.of_forall
    intro z
    rw [Finset.sum_apply]
    change (∑ i ∈ p.coeff.support, p.coeff i * UnitAddTorus.mFourier i z) = fixedCellLaurentAt z p
    rw [fixedCellLaurentAt_readback, Finsupp.sum]
  have hbound := Lp.norm_le_of_ae_bound (hardSup_nonneg univ p) (f := f) (by
    filter_upwards [hae] with z hz
    rw [hz]
    exact le_csSup (hardSup_bdd univ p) ⟨z, mem_univ z, rfl⟩)
  exact hf1.trans (by simpa [measureUnivNNReal] using hbound)

/-- The set of attainable fixed-grade negative-field monic norms. -/
def cor3NegativeMonicValues {d : ℕ} (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    (s u : ℝ) (n : ℕ) (k : LaurentModes d) : Set ℝ :=
  {a | ∃ p, fixedCellMonic F n k p ∧ cor3NegativeWeightedSup E s u n p = a}

/-- The fixed-cell negative-field logarithmic Chebyshev cost. -/
def cor3NegativeMonicLog {d : ℕ} (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    (s u : ℝ) (n : ℕ) (k : LaurentModes d) : ℝ :=
  Real.log (sInf (cor3NegativeMonicValues F E s u n k))

private theorem monicValues_nonempty {d n : ℕ} {F : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    (cor3NegativeMonicValues F E s u n k).Nonempty := by
  classical
  have hm : fixedCellMonic F n k (AddMonoidAlgebra.single k 1) := by
    constructor
    · simp [AddMonoidAlgebra.coeff_single]
    · intro j hj
      rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single k (one_ne_zero : (1 : ℂ) ≠ 0),
        Finset.mem_singleton] at hj
      subst j
      exact ⟨hk, le_rfl⟩
  exact ⟨_, _, hm, rfl⟩

private theorem monicValues_lower {d n : ℕ} {F : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {s u : ℝ} {k : LaurentModes d} {a : ℝ}
    (ha : a ∈ cor3NegativeMonicValues F E s u n k) : Real.exp (-(u * s * (n : ℝ)) / 2) ≤ a := by
  obtain ⟨p, hp, rfl⟩ := ha
  unfold cor3NegativeWeightedSup
  have h := mul_le_mul_of_nonneg_left (one_le_full_torus_monic hp.1)
    (Real.exp_pos (-(u * s * (n : ℝ)) / 2)).le
  rw [mul_one] at h
  exact h.trans (le_max_right _ _)

private theorem monicValues_bdd {d n : ℕ} {F : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u : ℝ) (k : LaurentModes d) :
    BddBelow (cor3NegativeMonicValues F E s u n k) :=
  ⟨_, fun _ ha ↦ monicValues_lower ha⟩

/-- The negative-field monic infimum is strictly positive, with no
minimizer assumption; the weighted full-torus coefficient controls it. -/
theorem cor3_negative_monic_inf_pos {d n : ℕ} {F : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    0 < sInf (cor3NegativeMonicValues F E s u n k) :=
  (Real.exp_pos _).trans_le (le_csInf (monicValues_nonempty E s u hk) (fun _ h ↦
    monicValues_lower h))

/-- Exact same-degree negative-field log-infimum inequality, whose negative
per-grade limit gives the mixed-body roof inclusion in Appendix A.4.
It does not require minimizers of the monic norm. -/
theorem cor3_negative_monic_log_add {d n : ℕ} {F G : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u v : ℝ) {k j : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade G n) :
    cor3NegativeMonicLog (F + G) E s (u + v) n (k + j) ≤
      cor3NegativeMonicLog F E s u n k + cor3NegativeMonicLog G E s v n j := by
  let A := cor3NegativeMonicValues F E s u n k
  let B := cor3NegativeMonicValues G E s v n j
  let C := cor3NegativeMonicValues (F + G) E s (u + v) n (k + j)
  have hA : 0 < sInf A := cor3_negative_monic_inf_pos E s u hk
  have hB : 0 < sInf B := cor3_negative_monic_inf_pos E s v hj
  have hC : 0 < sInf C := cor3_negative_monic_inf_pos E s (u + v)
    (add_mem_minkowski_laurent_grade hk hj)
  have pair (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : sInf C ≤ a * b := by
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨hm, hW⟩ := cor3_negative_weighted_monic_mul E s u v hp hq
    exact (csInf_le (monicValues_bdd E s (u + v) (k + j)) ⟨p * q, hm, rfl⟩).trans hW
  have z (a : ℝ) (ha : a ∈ A) : sInf C ≤ a * sInf B := by
    have ha' : 0 < a := hA.trans_le (csInf_le (monicValues_bdd E s u k) ha)
    have hb' : sInf C / a ≤ sInf B := le_csInf (monicValues_nonempty E s v hj)
      (fun b hb ↦ (div_le_iff₀ ha').2 (by rw [mul_comm b a]; exact pair a ha b hb))
    exact ((div_le_iff₀ ha').1 hb').trans_eq (mul_comm _ _)
  have hInf : sInf C ≤ sInf A * sInf B :=
    (div_le_iff₀ hB).1 (le_csInf (monicValues_nonempty E s u hk)
      (fun a ha ↦ (div_le_iff₀ hB).2 (z a ha)))
  have h := Real.log_le_log hC hInf
  change Real.log (sInf C) ≤ Real.log (sInf A) + Real.log (sInf B)
  rwa [Real.log_mul hA.ne' hB.ne'] at h

end C181Broader

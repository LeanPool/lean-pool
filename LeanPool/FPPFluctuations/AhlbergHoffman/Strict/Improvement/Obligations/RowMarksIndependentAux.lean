/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.Fintype.Prod
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAuxBasic

/-!
# Helper lemmas for `row_marks_independent`

The coloring of the block-index lattice `ℤ × ℤ` by `2 M` colors (parity of the block index, residue
of the row modulo `M`),
the input regions of the blocks, the disjointness of the regions of two distinct blocks of one
color, and the
measurability of a block mark with respect to the inputs of its region.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AhlbergHoffman.Strict.Improvement.RowMarksIndependentAux

/-- The coloring of the block-index lattice: the parity of the block index paired with the residue
of the row modulo `M`.
-/
def col (M : ℕ) (hM : 0 < M) (p : ℤ × ℤ) : Fin (2 * M) :=
  finProdFinEquiv
    ((⟨(p.1 % 2).toNat, by have := Int.emod_nonneg p.1 (two_ne_zero (α := ℤ)); omega⟩ : Fin 2),
     (⟨(p.2 % (M : ℤ)).toNat, by
        have h1 := Int.emod_nonneg p.2 (Int.natCast_ne_zero.2 hM.ne')
        have h2 := Int.emod_lt_of_pos p.2 (Int.natCast_pos.2 hM)
        omega⟩ : Fin M))

/-- Two lattice points of one color have the same parity of the block index and the same residue of
the row.
-/
theorem col_eq {M : ℕ} (hM : 0 < M) {p q : ℤ × ℤ} (h : col M hM p = col M hM q) :
    p.1 % 2 = q.1 % 2 ∧ p.2 % (M : ℤ) = q.2 % (M : ℤ) := by
  have h' := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
  have h1 := Int.emod_nonneg p.1 (two_ne_zero (α := ℤ))
  have h2 := Int.emod_nonneg q.1 (two_ne_zero (α := ℤ))
  have h3 := Int.emod_nonneg p.2 (Int.natCast_ne_zero.2 hM.ne')
  have h4 := Int.emod_nonneg q.2 (Int.natCast_ne_zero.2 hM.ne')
  constructor <;> omega

section Region

variable {ι : Type*}

/-- The inputs within max-distance `l` of the site `(i d, k σ)`. -/
def region (loc : ι → ℝ × ℝ) (l σ d : ℝ) (i k : ℤ) : Set ι :=
  {j | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l}

/-- The inputs seen by the block `p.1` (columns `p.1 b, …, p.1 b + b - 1`) on the constant row
`p.2`.
-/
def blockRegion (loc : ι → ℝ × ℝ) (l σ d : ℝ) (b : ℕ) (p : ℤ × ℤ) : Set ι :=
  ⋃ i ∈ Finset.Ico (p.1 * (b : ℤ)) (p.1 * (b : ℤ) + (b : ℤ)), region loc l σ d i p.2

/-- Blocks whose indices differ by at least `2` see disjoint inputs. -/
theorem disjoint_blockRegion_of_add_two_le (loc : ι → ℝ × ℝ) {l σ d d₀ : ℝ} (hd₀ : 0 < d₀) (hdd :
  d₀ ≤ d)
    {b : ℕ} (hb : 2 * l ≤ (b : ℝ) * d₀) {v v' : ℤ} (hvv : v + 2 ≤ v') (k k' : ℤ) :
    Disjoint (blockRegion loc l σ d b (v, k)) (blockRegion loc l σ d b (v', k')) := by
  rw [Set.disjoint_left]
  intro j hj hj'
  simp only [blockRegion, region, mem_iUnion, Finset.mem_Ico, mem_ofPred_eq, exists_prop] at hj hj'
  obtain ⟨i, ⟨hi1, hi2⟩, hi⟩ := hj
  obtain ⟨i', ⟨hi1', hi2'⟩, hi'⟩ := hj'
  have hmul : (v + 2) * (b : ℤ) ≤ v' * (b : ℤ) := mul_le_mul_of_nonneg_right hvv (by positivity)
  have hgap : (i : ℤ) + b + 1 ≤ i' := by linarith
  have hgapR : (i : ℝ) + b + 1 ≤ i' := by exact_mod_cast hgap
  have hx := (abs_le.1 (max_le_iff.1 hi).1)
  have hx' := (abs_le.1 (max_le_iff.1 hi').1)
  have hd : 0 < d := lt_of_lt_of_le hd₀ hdd
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : ((i : ℝ) + b + 1) * d ≤ (i' : ℝ) * d := mul_le_mul_of_nonneg_right hgapR hd.le
  have h2 : (b : ℝ) * d₀ ≤ (b : ℝ) * d := mul_le_mul_of_nonneg_left hdd hb0
  nlinarith [hx.1, hx.2, hx'.1, hx'.2]

/-- Blocks of one color are indexed by distinct lattice points of equal parity and equal row
residue; their regions
are disjoint. -/
theorem disjoint_blockRegion_of_col_eq (loc : ι → ℝ × ℝ) {l σ d d₀ : ℝ} (hσ : 0 < σ) (hd₀ : 0 < d₀)
(hdd : d₀ ≤ d)
    {M b : ℕ} (hM : 2 * l / σ < M) (hMpos : 0 < M) (hb : 2 * l ≤ (b : ℝ) * d₀) {p q : ℤ × ℤ} (hpq :
    p ≠ q)
    (hc : col M hMpos p = col M hMpos q) :
    Disjoint (blockRegion loc l σ d b p) (blockRegion loc l σ d b q) := by
  obtain ⟨hpar, hrow⟩ := col_eq hMpos hc
  by_cases hv : p.1 = q.1
  · -- same block, different rows congruent modulo `M`
    have hk : p.2 ≠ q.2 := fun hk => hpq (Prod.ext hv hk)
    have hdvd : (M : ℤ) ∣ q.2 - p.2 := (Int.ModEq.dvd (show p.2 ≡ q.2 [ZMOD M] from hrow))
    have habs : (M : ℤ).natAbs ∣ (q.2 - p.2).natAbs := Int.natAbs_dvd_natAbs.2 hdvd
    have hle : (M : ℤ).natAbs ≤ (q.2 - p.2).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hk.symm)) habs
    have hgap : (p.2 + M ≤ q.2) ∨ (q.2 + M ≤ p.2) := by omega
    have hMσ : 2 * l < (M : ℝ) * σ := by rwa [div_lt_iff₀ hσ] at hM
    rw [Set.disjoint_left]
    intro j hj hj'
    simp only [blockRegion, region, mem_iUnion, mem_ofPred_eq, exists_prop] at hj hj'
    obtain ⟨i, -, hi⟩ := hj
    obtain ⟨i', -, hi'⟩ := hj'
    have hy := (abs_le.1 (max_le_iff.1 hi).2)
    have hy' := (abs_le.1 (max_le_iff.1 hi').2)
    rcases hgap with hgap | hgap
    · have hgapR : (p.2 : ℝ) + M ≤ q.2 := by exact_mod_cast hgap
      have h1 : ((p.2 : ℝ) + M) * σ ≤ (q.2 : ℝ) * σ := mul_le_mul_of_nonneg_right hgapR hσ.le
      nlinarith [hy.1, hy.2, hy'.1, hy'.2]
    · have hgapR : (q.2 : ℝ) + M ≤ p.2 := by exact_mod_cast hgap
      have h1 : ((q.2 : ℝ) + M) * σ ≤ (p.2 : ℝ) * σ := mul_le_mul_of_nonneg_right hgapR hσ.le
      nlinarith [hy.1, hy.2, hy'.1, hy'.2]
  · -- different blocks of the same parity
    have hgap : p.1 + 2 ≤ q.1 ∨ q.1 + 2 ≤ p.1 := by omega
    rcases hgap with hgap | hgap
    · exact disjoint_blockRegion_of_add_two_le loc hd₀ hdd hb hgap _ _
    · exact (disjoint_blockRegion_of_add_two_le loc hd₀ hdd hb hgap _ _).symm

end Region

/-- A mark `{t < |(∑ i ∈ Ico a c, F i) / b - mbar|}` of a sum of observations measurable for a
sigma-field is
measurable for that sigma-field. -/
theorem measurableSet_mark {Ω : Type*} {m : MeasurableSpace Ω} (F : ℤ → Ω → ℝ) (a c : ℤ) (b mbar t :
ℝ)
    (hF : ∀ i ∈ Finset.Ico a c, Measurable[m] (F i)) :
    MeasurableSet[m] {ω | t < |(∑ i ∈ Finset.Ico a c, F i ω) / b - mbar|} := by
  have hsum : Measurable[m] fun ω => ∑ i ∈ Finset.Ico a c, F i ω := Finset.measurable_sum _ hF
  have hval : Measurable[m] fun ω => |(∑ i ∈ Finset.Ico a c, F i ω) / b - mbar| :=
    continuous_abs.measurable.comp ((hsum.div_const b).sub_const mbar)
  exact measurableSet_lt measurable_const hval

end AhlbergHoffman.Strict.Improvement.RowMarksIndependentAux

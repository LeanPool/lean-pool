/-
Copyright (c) 2026 Raúl E. Pariente-Martín, Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raúl E. Pariente-Martín, Pedro Tradacete
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Finite scalar p-sums

Finite scalar p-sums agree with Mathlib's finite ℓᵖ norms. The convexity parameter includes
the maximum-norm endpoint. The Hölder and mixed-norm inequalities here are used to bound
the free norms and compare them over different exponents.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter Set
universe u v w

namespace FBLOrderContinuousLH

/-- Convexity parameters, including the endpoint infinity. -/
abbrev Exponent := {p : ℝ≥0∞ // 1 ≤ p}

namespace Exponent
/-- The endpoint exponent ∞, whose free norm is the supremum on the dual unit ball. -/
def infinity : Exponent := ⟨⊤, le_top⟩
/-- Every convexity exponent is bounded by the infinity endpoint. -/
theorem le_infinity (p : Exponent) : p ≤ infinity :=
  (show p.val ≤ (⊤ : ℝ≥0∞) from le_top)
/-- The exponent 2, used for Euclidean admissibility and the Hilbert comparison. -/
def two : Exponent := ⟨2, by norm_num⟩
/-- The condition that a convexity exponent is strictly below ∞. Together with membership
in `Exponent`, it ensures that `p.1.toReal` is a real number at least one. -/
def IsFinite (p : Exponent) : Prop := p.val < ⊤
instance (p : Exponent) : Fact (1 ≤ p.val) := ⟨p.property⟩
end Exponent

/-- The scalar finite p-sum; at infinity it is the finite maximum, with empty value zero. -/
def scalarPSum (p : Exponent) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  if p.val = ⊤ then (Finset.univ.sup fun i => (⟨|a i|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0)
  else (∑ i, |a i| ^ p.val.toReal) ^ (1 / p.val.toReal)

/-- The scalar formula is Mathlib's finite `ℓᵖ` norm. -/
theorem scalarPSum_eq_piLp_norm (p : Exponent) {n : ℕ} (a : Fin n → ℝ) :
    scalarPSum p a = ‖WithLp.toLp p.val a‖ := by
  by_cases h : p.val = ⊤
  · rw [scalarPSum, ite_eq_left h, h]
    exact congrArg (fun r : ℝ≥0 => (r : ℝ)) (PiLp.nnNorm_toLp a).symm
  · have hp : 0 < p.val.toReal := ENNReal.toReal_pos_iff.mpr
      ⟨lt_of_lt_of_le zero_lt_one p.property, lt_top_iff_ne_top.mpr h⟩
    simp [scalarPSum, h, PiLp.norm_eq_sum hp]

/-- A finite scalar p-sum is nonnegative, including the empty family and p = ∞. -/
theorem scalarPSum_nonneg (p : Exponent) {n : ℕ} (a : Fin n → ℝ) :
    0 ≤ scalarPSum p a := by
  rw [scalarPSum_eq_piLp_norm]
  exact norm_nonneg _

/-- Minkowski inequality for finite scalar p-sums, valid also for the maximum norm. -/
theorem scalarPSum_add_le (p : Exponent) {n : ℕ} (a b : Fin n → ℝ) :
    scalarPSum p (fun i => a i + b i) ≤ scalarPSum p a + scalarPSum p b := by
  simp only [scalarPSum_eq_piLp_norm]
  exact norm_add_le (WithLp.toLp p.val a) (WithLp.toLp p.val b)

/-- Scaling a finite scalar family multiplies its p-sum by the absolute value of the scalar. -/
theorem scalarPSum_smul (p : Exponent) {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    scalarPSum p (fun i => c * a i) = |c| * scalarPSum p a := by
  simp only [scalarPSum_eq_piLp_norm]
  exact norm_smul c (WithLp.toLp p.val a)

/-- Coordinatewise domination in absolute value implies domination of scalar p-sums. -/
theorem scalarPSum_mono_abs (p : Exponent) {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i, |a i| ≤ |b i|) : scalarPSum p a ≤ scalarPSum p b := by
  by_cases htop : p.val = ⊤
  · simp only [scalarPSum, htop, ↓reduceIte]
    exact NNReal.coe_le_coe.mpr (Finset.sup_mono_fun (fun i _ => h i))
  · simp only [scalarPSum, htop, ↓reduceIte]
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (abs_nonneg _) _
    · apply Finset.sum_le_sum
      intro i hi
      exact Real.rpow_le_rpow (abs_nonneg _) (h i) ENNReal.toReal_nonneg
    · exact one_div_nonneg.mpr ENNReal.toReal_nonneg

/-- Taking coordinatewise absolute values leaves the scalar p-sum unchanged. -/
theorem scalarPSum_abs (p : Exponent) {n : ℕ} (a : Fin n → ℝ) :
    scalarPSum p (fun i => |a i|) = scalarPSum p a := by
  by_cases htop : p.val = ⊤ <;> simp [scalarPSum, htop]

/-- The scalar p-sum is continuous on a fixed finite product of real lines. This
provides the continuity needed for the homogeneous functional calculus. -/
theorem continuous_scalarPSum (p : Exponent) {n : ℕ} :
    Continuous (scalarPSum p : (Fin n → ℝ) → ℝ) := by
  convert (continuous_norm.comp
    (PiLp.continuous_toLp p.val (fun _ : Fin n => ℝ))) using 1
  ext a
  exact scalarPSum_eq_piLp_norm p a

namespace ScalarPSum

/-- The sum of nonnegative powers is bounded by the power of the sum. -/
private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, f i ^ r) ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) r
  | @insert i s his ih =>
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self ..)
    have hfs : ∀ j ∈ s, 0 ≤ f j := by
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert his, Finset.sum_insert his]
    calc
      f i ^ r + ∑ j ∈ s, f j ^ r ≤ f i ^ r + (∑ j ∈ s, f j) ^ r := by
        gcongr
        exact ih hfs
      _ ≤ (f i + ∑ j ∈ s, f j) ^ r :=
        Real.add_rpow_le_rpow_add hfi (Finset.sum_nonneg hfs) hr

/-- Finite real power sums decrease when the exponent increases. -/
private theorem realPSum_mono {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (a : Fin n → ℝ) :
    (∑ i, |a i| ^ q) ^ (1 / q) ≤ (∑ i, |a i| ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hsum : (∑ i, (|a i| ^ p) ^ (q / p)) ≤
      (∑ i, |a i| ^ p) ^ (q / p) := by
    apply sum_rpow_le_rpow_sum Finset.univ (fun i => |a i| ^ p) (by
      intro i hi
      exact Real.rpow_nonneg (abs_nonneg _) _) hr
  have hsum_nonneg : 0 ≤ ∑ i, |a i| ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (abs_nonneg _) _
  have hsumleft_nonneg : 0 ≤ ∑ i, (|a i| ^ p) ^ (q / p) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
  calc
    (∑ i, |a i| ^ q) ^ (1 / q) =
        (∑ i, (|a i| ^ p) ^ (q / p)) ^ (1 / q) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    _ ≤ ((∑ i, |a i| ^ p) ^ (q / p)) ^ (1 / q) :=
      Real.rpow_le_rpow hsumleft_nonneg hsum (one_div_nonneg.mpr hq.le)
    _ = (∑ i, |a i| ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hsum_nonneg]
      congr 1
      field_simp

/-- Hölder bounds a finite power sum of pointwise products. -/
theorem realPSum_mul_le {n : ℕ} {p q r : ℝ}
    (hpqr : p.HolderTriple q r) (a b : Fin n → ℝ) :
    (∑ i, |a i * b i| ^ r) ^ (1 / r) ≤
      (∑ i, |a i| ^ p) ^ (1 / p) * (∑ i, |b i| ^ q) ^ (1 / q) := by
  let A : Fin n → ℝ≥0 := fun i => ⟨|a i|, abs_nonneg _⟩
  let B : Fin n → ℝ≥0 := fun i => ⟨|b i|, abs_nonneg _⟩
  have h := NNReal.Lr_le_Lp_mul_Lq Finset.univ A B hpqr
  have hReal := NNReal.coe_le_coe.mpr h
  have hA (i : Fin n) : (A i : ℝ) = |a i| := rfl
  have hB (i : Fin n) : (B i : ℝ) = |b i| := rfl
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_sum, hA, hB,
    abs_mul] using hReal

/-- The auxiliary exponent for Hölder with strictly ordered exponents. -/
theorem holderTriple_of_lt {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    q.HolderTriple (p * q / (q - p)) p := by
  have hq : 0 < q := lt_trans hp hpq
  have hdiff : 0 < q - p := sub_pos.mpr hpq
  have hr : 0 < p * q / (q - p) := by positivity
  refine ⟨?_, hq, hr⟩
  field_simp
  ring

/-- Scalar p-sums with equal exponents commute over a rectangular finite family. -/
theorem scalarPSum_swap (p : Exponent) {n m : ℕ} (a : Fin n → Fin m → ℝ) :
    scalarPSum p (fun i => scalarPSum p (a i)) =
      scalarPSum p (fun j => scalarPSum p (fun i => a i j)) := by
  by_cases htop : p.val = ⊤
  · have hsup {k l : ℕ} (b : Fin k → Fin l → ℝ) :
        scalarPSum p (fun i => scalarPSum p (b i)) =
          ↑(Finset.univ.sup fun i => Finset.univ.sup fun j => (⟨|b i j|, abs_nonneg _⟩ : ℝ≥0)) := by
      simp only [scalarPSum, ite_eq_left htop]
      apply congrArg (fun x : ℝ≥0 => (x : ℝ))
      apply Finset.sup_congr rfl
      intro i _
      apply NNReal.eq
      exact abs_of_nonneg (NNReal.coe_nonneg _)
    rw [hsup a, hsup (fun j i => a i j)]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ))
      (Finset.sup_comm Finset.univ Finset.univ fun i j => (⟨|a i j|, abs_nonneg _⟩ : ℝ≥0))
  · have hp : 0 < p.val.toReal := ENNReal.toReal_pos_iff.mpr
      ⟨lt_of_lt_of_le zero_lt_one p.property, lt_top_iff_ne_top.mpr htop⟩
    have hsum {k l : ℕ} (b : Fin k → Fin l → ℝ) :
        scalarPSum p (fun i => scalarPSum p (b i)) =
          (∑ i, ∑ j, |b i j| ^ p.val.toReal) ^ (1 / p.val.toReal) := by
      simp only [scalarPSum, ite_eq_right htop]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hnonneg : 0 ≤ ∑ j, |b i j| ^ p.val.toReal :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (b i j)) _
      rw [abs_of_nonneg (Real.rpow_nonneg hnonneg _), one_div,
        Real.rpow_inv_rpow hnonneg hp.ne']
    rw [hsum a, hsum (fun j i => a i j), Finset.sum_comm]

/-- Minkowski for a finite sum of nonnegative finite real families. -/
private theorem realLp_finset_sum_le {ι κ : Type*}
    [Fintype κ] {r : ℝ} (hr : 1 ≤ r) (s : Finset ι)
    (a : ι → κ → ℝ) (ha : ∀ i ∈ s, ∀ j, 0 ≤ a i j) :
    (∑ j, (∑ i ∈ s, a i j) ^ r) ^ (1 / r) ≤
      ∑ i ∈ s, (∑ j, a i j ^ r) ^ (1 / r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    simp [Real.zero_rpow hrpos.ne', Real.zero_rpow (inv_ne_zero hrpos.ne')]
  | @insert i s his ih =>
    have hai : ∀ j, 0 ≤ a i j := fun j => ha i (Finset.mem_insert_self ..) j
    have has : ∀ k ∈ s, ∀ j, 0 ≤ a k j := by
      intro k hk j
      exact ha k (Finset.mem_insert_of_mem hk) j
    simp only [Finset.sum_insert his]
    calc
      (∑ j, (a i j + ∑ k ∈ s, a k j) ^ r) ^ (1 / r) ≤
          (∑ j, a i j ^ r) ^ (1 / r) +
            (∑ j, (∑ k ∈ s, a k j) ^ r) ^ (1 / r) :=
        Real.Lp_add_le_of_nonneg Finset.univ hr
          (by intro j hj; exact hai j)
          (by intro j hj; exact Finset.sum_nonneg fun k hk => has k hk j)
      _ ≤ (∑ j, a i j ^ r) ^ (1 / r) +
            ∑ k ∈ s, (∑ j, a k j ^ r) ^ (1 / r) := by
        gcongr
        exact ih has

/-- Minkowski interchange for finite real power sums. -/
private theorem realMixedPSum_mono {n m : ℕ} {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (a : Fin n → Fin m → ℝ) :
    (∑ j, ((∑ i, |a i j| ^ p) ^ (1 / p)) ^ q) ^ (1 / q) ≤
      (∑ i, ((∑ j, |a i j| ^ q) ^ (1 / q)) ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let r : ℝ := q / p
  have hr : 1 ≤ r := (one_le_div hp).mpr hpq
  let b : Fin n → Fin m → ℝ := fun i j => |a i j| ^ p
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j, 0 ≤ b i j := by
    intro i hi j
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hMink := realLp_finset_sum_le hr Finset.univ b hb
  have hMLnonneg : 0 ≤ (∑ j, (∑ i ∈ Finset.univ, b i j) ^ r) ^ (1 / r) := by
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg fun j hj =>
      Real.rpow_nonneg (Finset.sum_nonneg fun i hi => hb i hi j) _
  have hpow := Real.rpow_le_rpow hMLnonneg hMink (one_div_nonneg.mpr hp.le)
  convert hpow using 1
  · have hterm (j : Fin m) : ((∑ i, |a i j| ^ p) ^ (1 / p)) ^ q =
        (∑ i, b i j) ^ r := by
      change ((∑ i, |a i j| ^ p) ^ (1 / p)) ^ q =
        (∑ i, |a i j| ^ p) ^ r
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi =>
        Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      dsimp [r]
      field_simp
    simp_rw [hterm]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j hj =>
      Real.rpow_nonneg (Finset.sum_nonneg fun i hi => hb i hi j) _)]
    congr 1
    dsimp [r]
    field_simp
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hinner : (∑ j, b i j ^ r) = ∑ j, |a i j| ^ q := by
      apply Finset.sum_congr rfl
      intro j hj
      change (|a i j| ^ p) ^ r = |a i j| ^ q
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp [r]
      field_simp
    rw [hinner]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j hj =>
      Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    dsimp [r]
    field_simp

end ScalarPSum

/-- Finite scalar p-sums decrease as the exponent increases. -/
theorem scalarPSum_mono_exponent {p q : Exponent} (hpq : p ≤ q) {n : ℕ}
    (a : Fin n → ℝ) : scalarPSum q a ≤ scalarPSum p a := by
  by_cases hn : n = 0
  · subst n
    have hzero (r : Exponent) : scalarPSum r a = 0 := by
      rw [scalarPSum_eq_piLp_norm]
      have hz : (WithLp.toLp r.val a : PiLp r.val (fun _ : Fin 0 => ℝ)) = 0 :=
        Subsingleton.elim _ _
      rw [hz, norm_zero]
    rw [hzero p, hzero q]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  by_cases hq : q.val = ⊤
  · rw [scalarPSum_eq_piLp_norm, scalarPSum_eq_piLp_norm, hq, PiLp.norm_eq_ciSup]
    refine ciSup_le fun i => ?_
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p.val a) i
  · have hp : p.val ≠ ⊤ := by
      intro h
      have h' : q.val = ⊤ := top_le_iff.mp (h ▸ hpq)
      exact hq h'
    have hpReal : 0 < p.val.toReal := ENNReal.toReal_pos_iff.mpr
      ⟨lt_of_lt_of_le zero_lt_one p.property, lt_top_iff_ne_top.mpr hp⟩
    have hpqReal : p.val.toReal ≤ q.val.toReal := ENNReal.toReal_mono hq hpq
    simpa [scalarPSum, hp, hq] using ScalarPSum.realPSum_mono hpReal hpqReal a

/-- Mixed finite p-sums satisfy the Minkowski interchange inequality. -/
theorem scalarPSum_mixed_le_finite {p q : Exponent} (hpq : p ≤ q)
    (hq : q.IsFinite) {n m : ℕ} (a : Fin n → Fin m → ℝ) :
    scalarPSum q (fun j => scalarPSum p (fun i => a i j)) ≤
      scalarPSum p (fun i => scalarPSum q (fun j => a i j)) := by
  have hp : p.IsFinite := lt_of_le_of_lt hpq hq
  have hpReal : 0 < p.val.toReal := ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one p.property, hp⟩
  have hpqReal : p.val.toReal ≤ q.val.toReal :=
    ENNReal.toReal_mono (ne_of_lt hq) hpq
  have h := ScalarPSum.realMixedPSum_mono hpReal hpqReal a
  simpa [scalarPSum, ne_of_lt hp, ne_of_lt hq,
    abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (abs_nonneg _) _) _)] using h

namespace ScalarPSum

/-- A constant shift increases the scalar p-sum by at most the sum of the absolute shifts. -/
theorem scalarPSum_add_const_le (p : Exponent) {n : ℕ}
    (a : Fin n → ℝ) (ε : ℝ) :
    scalarPSum p (fun i => a i + ε) ≤ scalarPSum p a + n * |ε| := by
  let one : Exponent := ⟨1, le_rfl⟩
  calc
    scalarPSum p (fun i => a i + ε) ≤
        scalarPSum p a + scalarPSum p (fun _ : Fin n => ε) :=
      scalarPSum_add_le p a (fun _ => ε)
    _ ≤ scalarPSum p a + scalarPSum one (fun _ : Fin n => ε) := by
      gcongr
      exact scalarPSum_mono_exponent p.property (fun _ : Fin n => ε)
    _ = scalarPSum p a + n * |ε| := by
      simp [scalarPSum, one]

end ScalarPSum

end FBLOrderContinuousLH

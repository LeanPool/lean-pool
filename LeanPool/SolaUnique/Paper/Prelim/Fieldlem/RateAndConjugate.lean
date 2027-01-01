/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-! # Fieldlem: Rate And Conjugate -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PLaplace.Paper

private theorem neg_sub_neg_eq {n : ℕ} (u v : Fin n → ℝ) :
    -u - -v = -(u - v) := by
  abel

private theorem dot_neg_right {n : ℕ} (u v : Fin n → ℝ) :
    dot u (-v) = -dot u v := by
  simp [dot, Finset.sum_neg_distrib]

private theorem caratheodory_conjugate {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : IsCaratheodory Q b) :
    IsCaratheodory Q (conjugateField b) := by
  refine ⟨fun z => (hb.1 (-z)).neg, ?_⟩
  filter_upwards [hb.2] with x hx
  exact continuous_neg.comp (hx.comp continuous_neg)

private theorem centered_conjugate {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    SatisfiesCenteredStructure Q p hp hpn ν Λ (conjugateField b) := by
  obtain ⟨hbc, hν, hν₁, hΛ, hb⟩ := hb
  refine ⟨caratheodory_conjugate hbc, hν, hν₁, hΛ, ?_⟩
  filter_upwards [hb] with x hx z z₁ z₂
  simpa only [conjugateField, neg_sub_neg_eq, len_neg, dot_neg_left, dot_neg_right] using hx
      (-z) (-z₁) (-z₂)

private theorem homogeneity_conjugate {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n} {hν : 0 < ν} {hνΛ : ν < Λ}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A) :
    SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ (conjugateField A) := by
  unfold SatisfiesHomogeneity at hA ⊢
  filter_upwards [hA] with x hx z z₁ z₂ t ht
  obtain ⟨hmon, hhom, hdiff⟩ := hx (-z) (-z₁) (-z₂) t ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conjugateField, neg_sub_neg_eq, len_neg, dot_neg_left, dot_neg_right] using hmon
  · simpa only [conjugateField, smul_neg] using congrArg Neg.neg hhom
  · simpa only [conjugateField, neg_sub_neg_eq, len_neg] using hdiff

private theorem lintegral_const_div_Ioc {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) :
    (∫⁻ r in Ioc a b, ENNReal.ofReal (d / r)) = ENNReal.ofReal (d * Real.log (b / a)) := by
  have hcont : ContinuousOn (fun r : ℝ => d / r) (Icc a b) := by
    refine continuousOn_const.div continuousOn_id ?_
    intro r hr
    exact (ha.trans_le hr.1).ne'
  have hint : IntervalIntegrable (fun r : ℝ => d / r) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hnonneg : ∀ᵐ r ∂volume.restrict (Ioc a b), 0 ≤ d / r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact div_nonneg hd (ha.trans hr.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg, ← intervalIntegral.integral_of_le hab]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans_le hab)]

private theorem dini_sum_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {ω : ℝ → ℝ}
    (hω : AntitoneOn ω (Ici 1)) (hω₀ : ∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) :
    (∑' i : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (((i : ℝ) + 1) / (2 * p))) ^ q)) ≤
      ENNReal.ofReal (2 * p / Real.log 2) * ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ q / r) := by
  let ρ (i : ℕ) : ℝ := 2 ^ ((i : ℝ) / (2 * p))
  let J (i : ℕ) := Ioc (ρ i) (ρ (i + 1))
  let c : ℝ := Real.log 2 / (2 * p)
  have hp₂ : 0 < 2 * p := by positivity
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos hlog₂ hp₂
  have hρ : StrictMono ρ := by
    intro i j hij
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
      (div_lt_div_of_pos_right (by exact_mod_cast hij) hp₂)
  have hρ₁ (i : ℕ) : 1 ≤ ρ i := by
    have h := hρ.monotone (Nat.zero_le i)
    simpa [ρ] using h
  have hlog (i : ℕ) : Real.log (ρ (i + 1) / ρ i) = c := by
    rw [Real.log_div (zero_lt_one.trans_le (hρ₁ (i + 1))).ne' (zero_lt_one.trans_le (hρ₁ i)).ne']
    dsimp [ρ, c]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    push_cast
    ring
  have hlocal (i : ℕ) :
      ENNReal.ofReal c * ENNReal.ofReal (ω (ρ (i + 1)) ^ q) ≤
        ∫⁻ r in J i, ENNReal.ofReal (ω r ^ q / r) := by
    have hd : 0 ≤ ω (ρ (i + 1)) ^ q := Real.rpow_nonneg (hω₀ _ (hρ₁ _)) _
    calc
      _ = ∫⁻ r in J i, ENNReal.ofReal (ω (ρ (i + 1)) ^ q / r) := by
        change _ = ∫⁻ r in Ioc (ρ i) (ρ (i + 1)), ENNReal.ofReal (ω (ρ (i + 1)) ^ q / r)
        rw [lintegral_const_div_Ioc (zero_lt_one.trans_le (hρ₁ i))
          (hρ.monotone (Nat.le_succ i)) hd, hlog i, ENNReal.ofReal_mul hd, mul_comm]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (J i) from measurableSet_Ioc)] with r hr
        have hr₁ : 1 ≤ r := (hρ₁ i).trans hr.1.le
        have hωle : ω (ρ (i + 1)) ≤ ω r := hω hr₁ (hρ₁ _) hr.2
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (hω₀ _ (hρ₁ _)) hωle hq) (zero_le_one.trans hr₁))
  have hJ : Pairwise (fun i j => Disjoint (J i) (J j)) :=
    hρ.monotone.pairwise_disjoint_on_Ioc_succ
  have hsub : (⋃ i, J i) ⊆ Ioi (1 : ℝ) := by
    intro r hr
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    exact (hρ₁ i).trans_lt hi.1
  have hsum :
      ENNReal.ofReal c * (∑' i : ℕ, ENNReal.ofReal (ω (ρ (i + 1)) ^ q)) ≤
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ q / r) := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' i, ∫⁻ r in J i, ENNReal.ofReal (ω r ^ q / r) := tsum_le_tsum hlocal
      _ = ∫⁻ r in ⋃ i, J i, ENNReal.ofReal (ω r ^ q / r) :=
        (lintegral_iUnion (fun _ => measurableSet_Ioc) hJ _).symm
      _ ≤ _ := lintegral_mono_set hsub
  have hcancel : ENNReal.ofReal (2 * p / Real.log 2) * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp₂.le hlog₂.le)]
    rw [show (2 * p / Real.log 2) * c = 1 by
      dsimp [c]
      field_simp, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul, ρ, Nat.cast_add, Nat.cast_one] using
    mul_le_mul_right hsum (ENNReal.ofReal (2 * p / Real.log 2))

/-- `fieldlem#rate-and-conjugate`. For fixed recession
witnesses, the principal field and the error vanish at zero and satisfy the stated growth
bounds. The conjugated fields give recession witnesses with the same constants and modulus,
and the Dini integral bounds the sum at the positive integer scales `2^(i/(2p))`. -/
theorem fieldlem.rate_and_conjugate {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ)
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    (hsum : ∀ x ∈ (Q : Set (Fin n → ℝ)), ∀ z, b x z = A x z + E x z)
    (hAc : IsCaratheodory Q A) (hEc : IsCaratheodory Q E)
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A)
    (hωbounded : BddAbove (ω '' Ici 1)) (hω : AntitoneOn ω (Ici 1))
    (hω₀ : ∀ r : ℝ, 1 ≤ r → 0 ≤ ω r)
    (hE : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
      len (E x z) ≤ Λ + len z ^ (p - 1) * ω (len z))
    (hDini : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ conjExponent n p hp hpn / r) < ⊤) :
    let q := conjExponent n p hp hpn
    let D := ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ q / r)
    (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)),
      A x 0 = 0 ∧ E x 0 = 0 ∧ ∀ z : Fin n → ℝ,
        len (A x z) ≤ Λ * len z ^ (p - 1) ∧ len (E x z) ≤ 2 * Λ * len z ^ (p - 1)) ∧
    ((∀ x ∈ (Q : Set (Fin n → ℝ)), ∀ z,
        conjugateField b x z = conjugateField A x z + conjugateField E x z) ∧
      SatisfiesCenteredStructure Q p hp hpn ν Λ (conjugateField b) ∧
      IsCaratheodory Q (conjugateField A) ∧ IsCaratheodory Q (conjugateField E) ∧
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ (conjugateField A) ∧
      BddAbove (ω '' Ici 1) ∧ AntitoneOn ω (Ici 1) ∧ (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
        len (conjugateField E x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) ∧ D < ⊤) ∧
    ((∑' i : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (((i : ℝ) + 1) / (2 * p))) ^ q)) ≤
      ENNReal.ofReal (2 * p / Real.log 2) * D ∧ ENNReal.ofReal (2 * p / Real.log 2) * D < ⊤) := by
  dsimp only
  refine ⟨?_, ⟨?_, centered_conjugate hb, caratheodory_conjugate hAc, caratheodory_conjugate hEc,
    homogeneity_conjugate hA, hωbounded, hω, hω₀, ?_, hDini⟩, ?_, ?_⟩
  · have hbGrowth := hb.2.2.2.2
    have hAstruct := hA
    unfold SatisfiesHomogeneity at hAstruct
    filter_upwards [hbGrowth, hAstruct, ae_restrict_mem Q.isOpen.measurableSet] with x hbx hAx hx
    have hp₁ : 0 < p - 1 := by linarith
    have hAzero : A x 0 = 0 := by
      simpa only [zero_smul, Real.zero_rpow hp₁.ne'] using
        (hAx 0 0 0 0 le_rfl).2.1
    have hAgrowth (z : Fin n → ℝ) : len (A x z) ≤ Λ * len z ^ (p - 1) := by
      have hpow : len z ^ (p - 2) * len z = len z ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_of_nonneg
          (len_nonneg z) (by linarith : 0 ≤ p - 2) zero_le_one, Real.rpow_one]
      calc
        _ ≤ Λ * len z ^ (p - 2) * len z := by
          simpa only [hAzero, sub_zero, len_zero, add_zero] using (hAx z z 0 0 le_rfl).2.2
        _ = _ := by rw [mul_assoc, hpow]
    have hEgrowth (z : Fin n → ℝ) : len (E x z) ≤ 2 * Λ * len z ^ (p - 1) := by
      have hEq : E x z = b x z - A x z := by rw [hsum x hx z]; abel
      calc
        _ ≤ len (b x z) + len (A x z) := by
          simpa only [hEq, sub_eq_add_neg, len_neg] using len_add_le (b x z) (-A x z)
        _ ≤ 2 * Λ * len z ^ (p - 1) := by
          linarith [(hbx z 0 0).1, hAgrowth z]
    have hEzero : E x 0 = 0 := by
      have h := hEgrowth 0
      rw [len_zero, Real.zero_rpow hp₁.ne', mul_zero, ← norm_toLp_eq_len] at h
      have hv : WithLp.toLp 2 (E x 0) = (0 : EuclideanSpace ℝ (Fin n)) := norm_le_zero_iff.mp h
      simpa using congrArg WithLp.ofLp hv
    exact ⟨hAzero, hEzero, fun z => ⟨hAgrowth z, hEgrowth z⟩⟩
  · intro x hx z
    simp only [conjugateField, hsum x hx (-z), neg_add]
  · filter_upwards [hE] with x hx z hz
    simpa only [conjugateField, len_neg] using hx (-z) (by simpa only [len_neg] using hz)
  · apply dini_sum_bound (by linarith : 0 < p) _ hω hω₀
    unfold conjExponent
    exact div_nonneg (by linarith) (by linarith)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDini

end PLaplace.Paper

end

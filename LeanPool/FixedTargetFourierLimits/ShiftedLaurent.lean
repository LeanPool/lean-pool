/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalWitness
public import LeanPool.FixedTargetFourierLimits.LaurentSupport

/-! The common Laurent coefficient normalization in Appendix A.2. -/

@[expose] public section

namespace C153.ShiftedLaurent

open Matrix Polynomial
open C153.FiniteSampleCH C153.LaurentSupport C153.QuantitativeAlias C153.PhysicalWitness
open LaurentPolynomial (C T)

/-- The noisy logarithmic shift as a Laurent polynomial in the unit node. -/
noncomputable def shiftLaurent (D : ℝ) : LaurentPolynomial ℂ :=
  LaurentPolynomial.C (D : ℂ) * T 1 + LaurentPolynomial.C (D : ℂ) * T (-1) -
    LaurentPolynomial.C ((2 : ℂ) * (D : ℂ))

private theorem shiftLaurent_band (D : ℝ) {R : ℕ} (hR : 1 ≤ R) :
    InBand R (shiftLaurent D) := by
  intro r hr
  by_contra! h
  have hRZ : (1 : ℤ) ≤ R := by exact_mod_cast hR
  have hr1 : r ≠ 1 := by omega
  have hrn1 : r ≠ -1 := by omega
  have hr0 : r ≠ 0 := by omega
  have h1 : (LaurentPolynomial.C (D : ℂ) * T 1).coeff r = 0 := by
    by_contra hd
    exact hr1 (Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T _ _
      (Finsupp.mem_support_iff.mpr hd)))
  have hn1 : (LaurentPolynomial.C (D : ℂ) * T (-1)).coeff r = 0 := by
    by_contra hd
    exact hrn1 (Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T _ _
      (Finsupp.mem_support_iff.mpr hd)))
  apply (Finsupp.mem_support_iff.mp hr)
  change (LaurentPolynomial.C (D : ℂ) * T 1).coeff r +
    (LaurentPolynomial.C (D : ℂ) * T (-1)).coeff r -
    (LaurentPolynomial.C ((2 : ℂ) * (D : ℂ))).coeff r = 0
  rw [h1, hn1, LaurentPolynomial.C_apply, ite_eq_right hr0]
  ring

private theorem inBand_sub {R : ℕ} {p l : LaurentPolynomial ℂ}
    (hp : InBand R p) (hl : InBand R l) : InBand R (p - l) := by
  intro r hr
  by_contra! h
  have hp0 : p.coeff r = 0 := by
    by_contra hn
    have := hp r (Finsupp.mem_support_iff.mpr hn)
    omega
  have hl0 : l.coeff r = 0 := by
    by_contra hn
    have := hl r (Finsupp.mem_support_iff.mpr hn)
    omega
  apply (Finsupp.mem_support_iff.mp hr)
  change p.coeff r - l.coeff r = 0
  rw [hp0, hl0, sub_zero]

/-- The single characteristic polynomial over the Laurent coefficient ring
used at all Appendix A nodes. -/
noncomputable def witnessPolynomial {q R : ℕ} (model : Model q R) (D : ℝ) :
    Polynomial (LaurentPolynomial ℂ) :=
  (laurentTilted model - Matrix.scalar (Fin q) (shiftLaurent D)).charpoly

/-- The original two-variable coefficient at integer exponent `r` and degree `s`. -/
noncomputable def witnessCoeff {q R : ℕ} (model : Model q R) (D : ℝ) (r : ℤ) (s : ℕ) : ℂ :=
  ((witnessPolynomial model D).coeff s).coeff r

/-- The Laurent band of one coefficient of degree `s` in the witness variable. -/
def coeffBand (q R s : ℕ) : Finset ℤ := Finset.Icc (-((q - s) * R : ℕ) : ℤ) ((q - s) * R : ℕ)

/-- Eq. (A4)'s common whole-polynomial coefficient L1 norm before scaling. -/
noncomputable def witnessL1 {q R : ℕ} (model : Model q R) (D : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (q + 1), ∑ r ∈ coeffBand q R s, ‖witnessCoeff model D r s‖

theorem witnessCoeff_band {q R : ℕ} (model : Model q R) (D : ℝ) (hR : 1 ≤ R)
    {s : ℕ} (hs : s ≤ q) : InBand ((q - s) * R) ((witnessPolynomial model D).coeff s) := by
  have h := charpoly_coeff_band
    (laurentTilted model - Matrix.scalar (Fin q) (shiftLaurent D)) R (q - s) (by omega)
    (by
      intro a b
      change InBand R (laurentTilted model a b - Matrix.scalar (Fin q) (shiftLaurent D) a b)
      apply inBand_sub (laurentTilted_band model a b)
      by_cases hab : a = b
      · subst b
        simpa using shiftLaurent_band D hR
      · have hscalar : Matrix.scalar (Fin q) (shiftLaurent D) a b = 0 := by
          simp [Matrix.scalar_apply, hab]
        rw [hscalar]
        intro _ hx
        simp at hx)
  unfold witnessPolynomial
  rwa [show q - (q - s) = s by omega] at h

theorem witnessL1_one_le {q R : ℕ} (model : Model q R) (D : ℝ) :
    1 ≤ witnessL1 model D := by
  have hlead : (witnessPolynomial model D).coeff q = 1 := by
    let A := laurentTilted model - Matrix.scalar (Fin q) (shiftLaurent D)
    have hc := A.charpoly_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hc
    exact hc
  have hcoef : witnessCoeff model D 0 q = 1 := by
    simp [witnessCoeff, hlead]
  have hq : q ∈ Finset.range (q + 1) := by simp
  have h := Finset.single_le_sum
    (f := fun s ↦ ∑ r ∈ coeffBand q R s, ‖witnessCoeff model D r s‖)
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) hq
  simpa [witnessL1, coeffBand, hcoef] using h

private theorem shiftLaurent_eval (D : ℝ) (m j : ℕ) (z : ℂˣ) (hz : (z : ℂ) = node m j) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) z (shiftLaurent D) =
      (noisyShift D (nodeAngle m j) : ℂ) := by
  let k := nodeAngle m j
  have hnode : node m j = Complex.exp ((k : ℂ) * Complex.I) := rfl
  simp only [shiftLaurent, map_sub, map_add, LaurentPolynomial.eval₂_C_mul_T,
    LaurentPolynomial.eval₂_C, RingHom.id_apply, Units.val_zpow_eq_zpow_val, hz, hnode]
  rw [_root_.zpow_neg_one, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  change _ = (noisyShift D k : ℂ)
  rw [_root_.zpow_one, noisyShift]
  push_cast
  ring

theorem witnessPolynomial_map {q R : ℕ} (model : Model q R) (D : ℝ) (m j : ℕ)
    (z : ℂˣ) (hz : (z : ℂ) = node m j) :
    (witnessPolynomial model D).map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) =
      shiftedCharpolyAt model D m j := by
  rw [witnessPolynomial, ← Matrix.charpoly_map, shiftedCharpolyAt]
  congr 1
  ext a b : 1
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) z
      (laurentTilted model a b - Matrix.scalar (Fin q) (shiftLaurent D) a b) =
    model.tilted (node m j) a b -
      Matrix.scalar (Fin q) (noisyShift D (nodeAngle m j) : ℂ) a b
  rw [map_sub, laurentTilted_eval, hz]
  congr 1
  by_cases hab : a = b
  · subst b
    simpa using shiftLaurent_eval D m j z hz
  · simp [Matrix.scalar_apply, hab]

theorem witnessCoeff_at_eq_sum {q R : ℕ} (model : Model q R) (D : ℝ) (hR : 1 ≤ R) (m j : ℕ)
    {s : ℕ} (hs : s ≤ q) :
    (shiftedCharpolyAt model D m j).coeff s =
      ∑ r ∈ coeffBand q R s, witnessCoeff model D r s * node m j ^ r := by
  let z : ℂˣ := Units.mk0 (node m j) (Complex.exp_ne_zero _)
  have hz : (z : ℂ) = node m j := rfl
  have hband := witnessCoeff_band model D hR hs
  rw [← witnessPolynomial_map model D m j z hz, Polynomial.coeff_map]
  have hrec := inBand_reconstruct hband
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) z ((witnessPolynomial model D).coeff s) = _
  conv_lhs => rw [hrec]
  simp [coeffBand, witnessCoeff, Units.val_zpow_eq_zpow_val, hz,
    LaurentPolynomial.eval₂_C_mul_T]

theorem shiftedCharpolyAt_sum_le_witnessL1 {q R : ℕ} (model : Model q R) (D : ℝ)
    (hR : 1 ≤ R) (m j : ℕ) :
    (shiftedCharpolyAt model D m j).sum (fun _ c ↦ ‖c‖) ≤ witnessL1 model D := by
  have hdeg : (shiftedCharpolyAt model D m j).natDegree = q := by
    simp [shiftedCharpolyAt]
  rw [Polynomial.sum_over_range _ (fun _ ↦ norm_zero), hdeg, witnessL1]
  apply Finset.sum_le_sum
  intro s hs
  rw [witnessCoeff_at_eq_sum model D hR m j (by simpa using hs)]
  have hz : ‖node m j‖ = 1 := by rw [node, Complex.norm_exp]; simp
  simpa only [norm_mul, norm_zpow, hz, _root_.one_zpow, mul_one] using
    norm_sum_le (coeffBand q R s) (fun r ↦ witnessCoeff model D r s * node m j ^ r)

/-- The coefficient table divided by its common L1 norm. -/
noncomputable def normalizedCoeff {q R : ℕ} (model : Model q R) (D : ℝ) (r : ℤ) (s : ℕ) : ℂ :=
  witnessCoeff model D r s / (witnessL1 model D : ℂ)

/-- The normalized table evaluated at a complex position node and witness variable. -/
noncomputable def witnessValue {q R : ℕ} (model : Model q R) (D : ℝ) (z v : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (q + 1), ∑ r ∈ coeffBand q R s,
    normalizedCoeff model D r s * z ^ r * v ^ s

theorem normalizedCoeff_l1 {q R : ℕ} (model : Model q R) (D : ℝ) :
    (∑ s ∈ Finset.range (q + 1), ∑ r ∈ coeffBand q R s, ‖normalizedCoeff model D r s‖) = 1 := by
  have hB : 0 < witnessL1 model D := zero_lt_one.trans_le (witnessL1_one_le model D)
  simp only [normalizedCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
    ← Finset.sum_div]
  change witnessL1 model D / witnessL1 model D = 1
  exact div_self hB.ne'

theorem witnessValue_eq_eval {q R : ℕ} (model : Model q R) (D : ℝ)
    (hR : 1 ≤ R) (m j : ℕ) (v : ℂ) :
    witnessValue model D (node m j) v =
      (shiftedCharpolyAt model D m j).eval v / (witnessL1 model D : ℂ) := by
  have hdeg : (shiftedCharpolyAt model D m j).natDegree < q + 1 := by
    simp [shiftedCharpolyAt]
  rw [witnessValue, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [witnessCoeff_at_eq_sum model D hR m j (by simpa using hs),
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  unfold normalizedCoeff
  ring

/-- The sampled Appendix A witness with the one normalized triangular table,
for the genuine marked generator and the exact noisy-shift endpoint laws. -/
theorem witnessValue_le_of_tv {q R m N j : ℕ} (model : Model q R)
    (D : ℝ) (hD : 0 ≤ D) (hq : 0 < q) (hR : 1 ≤ R) (hj : j < N)
    (hm : 128 * (1 + D) * (q : ℝ) * (N : ℝ) ^ 2 ≤ m) (E : ℝ) (hE : 0 ≤ E)
    (hTV : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      C153.FourierTV.tvDistance (C153.PhysicalTimeK.physicalTimeLaw model n)
        (C153.NoisyTargetPMF.noisyShiftLaw D hD n) ≤ E) :
    ‖witnessValue model D (node m j) ((nodeAngle m j : ℂ) * Complex.I)‖ ≤
      (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1) * (2 * E) := by
  have hB : 0 < witnessL1 model D := zero_lt_one.trans_le (witnessL1_one_le model D)
  rw [witnessValue_eq_eval model D hR m j, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hB]
  exact normalized_sample_le_of_tv model D hD hq hj hm (witnessL1 model D) E
    hB hE (shiftedCharpolyAt_sum_le_witnessL1 model D hR m j) hTV

end C153.ShiftedLaurent

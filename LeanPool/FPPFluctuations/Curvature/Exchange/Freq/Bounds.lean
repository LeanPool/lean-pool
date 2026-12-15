/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Arrangements
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Polynomial cardinality bounds for central cutoffs and pairs of retained sites. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- On the slope chart the cutoff cell width is at most linear in the layer length. -/
theorem cxFreq_shift_le (μ : PtNorm 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ), 1 ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      (respShift μ k t : ℝ) ≤ B * (k : ℝ) ^ 19 := by
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  have hR₁ : 0 < scaleR μ 1 0 := (FPPLattice.Provider.scaleR_spec μ one_pos 0).1
  let A := C * (scaleR μ 1 0 + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ 2, by positivity, fun k hk t ht => ?_⟩
  have hL : 1 ≤ (k : ℝ) ^ 19 := one_le_pow₀ (by exact_mod_cast hk)
  have hscale : scaleR μ 1 t ≤ A := by
    have hh := hshift 0 t (by norm_num) (ht.trans (by norm_num)) 1 le_rfl
    simp only [sub_zero, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      ((Real.sqrt_le_sqrt ht).trans (by rw [Real.sqrt_one])) _) hC.le)
  have hpos : 0 < scaleR μ ((k : ℝ) ^ 19) t :=
    (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL) t).1
  have h := (scaleR_le_sqrt_mul μ one_pos hL t).trans
    (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ hpos.le h 2
  rw [div_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hL), mul_comm _ (A ^ 2)] at hh
  exact (Nat.floor_le (sq_nonneg _)).trans hh

private theorem cxFreq_choices_card_le (d : ℕ) (s : Site) (I : ℤ × ℤ) :
    (cxFreqChoices d s I).card ≤ d + 1 := by
  classical
  unfold cxFreqChoices
  split
  · have hh : (siteCell d s.2).card = d := by
      rw [siteCell, Int.card_Ico]
      have he : (s.2 + 1) * (d : ℤ) - s.2 * (d : ℤ) = d := by ring
      rw [he, Int.toNat_natCast]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans_eq
      hh) 1)
  · simp

private theorem cxFreq_pow_k_le {k j : ℕ} (hk : 1 ≤ k) {h₀ : ℝ} (hh₀' : h₀ < 1 / 10000)
    (hj : j ∈ cxFreqExponents h₀ k) : (k : ℝ) ^ 19 ≤ ((2 : ℝ) ^ j) ^ 38 := by
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
  have hr := (Finset.mem_filter.mp hj).2
  obtain ⟨_, _, _, hlo, _⟩ := (mem_markRadii_iff h₀ k _).mp hr
  have hlo' : ((k : ℝ) ^ 20) ^ (1 - h₀ / 4) ≤ (2 : ℝ) ^ j * (k : ℝ) ^ 19 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hlo
  have hpower : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have h := hlo'
    rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hk₀.le,
      ← Real.rpow_natCast (k : ℝ) 19] at h
    have hh : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (19 : ℝ) ≤
        (k : ℝ) ^ ((20 : ℕ) * (1 - h₀ / 4)) := by
      rw [← Real.rpow_add hk₀]
      apply Real.rpow_le_rpow_of_exponent_le hk₁
      norm_num
      linarith only [hh₀']
    exact (le_of_mul_le_mul_right (hh.trans (by norm_num at h ⊢; exact h))
      (Real.rpow_pos_of_pos hk₀ _))
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hk₀.le _) hpower 38
  rwa [← Real.rpow_natCast _ 38, ← Real.rpow_mul hk₀.le,
    show (1 / 2 : ℝ) * (38 : ℕ) = (19 : ℕ) by norm_num, Real.rpow_natCast] at hh

/-- The extra central cutoffs cost at most a fixed power of the dyadic distance. -/
theorem cxFreq_entries_poly (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h₀ : ℝ) (hh₀' : h₀ < 1 / 10000) (B : ℝ) (hB : 0 < B)
    (hd : (respShift μ k t : ℝ) ≤ B * (k : ℝ) ^ 19)
    (o ō : Site) (I : ℤ × ℤ) (a : ℕ) (ha : I.2 - I.1 = (2 : ℤ) ^ a)
    (j : ℕ) (hj : j ∈ cxFreqExponents h₀ k) :
    ((cxFreqEntries (respShift μ k t) k a j (cxFreqExponents h₀ k) o ō I).card : ℝ) ≤
      (4 * (B + 1)) * ((2 : ℝ) ^ (j - a + (a - j))) ^ 39 := by
  let d := respShift μ k t
  let R := cxFreqExponents h₀ k
  let x := (2 : ℝ) ^ (j - a + (a - j))
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx' : (2 : ℝ) ^ (j - a) ≤ x := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  have hcoeff : (0 : ℝ) ≤ B + 1 := by positivity
  have hc (M : ℕ) (hM : ∀ e : Bool, (cxFreqChoices d (pairSite o ō e) I).card ≤ M)
      (hMr : (M : ℝ) ≤ (B + 1) * x ^ 38) :
      ((cxFreqEntries d k a j R o ō I).card : ℝ) ≤ (4 * (B + 1)) * x ^ 39 := by
    have hcount : ((cxFreqEntries d k a j R o ō I).card : ℝ) ≤
        4 * (2 : ℝ) ^ (j - a) * (M : ℝ) := by
      exact_mod_cast cxFreq_entries_card d k a j R o ō I M hM
    refine hcount.trans ?_
    calc
      _ ≤ (4 * x) * ((B + 1) * x ^ 38) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hMr (Nat.cast_nonneg _) (by
          positivity)
      _ = _ := by ring
  change ((cxFreqEntries d k a j R o ō I).card : ℝ) ≤ (4 * (B + 1)) * x ^ 39
  by_cases hI : I = (0, 1)
  · have ha₀ : a = 0 := by
      subst I
      have hh : (2 : ℤ) ^ a = (2 : ℤ) ^ 0 := by simpa using ha.symm
      exact (pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num)) hh
    apply hc (d + 1) (fun e => cxFreq_choices_card_le d _ I)
    have hLL := cxFreq_pow_k_le hk hh₀' hj
    have hx38 : 1 ≤ x ^ 38 := one_le_pow₀ hx
    have hxk : (k : ℝ) ^ 19 ≤ x ^ 38 := by
      simpa only [x, ha₀, Nat.sub_zero, Nat.zero_sub, add_zero] using hLL
    push_cast
    calc
      (d : ℝ) + 1 ≤ B * x ^ 38 + x ^ 38 :=
        add_le_add (hd.trans (mul_le_mul_of_nonneg_left hxk hB.le)) hx38
      _ = _ := by ring
  · apply hc 1 (fun e => by simp [cxFreqChoices, hI])
    rw [Nat.cast_one]
    exact (by linarith only [hB] : (1 : ℝ) ≤ B + 1).trans
      (le_mul_of_one_le_right hcoeff (one_le_pow₀ hx))

theorem cxFreq_respLayers_le {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ : ζ ≤ 1 / 100) :
    respLayers ζ k ≤ k ^ 20 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  unfold respLayers
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hkpos.le,
    ← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_sub hkpos]
  apply Real.rpow_le_rpow_of_exponent_le hkR
  norm_num
  linarith only [hζ]

private theorem cxFreq_site_card {n L d m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) (h₀ : ℝ) :
    ((siteSet h₀ n L d m).card : ℝ) ≤ 6 * (n : ℝ) ^ 4 := by
  have hs : (siteSet h₀ n L d m).card ≤ m * (2 * n ^ 3 + 1) := by
    unfold siteSet
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    have he : (n : ℤ) ^ 3 + 1 - -(n : ℤ) ^ 3 = ((2 * n ^ 3 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  have hs' : ((siteSet h₀ n L d m).card : ℝ) ≤ (m : ℝ) * (2 * (n : ℝ) ^ 3 + 1) := by exact_mod_cast
    hs
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  refine hs'.trans ?_
  calc
    _ ≤ (2 * (n : ℝ)) * (3 * (n : ℝ) ^ 3) :=
      mul_le_mul (by exact_mod_cast hm) (by linarith only [hn3]) (by positivity) (by positivity)
    _ = _ := by ring

/-- Finite union over the two independently bounded site sets. -/
theorem cxFreq_site_union {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {n L d m m' : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) (hm' : m' ≤ 2 * n)
    (h₀ C p : ℝ) (hC : 0 < C) (E : Site → Site → Set Ω)
    (hE : ∀ o ō, Q (E o ō) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(p + 10)))) :
    Q {z | ∃ o ∈ siteSet h₀ n L d m, ∃ ō ∈ siteSet h₀ n L d m', z ∈ E o ō} ≤
      ENNReal.ofReal ((36 * C) * (n : ℝ) ^ (-p)) := by
  let S := siteSet h₀ n L d m ×ˢ siteSet h₀ n L d m'
  have hcover : {z | ∃ o ∈ siteSet h₀ n L d m, ∃ ō ∈ siteSet h₀ n L d m', z ∈ E o ō}
      ⊆ ⋃ pair ∈ S, E pair.1 pair.2 := by
    rintro z ⟨o, ho, ō, hō, hz⟩
    exact Set.mem_iUnion.mpr ⟨(o, ō), Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨ho, hō⟩, hz⟩⟩
  have hcard : (S.card : ℝ) ≤ 36 * (n : ℝ) ^ 8 := by
    dsimp [S]
    rw [Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ (6 * (n : ℝ) ^ 4) * (6 * (n : ℝ) ^ 4) :=
        mul_le_mul (cxFreq_site_card hn hm h₀) (cxFreq_site_card hn hm' h₀) (by positivity) (by
          positivity)
      _ = _ := by ring
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le S _).trans ?_)
  calc
    _ ≤ ∑ _pair ∈ S, ENNReal.ofReal (C * (n : ℝ) ^ (-(p + 10))) :=
      Finset.sum_le_sum fun pair _ => hE pair.1 pair.2
    _ = ENNReal.ofReal ((S.card : ℝ) * (C * (n : ℝ) ^ (-(p + 10)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 36 * (n : ℝ) ^ 8 * (C * (n : ℝ) ^ (-(p + 10))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (36 * C) * (n : ℝ) ^ (-(p + 2)) := by
          rw [← Real.rpow_natCast (n : ℝ) 8]
          calc
            _ = (36 * C) * ((n : ℝ) ^ (8 : ℝ) * (n : ℝ) ^ (-(p + 10))) := by ring_nf
            _ = _ := by
              rw [← Real.rpow_add (zero_lt_one.trans_le hn₁)]
              congr 2
              norm_num
              ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) (by
          positivity)

end FPPCurvature

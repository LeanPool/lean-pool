/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Simultaneous cut repair inside an interval of whole layers (pl:3587). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem one_price_polynomial_le_exp {B c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (B * (k : ℝ) ^ 21) ^ 8 ≤ Real.exp (c / 2 * ((k : ℝ) ^ 20) ^ p) := by
  let q := 20 * p
  let D := (168 : ℝ) / q
  have hq : 0 < q := by dsimp [q]; positivity
  have htend := (tendsto_exp_mul_div_rpow_atTop D (c / 2) (half_pos hc)).comp
    (tendsto_rpow_atTop hq)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (eventually_ge_atTop (B ^ 8)))
  refine ⟨max 1 ⌈K⌉₊, fun k hk => ?_⟩
  have hkr : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k from zero_lt_one.trans_le ((le_max_left ..).trans hk))
  have hkK : K ≤ k :=
    (Nat.le_ceil K).trans (Nat.cast_le.mpr ((le_max_right 1 ⌈K⌉₊).trans hk))
  have hh : B ^ 8 ≤ Real.exp (c / 2 * (k : ℝ) ^ q) / (((k : ℝ) ^ q) ^ D) := hK k hkK
  have hp1 : (k : ℝ) ^ q = ((k : ℝ) ^ 20) ^ p := Real.rpow_natCast_mul hkr.le 20 _
  have hp2 : ((k : ℝ) ^ q) ^ D = ((k : ℝ) ^ 21) ^ 8 := by
    rw [← Real.rpow_mul hkr.le, show q * D = 168 by dsimp [D]; field_simp,
      Real.rpow_ofNat, ← pow_mul]
  rw [hp2, hp1] at hh
  rw [mul_pow]
  exact (le_div_iff₀ (by positivity)).mp hh

private theorem one_scaleW_le_linear (μ : PtNorm 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, 1 ≤ l → scaleW μ l t ≤ B * l := by
  obtain ⟨_, C, _, hC, hrough⟩ := scaleRA_rough μ
  refine ⟨(2 * C) ^ 2, by positivity, fun t ht l hl => ?_⟩
  have h₁ := (hrough t (ht.trans (by norm_num)) 1 1 le_rfl one_pos).2
  rw [scaleRA_one, Real.sqrt_one, one_pow, one_mul] at h₁
  have hs := scaleR_le_sqrt_mul μ one_pos hl t
  rw [div_one] at hs
  have hsN : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ hr => hr.1.le
  have hu : scaleR μ l t ≤ Real.sqrt l * (2 * C) :=
    hs.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (Real.sqrt_nonneg _))
  simpa only [scaleW, mul_pow, Real.sq_sqrt (zero_le_one.trans hl), mul_comm] using
    pow_le_pow_left₀ hsN hu 2

private noncomputable def cutIndexWeight (q : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  oneIndexWeight q.1 * (oneIndexWeight q.2.1 * (oneIndexWeight q.2.2.1 * oneIndexWeight q.2.2.2))

private theorem cutIndexWeight_nonneg (q : ℤ × ℤ × ℤ × ℤ) : 0 ≤ cutIndexWeight q :=
  mul_nonneg (oneIndexWeight_nonneg _) (mul_nonneg (oneIndexWeight_nonneg _)
    (mul_nonneg (oneIndexWeight_nonneg _) (oneIndexWeight_nonneg _)))

private theorem cutIndexWeight_summable : Summable cutIndexWeight := by
  let f (i : ℤ) := oneIndexWeight (i : ℝ)
  let g (i : ℤ × ℤ) := f i.1 * f i.2
  let h (i : ℤ × ℤ × ℤ) := f i.1 * g i.2
  have hf (i : ℤ) : 0 ≤ f i := oneIndexWeight_nonneg _
  have hg (i : ℤ × ℤ) : 0 ≤ g i := mul_nonneg (hf _) (hf _)
  have hh (i : ℤ × ℤ × ℤ) : 0 ≤ h i := mul_nonneg (hf _) (hg _)
  have hs : Summable f := oneIndexWeight_summable_int
  have hgs : Summable g := one_summable_prod hf hf hs hs
  have hhs : Summable h := one_summable_prod hf hg hs hgs
  exact one_summable_prod hf hh hs hhs

private theorem cutIndexWeight_lower {R : ℝ} (q : ℤ × ℤ × ℤ × ℤ)
    (h₁ : 2 + |(q.1 : ℝ)| ≤ R) (h₂ : 2 + |(q.2.1 : ℝ)| ≤ R)
    (h₃ : 2 + |(q.2.2.1 : ℝ)| ≤ R) (h₄ : 2 + |(q.2.2.2 : ℝ)| ≤ R) :
    (R ^ 8)⁻¹ ≤ cutIndexWeight q := by
  have hweight (x : ℝ) (hx : 2 + |x| ≤ R) :
      (R ^ 2)⁻¹ ≤ oneIndexWeight x := by
    have hx₀ : 0 < 2 + |x| := by linarith only [abs_nonneg x]
    have hj₀ := hx₀.trans_le hx
    have he := Real.exp_natCast_mul 2 (Real.log (R))
    norm_num only [Nat.cast_ofNat, Real.exp_log hj₀] at he
    rw [← oneIndexWeight_exp, ← he, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_log hx₀ hx])
  have h := mul_le_mul (hweight _ h₁) (mul_le_mul (hweight _ h₂)
    (mul_le_mul (hweight _ h₃) (hweight _ h₄) (by positivity) (oneIndexWeight_nonneg _))
    (by positivity) (oneIndexWeight_nonneg _)) (by positivity) (oneIndexWeight_nonneg _)
  simpa only [cutIndexWeight, ← mul_inv, ← pow_add] using h

private theorem cutIndex_offset_le {i a b : ℤ} {L R : ℝ} (hi : 0 ≤ i) (hib : i ≤ b - a)
    (hL : 1 ≤ L) (hR : ((b : ℝ) - a) * L ≤ R) : |(i : ℝ)| ≤ R := by
  rw [abs_of_nonneg (by exact_mod_cast hi)]
  have hab : 0 ≤ b - a := hi.trans hib
  exact (show (i : ℝ) ≤ (b : ℝ) - a by exact_mod_cast hib).trans
    ((le_mul_of_one_le_right (by exact_mod_cast hab) hL).trans hR)

/-- The conclusion of `one_measure_cut_price_window`. -/
private abbrev OneMeasureCutPriceWindowConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (C c p : ℝ) : Prop :=
    ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h u : ℝ, u ≤ 1 / 4 →
      (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
        |lineOffset t 0 (cutSite (k ^ 19) j w - cutSite (k ^ 19) i y)| ≤
          u * ((j - i) * (k ^ 19) : ℝ) →
        ∀ v : ℝ, 1 ≤ v →
        P {ω | ENNReal.ofReal ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            v * scaleR μ ((j - i) * (k ^ 19) : ℝ) t) < layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20 + v) ^ p)))) →
      ∀ z : ℝ, 1 ≤ z →
      P {ω | ¬ ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
        |lineOffset t 0 (cutSite (k ^ 19) j w - cutSite (k ^ 19) i y)| ≤
          u * ((j - i) * (k ^ 19) : ℝ) →
        layeredTime (k ^ 19) i j ω y w ≤ ENNReal.ofReal
          ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            (max 1 (16 / c) * (z + Real.log
              (profileH μ t h ((j - i) * (k ^ 19) : ℝ) (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j
                w)))) ^
              p⁻¹ * scaleR μ ((j - i) * (k ^ 19) : ℝ) t)} ≤
        ENNReal.ofReal (M * Real.exp (-z))

/-- The proof of `one_measure_cut_price_window`, stated with names for its long hypotheses and its
conclusion. -/
private theorem one_measure_cut_price_window_core (P : Measure (Config 1)) (μ : PtNorm 1)
    {C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    OneMeasureCutPriceWindowConclusion P μ C c p := by
  unfold OneMeasureCutPriceWindowConclusion
  obtain ⟨W, hW, hWidth⟩ := one_scaleW_le_linear μ
  let B := 32 + 8 * W
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨k₁, hk₁⟩ := one_price_polynomial_le_exp (B := B) hc hp
  let ι := ℤ × ℤ × ℤ × ℤ
  have hsum : 0 ≤ ∑' q, cutIndexWeight q := tsum_nonneg cutIndexWeight_nonneg
  refine ⟨C * (∑' q, cutIndexWeight q) + 1,
    by linarith only [mul_nonneg hC.le hsum], max 2 k₁, ?_⟩
  intro k hk t ht a b hab hSize h u hu hprice z hz
  simp only [← Nat.cast_pow] at hSize hprice ⊢
  have hnCast : ((k ^ 20 : ℕ) : ℝ) = (k : ℝ) ^ 20 := Nat.cast_pow ..
  rw [hnCast] at hSize
  simp only [hnCast] at hprice
  let L : ℕ := k ^ 19
  let A := max 1 (16 / c)
  let site (i y : ℤ) := cutSite L i y
  let len (i j : ℤ) : ℝ := ((j - i) * L : ℝ)
  let H (i j y w : ℤ) := profileH μ t h (len i j) (site i y) (site j w)
  let center (i : ℤ) := ⌊h + t * (i * L : ℝ)⌋
  let level (i j y w : ℤ) := (A * (z + Real.log (H i j y w))) ^ p⁻¹
  let E (i j y w : ℤ) : Set (Config 1) :=
    {ω | a ≤ i ∧ i < j ∧ j ≤ b ∧ |lineOffset t 0 (site j w - site i y)| ≤ u * len i j ∧
      ENNReal.ofReal ((passageTime ω (site i y) (site j w) : ℝ) +
        level i j y w * scaleR μ (len i j) t) < layeredTime L i j ω y w}
  let idx (q : ι) : Set (Config 1) :=
    E (a + q.1) (a + q.2.1) (center (a + q.1) + q.2.2.1)
      (center (a + q.1) + q.2.2.1 + q.2.2.2)
  have hcover : {ω | ¬ ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
      |lineOffset t 0 (site j w - site i y)| ≤ u * len i j →
        layeredTime L i j ω y w ≤ ENNReal.ofReal
          ((passageTime ω (site i y) (site j w) : ℝ) +
             level i j y w * scaleR μ (len i j) t)} ⊆ ⋃ q, idx q := by
    intro ω hω
    by_contra hbad
    apply hω
    intro i j hi hij hj y w hw
    apply le_of_not_gt
    intro hlt
    let q : ι := (i - a, j - a, y - center i, w - y)
    apply hbad
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    have ei : a + (i - a) = i := by omega
    have ej : a + (j - a) = j := by omega
    have ey : center i + (y - center i) = y := by omega
    have ew : y + (w - y) = w := by omega
    simpa only [idx, q, ei, ej, ey, ew, E, mem_ofPred_eq] using And.intro hi
      (And.intro hij (And.intro hj (And.intro hw hlt)))
  refine (measure_mono hcover).trans ((one_measure_iUnion_le P idx cutIndexWeight C z
    cutIndexWeight_nonneg cutIndexWeight_summable hC.le ?_).trans ?_)
  · intro q
    let i := a + q.1
    let j := a + q.2.1
    let y := center i + q.2.2.1
    let w := y + q.2.2.2
    by_cases hel : a ≤ i ∧ i < j ∧ j ≤ b ∧ |lineOffset t 0 (site j w - site i y)| ≤ u * len i j
    · obtain ⟨hi, hij, hj, hoff⟩ := hel
      let l := len i j
      let HH := H i j y w
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (one_le_two.trans ((le_max_left ..).trans hk) : 1
        ≤ k)
      have hL : (1 : ℝ) ≤ L := by dsimp [L]; rw [Nat.cast_pow]; exact one_le_pow₀ hkr
      have hl₁ : 1 ≤ l := hL.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast
        (show (1 : ℤ) ≤ j - i by omega)))
      have hlH : l ≤ ((b : ℝ) - a) * L := by
        dsimp [l, len]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j - i ≤ b - a by omega)) (by
          positivity)
      have hpoly : ((b : ℝ) - a) * L ≤ 8 * (k : ℝ) ^ 21 := by
        refine hSize.trans ?_
        have hpow : ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) ≤ (k : ℝ) ^ 21 := by
          rw [← Real.rpow_natCast_mul (by positivity) 20, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hkr (by norm_num)
        linarith only [hpow]
      have hHH : 2 ≤ HH := one_profileH_ge_two ..
      have hlog : 0 ≤ Real.log HH := Real.log_nonneg (one_le_two.trans hHH)
      have hx : 1 ≤ z + Real.log HH := by linarith only [hz, hlog]
      have hA : 1 ≤ A := le_max_left ..
      have hv := one_rpow_threshold hA hp hx
      have hcut : P (idx q) ≤ ENNReal.ofReal
          (C * Real.exp (-(c * ((k : ℝ) ^ 20 + level i j y w) ^ p))) := by
        refine (measure_mono (t := {ω | ENNReal.ofReal ((passageTime ω (site i y) (site j w) : ℝ) +
          level i j y w * scaleR μ l t) < layeredTime L i j ω y w}) ?_).trans
          (hprice i j hi hij hj y w hoff _ hv.1)
        exact fun _ hh => hh.2.2.2.2
      refine hcut.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc C]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      let J : ℝ := B * (k : ℝ) ^ 21
      have hJ : 0 < J := by dsimp [J]; positivity
      have hJ₁ : (1 : ℝ) ≤ (k : ℝ) ^ 21 := one_le_pow₀ hkr
      have ho : |((w - y : ℤ) : ℝ)| ≤ 2 * l := by
        have hEq : lineOffset t 0 (site j w - site i y) = (w : ℝ) - y - t * l := by
          simp only [site, l, len, cutSite, vtx, lineOffset, Prod.fst_sub, Prod.snd_sub,
            Pi.sub_apply,
            Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_zero, sub_mul]
        rw [hEq] at hoff
        rw [Int.cast_sub]
        have htri := abs_add_le ((w : ℝ) - y - t * l) (t * l)
        rw [sub_add_cancel, abs_mul, abs_of_nonneg (zero_le_one.trans hl₁)] at htri
        have ht' := mul_le_mul_of_nonneg_right ht (zero_le_one.trans hl₁)
        have hu' := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hl₁)
        linarith only [htri, hoff, ht', hu', hl₁]
      have hy : |((y - center i : ℤ) : ℝ)| ≤ |lineOffset t h (site i y)| + 1 := by
        have hf := Int.floor_le (h + t * (i * L : ℝ))
        have hf' := Int.lt_floor_add_one (h + t * (i * L : ℝ))
        have hEq : (y : ℝ) - (center i : ℝ) =
            lineOffset t h (site i y) + (h + t * (i * L : ℝ) - center i) := by
          simp only [site, cutSite, vtx, lineOffset, Int.cast_mul, Int.cast_natCast]
          ring
        rw [Int.cast_sub, hEq]
        exact (abs_add_le ..).trans (add_le_add_right
          (by rw [abs_of_nonneg (sub_nonneg.mpr hf)]; linarith only [hf']) _)
      have hrel : |lineOffset t h (site i y)| ≤ (8 * W * (k : ℝ) ^ 21) * HH := by
        have hww : 0 < scaleW μ l t := by
          unfold scaleW
          exact sq_pos_of_pos (Provider.scaleR_spec μ (zero_lt_one.trans_le hl₁) t).1
        have hwt := hWidth t ht l hl₁
        have hbound : |lineOffset t h (site i y)| ≤ scaleW μ l t * HH := by
          dsimp [HH, H, profileH]
          rw [mul_add, mul_div_cancel₀ _ hww.ne']
          linarith only [hww, abs_nonneg (lineOffset t h (site j w))]
        refine hbound.trans (mul_le_mul_of_nonneg_right (hwt.trans ?_) (by linarith only [hHH]))
        calc
          _ ≤ W * (8 * (k : ℝ) ^ 21) := mul_le_mul_of_nonneg_left (hlH.trans hpoly) hW.le
          _ = _ := by ring
      have hidx1 := cutIndex_offset_le (i := q.1) (a := a) (b := b)
        (by dsimp [i] at hi; omega) (by dsimp [i, j] at hij hj; omega) hL hpoly
      have hidx2 := cutIndex_offset_le (i := q.2.1) (a := a) (b := b)
        (by dsimp [i, j] at hi hij; omega) (by dsimp [j] at hj; omega) hL hpoly
      have hidx3 : |(q.2.2.1 : ℝ)| ≤ (8 * W * (k : ℝ) ^ 21) * HH + 1 := by
        have eq : y - center i = q.2.2.1 := by dsimp [y]; omega
        rw [eq] at hy
        exact hy.trans (add_le_add_left hrel _)
      have hidx4 : |(q.2.2.2 : ℝ)| ≤ 16 * (k : ℝ) ^ 21 := by
        have eq : w - y = q.2.2.2 := by dsimp [w]; omega
        rw [eq] at ho
        linarith only [ho, hlH.trans hpoly]
      have hscale : 1 ≤ (k : ℝ) ^ 21 * HH := one_le_mul_of_one_le_of_one_le hJ₁ (one_le_two.trans
        hHH)
      have hnum {x : ℝ} (hh : |x| ≤ 16 * (k : ℝ) ^ 21) : 2 + |x| ≤ J * HH := by
        have haux := mul_le_mul_of_nonneg_left (one_le_two.trans hHH)
          (show 0 ≤ 16 * (k : ℝ) ^ 21 by positivity)
        dsimp [J, B]
        nlinarith only [hh, haux, hscale,
          mul_nonneg hW.le (show 0 ≤ (k : ℝ) ^ 21 * HH by linarith only [hscale])]
      have h₁ := hnum (show |(q.1 : ℝ)| ≤ _ by linarith only [hidx1, hJ₁])
      have h₂ := hnum (show |(q.2.1 : ℝ)| ≤ _ by linarith only [hidx2, hJ₁])
      have h₃ : 2 + |(q.2.2.1 : ℝ)| ≤ J * HH := by
        dsimp [J, B]
        nlinarith only [hidx3, hscale]
      have h₄ := hnum hidx4
      have hweights := cutIndexWeight_lower q h₁ h₂ h₃ h₄
      have hpolyExp := hk₁ k ((le_max_right ..).trans hk)
      have hExpJ : Real.exp (-(c / 2 * ((k : ℝ) ^ 20) ^ p)) ≤ (J ^ 8)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) hpolyExp
      have hExpH : Real.exp (-(8 * Real.log HH)) = (HH ^ 8)⁻¹ := by
        have hh := Real.exp_natCast_mul 8 (Real.log HH)
        norm_num only [Nat.cast_ofNat, Real.exp_log (show 0 < HH by linarith only [hHH])] at hh
        rw [Real.exp_neg, hh]
      let n : ℝ := (k : ℝ) ^ 20
      have hE : c / 2 * n ^ p + z + 8 * Real.log HH ≤ c * (n + level i j y w) ^ p := by
        have hn := Real.rpow_le_rpow (show 0 ≤ n by dsimp [n]; positivity)
          (le_add_of_nonneg_right (zero_le_one.trans hv.1)) hp.le
        have hlv := Real.rpow_le_rpow (zero_le_one.trans hv.1)
          (le_add_of_nonneg_left (show 0 ≤ n by dsimp [n]; positivity)) hp.le
        change level i j y w ^ p ≤ _ at hlv
        rw [show level i j y w ^ p = A * (z + Real.log HH) from hv.2] at hlv
        have hA' : 16 ≤ c * A := by
          rw [mul_comm]
          exact (div_le_iff₀ hc).mp (le_max_right ..)
        have hh := mul_le_mul_of_nonneg_right hA' (zero_le_one.trans hx)
        nlinarith only [mul_le_mul_of_nonneg_left hn (half_pos hc).le,
          mul_le_mul_of_nonneg_left hlv (half_pos hc).le, hh, hz]
      calc
        _ ≤ Real.exp (-z) * (Real.exp (-(c / 2 * n ^ p)) * Real.exp (-(8 * Real.log HH))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hE])
        _ ≤ Real.exp (-z) * ((J ^ 8)⁻¹ * (HH ^ 8)⁻¹) := by
          rw [hExpH]
          gcongr
        _ ≤ Real.exp (-z) * cutIndexWeight q := by
          rw [← mul_inv, ← mul_pow]
          exact mul_le_mul_of_nonneg_left hweights (Real.exp_nonneg _)
    · have hEmpty : idx q = ∅ := by
        ext ω
        exact iff_false_intro fun hh => hel ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
      rw [hEmpty, measure_empty]
      exact zero_le
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

/-- The probability that any eligible pair in the interval exceeds its allocated repair error. -/
theorem one_measure_cut_price_window
    (P : Measure (Config 1)) (μ : PtNorm 1) {C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h u : ℝ, u ≤ 1 / 4 →
      (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
        |lineOffset t 0 (cutSite (k ^ 19) j w - cutSite (k ^ 19) i y)| ≤
          u * ((j - i) * (k ^ 19) : ℝ) →
        ∀ v : ℝ, 1 ≤ v →
        P {ω | ENNReal.ofReal ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            v * scaleR μ ((j - i) * (k ^ 19) : ℝ) t) < layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20 + v) ^ p)))) →
      ∀ z : ℝ, 1 ≤ z →
      P {ω | ¬ ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
        |lineOffset t 0 (cutSite (k ^ 19) j w - cutSite (k ^ 19) i y)| ≤
          u * ((j - i) * (k ^ 19) : ℝ) →
        layeredTime (k ^ 19) i j ω y w ≤ ENNReal.ofReal
          ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            (max 1 (16 / c) * (z + Real.log
              (profileH μ t h ((j - i) * (k ^ 19) : ℝ) (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j
                w)))) ^
              p⁻¹ * scaleR μ ((j - i) * (k ^ 19) : ℝ) t)} ≤
        ENNReal.ofReal (M * Real.exp (-z)) :=
  one_measure_cut_price_window_core P μ hC hc hp

end FPPCurvature

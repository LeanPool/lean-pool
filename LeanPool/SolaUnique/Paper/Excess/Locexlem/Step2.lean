/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step1
public import LeanPool.SolaUnique.Paper.Excess.Poincare.ZeroSet
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz

/-!
# locexlem#step2. Finite precise values

A sign is fixed throughout the estimate. The zero set for Poincaré is the complement
in the ball of a measurable hull of the thin set in (le-thin).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

variable {d : Data p Q} {N A : Set Q} {μ : Measure Q} {f : Bool → Q → ℝ}

private def signed (b : Bool) (t : ℝ) : ℝ := if b then t else -t

private def ramp (b : Bool) (l : ℕ) (t : ℝ) := max (signed b t - l + 1 / 2) 0

private theorem ramp_lip (b : Bool) (l : ℕ) : LipschitzWith 1 (ramp b l) := by
  apply LipschitzWith.max_const
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right]
  cases b
  · change |-x - -y| ≤ |x - y|
    rw [neg_sub_neg, abs_sub_comm]
  · exact le_rfl

private theorem ramp_zero (b : Bool) (l : ℕ) (hl : 1 ≤ l) : ramp b l 0 = 0 := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : signed b 0 = 0 := by cases b <;> simp [signed]
  exact max_eq_right (by rw [hs]; linarith)

private theorem ramp_large {b : Bool} {l : ℕ} {a : ℝ} {w : (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (hy : y ∈ tail w b l) (ha : 0 < a) (hal : (l : ℝ) ≤ a) :
    1 / 2 ≤ |ramp b l (trunc a ha (w y))| := by
  refine le_trans ?_ (le_abs_self _)
  apply le_max_of_le_left
  cases b <;> simp only [tail, Set.mem_ofPred, Bool.false_eq_true, ite_false, ite_true] at hy <;>
    simp only [signed, Bool.false_eq_true, ite_false, ite_true, trunc, min_def, max_def] <;>
    split_ifs <;> linarith

private theorem small_ramp {b : Bool} {l : ℕ} (hl : 1 ≤ l) {a z t : ℝ}
    (ha : 0 < a) (hz : signed b z + 1 ≤ l)
    (ht : ¬1 / 2 ≤ |t - trunc a ha z|) : ramp b l t = 0 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h := abs_lt.mp (lt_of_not_ge ht)
  apply max_eq_right
  cases b <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, trunc, min_def,
    max_def] at hz h ⊢ <;> split_ifs at h <;> linarith

private theorem ball_volume (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * unitVol n := by
  unfold unitVol ball
  rw [volume_real_euclidBall _ hr, volume_real_euclidBall _ zero_lt_one, one_pow, one_mul]

private theorem small_ball (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x (r / 16)) = volume.real (ball x r) / 16 ^ n := by
  rw [ball_volume x (by positivity), ball_volume x hr, div_pow]
  ring

private theorem ball_pos (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (volume_euclidBall_ne_zero x hr) (volume_euclidBall_ne_top x r)

private theorem thin_and_zero {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {b : Bool} {l : ℕ} {w v : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hc : c ≤ unitVol n / (2 * 16 ^ n)) {B : Set (Fin n → ℝ)}
    (hb : B ⊆ ball x r) (hvol : volume.real B ≤ volume.real (ball x r) / (2 * 16 ^ n))
    (hv : ∀ y ∈ ball x r, y ∉ B → v y = 0)
    (htail : ∀ y ∈ tail w b l, 1 / 2 ≤ |v y|) :
    Thin w c x b l r ∧ ∃ Z : Set (Fin n → ℝ), MeasurableSet Z ∧ Z ⊆ ball x r ∧
      volume.real (ball x r) / 2 ≤ volume.real Z ∧ ∀ y ∈ Z, v y = 0 := by
  let T := toMeasurable volume B
  have hT : volume.real T = volume.real B := congrArg ENNReal.toReal (measure_toMeasurable B)
  have hTfin : volume T ≠ ∞ := by
    rw [show volume T = volume B from measure_toMeasurable B]
    exact ne_top_of_le_ne_top (volume_euclidBall_ne_top _ _) (measure_mono hb)
  have hz (y : Fin n → ℝ) (hy : y ∈ ball x r \ T) : v y = 0 :=
    hv y hy.1 (fun h => hy.2 (subset_toMeasurable volume B h))
  constructor
  · have hs : ball x (r / 16) \ T ⊆ ball x (r / 16) \ tail w b l := by
      intro y hy
      refine ⟨hy.1, fun ht => ?_⟩
      have hh := htail y ht
      rw [hz y ⟨euclidBall_mono x (by linarith : r / 16 ≤ r) hy.1, hy.2⟩, abs_zero] at hh
      norm_num at hh
    refine le_trans ?_ (measureReal_mono hs (ne_top_of_le_ne_top
      (volume_euclidBall_ne_top _ _) (measure_mono Set.sdiff_subset)))
    refine le_trans ?_ (le_measureReal_sdiff hTfin)
    rw [hT, small_ball x hr]
    have h1 := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le n)
    rw [ball_volume x hr] at hvol ⊢
    calc
      _ ≤ unitVol n / (2 * 16 ^ n) * r ^ n := h1
      _ = r ^ n * unitVol n / 16 ^ n - r ^ n * unitVol n / (2 * 16 ^ n) := by ring
      _ ≤ _ := sub_le_sub_left hvol _
  · refine ⟨_, (euclidBall x r).isOpen.measurableSet.diff (measurableSet_toMeasurable _ B),
      Set.sdiff_subset, ?_, hz⟩
    refine le_trans ?_ (le_measureReal_sdiff hTfin)
    rw [hT]
    have h2 : volume.real B ≤ volume.real (ball x r) / 2 :=
      hvol.trans (div_le_div_of_nonneg_left measureReal_nonneg (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))))
    linarith


private theorem deviation_small {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {u : (Fin n → ℝ) → ℝ} {a : ℝ} (hu : IntegrableOn u (ball x r))
    (havg : (⨍ y in ball x r, |u y - a|) < 1 / (4 * 16 ^ n)) :
    volume.real ({y | 1 / 2 ≤ |u y - a|} ∩ ball x r) ≤
      volume.real (ball x r) / (2 * 16 ^ n) := by
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top _ _)
  have hi := (hu.sub (integrable_const a)).abs
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi (1 / 2)
  rw [measureReal_restrict_apply' (euclidBall x r).isOpen.measurableSet] at h
  rw [setAverage_eq, smul_eq_mul, inv_mul_lt_iff₀ (ball_pos x hr)] at havg
  change 1 / 2 * volume.real ({y | 1 / 2 ≤ |u y - a|} ∩ ball x r) ≤
    ∫ y in ball x r, |u y - a| at h
  have h' := h.trans havg.le
  rw [show volume.real (ball x r) * (1 / (4 * 16 ^ n)) =
    1 / 2 * (volume.real (ball x r) / (2 * 16 ^ n)) by ring] at h'
  exact le_of_mul_le_mul_left h' (by norm_num)

private theorem ramp_poincare (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      ∀ (u : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev (euclidBall x r) p Fact.out u H →
      ∀ (b : Bool) (l : ℕ), 1 ≤ l → ∀ (S Z : Set (Fin n → ℝ)), MeasurableSet Z →
      Z ⊆ ball x r → volume.real (ball x r) / 2 ≤ volume.real Z →
      (∀ y ∈ Z, ramp b l (u y) = 0) → (∀ y ∈ S, 1 / 2 ≤ |ramp b l (u y)|) →
      volume.real (S ∩ ball x r) ≤ c * r ^ p * ∫ y in ball x r, len (H y) ^ p := by
  obtain ⟨c, hc, hpc⟩ := lem_poincare.zero_set p hp hpn
  refine ⟨(2 : ℝ) ^ p * (c * 2), by positivity, ?_⟩
  intro x r hr u H hu b l hl S Z hZ hs hvol hz hlarge
  have hp0 : 0 < p := by linarith
  have hpos := lt_of_lt_of_le (half_pos (ball_pos x hr)) hvol
  have hZpos : 0 < volume Z := ENNReal.toReal_pos_iff.mp hpos |>.1
  let v := ramp b l ∘ u
  have hF := ramp_lip b l
  have hv := lipschitz_comp_jet Fact.out hu hF (hF.comp_memLp (ramp_zero b l hl) hu.1)
  obtain ⟨z, he, hg⟩ := exists_sobolev_of_memSobolev Fact.out hv
  have hzero : ∀ᵐ y ∂volume.restrict Z, z.value y = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs he, ae_restrict_mem hZ] with y hy hyZ
    exact hy.trans (hz y hyZ)
  have hpc' := hpc x r hr z Z hZ hs hZpos hzero
  have hval : (∫ y in ball x r, |v y| ^ p) = ∫ y in ball x r, |z.value y| ^ p :=
    integral_congr_ae (he.symm.mono fun _ hy => congrArg (fun t : ℝ => |t| ^ p) hy)
  have hi := A21_integrable_len_rpow hp0 hu.2.1
  have hgrad : (∫ y in ball x r, ‖z.grad y‖ ^ p) ≤ ∫ y in ball x r, len (H y) ^ p := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hi ?_
    filter_upwards [hg] with y hy
    rw [norm_ofLp_eq_len, hy, len_smul]
    have hder : |deriv (ramp b l) (u y)| ≤ 1 := by
      simpa only [Real.norm_eq_abs, NNReal.coe_one] using
        (norm_deriv_le_of_lipschitz hF (x₀ := u y))
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (len_nonneg _))
      (mul_le_of_le_one_left (len_nonneg _) hder) hp0.le
  have hw := hv.1.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hw
  have hvi : Integrable (fun y => |v y| ^ p) (volume.restrict (ball x r)) := by
    simpa only [Real.norm_eq_abs] using hw
  have hcheb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hvi ((1 / 2 : ℝ) ^ p)
  rw [measureReal_restrict_apply' (euclidBall x r).isOpen.measurableSet] at hcheb
  have hle : (1 / 2 : ℝ) ^ p * volume.real (S ∩ ball x r) ≤ ∫ y in ball x r, |v y| ^ p := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (by positivity)) hcheb
    · exact Set.inter_subset_inter_left _ (fun y hy => Real.rpow_le_rpow
        (by norm_num) (hlarge y hy) hp0.le)
    · exact ne_top_of_le_ne_top (volume_euclidBall_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hrati : volume.real (ball x r) / volume.real Z ≤ 2 :=
    (div_le_iff₀ hpos).2 (by linarith)
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div, inv_mul_le_iff₀
    (by positivity), hval] at hle
  calc
    _ ≤ 2 ^ p * (c * (volume.real (ball x r) / volume.real Z) * r ^ p *
        ∫ y in ball x r, ‖z.grad y‖ ^ p) :=
      hle.trans (mul_le_mul_of_nonneg_left hpc' (by positivity))
    _ ≤ 2 ^ p * (c * 2 * r ^ p * ∫ y in ball x r, len (H y) ^ p) := by
      have hnn : 0 ≤ ∫ y in ball x r, ‖z.grad y‖ ^ p :=
        integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      gcongr
    _ = _ := by ring


private theorem finite_sign (H : Setup d N μ A f) (x : Q) (hx : x ∉ N) (ha : x ∉ A)
    (b : Bool) (l : ℕ) (hl : 1 ≤ l) (hlevel : signed b (d.wt x) + 1 ≤ l) : f b x = 0 := by
  obtain ⟨c, hc, hpc⟩ := ramp_poincare p d.hp d.hpn
  let j := l + 1
  have hj : (0 : ℝ) < j := by unfold j; positivity
  have hjl : (l : ℝ) ≤ j := Nat.cast_le.2 (by omega)
  let u := fun y => trunc j hj (d.w y)
  have hcar : x ∉ carrier N (fun y : Q => d.wt y) b l := by
    rintro ⟨-, h⟩
    cases b <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] at hlevel h <;> linarith
  apply H.vanish x ha b l hl hcar (c * 2 ^ j * j) (by positivity)
  obtain ⟨t, ht, hsub⟩ := exists_euclidBall_sub Q.isOpen x.property
  have hmean := H.precise x hx j hj
  filter_upwards [Ioo_mem_nhdsGT ht, hmean.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * 16 ^ n)))] with r hr hsmall
  have hr0 := hr.1
  have hs := (euclidBall_mono x.val hr.2.le).trans hsub
  have hjQ := d.tr.jet j hj
  have hjet : MemSobolev (euclidBall x.val r) p Fact.out u (d.G j) :=
    ⟨hjQ.1.mono_measure (Measure.restrict_mono hs le_rfl),
      hjQ.2.1.mono_measure (Measure.restrict_mono hs le_rfl),
      Positive.UT5_hasWeakGradient_restrict Q.isOpen (euclidBall x.val r).isOpen hs hjQ.2.2⟩
  have : IsFiniteMeasure (volume.restrict (ball x.val r)) :=
    isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top _ _)
  have hi : IntegrableOn u (ball x.val r) :=
    hjet.1.integrable (ENNReal.one_le_ofReal.2 Fact.out)
  have hbad := deviation_small hr0 hi (a := trunc j hj (d.wt x)) hsmall
  have hlarge (y : Fin n → ℝ) (hy : y ∈ tail d.w b l) : 1 / 2 ≤ |ramp b l (u y)| :=
    ramp_large hy hj hjl
  obtain ⟨hthin, Z, hZ, hZs, hZvol, hz⟩ := thin_and_zero hr0 d.hc' Set.inter_subset_right hbad
    (fun y hy hy' => small_ramp (t := u y) hl hj hlevel (fun h => hy' ⟨h, hy⟩)) hlarge
  refine ⟨hs, hthin, ?_⟩
  calc
    _ ≤ c * r ^ p * ∫ y in ball x.val r, len (d.G j y) ^ p :=
      hpc x r hr0 u _ hjet b l hl _ Z hZ hZs hZvol hz hlarge
    _ ≤ c * r ^ p * ((2 ^ j * (j : ℝ)) * mass μ x r) :=
      mul_le_mul_of_nonneg_left (H.energy_ball j (by omega) x r hs) (by positivity)
    _ = _ := by ring

/-- `locexlem#step2`. At every typical point outside N,
both densities vanish. For either sign any integer above the signed value by one works. -/
theorem step2 (H : Setup d N μ A f) (x : Q) (hx : x ∉ N) (ha : x ∉ A) :
    f true x = 0 ∧ f false x = 0 := by
  have h (b : Bool) : f b x = 0 := by
    obtain ⟨l, hl⟩ := exists_nat_gt (max 1 (signed b (d.wt x) + 1))
    have h1 : (1 : ℝ) ≤ l := (le_max_left _ _).trans hl.le
    exact finite_sign H x hx ha b l (by exact_mod_cast h1) ((le_max_right _ _).trans hl.le)
  exact ⟨h true, h false⟩

end PLaplace.Paper.locexlem

end

end

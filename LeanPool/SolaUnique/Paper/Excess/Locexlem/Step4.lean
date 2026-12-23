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

/-!
# locexlem#step4. A fixed fraction of zeros

The Borel zero set used for Poincaré is obtained from a measurable version on the ball.
The given function itself is used in the volume hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

variable {d : Data p Q} {N A : Set Q} {μ : Measure Q} {f : Bool → Q → ℝ}

/-- Condition in clause (iii) at one point. -/
def ZeroFraction (d : Data p Q) (x : Q) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 < s → s < t →
    16 ^ n * d.c * s ^ n ≤
      volume.real ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ d.w y = 0} ∩ ball x.val s)

private theorem small_thin {x : Q} {r : ℝ} (hr : 0 < r)
    (hz : 16 ^ n * d.c * (r / 16) ^ n ≤
      volume.real ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ d.w y = 0} ∩ ball x.val (r / 16)))
    (b : Bool) : Thin d.w d.c x b 1 r := by
  have he : 16 ^ n * d.c * (r / 16) ^ n = d.c * r ^ n := by
    rw [div_pow]
    field_simp
  rw [he] at hz
  have hfin := volume_euclidBall_lt_top x.val (show 0 < r / 16 by positivity)
  refine hz.trans (measureReal_mono ?_ (measure_ne_top_of_subset Set.sdiff_subset hfin.ne))
  rintro y ⟨⟨-, hy⟩, hyB⟩
  refine ⟨hyB, ?_⟩
  cases b <;> simp [tail, hy]

private theorem zero_set (d : Data p Q) (x : Q) {r : ℝ} (hs : ball x.val r ⊆ Q) :
    ∃ Z : Set (Fin n → ℝ), MeasurableSet Z ∧ Z ⊆ ball x.val r ∧
      volume.real Z = volume.real
        ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ d.w y = 0} ∩ ball x.val r) ∧
      ∀ᵐ y ∂volume.restrict Z, d.w y = 0 := by
  let B := ball x.val r
  have hB : MeasurableSet B := (euclidBall x.val r).isOpen.measurableSet
  have hw : AEMeasurable d.w (volume.restrict B) :=
    d.int.aemeasurable.mono_measure (Measure.restrict_mono hs le_rfl)
  let g := hw.mk d.w
  have hg : Measurable g := hw.measurable_mk
  have he : d.w =ᵐ[volume.restrict B] g := hw.ae_eq_mk
  let Z := {y | g y = 0} ∩ B
  have hm : MeasurableSet Z := (measurableSet_eq_fun hg measurable_const).inter hB
  refine ⟨Z, hm, Set.inter_subset_right, ?_, ?_⟩
  · unfold Z
    rw [← measureReal_restrict_apply' hB, ← measureReal_restrict_apply' hB]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he, ae_restrict_mem hB] with y hy hyB
    exact propext ⟨fun h => ⟨hs hyB, hy.trans h⟩, fun h => hy.symm.trans h.2⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show Z ⊆ B from Set.inter_subset_right) he, ae_restrict_mem hm] with y hy hyZ
    exact hy.trans hyZ.1

private theorem abs_one {t : ℝ} (ht : 1 < |t|) : |trunc 1 zero_lt_one t| = 1 := by
  rcases lt_abs.mp ht with h | h <;> simp only [trunc, max_def, min_def, abs_eq_max_neg] <;>
    split_ifs <;> linarith

private theorem zero_poincare (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      ∀ (w : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev (euclidBall x r) p Fact.out (fun y => trunc 1 zero_lt_one (w y)) H →
      ∀ Z : Set (Fin n → ℝ), MeasurableSet Z → Z ⊆ ball x r → 0 < volume.real Z →
      (∀ᵐ y ∂volume.restrict Z, w y = 0) →
      volume.real ({y | 1 < |w y|} ∩ ball x r) ≤
        c * (volume.real (ball x r) / volume.real Z) * r ^ p *
          ∫ y in ball x r, len (H y) ^ p := by
  obtain ⟨c, hc, hpc⟩ := lem_poincare.zero_set p hp hpn
  refine ⟨c, hc, ?_⟩
  intro x r hr w H hu Z hZ hs hpos hz
  have hp0 : 0 < p := by linarith
  let u := fun y => trunc 1 zero_lt_one (w y)
  obtain ⟨z, he, hg⟩ := exists_sobolev_of_memSobolev Fact.out hu
  have hzero : ∀ᵐ y ∂volume.restrict Z, z.value y = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs he, hz] with y hy hy'
    rw [hy, hy']
    norm_num [trunc]
  have hpc' := hpc x r hr z Z hZ hs (ENNReal.toReal_pos_iff.mp hpos).1 hzero
  have hval : (∫ y in ball x r, |u y| ^ p) = ∫ y in ball x r, |z.value y| ^ p :=
    integral_congr_ae (he.symm.mono fun _ hy => congrArg (fun t : ℝ => |t| ^ p) hy)
  have hgrad : (∫ y in ball x r, ‖z.grad y‖ ^ p) = ∫ y in ball x r, len (H y) ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    rw [norm_ofLp_eq_len, hy]
  have hw := hu.1.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hw
  have hi : Integrable (fun y => |u y| ^ p) (volume.restrict (ball x r)) := by
    simpa only [Real.norm_eq_abs] using hw
  have hcheb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hi 1
  rw [measureReal_restrict_apply' (euclidBall x r).isOpen.measurableSet, one_mul] at hcheb
  rw [← hval, hgrad] at hpc'
  refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset Set.inter_subset_right
    (volume_euclidBall_ne_top _ _))) (hcheb.trans hpc')
  apply Set.inter_subset_inter_left
  intro y hy
  change (1 : ℝ) ≤ |trunc 1 zero_lt_one (w y)| ^ p
  rw [abs_one hy, Real.one_rpow]


private theorem fixed_fraction (H : Setup d N μ A f) (x : Q) (hx : x ∉ A)
    (hz : ZeroFraction d x) :
    ∃ Θ : ℝ, 0 < Θ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x.val r ⊆ Q ∧
      (∀ b, Thin d.w d.c x b 1 r) ∧
      volume.real ({y | 1 < |d.w y|} ∩ ball x.val r) ≤ Θ * r ^ p * mass μ x r := by
  obtain ⟨c, hc, hpc⟩ := zero_poincare p d.hp d.hpn
  obtain ⟨t, ht, htZ⟩ := hz
  obtain ⟨u, hu, hsub⟩ := exists_euclidBall_sub Q.isOpen x.property
  have hc' := d.hc
  have hU : 0 < unitVol n :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero _ zero_lt_one) (volume_euclidBall_ne_top _ _)
  refine ⟨2 * c * unitVol n / (16 ^ n * d.c), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht, Ioo_mem_nhdsGT hu] with r hr hru
  have hr0 := hr.1
  have hs := (euclidBall_mono x.val hru.2.le).trans hsub
  refine ⟨hs, small_thin hr0 (htZ _ (by positivity) (by linarith [hr.2])), ?_⟩
  obtain ⟨Z, hZ, hZs, he, hz'⟩ := zero_set d x hs
  have hlow : 16 ^ n * d.c * r ^ n ≤ volume.real Z := he.symm ▸ htZ r hr0 hr.2
  have hpos : 0 < volume.real Z := lt_of_lt_of_le (by positivity) hlow
  have hv : volume.real (ball x.val r) = r ^ n * unitVol n := by
    unfold unitVol ball
    rw [volume_real_euclidBall _ hr0, volume_real_euclidBall _ zero_lt_one, one_pow, one_mul]
  have hratio : volume.real (ball x.val r) / volume.real Z ≤ unitVol n / (16 ^ n * d.c) := by
    rw [hv]
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlow) ?_
    exact le_of_eq (by field_simp)
  have hj : MemSobolev Q p Fact.out (fun y => trunc 1 zero_lt_one (d.w y)) (d.G 1) := by
    simpa only [trunc, Nat.cast_one] using d.tr.jet 1 (by norm_num)
  have hjet : MemSobolev (euclidBall x.val r) p Fact.out
      (fun y => trunc 1 zero_lt_one (d.w y)) (d.G 1) :=
    ⟨hj.1.mono_measure (Measure.restrict_mono hs le_rfl),
      hj.2.1.mono_measure (Measure.restrict_mono hs le_rfl),
      Positive.UT5_hasWeakGradient_restrict Q.isOpen (euclidBall x.val r).isOpen hs hj.2.2⟩
  have hen := H.energy_ball 1 le_rfl x r hs
  rw [pow_one, Nat.cast_one, mul_one] at hen
  have hm := (H.typical x hx).pos r hr0
  calc
    _ ≤ c * (volume.real (ball x.val r) / volume.real Z) * r ^ p *
        ∫ y in ball x.val r, len (d.G 1 y) ^ p := hpc x r hr0 _ _ hjet Z hZ hZs hpos hz'
    _ ≤ c * (unitVol n / (16 ^ n * d.c)) * r ^ p * (2 * mass μ x r) := by
      have hi : 0 ≤ ∫ y in ball x.val r, len (d.G 1 y) ^ p :=
        integral_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _
      gcongr
    _ = _ := by ring

/-- `locexlem#step4`. Both conditional estimates apply at
height one on every sufficiently small ball, and both densities are zero. -/
theorem step4 (H : Setup d N μ A f) (E : Set Q) (_hE : MeasurableSet E)
    (hfrac : ∀ x ∈ E, ZeroFraction d x) (x : Q) (hx : x ∈ E) (hn : x ∈ N) (ha : x ∉ A) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ball x.val r ⊆ Q ∧
      Thin d.w d.c x true 1 r ∧ Thin d.w d.c x false 1 r) ∧
    f true x = 0 ∧ f false x = 0 := by
  obtain ⟨Θ, hΘ, he⟩ := fixed_fraction H x ha (hfrac x hx)
  have hzero (b : Bool) : f b x = 0 := by
    apply H.vanish x ha b 1 le_rfl (fun h => h.1 hn) Θ hΘ
    filter_upwards [he] with r hr
    refine ⟨hr.1, hr.2.1 b, le_trans (measureReal_mono ?_ (measure_ne_top_of_subset
      Set.inter_subset_right (volume_euclidBall_ne_top _ _))) hr.2.2⟩
    apply Set.inter_subset_inter_left
    intro y hy
    cases b
    · have h : d.w y < -1 := by simpa [tail] using hy
      exact lt_of_lt_of_le (by linarith) (neg_le_abs (d.w y))
    · have h : 1 < d.w y := by simpa [tail] using hy
      exact h.trans_le (le_abs_self _)
  exact ⟨he.mono fun _ hr => ⟨hr.1, hr.2.1 true, hr.2.1 false⟩, hzero true, hzero false⟩

end PLaplace.Paper.locexlem

end

end

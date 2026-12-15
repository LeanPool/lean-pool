/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.MeanStep
import LeanPool.FPPFluctuations.Shape.Free
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SmallMean.ChainGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The expected cost of crossing one strip with a free terminal point -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric Filter MeasureTheory ProbabilityTheory
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Tube FPPFluctuations.Shape
open scoped ENNReal Topology

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_adjacent_indep (X : Setting.{u} 1) (t n : ℝ) :
    Indep (X.info (e1Slab 0 t).set) (X.info (e1Slab t n).set) X.P := by
  let sl : Fin 2 → Slab 1 := ![e1Slab 0 t, e1Slab t n]
  have hd : Disjoint (interior (sl 0).set) (interior (sl 1).set) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₀ := (Infra.Slab.interior_slab_subset _ hx).2
    have h₁ := (Infra.Slab.interior_slab_subset _ hy).1
    have hcoord (a s : ℝ) : Infra.Slab.slabCoord (e1Slab a s) x = Pt.lon x - a := by
      change Pt.lon ((AffineIsometryEquiv.constVAdd ℝ (Pt 1) (a • e₁)).symm x) = _
      rw [SmallMean.constVAdd_symm_apply]
      simp only [Pt.lon_sub, Pt.lon_smul, Pt.lon_e₁, mul_one]
    change Infra.Slab.slabCoord (e1Slab 0 t) x < t at h₀
    change 0 < Infra.Slab.slabCoord (e1Slab t n) x at h₁
    rw [hcoord, sub_zero] at h₀
    rw [hcoord] at h₁
    linarith
  have hpair : Pairwise (Function.onFun Disjoint fun i => interior (sl i).set) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  exact (X.iIndep_info (Fin 2) (fun i => (sl i).set)
    (fun i => Infra.Slab.measurableSet_slab_set (sl i))
    (fun i => Infra.Slab.volume_frontier_slab_set (sl i)) hpair).indep
      (show (0 : Fin 2) ≠ 1 by decide)

private theorem flat_exists_chain (X : Setting.{u} 1) {m M n δ : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 1 ≤ n) (hδ : 0 < δ) (k : ℕ) :
    ∃ A : X.Ω → ℚ, ∃ S : X.Ω → ℝ,
      Measurable[X.info (e1Slab 0 ((k : ℝ) * n)).set] A ∧
      Measurable[X.info (e1Slab 0 ((k : ℝ) * n)).set] S ∧
      (∀ ω, 0 ≤ S ω ∧ S ω ≤ (k : ℝ) * (M * n + 3 * δ)) ∧
      (∫ ω, S ω ∂X.P) = (k : ℝ) * ((∫ ω, flatRV X M n 0 ω ∂X.P) + δ) ∧
      ∀ᵐ ω ∂X.P, X.passTime ω 0 (pt ((k : ℝ) * n) (A ω)) ≤ S ω := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const, ?_, ?_, ae_of_all _ fun ω
      => ?_⟩
    · simp
    · simp
    · have h := Profiles.passTime_le_mul_dist hM (hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)) ω 0 0
      simpa only [Nat.cast_zero, zero_mul, Rat.cast_zero, show pt 0 0 = (0 : Pt 1) by simp [pt,
        Pt.mk],
        dist_self, mul_zero] using h
  | succ k ih =>
    obtain ⟨A, S, hA, hS, hB, hE, hPass⟩ := ih
    let t := (k : ℝ) * n
    have ht : 0 ≤ t := by dsimp [t]; positivity
    obtain ⟨G, J, hG, hJ, hGb, hGe, hJcost⟩ := flat_exists_slab_step X hm hX hn hδ t
    let A' (ω : X.Ω) := J ω (A ω)
    let V (ω : X.Ω) := G ω (A ω)
    let S' (ω : X.Ω) := S ω + (V ω + δ)
    have ht' : ((k + 1 : ℕ) : ℝ) * n = t + n := by simp [t, add_mul]
    have hprev : (e1Slab (m := 1) 0 t).set ⊆ (e1Slab 0 (t + n)).set := by
      intro x hx
      obtain ⟨h0, hx⟩ := Gain.mem_e1Slab_set.mp hx
      exact Gain.mem_e1Slab_set.mpr ⟨h0, hx.trans (by linarith)⟩
    have hnext : (e1Slab (m := 1) t n).set ⊆ (e1Slab 0 (t + n)).set := by
      intro x hx
      obtain ⟨h0, hx⟩ := Gain.mem_e1Slab_set.mp hx
      exact Gain.mem_e1Slab_set.mpr ⟨ht.trans h0, by simpa only [zero_add] using hx⟩
    have heval {α : Type} [MeasurableSpace α] : Measurable (fun p : ℚ × (ℚ → α) => p.2 p.1) :=
      measurable_from_prod_countable_right measurable_pi_apply
    have hA' : Measurable[X.info (e1Slab 0 (t + n)).set] A' :=
      heval.comp ((hA.mono (X.info_mono hprev) le_rfl).prodMk (hJ.mono (X.info_mono hnext) le_rfl))
    have hV : Measurable[X.info (e1Slab 0 (t + n)).set] V :=
      heval.comp ((hA.mono (X.info_mono hprev) le_rfl).prodMk (hG.mono (X.info_mono hnext) le_rfl))
    have hS' : Measurable[X.info (e1Slab 0 (t + n)).set] S' :=
      (hS.mono (X.info_mono hprev) le_rfl).add (hV.add_const δ)
    have hind : IndepFun A G X.P := indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (flat_adjacent_indep X t n) hA.comap_le) hG.comap_le
    have hEV : (∫ ω, V ω ∂X.P) = (∫ ω, flatRV X M n 0 ω ∂X.P) :=
      flat_expectation_at_random_height (hA.mono (X.info_le _) le_rfl) (hG.mono (X.info_le _)
        le_rfl)
        hind hGb hGe
    have hiS := flat_integrable_bounded (P := X.P) ((hS.mono (X.info_le _) le_rfl).aemeasurable)
      (ae_of_all _ hB)
    have hiV := flat_integrable_bounded (P := X.P) ((hV.mono (X.info_le _) le_rfl).aemeasurable)
      (ae_of_all _ fun ω => hGb ω (A ω))
    rw [ht']
    refine ⟨A', S', hA', hS', fun ω => ⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp [S', V]; linarith only [(hB ω).1, (hGb ω (A ω)).1, hδ]
    · dsimp [S', V]; push_cast
      linarith only [(hB ω).2, (hGb ω (A ω)).2, add_mul (k : ℝ) 1 (M * n + 3 * δ), one_mul (M * n +
        3 * δ)]
    · have hδi : Integrable (fun _ : X.Ω => δ) X.P := integrable_const δ
      have hsum : (∫ ω, S' ω ∂X.P) = (∫ ω, S ω ∂X.P) + (∫ ω, V ω + δ ∂X.P) := by
        simpa only [Pi.add_apply, S'] using integral_add hiS (hiV.add hδi)
      have hinc : (∫ ω, V ω + δ ∂X.P) = (∫ ω, V ω ∂X.P) + δ := by
        simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using integral_add hiV
          hδi
      rw [hsum, hinc, hE, hEV]
      push_cast
      ring
    · filter_upwards [hPass, hJcost] with ω hw hj
      have hx : pt t (A ω) ∈ (e1Slab (m := 1) t n).set :=
        Gain.mem_e1Slab_set.mpr ⟨le_rfl, le_add_of_nonneg_right hn₀.le⟩
      have hy : pt (t + n) (A' ω) ∈ (e1Slab (m := 1) t n).set :=
        Gain.mem_e1Slab_set.mpr ⟨le_add_of_nonneg_right hn₀.le, le_rfl⟩
      exact (Profiles.passTime_triangle hM ω 0 _ _).trans
        (add_le_add hw ((flat_free_le_slabTime X hM _ hn₀ ω hx hy).trans (hj (A ω))))

private theorem flat_chain_shape_lower (X : Setting.{u} 1) {m M n δ : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 1 ≤ n) (hδ : 0 < δ)
    {C c σ r₀ : ℝ} {D : ℝ} (hD : 0 < D) (hw : (M * n + 3 * δ) / (m * n) ≤ D)
    (hshape : ∀ r : ℝ, r₀ ≤ r → ∀ z : Pt 1,
      X.P {ω | ∃ x ∈ closedBall z (D * r), ∃ y ∈ closedBall z (D * r),
          r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * r ^ σ))))
    (k : ℕ) (hk : 1 ≤ k) (hr : r₀ ≤ (k : ℝ) * n) :
    let r := (k : ℝ) * n
    (r - r ^ ((9 : ℝ) / 10)) * (1 - max C 0 * Real.exp (-(c * r ^ σ))) ≤
      (k : ℝ) * ((∫ ω, flatRV X M n 0 ω ∂X.P) + δ) := by
  dsimp only
  let r := (k : ℝ) * n
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr₁ : 1 ≤ r := one_le_mul_of_one_le_of_one_le hkr hn
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  obtain ⟨A, S, _, hS, hB, hE, hp⟩ := flat_exists_chain X hm hX hn hδ k
  let bad : Set X.Ω := {ω | ∃ x ∈ closedBall (0 : Pt 1) (D * r), ∃ y ∈ closedBall (0 : Pt 1) (D *
    r),
    r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|}
  let badM := toMeasurable X.P bad
  let a := r - r ^ ((9 : ℝ) / 10)
  have ha : 0 ≤ a := by
    apply sub_nonneg.mpr
    calc
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
      _ = _ := Real.rpow_one _
  have hbad : X.P.real badM ≤ max C 0 * Real.exp (-(c * r ^ σ)) := by
    change (X.P (toMeasurable X.P bad)).toReal ≤ _
    rw [measure_toMeasurable]
    have he := (hshape r hr 0).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _)))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) he
  have hbadm : MeasurableSet badM := measurableSet_toMeasurable _ _
  have hlower : ∀ᵐ ω ∂X.P, badMᶜ.indicator (fun _ => a) ω ≤ S ω := by
    filter_upwards [hp] with ω hω
    by_cases hwgood : ω ∈ badMᶜ
    · rw [indicator_of_mem hwgood]
      let y := pt r (A ω)
      have hxy := Infra.TimeConstant.passage_bounds hm.le (hX ω) 0 y
      have hbound : m * dist (0 : Pt 1) y ≤ S ω := hxy.1.trans hω
      have hD' := (div_le_iff₀ (mul_pos hm hn₀)).mp hw
      have hd : dist y 0 ≤ D * r := by
        rw [dist_comm, ← mul_le_mul_iff_right₀ hm]
        exact hbound.trans ((hB ω).2.trans (by
          dsimp [r]
          nlinarith only [mul_le_mul_of_nonneg_left hD' (show 0 ≤ (k : ℝ) by positivity)]))
      have hbad' : ω ∉ bad := fun hmem => hwgood (subset_toMeasurable _ _ hmem)
      have he : |X.passTime ω 0 y - dist (0 : Pt 1) y| ≤ r ^ ((9 : ℝ) / 10) :=
        le_of_not_gt fun h => hbad' ⟨0, by rw [mem_closedBall, dist_self]; positivity, y, hd, h⟩
      have hlong := (tube_dist_bounds y 0).1
      rw [show Pt.lon y = r from rfl, Pt.lon_zero, sub_zero, abs_of_pos hr₀, dist_comm] at hlong
      linarith only [(abs_le.mp he).1, hω, hlong]
    · rw [indicator_of_notMem hwgood]
      exact (hB ω).1
  have hi := flat_integrable_bounded (P := X.P) ((hS.mono (X.info_le _) le_rfl).aemeasurable)
    (ae_of_all _ hB)
  have h := integral_mono_ae ((integrable_const a).indicator hbadm.compl) hi hlower
  rw [integral_indicator_const a hbadm.compl, measureReal_compl hbadm, probReal_univ, smul_eq_mul,
    hE] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hbad 1) ha).trans (by simpa only [mul_comm a]
    using h)

/-- **Lemma `flat`, first assertion** (l.425): `E F(0) ≥ n` for all `n ≥ 1`. -/
theorem le_integral_flatRV (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n : ℝ) (hn : 1 ≤ n) :
    n ≤ ∫ ω, flatRV X M n 0 ω ∂X.P := by
  let E := ∫ ω, flatRV X M n 0 ω ∂X.P
  by_contra! hE
  let δ := (n - E) / 2
  have hδ : 0 < δ := by dsimp [δ, E] at *; linarith
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let D := 1 + |(M * n + 3 * δ) / (m * n)|
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : (M * n + 3 * δ) / (m * n) ≤ D := (le_abs_self _).trans (le_add_of_nonneg_left
    zero_le_one)
  obtain ⟨C, c, σ, r₀, hc, hσ, hshape⟩ := measure_shape_free m M X hnorm hm hX D hD
  let R (k : ℕ) : ℝ := (k : ℝ) * n
  have hR : Tendsto R atTop atTop := by
    simpa only [R, mul_comm] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hn₀
  have hpow : Tendsto (fun r : ℝ => r ^ (-(1 : ℝ) / 10)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 10)
  have hExp : Tendsto (fun r : ℝ => Real.exp (-(c * r ^ σ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hσ).const_mul_atTop hc)
  have htend : Tendsto (fun r : ℝ => n * (1 - r ^ (-(1 : ℝ) / 10)) *
      (1 - max C 0 * Real.exp (-(c * r ^ σ)))) atTop (𝓝 n) := by
    simpa only [mul_zero, sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul n).mul ((tendsto_const_nhds (x :=
        (1 : ℝ))).sub (hExp.const_mul (max C 0)))
  have hev : ∀ᶠ k in atTop, n * (1 - R k ^ (-(1 : ℝ) / 10)) *
      (1 - max C 0 * Real.exp (-(c * R k ^ σ))) ≤ E + δ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hR.eventually_ge_atTop r₀] with k hk hr
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hk)
    have h := flat_chain_shape_lower X hm hX hn hδ hD hw hshape k hk hr
    have hh : R k - R k ^ ((9 : ℝ) / 10) = (k : ℝ) * (n * (1 - R k ^ (-(1 : ℝ) / 10))) := by
      have hR₀ : 0 < R k := mul_pos hk₀ hn₀
      rw [← mul_assoc, mul_sub, mul_one]
      change _ = R k - R k * R k ^ (-(1 : ℝ) / 10)
      have he : R k * R k ^ (-(1 : ℝ) / 10) = R k ^ ((9 : ℝ) / 10) := by
        nth_rw 1 [← Real.rpow_one (R k)]
        rw [← Real.rpow_add hR₀]
        congr 1
        norm_num
      rw [he]
    change (R k - R k ^ ((9 : ℝ) / 10)) * (1 - max C 0 * Real.exp (-(c * R k ^ σ))) ≤
      (k : ℝ) * (E + δ) at h
    rw [hh, mul_assoc] at h
    exact le_of_mul_le_mul_left h hk₀
  have hle := le_of_tendsto_of_tendsto (htend.comp hR) tendsto_const_nhds hev
  dsimp [δ] at hle
  linarith only [hle, hE]

end FPPFluctuations.Flat

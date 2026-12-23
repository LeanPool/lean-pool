/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallDomain
public import LeanPool.SolaUnique.Paper.Excess.Sosilem.ConstantLocalData
public import LeanPool.SolaUnique.Paper.Prelim.Potential
import LeanPool.SolaUnique.Paper.Flux.Super
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Energy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Sosilem: Step4 -/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff CompactlySupported

namespace PLaplace.Paper

section Positivity

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
variable {B : Opens (Fin n → ℝ)}

local notation "W" => SobolevSpace B p
local notation "V" => (zeroTraceSubspace B p : Type _)
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

private theorem exists_nonneg_quasi_rep (hp : 2 < p) (hpn : p < n)
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (w : W)
    (hw : ∀ᵐ x ∂mB, 0 ≤ w.value x) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet B hB hBL w f ∧ ∀ x, 0 ≤ f x := by
  obtain ⟨f, hf, he, hu⟩ := (lem_qc (n := n) p hp hpn).2.2.1 B (⇑w.value)
    (fun x i => w.grad x i) (memSobolevLoc_of_sobolevSpace _ w)
  let g x := max (f x) 0
  have hg : IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) g := by
    intro ε hε
    obtain ⟨O, hO, hCap, hc⟩ := hf ε hε
    exact ⟨O, hO, hCap, lipschitzWith_posPart.continuous.comp_continuousOn hc⟩
  have hge : g =ᵐ[mB] w.value := by
    filter_upwards [he, hw] with x hex hbx
    change max (f x) 0 = w.value x
    rw [hex, max_eq_left hbx]
  refine ⟨g, ⟨hg, hge, ?_⟩, fun x => le_max_right _ _⟩
  intro U F hU hF
  have hFqc : IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) F := fun ε hε => by
    obtain ⟨O, hO, hCap, hc⟩ := hF.1 ε hε
    exact ⟨O, hO, hCap, hc.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  have heF : F =ᵐ[volume] U.value := hF.2
  have heF' : F =ᵐ[mB] U.value := ae_mono Measure.restrict_le_self heF
  have hfg := hu g hg hge
  have hfF := hu F hFqc (heF'.trans hU)
  exact isPolar_mono (by
    rintro x ⟨hx, hne⟩
    by_cases h : f x = g x
    · exact Or.inr ⟨hx, fun h' => hne (h.symm.trans h')⟩
    · exact Or.inl ⟨hx, h⟩) (isPolar_union (by linarith) hfg hfF)

private theorem negative_test (hp : 1 < p) [IsFiniteMeasure mB] (v : V) :
    ∃ z : V,
      (∀ᵐ x ∂mB, (z : W).value x = min (max (-(v : W).value x) 0) 1) ∧
      (∀ᵐ x ∂mB, (z : W).grad x =
        if (v : W).value x < 0 ∧ -(v : W).value x < 1 then -(v : W).grad x else 0) := by
  have hLip : LipschitzWith 0 (fun _ : Fin n → ℝ => (0 : ℝ)) := LipschitzWith.const' _
  obtain ⟨z, hzv, hzg⟩ := exists_posPart_grad hp hLip (fun _ => le_rfl) (-v)
  obtain ⟨w, hw, _⟩ := exists_truncation 1 zero_lt_one (z : W)
  let w₀ : V := ⟨w, truncW_mem_zero 1 zero_lt_one z.property hw⟩
  have hnv : ⇑((-v : V) : W).value =ᵐ[mB] -⇑(v : W).value := Lp.coeFn_neg _
  have hng : ⇑((-v : V) : W).grad =ᵐ[mB] -⇑(v : W).grad := Lp.coeFn_neg _
  refine ⟨w₀, ?_, ?_⟩
  · filter_upwards [hw.1, hzv, hnv] with x h1 h2 h3
    change w.value x = _
    rw [h1, h2, h3, Pi.neg_apply, sub_zero, sub_zero]
    change max (-1) (min (max (-(v : W).value x) 0) 1) = _
    rw [max_eq_right ((show -(1 : ℝ) ≤ 0 by norm_num).trans
      (le_min (le_max_right _ _) zero_le_one))]
  · filter_upwards [hw.2, hzv, hzg, hnv, hng] with x h1 h2 h3 h4 h5
    change w.grad x = _
    rw [h4, Pi.neg_apply, sub_zero, sub_zero] at h2
    rw [h4, Pi.neg_apply, sub_zero, h5, Pi.neg_apply] at h3
    have hg : (z : W).grad x = if (v : W).value x < 0 then -(v : W).grad x else 0 := by
      apply WithLp.ofLp_injective 2
      change (EuclideanSpace.equiv (Fin n) ℝ) ((z : W).grad x) = _
      rw [h3]
      by_cases h : (v : W).value x < 0
      · rw [ite_eq_left (neg_pos.mpr h), ite_eq_left h, map_neg]
        ext i
        simp [lineDeriv]
      · rw [ite_eq_right (fun h' => h (neg_pos.mp h')), ite_eq_right h]
        exact (WithLp.ofLp_zero (p := 2)).symm
    rw [h1, h2, abs_of_nonneg (le_max_right _ _), hg]
    by_cases h : (v : W).value x < 0
    · rw [max_eq_left (neg_nonneg.mpr h.le), ite_eq_left h]
      simp only [h, true_and]
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt h)), ite_eq_left zero_lt_one, ite_eq_right h,
        ite_eq_right (fun hc => h hc.1)]

private theorem nonneg_of_energy_solution
    (hn : 1 ≤ n) (hp : 2 < p) (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {ν : ℝ} (hν : 0 < ν)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : ∀ᵐ x ∂mB, ∀ ξ : Fin n → ℝ, ν * len ξ ^ p ≤ dot (b x ξ) ξ)
    (v : V) (L : V →L[ℝ] ℝ)
    (hv : ∀ φ : V,
      let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp ((φ : W).grad x))
      Integrable f mB ∧ ∫ x, f x ∂mB = L φ)
    (hL : ∀ w : V, (∀ᵐ x ∂mB, 0 ≤ (w : W).value x ∧ (w : W).value x ≤ 1) → 0 ≤ L w) :
    ∀ᵐ x ∂mB, 0 ≤ (v : W).value x := by
  let : IsFiniteMeasure mB := isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  obtain ⟨z, hz, hzg⟩ := negative_test (one_lt_two.trans hp) v
  have htest : 0 ≤ L z := hL z (hz.mono fun _ hx =>
    hx ▸ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩)
  have he : ν * ‖(z : W).grad‖ ^ p ≤ -L z := by
    rw [← (hv z).2, ← integral_neg, ← integral_Lp_norm_rpow, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_rpow _).const_mul ν) (hv z).1.neg ?_
    filter_upwards [hb, hzg] with x hbx hzx
    change ν * ‖(z : W).grad x‖ ^ p ≤
      -dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp ((z : W).grad x))
    rw [hzx]
    split_ifs
    · rw [norm_neg, norm_ofLp_eq_len, WithLp.ofLp_neg]
      simpa only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg] using
        hbx (WithLp.ofLp ((v : W).grad x))
    · simp [Real.zero_rpow (zero_lt_two.trans hp).ne', dot]
  have hg : (z : W).grad = 0 := by
    by_contra h
    exact (not_lt_of_ge (he.trans (neg_nonpos.mpr htest)))
      (mul_pos hν (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _))
  obtain ⟨_, hP⟩ := norm_le_grad_of_memW10_boundedOpen hn p B hB
  have h := hP z
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, hg, eNorm_zero, mul_zero] at h
  have h0 := Lp.eq_zero_iff_ae_eq_zero.mp (eNorm_eq_zero.mp (le_antisymm h bot_le))
  filter_upwards [h0, hz] with x hx hzx
  have hpos : min (max (-(v : W).value x) 0) 1 = 0 := hzx.symm.trans hx
  by_contra! hneg
  exact (ne_of_gt (lt_min ((neg_pos.mpr hneg).trans_le (le_max_left _ _)) zero_lt_one)) hpos

end Positivity

section Potential

variable {n : ℕ} {p : ℝ} {hp : 2 < p} {hpn : p < n}

private theorem superharmonic_on_subball {Q : Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {hb : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hb u)
    (hfin : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤)
    (y : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (hD : (euclidBall y R : Set (Fin n → ℝ)) ⊆ Q) :
    IsSuperharmonic (euclidBall y R) p hp hpn b (IsCenteredField.mono hD hb) u := by
  let D := euclidBall y R
  refine ⟨fun x hx => hu.1 x (hD hx), hu.2.1.mono hD, ?_,
    fun U hU hUD f hf hsol hp => hu.2.2.2 U hU (hUD.trans hD) f hf hsol hp⟩
  intro x hx
  have h : ∀ᵐ z ∂volume.restrict (D : Set (Fin n → ℝ)), z ∈ (D : Set (Fin n → ℝ)) ∧ u z ≠ ⊤ :=
    (ae_restrict_mem D.isOpen.measurableSet).and (ae_mono (Measure.restrict_mono hD le_rfl) hfin)
  obtain ⟨z, hz, hzf⟩ := exists_mem_euclidBall_of_ae hR h
  have hc : IsPreconnected (D : Set (Fin n → ℝ)) := @PLaplace.isPreconnected_ball n y R hR
  exact ⟨z, hc.subset_connectedComponentIn hx Set.Subset.rfl hz, hzf⟩

private theorem finite_comap {Q D : Opens (Fin n → ℝ)} (hD : D ≤ Q)
    (κ : Measure Q) [IsFiniteMeasure κ] : IsFiniteMeasure (κ.comap (Set.inclusion hD)) :=
  ⟨by
    rw [(Opens.isOpenEmbedding_of_le hD).measurableEmbedding.comap_apply κ Set.univ]
    exact measure_lt_top _ _⟩

private theorem riesz_on_subdomain {Q D : Opens (Fin n → ℝ)} (hD : D ≤ Q)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} {κ : Measure Q} [IsFiniteMeasure κ]
    (hκ : Positive.IsRieszMeasure Q b u κ) :
    Positive.IsRieszMeasure D b u (κ.comap (Set.inclusion hD)) := by
  let e : D → Q := Set.inclusion hD
  have he := (Opens.isOpenEmbedding_of_le hD).measurableEmbedding
  let : IsFiniteMeasure (κ.comap e) := finite_comap hD κ
  let : PolishSpace D := D.isOpen.polishSpace
  obtain ⟨hf, _, _, G, hG, hbG, heq⟩ := hκ
  refine ⟨ae_mono (Measure.restrict_mono hD le_rfl) hf, inferInstance, inferInstance, G,
    PC1_memSobolevLoc_mono hD hG, PC1_memLpLoc_mono hD hbG, ?_⟩
  intro φ hφ hc hs
  have hzero : ∀ x, x ∉ (D : Set (Fin n → ℝ)) →
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
    intro x hx
    have hd : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs (tsupport_fderiv_subset ℝ h)))
    simp only [hd, zero_apply, dot, mul_zero, Finset.sum_const_zero]
  have hIQ : ∀ x, x ∉ (Q : Set (Fin n → ℝ)) →
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 :=
    fun x hx => hzero x (fun h => hx (hD h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hIQ, heq φ hφ hc (hs.trans hD)]
  change (∫ x : Q, φ x ∂κ) = ∫ x : D, φ x ∂κ.comap e
  have hmap : (∫ x : Q, φ x ∂(κ.comap e).map e) = ∫ x : D, φ x ∂κ.comap e :=
    he.integral_map (fun x : Q => φ x)
  rw [← hmap, he.map_comap κ]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun hs' => hx ⟨⟨x, hs hs'⟩, Subtype.ext rfl⟩)

private theorem wolff_annulus {D : Opens (Fin n → ℝ)}
    (κ : Measure D) [IsLocallyFiniteMeasure κ] (y : D) (r : ℝ) (hr : 0 < r)
    (hD : (euclidBall (y : Fin n → ℝ) (r / 4) : Set (Fin n → ℝ)) ⊆ D)
    {S : ℝ} (hS : 0 ≤ S)
    (hSball : ∀ ρ ∈ Set.Ioo (r / 8) (r / 4), ENNReal.ofReal S ≤
      κ (Subtype.val ⁻¹' (euclidBall (y : Fin n → ℝ) ρ : Set (Fin n → ℝ)))) :
    ENNReal.ofReal (((S / (r / 4) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) * Real.log 2) ≤
      wolffPotential D p hp hpn κ y (r / 4) (div_pos hr (by norm_num)) hD := by
  let d := (n : ℝ) - p
  let a := 1 / (p - 1)
  let M := (S / (r / 4) ^ d) ^ a
  let J := Set.Ioo (r / 8) (r / 4)
  have hd : 0 ≤ d := (sub_pos.mpr hpn).le
  have ha : 0 ≤ a := div_nonneg zero_le_one (sub_nonneg.mpr (one_lt_two.trans hp).le)
  have hM : 0 ≤ M := Real.rpow_nonneg (div_nonneg hS (Real.rpow_nonneg (by positivity) _)) _
  have h8 : 0 < r / 8 := by positivity
  have h4 : 0 < r / 4 := by positivity
  have h84 : r / 8 ≤ r / 4 := by linarith only [hr]
  have hi : IntervalIntegrable (fun x : ℝ => 1 / x) volume (r / 8) (r / 4) :=
    (continuousOn_const.div continuousOn_id (by
      rw [Set.uIcc_of_le h84]
      exact fun _ hx => (h8.trans_le hx.1).ne')).intervalIntegrable
  have hiJ : IntegrableOn (fun x : ℝ => 1 / x) J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h84).mp hi |>.mono_set Set.Ioo_subset_Ioc_self
  have hiM : Integrable (fun x : ℝ => M / x) (volume.restrict J) := by
    simpa only [mul_one_div] using hiJ.const_mul M
  have hlog : (∫ ρ in J, M / ρ) = M * Real.log 2 := by
    rw [show (fun ρ : ℝ => M / ρ) = fun ρ => M * (1 / ρ) by simp only [mul_one_div],
      integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le h84,
      integral_one_div_of_pos h8 h4, show r / 4 / (r / 8) = 2 by field_simp; norm_num]
  rw [← hlog, ofReal_integral_eq_lintegral_ofReal hiM]
  · unfold wolffPotential
    have hJ : J ⊆ Set.Ioo 0 (r / 4) := fun _ hx => ⟨h8.trans hx.1, hx.2⟩
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' (Measure.restrict_mono hJ le_rfl)
        le_rfl)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with ρ hρ
    have hρ₀ := h8.trans hρ.1
    have hρpow : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ₀ _
    have hbpow : 0 < (r / 4) ^ d := Real.rpow_pos_of_pos h4 _
    rw [ENNReal.ofReal_div_of_pos hρ₀]
    apply ENNReal.div_le_div_right
    dsimp only [M]
    rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hS hbpow.le) ha,
      ENNReal.ofReal_div_of_pos hbpow]
    apply ENNReal.rpow_le_rpow _ ha
    calc
      ENNReal.ofReal S / ENNReal.ofReal ((r / 4) ^ d) ≤
          ENNReal.ofReal S / ENNReal.ofReal (ρ ^ d) :=
        ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hρ₀.le hρ.2.le hd)) _
      _ ≤ _ := ENNReal.div_le_div_right (hSball ρ hρ) _
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with x hx
    exact div_nonneg hM (h8.trans hx.1).le

end Potential

private theorem nonneg_of_essInf_limit {n : ℕ} {Q : Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal}
    (hu : ∀ x ∈ (Q : Set (Fin n → ℝ)),
      Tendsto (fun r => essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
        (𝓝[>] 0) (𝓝 (u x)))
    (h : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 ≤ u x) :
    ∀ x ∈ (Q : Set (Fin n → ℝ)), 0 ≤ u x := by
  intro x hx
  obtain ⟨δ, hδ, hδQ⟩ := exists_euclidBall_sub Q.isOpen hx
  apply ge_of_tendsto (hu x hx)
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with s hs
  exact le_essInf_of_ae_le 0 (ae_mono
    (Measure.restrict_mono ((euclidBall_mono x hs.le).trans hδQ) le_rfl) h)

private theorem annulus_scale {n : ℕ} {p cW S r : ℝ}
    (hr : 0 < r) (hS : 0 ≤ S) :
    let d := (n : ℝ) - p
    let a := 1 / (p - 1)
    cW⁻¹ * ((S / (r / 4) ^ d) ^ a * Real.log 2) =
      (4 ^ (d / (p - 1)) * Real.log 2 / cW) * (S / r ^ d) ^ a := by
  intro d a
  have hd : 0 < r ^ d := Real.rpow_pos_of_pos hr _
  have h4 : 0 < (4 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow hr.le (by norm_num : 0 ≤ (4 : ℝ))]
  rw [show S / (r ^ d / 4 ^ d) = 4 ^ d * (S / r ^ d) by field_simp]
  rw [Real.mul_rpow h4.le (div_nonneg hS hd.le), ← Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ)),
    show d * a = d / (p - 1) by simp only [a, division_def, one_mul]]
  ring

/-- `sosilem#step4`: each positive comparison solution has a nonnegative
superharmonic representative of the prescribed Riesz measure and the inner-ball lower bound
with the annular constant from the Wolff estimate. -/
theorem sosilem.step4 {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ cW ≥ 1, ∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b),
      let B := euclidBall x₀ r
      let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
      let W := SobolevSpace B p
      let V := ↥(zeroTraceSubspace B p)
      let mB := volume.restrict (B : Set (Fin n → ℝ))
      let A : Set B := Subtype.val ⁻¹' (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))
      let c₁ := 4 ^ (((n : ℝ) - p) / (p - 1)) * Real.log 2 / cW
      ∀ (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (κ : Measure B) [IsFiniteMeasure κ],
        IsBallEnergyMeasure x₀ r hr p κ.toSignedMeasure →
      ∀ (L : V →L[ℝ] ℝ) (v : V),
        IsEnergyPairing .dirichlet B hB hBL p κ.toSignedMeasure L →
        (∀ φ : V,
          let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp ((φ : W).grad x))
          Integrable f mB ∧ ∫ x, f x ∂mB = L φ) →
        (∀ᵐ x ∂mB, 0 ≤ (v : W).value x) ∧
        (∃ u : (Fin n → ℝ) → EReal, IsSuperharmonic B p hp hpn b ⟨ν, Λ, hb⟩ u ∧
          u =ᵐ[mB] (fun x => ((v : W).value x : EReal)) ∧
          (∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ u x) ∧ Positive.IsRieszMeasure B b u κ) ∧
        ∀ᵐ y ∂volume.restrict (euclidBall x₀ (r / 16) : Set (Fin n → ℝ)),
          c₁ * (κ.real A / r ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) ≤ (v : W).value y := by
  obtain ⟨cW, hcW, hPot⟩ := thm_potential n p hp hpn ν Λ
  refine ⟨cW, hcW, ?_⟩
  intro x₀ r hr b hb B hB W V mB A c₁ hBL κ _ hκ L v hL hv
  have hb₀ : ∀ᵐ x ∂mB, ∀ ξ : Fin n → ℝ, ν * len ξ ^ p ≤ dot (b x ξ) ξ := by
    filter_upwards [hb.2.2.2.2] with x hx ξ
    have hz : b x 0 = 0 := by
      have hh := (hx 0 0 0).1
      rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hh
      rw [← norm_toLp_eq_len, norm_le_zero_iff] at hh
      exact WithLp.toLp_injective 2 hh
    simpa only [hz, sub_zero] using (hx ξ ξ 0).2
  obtain ⟨_, hPair⟩ := (sosilem.ball_domain x₀ r hr p hp hpn ν Λ b hb).2.2
  have hnn := nonneg_of_energy_solution (by exact_mod_cast (show (1 : ℝ) ≤ n by linarith))
    hp hB hb.2.1 hb₀ v L hv (fun z hz => by
      obtain ⟨f, hf, hfp⟩ := exists_nonneg_quasi_rep hp hpn hB hBL (z : W) (hz.mono fun _ hx =>
          hx.1)
      have hm := memLp_top_of_bound (Lp.aestronglyMeasurable (z : W).value)
        1 (hz.mono fun _ hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
      obtain ⟨_, he⟩ := (hPair κ.toSignedMeasure hκ).2 L hL z hm f hf
      change L z = ∫ᵛ x, f ((x : B) : Fin n → ℝ) ∂<•κ.toSignedMeasure at he
      rw [he, VectorMeasure.integral_toSignedMeasure]
      exact integral_nonneg fun x => hfp x)
  obtain ⟨m, hm, hmn, hLocal, hlimit⟩ :=
    sosilem.constant_local_data p hp hpn ν Λ x₀ r hr b hb hBL κ hκ L v hL hv
  have h := lem_super B p hp hpn b 1 le_rfl (fun _ _ => m) (fun _ _ => ⇑(v : W).value)
    hLocal (fun _ _ => hmn) m (fun _ _ => tendsto_const_nhds) 0 (⇑(v : W).value)
    (fun x i => (v : W).grad x i) hlimit
  obtain ⟨u, hu, huv, _, hRiesz, _⟩ := h.2.2
  have hR : Positive.IsRieszMeasure B b u κ := hm ▸ hRiesz
  have hEss := ((hPot B b hb).2.1 u hu).1
  have huNN : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ u x := nonneg_of_essInf_limit hEss (by
    filter_upwards [huv, hnn] with x hx hy
    rw [hx]
    exact EReal.coe_nonneg.mpr hy)
  refine ⟨hnn, ⟨u, hu, huv, huNN, hR⟩, ?_⟩
  let I := euclidBall x₀ (r / 16)
  have hIB : (I : Set (Fin n → ℝ)) ⊆ B := euclidBall_mono x₀ (by linarith only [hr])
  filter_upwards [ae_restrict_mem I.isOpen.measurableSet,
    ae_mono (Measure.restrict_mono hIB le_rfl) huv] with y hy hey
  let R := r / 4
  let D := euclidBall y (3 * R)
  have hR₀ : 0 < R := by dsimp [R]; positivity
  have hRD : (euclidBall y R : Set (Fin n → ℝ)) ⊆ D :=
    euclidBall_mono y (by linarith only [hR₀])
  have hDB : D ≤ B := euclidBall_sub hy (by dsimp [R]; linarith only [hr])
  let e : D → B := Set.inclusion hDB
  let κD := κ.comap e
  let : IsFiniteMeasure κD := finite_comap hDB κ
  have hRDm := riesz_on_subdomain hDB hR
  have hSu := superharmonic_on_subball hu (hR.1.mono fun _ hx => hx.2) y
    (by linarith only [hR₀] : 0 < 3 * R) hDB
  let yD : D := ⟨y, mem_euclidBall_self y (by linarith only [hR₀])⟩
  have hW := ((hPot B b hb).2.2.2.1 y R hR₀ hDB u hSu
    (fun z hz => huNN z (hDB hz)) κD hRDm).1
  let : IsLocallyFiniteMeasure κD := hRDm.2.2.1
  have hmass (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (r / 8) (r / 4)) :
      ENNReal.ofReal (κ.real A) ≤
        κD (Subtype.val ⁻¹' (euclidBall y ρ : Set (Fin n → ℝ))) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    let T : Set D := Subtype.val ⁻¹' (euclidBall y ρ : Set (Fin n → ℝ))
    have he : MeasurableEmbedding e := (Opens.isOpenEmbedding_of_le hDB).measurableEmbedding
    have hκD : κD T = κ (e '' T) := he.comap_apply κ T
    change κ A ≤ κD T
    refine le_trans (measure_mono ?_) hκD.ge
    intro z hz
    have hx : x₀ ∈ (euclidBall y (r / 16) : Set (Fin n → ℝ)) := by
      change len (x₀ - y) < r / 16
      rw [len_sub_comm]
      exact hy
    have hinside : (z : Fin n → ℝ) ∈ (euclidBall y ρ : Set (Fin n → ℝ)) :=
      euclidBall_sub hx (by linarith only [hρ.1]) hz
    have hD₁ : (z : Fin n → ℝ) ∈ (D : Set (Fin n → ℝ)) :=
      euclidBall_mono y (by dsimp only [R]; linarith only [hρ.2, hr]) hinside
    exact ⟨⟨z, hD₁⟩, hinside, Subtype.ext rfl⟩
  have hlow := wolff_annulus (hp := hp) (hpn := hpn) κD yD r hr hRD
    (S := κ.real A) ENNReal.toReal_nonneg hmass
  have hreal : 0 ≤ ((κ.real A / (r / 4) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) * Real.log 2 :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by
        positivity) _)) _)
      (Real.log_nonneg one_le_two)
  have hlow' := mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlow)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (zero_le_one.trans hcW)))
  have hbound := hlow'.trans hW
  rw [EReal.coe_ennreal_ofReal, max_eq_left hreal, ← EReal.coe_mul,
    annulus_scale (n := n) (p := p) (S := κ.real A) (cW := cW) hr ENNReal.toReal_nonneg, hey] at
        hbound
  exact EReal.coe_le_coe_iff.mp hbound

end PLaplace.Paper

end

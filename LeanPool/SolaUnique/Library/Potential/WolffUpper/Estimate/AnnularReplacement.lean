/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.DirichletProblem
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.LevelFlux
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.PositivePart
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.Potential.Supersolution

/-!
# Annular replacement and the mass bound

The homogeneous replacement on the annulus glues to a supersolution.
Riesz testing bounds its flux by the original measure of the closed ball.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section ReplacementConstruction

open _root_.PLaplace.Positive
open scoped ENNReal NNReal ContDiff

theorem WU2_memLp_flux_of_memLp {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Q p ν Λ b)
    (hΛ : 0 ≤ Λ) {G : (Fin n → ℝ) → (Fin n → ℝ)} {L : Set (Fin n → ℝ)}
    (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) (hGL : MemLp G (ENNReal.ofReal p) (volume.restrict L)) :
    MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) := by
  obtain ⟨hp, ⟨hbm, hbc⟩, hbs⟩ := hb
  have hq : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal (p / (p - 1)) :=
    (ENNReal.ofReal_div_of_pos (by linarith)).symm
  have hμ : volume.restrict L ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hLQ le_rfl
  have hBm : AEStronglyMeasurable (fun x => b x (G x)) (volume.restrict L) :=
    PLaplace.aestronglyMeasurable_flux_of_aeContinuous (fun z => (hbm z).mono_measure hμ)
        (ae_mono hμ hbc)
      hGL.aestronglyMeasurable
  have hg := hGL.norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [hq, ENNReal.toReal_ofReal (by linarith)] at hg
  refine (hg.const_mul (Λ * Real.sqrt n ^ (p - 1))).mono' hBm ?_
  filter_upwards [ae_mono hμ hbs] with x hx
  calc ‖b x (G x)‖ ≤ len (b x (G x)) := PLaplace.norm_le_len _
    _ ≤ Λ * len (G x) ^ (p - 1) := (hx (G x)).2
    _ ≤ Λ * (Real.sqrt n * ‖G x‖) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (PLaplace.len_nonneg _) (PLaplace.len_le_sqrt_mul_norm _) (by
              linarith)) hΛ
    _ = Λ * Real.sqrt n ^ (p - 1) * ‖G x‖ ^ (p - 1) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
        ring

theorem WU2_dot_zero_left {n : ℕ} (d : Fin n → ℝ) : dot 0 d = 0 := by
  simp [dot]

theorem WU2_len_eq_zero {n : ℕ} {v : Fin n → ℝ} (h : len v = 0) : v = 0 :=
  norm_le_zero_iff.1 ((PLaplace.norm_le_len v).trans h.le)

/-- The weak gradient of a local jet vanishes a.e. on the zero set of the function. -/
theorem WU2_grad_zero_on_level {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {f : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr f F) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), f x = 0 → F x = 0 := by
  have J1 := PLaplace.posPart_locJet hr h 0
  have J2 := PLaplace.posPart_locJet hr (WU2_memSobolevLoc_const_mul hr h (-1)) 0
  have J := PLaplace.memSobolevLoc_sub hr J1 J2
  have ht : ∀ t : ℝ, max (t - 0) 0 - max (-1 * t - 0) 0 = t := fun t => by
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ t - 0),
        max_eq_right (by linarith : -1 * t - 0 ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : t - 0 ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ -1 * t - 0)]
      ring
  have hJ : HasWeakGradient Ω f (fun x => (if 0 < f x then F x else 0) -
      (if 0 < -1 * f x then (-1 : ℝ) • F x else 0)) :=
    PLaplace.hasWeakGradient_congr_ae_coord J.2.2 (ae_of_all _ fun x => ht (f x))
      (ae_of_all _ fun x i => rfl)
  have key := PLaplace.ae_eq_of_hasWeakGradient h.2.2 hJ
      (PLaplace.locallyIntegrableOn_of_memLpLoc h.2.1)
    (PLaplace.locallyIntegrableOn_of_memLpLoc J.2.1)
  simp only [inf_idem] at key
  filter_upwards [key] with x hx h0
  rw [hx, h0]
  simp

/-- The Dirichlet solution `h + w` of the replacement lies between `0` and `h`. -/
theorem WU2_dirichlet_bounds {n : ℕ} (hn : 1 ≤ n) {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (hU : Bornology.IsBounded (U : Set (Fin n → ℝ)))
    {ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn U p ν Λ b)
    (hΛ : 0 ≤ Λ)
    (hm : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hhL : MemLp h (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))))
    (hHL : MemLp H (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))))
    (hHw : HasWeakGradient U h H) (hh0 : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 ≤ h x)
    (hsup : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (U : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (U : Set (Fin n → ℝ)), dot (b x (H x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (w : zeroTraceSubspace U p)
    (hw : ∀ z : zeroTraceSubspace U p, ∫ x in (U : Set (Fin n → ℝ)),
      dot (b x (H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x)) = 0) :
    ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      (w : SobolevSpace U p).value x ≤ 0 ∧ 0 ≤ h x + (w : SobolevSpace U p).value x := by
  have : IsFiniteMeasure (volume.restrict (U : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hA1 : MemLp (fun x => b x (H x + (EuclideanSpace.equiv (Fin n) ℝ)
      ((w : SobolevSpace U p).grad x))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    WU2_memLp_flux_of_memLp hb hΛ subset_rfl (hHL.add (PLaplace.memLp_gradField _))
  have hA2 : MemLp (fun x => b x (H x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    WU2_memLp_flux_of_memLp hb hΛ subset_rfl hHL
  have hA0 : MemLp (fun x => b x ((fun _ => (0 : Fin n → ℝ)) x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    WU2_memLp_flux_of_memLp hb hΛ subset_rfl (memLp_const 0)
  have hb0 := PLaplace.flux_at_zero hb
  -- `w ≤ 0`: test with `w₊`
  obtain ⟨z, hzv, hzg⟩ := WU2_exists_posPart_grad (g := fun _ => 0)
    (Dg := fun _ => (0 : Fin n → ℝ)) hp1 (memLp_const 0) (memLp_const 0)
    WU2_hasWeakGradient_zero (fun _ _ => le_rfl) w
  have hzs : 0 ≤ ∫ x in (U : Set (Fin n → ℝ)),
      dot (b x (H x)) ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x)) := by
    have h1 := WU2_flux_nonpos hp1 (T := fun x => -b x (H x)) hA2.neg
      (fun φ h1 h2 h3 h4 => by
        simp only [PLaplace.dot_neg_left, integral_neg]
        linarith [hsup φ h1 h2 h3 h4]) z (by
          filter_upwards [hzv] with x hx
          rw [hx]
          exact le_max_right _ _)
    simp only [PLaplace.dot_neg_left, integral_neg] at h1
    linarith
  have hz1 : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x) = 0 := by
    refine PLaplace.truncated_grad_eq_zero_of_monoDefect (b := b)
      (A₁ := fun x => H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x))
      (A₂ := H) (f := fun x => (w : SobolevSpace U p).value x) hm ?_
      (PLaplace.integrable_dot hA1 (PLaplace.memLp_gradField _))
      (PLaplace.integrable_dot hA2 (PLaplace.memLp_gradField _)) ?_
    · filter_upwards [hzg] with x hx
      rw [hx]
      simp only [sub_zero, add_sub_cancel_left]
    · rw [hw z]
      exact hzs
  have hz0 := PLaplace.value_eq_zero_of_grad hn hU hz1
  -- `h + w ≥ 0`: test with `(-w - h)₊`
  obtain ⟨z2, hz2v, hz2g⟩ := WU2_exists_posPart_grad hp1 hhL hHL hHw hh0 (-w)
  have hz21 : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) ((z2 : SobolevSpace U p).grad x) = 0 := by
    have en : ((-w : zeroTraceSubspace U p) : SobolevSpace U p) = -(w : SobolevSpace U p) := rfl
    refine PLaplace.truncated_grad_eq_zero_of_monoDefect (b := b) (A₁ := fun _ => 0)
      (A₂ := fun x => H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x))
      (f := fun x => -(w : SobolevSpace U p).value x - h x) hm ?_
      (PLaplace.integrable_dot hA0 (PLaplace.memLp_gradField _))
      (PLaplace.integrable_dot hA1 (PLaplace.memLp_gradField _)) ?_
    · have e1 : ((-(w : SobolevSpace U p)) : SobolevSpace U p).value =
          -(w : SobolevSpace U p).value := rfl
      have e2 : ((-(w : SobolevSpace U p)) : SobolevSpace U p).grad =
          -(w : SobolevSpace U p).grad := rfl
      filter_upwards [hz2g, Lp.coeFn_neg (w : SobolevSpace U p).value,
        Lp.coeFn_neg (w : SobolevSpace U p).grad] with x hx h1 h2
      rw [hx, en, e1, e2, h1, h2]
      simp only [Pi.neg_apply, map_neg]
      split_ifs
      · abel
      · rfl
    · rw [hw z2]
      refine le_of_eq (integral_eq_zero_of_ae ?_)
      filter_upwards [hb0] with x hx
      simp only [hx, WU2_dot_zero_left]
      rfl
  have hz20 := PLaplace.value_eq_zero_of_grad hn hU hz21
  have en : ((-w : zeroTraceSubspace U p) : SobolevSpace U p).value =
      -(w : SobolevSpace U p).value := rfl
  filter_upwards [hz0, hzv, hz20, hz2v, Lp.coeFn_neg (w : SobolevSpace U p).value]
    with x h1 h2 h3 h4 h5
  rw [h1] at h2
  rw [h3, en, h5] at h4
  simp only [Pi.neg_apply] at h4
  constructor
  · by_contra hc
    have : (0 : ℝ) < max ((w : SobolevSpace U p).value x - 0 - 0) 0 :=
      lt_max_of_lt_left (by linarith [not_le.1 hc])
    linarith
  · by_contra hc
    have : (0 : ℝ) < max (-(w : SobolevSpace U p).value x - h x - 0) 0 :=
      lt_max_of_lt_left (by linarith [not_le.1 hc])
    linarith

theorem WU2_memSobolevLoc_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {f g : (Fin n → ℝ) → ℝ} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemSobolevLoc Ω r hr f F) (hg : MemSobolevLoc Ω r hr g G) :
    MemSobolevLoc Ω r hr (fun x => f x + g x) (fun x => F x + G x) :=
  ⟨fun V hV hVΩ => (hf.1 V hV hVΩ).add (hg.1 V hV hVΩ),
    fun V hV hVΩ => (hf.2.1 V hV hVΩ).add (hg.2.1 V hV hVΩ), PLaplace.hasWeakGradient_add hf.2.2
        hg.2.2⟩

/-- The gradient of a smooth function with compact support is continuous with compact support. -/
theorem WU2_grad_smooth {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1)) ∧
      HasCompactSupport (fun x i => fderiv ℝ φ x (Pi.single i 1)) ∧
      ∀ x, x ∉ tsupport φ → (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
  have h0 : ∀ x, x ∉ tsupport φ → (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  exact ⟨continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    HasCompactSupport.intro hφc fun x hx => h0 x hx, h0⟩

theorem WU2_smooth_jet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemSobolevLoc Ω r hr φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  obtain ⟨h1, h2, -⟩ := WU2_grad_smooth hφ hφc
  exact ⟨fun V _ _ => (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _,
    fun V _ _ => (h1.memLp_of_hasCompactSupport h2).restrict _,
    PLaplace.hasWeakGradient_of_contDiff hφ⟩

theorem WU2_integrable_dot_vanish {n : ℕ} {D K : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {p q : ENNReal} [ENNReal.HolderTriple q p 1] {A V : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : MemLp A q (volume.restrict K)) (hV : MemLp V p (volume.restrict K))
    (h0 : ∀ x, x ∉ K → V x = 0) :
    Integrable (fun x => dot (A x) (V x)) (volume.restrict D) :=
  IntegrableOn.of_forall_sdiff_eq_zero (PLaplace.integrable_dot hA hV) hD
    fun x hx => by rw [h0 x hx.2, PLaplace.dot_zero]

/-- The pasting identity: the part of `Dφ` carried by `min(φ, c (-W))` contributes nothing, since
`min(c (-W), φ)` restricts to an element of `W^{1,p}_0(U)` and `h + W` solves the equation in
`U`. -/
theorem WU2_paste_zero {n : ℕ} {D U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUD : (U : Set (Fin n → ℝ)) ⊆ D) {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hU : Bornology.IsBounded (U : Set (Fin n → ℝ)))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (w : zeroTraceSubspace U p)
    (hw : ∀ z : zeroTraceSubspace U p, ∫ x in (U : Set (Fin n → ℝ)),
      dot (b x (H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x)) = 0)
    {W : (Fin n → ℝ) → ℝ} {GW : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjetW : MemSobolevLoc D p (Fact.out) W GW)
    (hWU : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      W x = (w : SobolevSpace U p).value x ∧
        GW x = (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x))
    (hWout : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∉ U → W x = 0 ∧ GW x = 0)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {c : ℝ} :
    ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x))
      ((fun i => fderiv ℝ φ x (Pi.single i 1)) -
        (if 0 < φ x + c * W x then (fun i => fderiv ℝ φ x (Pi.single i 1)) + c • GW x
          else 0)) = 0 := by
  have hp : 1 ≤ p := Fact.out
  have : IsFiniteMeasure (volume.restrict (U : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  have hjφ : MemSobolevLoc D p hp φ Dφ := WU2_smooth_jet hp hφ hφc
  have hjf := WU2_memSobolevLoc_add hp hjφ (WU2_memSobolevLoc_const_mul hp hjetW c)
  have hlev := WU2_grad_zero_on_level hp hjf
  -- the test `e = c (-w) - (c (-w) - φ)₊ ∈ W^{1,p}_0(U)`
  obtain ⟨hgφ, hcφ, -⟩ := WU2_grad_smooth hφ hφc
  obtain ⟨z, hzv, hzg⟩ := WU2_exists_posPart_grad (B := U) (g := φ) (Dg := Dφ) hp1
    ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _)
    ((hgφ.memLp_of_hasCompactSupport hcφ).restrict _) (PLaplace.hasWeakGradient_of_contDiff hφ)
    (fun x _ => hφ0 x) ((-c) • w)
  have hzero : ∀ x, x ∉ (U : Set (Fin n → ℝ)) → W x = 0 → GW x = 0 →
      (Dφ x - (if 0 < φ x + c * W x then Dφ x + c • GW x else 0)) = 0 := by
    intro x _ h1 h2
    rw [h1, h2]
    simp only [mul_zero, add_zero, smul_zero]
    split_ifs with h3
    · exact sub_self _
    · have hmin : IsLocalMin φ x := Eventually.of_forall fun y => by
        rw [show φ x = 0 from le_antisymm (not_lt.1 h3) (hφ0 x)]
        exact hφ0 y
      funext i
      simp [hDφ, hmin.fderiv_eq_zero]
  have e1 : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x))
      (Dφ x - (if 0 < φ x + c * W x then Dφ x + c • GW x else 0)) =
      ∫ x in (U : Set (Fin n → ℝ)), dot (b x (H x + GW x))
      (Dφ x - (if 0 < φ x + c * W x then Dφ x + c • GW x else 0)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet
      hUD ?_
    have hWout' := (ae_restrict_iff' D.isOpen.measurableSet).1 hWout
    filter_upwards [hWout'] with x hx hxd
    obtain ⟨h1, h2⟩ := hx hxd.1 hxd.2
    rw [hzero x hxd.2 h1 h2, PLaplace.dot_zero]
  have ew : ((((-c) • w : zeroTraceSubspace U p)) : SobolevSpace U p) =
      (-c) • (w : SobolevSpace U p) := rfl
  have ev : ((-c) • (w : SobolevSpace U p)).value = (-c) • (w : SobolevSpace U p).value := rfl
  have eg : ((-c) • (w : SobolevSpace U p)).grad = (-c) • (w : SobolevSpace U p).grad := rfl
  have ee : ((((-c) • w - z : zeroTraceSubspace U p)) : SobolevSpace U p).grad =
      ((-c) • (w : SobolevSpace U p)).grad - (z : SobolevSpace U p).grad := rfl
  rw [e1]
  refine (integral_congr_ae ?_).trans (hw ((-c) • w - z))
  filter_upwards [hWU, hzg, ae_restrict_of_ae_restrict_of_subset hUD hlev,
    Lp.coeFn_smul (-c) (w : SobolevSpace U p).value, Lp.coeFn_smul (-c) (w : SobolevSpace U p).grad,
    Lp.coeFn_sub ((-c) • (w : SobolevSpace U p)).grad (z : SobolevSpace U p).grad]
    with x hx hg hl hs1 hs2 hs3
  obtain ⟨hx1, hx2⟩ := hx
  rw [ew] at hg
  rw [ee, hs3, Pi.sub_apply, map_sub, hg, ev, eg, hs1, hs2]
  simp only [Pi.smul_apply, smul_eq_mul, map_smul, ← hx1, ← hx2]
  congr 1
  rcases lt_trichotomy 0 (φ x + c * W x) with h3 | h3 | h3
  · have h4 : ¬ (0 < -c * W x - φ x) := by linarith
    simp only [h3, h4, ↓reduceIte, sub_zero, neg_smul]
    abel
  · have h4 : ¬ (0 < -c * W x - φ x) := by linarith
    have h5 : ¬ (0 < φ x + c * W x) := by linarith
    simp only [h4, h5, ↓reduceIte, sub_zero, neg_smul]
    exact eq_neg_of_add_eq_zero_left (hl h3.symm)
  · have h4 : 0 < -c * W x - φ x := by linarith
    have h5 : ¬ (0 < φ x + c * W x) := by linarith
    simp only [h4, h5, ↓reduceIte, sub_zero, neg_smul]
    abel

/-- The pasting inequality at level `c > 0`: with `Ψ = 1_{φ + cW > 0} (Dφ + c DW)`,
`∫ b(H + DW)·Dφ = ∫ b(H + DW)·Ψ ≥ ∫ (b(H + DW) - b(H))·1_{φ + cW > 0} Dφ`. -/
theorem WU2_paste_ineq {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp1 : 1 < p) {ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b) (hΛ : 0 ≤ Λ)
    (hm : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsup : IsSupersolution D p b h H)
    {W : (Fin n → ℝ) → ℝ} {GW : (Fin n → ℝ) → (Fin n → ℝ)} (hW0 : ∀ x, W x ≤ 0)
    (hWL : MemLp W (ENNReal.ofReal p) volume) (hGWL : MemLp GW (ENNReal.ofReal p) volume)
    (hWw : HasWeakGradient D W GW)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (D : Set (Fin n → ℝ))) {c : ℝ} (hc : 0 < c)
    (hzero : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x))
      ((fun i => fderiv ℝ φ x (Pi.single i 1)) -
        (if 0 < φ x + c * W x then (fun i => fderiv ℝ φ x (Pi.single i 1)) + c • GW x
          else 0)) = 0) :
    Integrable (fun x => dot (b x (H x + GW x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (D : Set (Fin n → ℝ))) ∧
      ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x))
        (if 0 < φ x + c * W x then (fun i => fderiv ℝ φ x (Pi.single i 1)) else 0) ≤
      ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x)) (fun i => fderiv ℝ φ x (Pi.single i
          1)) := by
  have hp : 1 ≤ p := Fact.out
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφc
  obtain ⟨hp', hjH, hS⟩ := hsup
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  obtain ⟨hgφ, hcφ, hφK⟩ := WU2_grad_smooth hφ hφc
  have hDφm : MemLp Dφ (ENNReal.ofReal p) volume := hgφ.memLp_of_hasCompactSupport hcφ
  have hjW : MemSobolevLoc D p hp W GW := ⟨fun V _ _ => hWL.restrict _, fun V _ _ =>
      hGWL.restrict _,
    hWw⟩
  have hjG : MemLpLoc D p hp (fun x => H x + GW x) := fun V hV hVD =>
    (hjH.2.1 V hV hVD).add (hGWL.restrict _)
  have hAv : MemLp (fun x => b x (H x + GW x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict K) := PLaplace.memLp_flux_on_compact hb hΛ hjG hK hφD
  have hAh : MemLp (fun x => b x (H x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict K) := PLaplace.memLp_flux_on_compact hb hΛ hjH.2.1 hK hφD
  have hjf := WU2_memSobolevLoc_add hp (WU2_smooth_jet (Ω := D) hp hφ hφc)
    (WU2_memSobolevLoc_const_mul hp hjW c)
  have J := PLaplace.posPart_locJet hp hjf 0
  have hfm : AEStronglyMeasurable (fun x => φ x + c * W x) volume :=
    hφ.continuous.aestronglyMeasurable.add (hWL.aestronglyMeasurable.const_mul c)
  set Ψ : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => if 0 < φ x + c * W x then Dφ x + c • GW x else 0 with hΨ
  set Vc : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if 0 < φ x + c * W x then Dφ x else 0 with hVc
  have hΨm : MemLp Ψ (ENNReal.ofReal p) volume :=
    (hDφm.add (hGWL.const_smul c)).norm.mono' (PLaplace.aestronglyMeasurable_ite hfm
      (hDφm.aestronglyMeasurable.add (hGWL.aestronglyMeasurable.const_smul c)) 0)
      (ae_of_all _ fun x => by
        rw [hΨ]
        simp only
        split_ifs
        · exact le_rfl
        · simp)
  have hVcm : MemLp Vc (ENNReal.ofReal p) volume :=
    hDφm.norm.mono' (PLaplace.aestronglyMeasurable_ite hfm hDφm.aestronglyMeasurable 0)
      (ae_of_all _ fun x => by
        rw [hVc]
        simp only
        split_ifs
        · exact le_rfl
        · simp)
  have hneg : ∀ x, x ∉ K → ¬ (0 < φ x + c * W x) := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx]
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (hW0 x)
    linarith
  have hΨK : ∀ x, x ∉ K → Ψ x = 0 := fun x hx => by
    rw [hΨ]
    simp only [hneg x hx, ↓reduceIte]
  have hVcK : ∀ x, x ∉ K → Vc x = 0 := fun x hx => by
    rw [hVc]
    simp only [hneg x hx, ↓reduceIte]
  -- the supersolution property of `h`, tested with `(φ + cW)₊`
  have hjl := PLaplace.integral_dot_nonpos_of_jet (Q := D) hp1 (B := fun x => -b x (H x))
    (fun χ h1 h2 h3 h4 => by
      obtain ⟨i1, i2⟩ := hS χ h1 h2 h3 h4
      refine ⟨i1.neg.congr (ae_of_all _ fun x => ?_), ?_⟩
      · simp only [Pi.neg_apply, PLaplace.dot_neg_left]
      · simp only [PLaplace.dot_neg_left, integral_neg]
        linarith)
    (fun L hL hLD => (PLaplace.memLp_flux_on_compact hb hΛ hjH.2.1 hL hLD).neg) hK hφD
    (ψ := fun x => max (φ x + c * W x - 0) 0) (Ψ := Ψ) (fun x => le_max_right _ _)
    (fun x hx => max_eq_right (by have := not_lt.1 (hneg x hx); linarith))
    hΨK
    (((hφ.continuous.integrable_of_hasCompactSupport hφc).norm.mono'
      ((hfm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => by
        change ‖max (φ x + c * W x - 0) 0‖ ≤ ‖φ x‖
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        refine max_le ?_ (abs_nonneg _)
        have := mul_nonpos_of_nonneg_of_nonpos hc.le (hW0 x)
        linarith [le_abs_self (φ x)])).locallyIntegrable) hΨm J.2.2
  have i1 : Integrable (fun x => dot (b x (H x + GW x)) (Dφ x))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    WU2_integrable_dot_vanish hDm hAv (hDφm.restrict _) hφK
  have i2 : Integrable (fun x => dot (b x (H x + GW x)) (Ψ x))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    WU2_integrable_dot_vanish hDm hAv (hΨm.restrict _) hΨK
  have i3 : Integrable (fun x => dot (b x (H x)) (Ψ x))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    WU2_integrable_dot_vanish hDm hAh (hΨm.restrict _) hΨK
  have i4 : Integrable (fun x => dot (b x (H x + GW x) - b x (H x)) (Ψ x))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    WU2_integrable_dot_vanish hDm (hAv.sub hAh) (hΨm.restrict _) hΨK
  have i5 : Integrable (fun x => dot (b x (H x + GW x) - b x (H x)) (Vc x))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    WU2_integrable_dot_vanish hDm (hAv.sub hAh) (hVcm.restrict _) hVcK
  refine ⟨i1, ?_⟩
  have e1 : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x)) (Dφ x) =
      ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x)) (Ψ x) := by
    have h0 : ∫ x in (D : Set (Fin n → ℝ)), (dot (b x (H x + GW x)) (Dφ x) -
        dot (b x (H x + GW x)) (Ψ x)) = 0 := by
      rw [← hzero]
      exact integral_congr_ae (ae_of_all _ fun x => PLaplace.dot_sub_right _ _ _)
    rw [integral_sub i1 i2] at h0
    linarith
  have e2 : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x)) (Ψ x) =
      (∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x)) (Ψ x)) +
        ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x)) (Ψ x) := by
    rw [← integral_add i3 i4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [PLaplace.dot_sub_left]
    ring
  have e3 : 0 ≤ ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x)) (Ψ x) := by
    have := hjl.2
    simp only [PLaplace.dot_neg_left, integral_neg] at this
    linarith
  have e4 : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x)) (Vc x) ≤
      ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x)) (Ψ x) := by
    refine integral_mono_ae i5 i4 ?_
    filter_upwards [hm] with x hx
    rw [hVc, hΨ]
    simp only
    split_ifs
    · rw [WU2_dot_add, PLaplace.dot_smul]
      have := hx (H x + GW x) (H x)
      rw [add_sub_cancel_left] at this
      have := mul_nonneg hc.le this
      linarith
    · exact le_rfl
  change ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x)) (Vc x) ≤
    ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x)) (Dφ x)
  linarith

/-- The defect term of the pasting inequality tends to zero as `c = j + 1 → ∞`. -/
theorem WU2_paste_limit {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp1 : 1 < p) {ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b) (hΛ : 0 ≤ Λ) {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjH : MemLpLoc D p (Fact.out) H)
    {W : (Fin n → ℝ) → ℝ} {GW : (Fin n → ℝ) → (Fin n → ℝ)} (hW0 : ∀ x, W x ≤ 0)
    (hWL : MemLp W (ENNReal.ofReal p) volume) (hGWL : MemLp GW (ENNReal.ofReal p) volume)
    (hWw : HasWeakGradient D W GW)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (D : Set (Fin n → ℝ))) :
    Tendsto (fun j : ℕ => ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x + GW x) - b x (H x))
        (if 0 < φ x + ((j : ℝ) + 1) * W x then (fun i => fderiv ℝ φ x (Pi.single i 1)) else 0))
      atTop (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφc
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  obtain ⟨hgφ, hcφ, hφK⟩ := WU2_grad_smooth hφ hφc
  have hDφm : MemLp Dφ (ENNReal.ofReal p) volume := hgφ.memLp_of_hasCompactSupport hcφ
  have hjW : MemSobolevLoc D p hp W GW := ⟨fun V _ _ => hWL.restrict _, fun V _ _ =>
      hGWL.restrict _,
    hWw⟩
  have hjG : MemLpLoc D p hp (fun x => H x + GW x) := fun V hV hVD =>
    (hjH V hV hVD).add (hGWL.restrict _)
  have hA : MemLp (fun x => b x (H x + GW x) - b x (H x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict K) :=
    (PLaplace.memLp_flux_on_compact hb hΛ hjG hK hφD).sub (PLaplace.memLp_flux_on_compact hb hΛ
        hjH hK hφD)
  have hlev := WU2_grad_zero_on_level hp hjW
  set F : ℕ → (Fin n → ℝ) → ℝ := fun j x => dot (b x (H x + GW x) - b x (H x))
    (if 0 < φ x + ((j : ℝ) + 1) * W x then Dφ x else 0) with hF
  have hFi : ∀ j, Integrable (F j) (volume.restrict (D : Set (Fin n → ℝ))) := by
    intro j
    have hfm : AEStronglyMeasurable (fun x => φ x + ((j : ℝ) + 1) * W x) volume :=
      hφ.continuous.aestronglyMeasurable.add (hWL.aestronglyMeasurable.const_mul _)
    have hVm : MemLp (fun x => if 0 < φ x + ((j : ℝ) + 1) * W x then Dφ x else 0)
        (ENNReal.ofReal p) volume :=
      hDφm.norm.mono' (PLaplace.aestronglyMeasurable_ite hfm hDφm.aestronglyMeasurable 0)
        (ae_of_all _ fun x => by
          split_ifs
          · exact le_rfl
          · simp)
    exact WU2_integrable_dot_vanish hDm hA (hVm.restrict _) fun x hx => by
      change (if 0 < φ x + ((j : ℝ) + 1) * W x then Dφ x else 0) = 0
      split_ifs
      · exact hφK x hx
      · rfl
  have hbd : Integrable (fun x => ‖dot (b x (H x + GW x) - b x (H x)) (Dφ x)‖)
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    (WU2_integrable_dot_vanish hDm hA (hDφm.restrict _) hφK).norm
  have key := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => 0) _
    (fun j => (hFi j).aestronglyMeasurable) hbd
    (fun j => ae_of_all _ fun x => by
      rw [hF]
      simp only
      split_ifs
      · exact le_rfl
      · rw [PLaplace.dot_zero, norm_zero]
        exact norm_nonneg _)
    (by
      filter_upwards [hlev] with x hx
      by_cases hW : W x = 0
      · have h0 : ∀ j, F j x = 0 := fun j => by
          rw [hF]
          simp only [hx hW, add_zero, sub_self, WU2_dot_zero_left]
        simp only [h0]
        exact tendsto_const_nhds
      · have hWn : W x < 0 := lt_of_le_of_ne (hW0 x) hW
        refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
        refine eventually_atTop.2 ⟨⌈φ x / (-W x)⌉₊, fun j hj => ?_⟩
        have h1 : φ x / (-W x) ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
        have h2 := (div_le_iff₀ (by linarith : 0 < -W x)).1 h1
        have e1 : (j : ℝ) * -W x = -((j : ℝ) * W x) := by ring
        have e2 : ((j : ℝ) + 1) * W x = (j : ℝ) * W x + W x := by ring
        have h3 : ¬ (0 < φ x + ((j : ℝ) + 1) * W x) := by
          rw [e2]
          linarith
        rw [hF]
        simp only [h3, ↓reduceIte, PLaplace.dot_zero])
  have h0 : (∫ x in (D : Set (Fin n → ℝ)), (fun _ => (0 : ℝ)) x) = 0 := integral_zero _ _
  rw [h0] at key
  exact key

/-- The pasting lemma: `h + W` is a supersolution in `D` when `W ≤ 0` vanishes off `U ⊆ D`,
`W = w` in `U`, and `h + w` solves the equation in `U`. -/
theorem WU2_paste {n : ℕ} {D U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUD : (U : Set (Fin n → ℝ)) ⊆ D) {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hU : Bornology.IsBounded (U : Set (Fin n → ℝ))) {ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn D p ν Λ b) (hΛ : 0 ≤ Λ)
    (hm : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsup : IsSupersolution D p b h H)
    (w : zeroTraceSubspace U p)
    (hw : ∀ z : zeroTraceSubspace U p, ∫ x in (U : Set (Fin n → ℝ)),
      dot (b x (H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x)) = 0)
    {W : (Fin n → ℝ) → ℝ} {GW : (Fin n → ℝ) → (Fin n → ℝ)} (hW0 : ∀ x, W x ≤ 0)
    (hWL : MemLp W (ENNReal.ofReal p) volume) (hGWL : MemLp GW (ENNReal.ofReal p) volume)
    (hWw : HasWeakGradient D W GW)
    (hWU : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      W x = (w : SobolevSpace U p).value x ∧
        GW x = (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x))
    (hWout : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∉ U → W x = 0 ∧ GW x = 0) :
    IsSupersolution D p b (fun x => h x + W x) (fun x => H x + GW x) := by
  have hp : 1 ≤ p := Fact.out
  have hsup' := hsup
  obtain ⟨hp', hjH, -⟩ := hsup'
  have hjW : MemSobolevLoc D p hp W GW := ⟨fun V _ _ => hWL.restrict _, fun V _ _ =>
      hGWL.restrict _,
    hWw⟩
  refine ⟨hp, WU2_memSobolevLoc_add hp hjH hjW, fun φ hφ hφc hφD hφ0 => ?_⟩
  have key : ∀ j : ℕ, _ := fun j : ℕ => WU2_paste_ineq hp1 hb hΛ hm hsup hW0 hWL hGWL hWw hφ hφc
    hφD (c := (j : ℝ) + 1) (by positivity)
    (WU2_paste_zero hUD hp1 hU w hw hjW hWU hWout hφ hφc hφ0)
  exact ⟨(key 0).1, le_of_tendsto' (WU2_paste_limit hp1 hb hΛ hjH.2.1 hW0 hWL hGWL hWw hφ hφc hφD)
    fun j => (key j).2⟩

theorem WU2_memSobolevLoc_congr {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {u u' : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr u G) (he : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u') :
    MemSobolevLoc Q r hr u' G :=
  ⟨fun V hV hVQ => (h.1 V hV hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) he),
    h.2.1, PLaplace.hasWeakGradient_congr_ae_coord h.2.2 he (ae_of_all _ fun _ _ => rfl)⟩

theorem WU2_isSupersolution_congr {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u u' : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b u G)
    (he : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u') : IsSupersolution Q p b u' G := by
  obtain ⟨hp, hj, hS⟩ := h
  exact ⟨hp, WU2_memSobolevLoc_congr hj he, hS⟩

/-- The zero extension of a nonpositive `w ∈ W^{1,p}_0(U)` to a nonpositive measurable
`W ∈ W^{1,p}(ℝⁿ)`, equal to `w` in `U` and vanishing (with its gradient) off `U`. -/
theorem WU2_extend {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {w : zeroTraceSubspace U p}
    (hw0 : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), (w : SobolevSpace U p).value x ≤ 0) :
    ∃ (W : (Fin n → ℝ) → ℝ) (GW : (Fin n → ℝ) → (Fin n → ℝ)), Measurable W ∧ (∀ x, W x ≤ 0) ∧
      MemLp W (ENNReal.ofReal p) volume ∧ MemLp GW (ENNReal.ofReal p) volume ∧
      HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) W GW ∧
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
        W x = (w : SobolevSpace U p).value x ∧
          GW x = (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x)) ∧
      (∀ᵐ x ∂volume, x ∉ U → W x = 0 ∧ GW x = 0) := by
  have hUm : MeasurableSet (U : Set (Fin n → ℝ)) := U.isOpen.measurableSet
  obtain ⟨Z, hZ⟩ := exists_zeroExtension U p
  obtain ⟨hZv, hZg⟩ := hZ w
  set s : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p := Z w with hs
  have hbds' := (ae_restrict_iff' hUm).1 hw0
  have hWe : (fun x => min (s.value x) 0) =ᵐ[volume] ⇑s.value := by
    filter_upwards [hZv, hbds'] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ (U : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hx]
      exact min_eq_left (h2 hx)
    · rw [Set.indicator_of_notMem hx]
      exact min_eq_left le_rfl
  have e : volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      volume := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have hGWL : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (s.grad x)) (ENNReal.ofReal p)
      volume := (PLaplace.memLp_gradField s).mono_measure e.symm.le
  have h1 : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) (⇑s.value)
      (fun x i => s.grad x i) := s.2
  refine ⟨fun x => min (s.value x) 0, fun x => (EuclideanSpace.equiv (Fin n) ℝ) (s.grad x),
    (Lp.stronglyMeasurable s.value).measurable.min measurable_const,
    fun x => min_le_right _ _, ((Lp.memLp s.value).mono_measure e.symm.le).ae_eq hWe.symm, hGWL,
    PLaplace.hasWeakGradient_congr_ae_coord h1 (ae_restrict_of_ae hWe.symm) (ae_of_all _ fun _ _
        => rfl),
    ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hWe, ae_restrict_of_ae hZv, ae_restrict_of_ae hZg,
      ae_restrict_mem hUm] with x h1 h2 h3 hx
    refine ⟨?_, ?_⟩
    · rw [h1, h2, Set.indicator_of_mem hx]
    · change (EuclideanSpace.equiv (Fin n) ℝ) (s.grad x) = _
      rw [h3, Set.indicator_of_mem hx]
  · filter_upwards [hWe, hZv, hZg] with x h1 h2 h3 hx
    refine ⟨?_, ?_⟩
    · rw [h1, h2, Set.indicator_of_notMem hx]
    · change (EuclideanSpace.equiv (Fin n) ℝ) (s.grad x) = 0
      rw [h3, Set.indicator_of_notMem hx, map_zero]

/-- A function solving the equation in `U` (tested through `W^{1,p}_0(U)`) is a subsolution
in `U`. -/
theorem WU2_sub_of_eq {n : ℕ} {D U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUD : (U : Set (Fin n → ℝ)) ⊆ D) {p : ℝ} [Fact (1 ≤ p)] {ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn D p ν Λ b) (hΛ : 0 ≤ Λ)
    {v : (Fin n → ℝ) → ℝ} {Gv H : (Fin n → ℝ) → (Fin n → ℝ)} (hjG : MemLpLoc D p (Fact.out) Gv)
    (hjU : MemSobolevLoc U p (Fact.out) v Gv) (w : zeroTraceSubspace U p)
    (hw : ∀ z : zeroTraceSubspace U p, ∫ x in (U : Set (Fin n → ℝ)),
      dot (b x (H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace U p).grad x)) = 0)
    (hGU : ∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))),
      b x (Gv x) = b x (H x + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace U p).grad x))) :
    IsSubsolution U p b v Gv := by
  have hp : 1 ≤ p := Fact.out
  have hp1 : 1 < p := hb.1
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  refine ⟨hp, hjU, fun φ h1 h2 h3 h4 => ?_⟩
  obtain ⟨hgφ, hcφ, hφK⟩ := WU2_grad_smooth h1 h2
  have hint := WU2_integrable_dot_vanish (D := U) (K := tsupport φ) (p := ENNReal.ofReal p)
    U.isOpen.measurableSet
    (PLaplace.memLp_flux_on_compact hb hΛ hjG h2 (h3.trans hUD))
    ((hgφ.memLp_of_hasCompactSupport hcφ).restrict _) hφK
  refine ⟨hint, le_of_eq ?_⟩
  obtain ⟨z, -, hzg⟩ := PLaplace.exists_zeroTrace_test (p := p) h1 h2 h3
  rw [← hw z]
  refine integral_congr_ae ?_
  filter_upwards [hGU, hzg] with x hx hz
  rw [hx]
  congr 1
  funext i
  exact (hz i).symm

/-- The annular replacement: for `U` with compact closure in `D`, the Poisson modification `v` of a
nonnegative continuous supersolution `h` in `U` is a measurable supersolution in `D`, a subsolution
in `U`, `0 ≤ v ≤ h` a.e. in `D`, and `(v, Dv) = (h, Dh)` a.e. in `D ∖ U`. -/
theorem WU2_replace {n : ℕ} (hn : 1 ≤ n) {D U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUc : IsCompact (closure (U : Set (Fin n → ℝ))))
    (hUD : closure (U : Set (Fin n → ℝ)) ⊆ D) {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hhc : ContinuousOn h (D : Set (Fin n → ℝ))) (hsup : IsSupersolution D p b h H)
    (hh0 : ∀ x ∈ (D : Set (Fin n → ℝ)), 0 ≤ h x) :
    ∃ (v : (Fin n → ℝ) → ℝ) (Gv : (Fin n → ℝ) → (Fin n → ℝ)), Measurable v ∧
      IsSupersolution D p b v Gv ∧ IsSubsolution U p b v Gv ∧
      (∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), 0 ≤ v y ∧ v y ≤ h y) ∧
      (∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), y ∉ U → v y = h y ∧ Gv y = H y) := by
  classical
  have hp : 1 ≤ p := Fact.out
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hUD' : (U : Set (Fin n → ℝ)) ⊆ D := subset_closure.trans hUD
  have hU : Bornology.IsBounded (U : Set (Fin n → ℝ)) := hUc.isBounded.subset subset_closure
  have : IsFiniteMeasure (volume.restrict (U : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hUm : MeasurableSet (U : Set (Fin n → ℝ)) := U.isOpen.measurableSet
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  have hsup' := hsup
  obtain ⟨hp', hjH, -⟩ := hsup'
  have hHU : MemLp H (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))) :=
    hjH.2.1 U hUc hUD
  have hhU : MemLp h (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))) :=
    hjH.1 U hUc hUD
  have hbU : StructureOn U p ν Λ b := PLaplace.structureOn_mono hb hUD'
  have hm0 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η) := by
    filter_upwards [hm] with x hx ξ η
    by_cases he : ξ = η
    · rw [he, sub_self, sub_self, PLaplace.dot_zero]
    · exact (hx ξ η he).le
  obtain ⟨w, hw⟩ := WU2_exists_dirichlet hn hp2 hU hν hΛ.le hbU
    (ae_restrict_of_ae_restrict_of_subset hUD' hm0) hHU
  have hbds := WU2_dirichlet_bounds hn hp1 hU hbU hΛ.le
    (ae_restrict_of_ae_restrict_of_subset hUD' hm) hhU hHU
    (PLaplace.hasWeakGradient_mono hjH.2.2 hUD') (fun x hx => hh0 x (hUD' hx))
    (fun φ h1 h2 h3 h4 => ((PLaplace.isSupersolution_mono hsup hUD').2.2 φ h1 h2 h3 h4).2) w hw
  have hbds' := (ae_restrict_iff' hUm).1 hbds
  obtain ⟨W, GW, hWm, hW0, hWL, hGWL, hWw, hWU, hWout⟩ :=
    WU2_extend (w := w) (by filter_upwards [hbds] with x hx using hx.1)
  have hWout' : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∉ U → W x = 0 ∧ GW x = 0 :=
    ae_restrict_of_ae hWout
  have hpaste := WU2_paste hUD' hp1 hU hb hΛ.le hm0 hsup w hw hW0 hWL hGWL
    (PLaplace.hasWeakGradient_mono hWw (Set.subset_univ _)) hWU hWout'
  set v : (Fin n → ℝ) → ℝ := fun x => (D : Set (Fin n → ℝ)).piecewise h 0 x + W x with hvdef
  have hvD : ∀ x ∈ (D : Set (Fin n → ℝ)), v x = h x + W x := fun x hx => by
    rw [hvdef]
    simp only [Set.piecewise_eq_of_mem _ _ _ hx]
  have hvae : (fun x => h x + W x) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] v := by
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [hvD x hx]
  have hvsup := WU2_isSupersolution_congr hpaste hvae
  refine ⟨v, fun x => H x + GW x, ?_, hvsup, ?_, ?_, ?_⟩
  · exact (hhc.measurable_piecewise continuousOn_const hDm).add hWm
  · exact WU2_sub_of_eq hUD' hb hΛ.le (fun V hV hVD => (hjH.2.1 V hV hVD).add (hGWL.restrict _))
      (WU2_memSobolevLoc_mono hvsup.2.1 hUD') w hw
      (by filter_upwards [hWU] with x hx using by rw [hx.2])
  · filter_upwards [ae_restrict_mem hDm, hWout', ae_restrict_of_ae hbds',
      ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hWU)] with x hx h1 h2 h3
    rw [hvD x hx]
    refine ⟨?_, by linarith [hW0 x]⟩
    by_cases hxU : x ∈ (U : Set (Fin n → ℝ))
    · rw [(h3 hxU).1]
      exact (h2 hxU).2
    · rw [(h1 hxU).1, add_zero]
      exact hh0 x hx
  · filter_upwards [ae_restrict_mem hDm, hWout'] with x hx h1 hxU
    rw [hvD x hx, (h1 hxU).1, (h1 hxU).2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩

end ReplacementConstruction

section MassBound

open _root_.PLaplace.Positive
open scoped ENNReal NNReal ContDiff

/-- The mass bound of the level step: if `v` is a supersolution in `B(x, 4ρ) ⊆ D` whose gradient
equals the gradient `H` of `h` in the collar `13ρ/8 ≤ |y - x| ≤ 15ρ/8`, then every admissible test
`ψ ≤ 1` supported in `Bc(x, 4ρ/3)` has `∫ b(Dv)·Dψ ≤ m(Bc(x, 2ρ))`, `m` the Riesz measure of `h`. -/
theorem WU2_mass {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b) {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjh : MemSobolevLoc D p hp1.le h H) {m : Measure D}
    (hm : IsRieszMeasure D b (fun y => (h y : EReal)) m) {x : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQD : (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) ⊆ D)
    {v : (Fin n → ℝ) → ℝ} {Gv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hvs : IsSupersolution (euclidBall x (4 * ρ)) p b v Gv)
    (hcol : ∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))),
      13 * ρ / 8 ≤ len (y - x) → len (y - x) ≤ 15 * ρ / 8 → Gv y = H y) :
    ∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)), (∀ y, 0 ≤ ψ y) →
      (∀ y, ψ y ≤ 1) → (∀ y, 4 * ρ / 3 < len (y - x) → ψ y = 0) →
      (∀ y, 4 * ρ / 3 < len (y - x) → Ψ y = 0) → LocallyIntegrable ψ volume →
      MemLp Ψ (ENNReal.ofReal p) volume → HasWeakGradient (euclidBall x (4 * ρ)) ψ Ψ →
      ∫ y in (euclidBall x (4 * ρ) : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤
        ((m.map Subtype.val) {y | len (y - x) ≤ 2 * ρ}).toReal := by
  intro ψ Ψ hψ0 hψ1 hψs hΨs hψl hΨm hψw
  have hp : 1 ≤ p := hp1.le
  set Q := euclidBall x (4 * ρ) with hQ
  have hQm : MeasurableSet (Q : Set (Fin n → ℝ)) := Q.isOpen.measurableSet
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  obtain ⟨M, -, hcut⟩ := PLaplace.exists_cutoff n
  obtain ⟨χ, hχ, hχc, hχs, hχ0, hχ1, hχe, -⟩ :=
    hcut x (13 * ρ / 8) (15 * ρ / 8) (by positivity) (by linarith)
  set K := {y : Fin n → ℝ | len (y - x) ≤ 15 * ρ / 8} with hKdef
  have hK : IsCompact K := PLaplace.isCompact_euclidClosedBall x _
  have hKQ : K ⊆ (Q : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 4 * ρ
    have : len (y - x) ≤ 15 * ρ / 8 := hy
    linarith
  set Dχ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ χ y (Pi.single i 1) with hDχ
  obtain ⟨hgχ, hcχ, hχK⟩ := WU2_grad_smooth hχ hχc
  have hDχm : MemLp Dχ (ENNReal.ofReal p) volume := hgχ.memLp_of_hasCompactSupport hcχ
  have hout : ∀ y, 15 * ρ / 8 < len (y - x) → y ∉ tsupport χ := fun y hy h' => by
    have : len (y - x) ≤ 15 * ρ / 8 := hχs h'
    linarith
  have hDχ0 : ∀ y, len (y - x) < 13 * ρ / 8 → Dχ y = 0 := by
    intro y hy
    have hev : χ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt (PLaplace.continuous_len_sub x) continuous_const).mem_nhds hy]
          with z hz
      exact hχe z (le_of_lt hz)
    funext i
    simp [hDχ, WU2_fderiv_eq_zero_of_eventually hev]
  have hDχ1 : ∀ y, 15 * ρ / 8 < len (y - x) → Dχ y = 0 := fun y hy => hχK y (hout y hy)
  -- step 1: the supersolution inequality with `χ - ψ ≥ 0`
  have hvs' := hvs
  obtain ⟨hpv, hjv, hS⟩ := hvs'
  have hbQ : StructureOn Q p ν Λ b := PLaplace.structureOn_mono hb hQD
  have hjl := PLaplace.integral_dot_nonpos_of_jet (Q := Q) hp1 (B := fun y => -b y (Gv y))
    (fun χ' h1 h2 h3 h4 => by
      obtain ⟨i1, i2⟩ := hS χ' h1 h2 h3 h4
      refine ⟨i1.neg.congr (ae_of_all _ fun y => ?_), ?_⟩
      · simp only [Pi.neg_apply, PLaplace.dot_neg_left]
      · simp only [PLaplace.dot_neg_left, integral_neg]
        linarith)
    (fun L hL hLQ => (PLaplace.memLp_flux_on_compact hbQ hΛ hjv.2.1 hL hLQ).neg) hK hKQ
    (ψ := fun y => χ y - ψ y) (Ψ := fun y => Dχ y - Ψ y)
    (fun y => by
      by_cases hy : len (y - x) ≤ 4 * ρ / 3
      · rw [hχe y (by linarith)]
        linarith [hψ1 y]
      · rw [hψs y (by linarith)]
        linarith [hχ0 y])
    (fun y hy => by
      have hy' : 15 * ρ / 8 < len (y - x) := lt_of_not_ge hy
      rw [image_eq_zero_of_notMem_tsupport (hout y hy'), hψs y (by linarith), sub_zero])
    (fun y hy => by
      have hy' : 15 * ρ / 8 < len (y - x) := lt_of_not_ge hy
      rw [hDχ1 y hy', hΨs y (by linarith), sub_zero])
    (hχ.continuous.locallyIntegrable.sub hψl) (hDχm.sub hΨm)
    (PLaplace.hasWeakGradient_sub (PLaplace.hasWeakGradient_of_contDiff hχ) hψw)
  have hχQ : tsupport χ ⊆ (Q : Set (Fin n → ℝ)) := hχs.trans hKQ
  have iχ := (hS χ hχ hχc hχQ hχ0).1
  have e1 : ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) =
      (∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Dχ y)) +
        ∫ y in (Q : Set (Fin n → ℝ)), dot (-b y (Gv y)) (Dχ y - Ψ y) := by
    rw [← integral_add iχ hjl.1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [PLaplace.dot_neg_left, ← PLaplace.dot_sub_right]
    ring
  have s1 : ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤
      ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Dχ y) := by
    rw [e1]
    linarith [hjl.2]
  -- step 2: the collar
  have e2 : ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Dχ y) =
      ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (H y)) (Dχ y) := by
    refine integral_congr_ae ?_
    filter_upwards [hcol] with y hy
    by_cases h1 : len (y - x) < 13 * ρ / 8
    · rw [hDχ0 y h1, PLaplace.dot_zero, PLaplace.dot_zero]
    · by_cases h2 : 15 * ρ / 8 < len (y - x)
      · rw [hDχ1 y h2, PLaplace.dot_zero, PLaplace.dot_zero]
      · rw [hy (not_lt.1 h1) (not_lt.1 h2)]
  -- step 3: from `Q` to `D`
  have e3 : ∫ y in (D : Set (Fin n → ℝ)), dot (b y (H y)) (Dχ y) =
      ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (H y)) (Dχ y) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDm hQD fun y hy => by
      have : 4 * ρ ≤ len (y - x) := not_lt.1 hy.2
      rw [hDχ1 y (by linarith), PLaplace.dot_zero]
  -- step 4: the Riesz measure
  obtain ⟨-, hint, e4⟩ := WU2_riesz_test hp1 hb hjh hm (WU2_smooth_jet hp1.le hχ hχc)
    hχ.continuous.continuousOn hχc (hχQ.trans hQD)
  -- step 5: `∫ χ dm ≤ m(Bc(x, 2ρ))`
  set S := {y : Fin n → ℝ | len (y - x) ≤ 2 * ρ} with hSdef
  have hSm : MeasurableSet S :=
    (isClosed_le (PLaplace.continuous_len_sub x) continuous_const).measurableSet
  have hSD : S ⊆ (D : Set (Fin n → ℝ)) := fun y hy => hQD (by
    change len (y - x) < 4 * ρ
    have : len (y - x) ≤ 2 * ρ := hy
    linarith)
  have : IsLocallyFiniteMeasure m := hm.2.2.1
  have hS'm : MeasurableSet ((Subtype.val : D → Fin n → ℝ) ⁻¹' S) :=
    measurable_subtype_coe hSm
  have hS'f : m ((Subtype.val : D → Fin n → ℝ) ⁻¹' S) ≠ ⊤ :=
    (PLaplace.isCompact_preimage D x (2 * ρ) hSD).measure_lt_top.ne
  have hle : ∫ y : D, χ y ∂m ≤ ∫ y : D, ((Subtype.val : D → Fin n → ℝ) ⁻¹' S).indicator 1 y ∂m := by
    refine integral_mono hint ((integrableOn_const hS'f).integrable_indicator hS'm) fun y => ?_
    by_cases hy : y ∈ (Subtype.val : D → Fin n → ℝ) ⁻¹' S
    · rw [Set.indicator_of_mem hy]
      exact hχ1 _
    · rw [Set.indicator_of_notMem hy]
      have : 2 * ρ < len ((y : Fin n → ℝ) - x) := lt_of_not_ge hy
      rw [image_eq_zero_of_notMem_tsupport (hout _ (by linarith))]
  rw [integral_indicator_one hS'm] at hle
  rw [Measure.map_apply measurable_subtype_coe hSm]
  calc ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y)
      ≤ ∫ y in (Q : Set (Fin n → ℝ)), dot (b y (Gv y)) (Dχ y) := s1
    _ = ∫ y : D, χ y ∂m := by rw [e2, ← e3]; exact e4
    _ ≤ _ := hle

end MassBound

end PLaplace

end

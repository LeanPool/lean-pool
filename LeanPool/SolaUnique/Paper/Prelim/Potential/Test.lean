/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.FiniteRep
public import LeanPool.SolaUnique.Paper.Prelim.Potential.PolarCarrier
public import Mathlib.Analysis.Calculus.Deriv.Basic

import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Potential: Test -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem memLpLoc_gradient_sub_one {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLpLoc D p (by linarith) G) : MemLpLoc D (p - 1) (by linarith) G := by
  intro V hVc hVD
  let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (hG V hVc hVD).mono_exponent (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))

private theorem centered_structure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    (0 < ν ∧ ν ≤ Λ) ∧ Positive.StructureOn Q p ν Λ b ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
        0 < dot (b x z - b x w) (z - w)) := by
  have hνΛ : 0 < ν ∧ ν ≤ Λ := ⟨hb.2.1, hb.2.2.1.trans hb.2.2.2.1⟩
  have hstr : Positive.StructureOn Q p ν Λ b := by
    refine ⟨by linarith, hb.1, ?_⟩
    filter_upwards [(fieldlem Q p hp hpn ν Λ b hb).1, hb.2.2.2.2] with x hx hg
    exact fun z => ⟨hx.2 z, (hg z z z).1⟩
  have hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w) := by
    filter_upwards [hb.2.2.2.2] with x hx z w hzw
    have hlen : 0 < len (z - w) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)).trans_le (norm_le_len _)
    exact (mul_pos hνΛ.1 (Real.rpow_pos_of_pos hlen _)).trans_le (hx z z w).2
  exact ⟨hνΛ, hstr, hmono⟩

private theorem positive_superharmonic {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hνΛ : 0 < ν ∧ ν ≤ Λ) (hstr : Positive.StructureOn Q p ν Λ b)
    (hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w))
    {hbc : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hbc u) : Positive.IsSuperharmonic Q p b u := by
  have hsuper : Positive.IsSuperharmonic Q p b u := by
    refine ⟨⟨ν, Λ, hνΛ.1, hνΛ.1.trans_le hνΛ.2, hstr, hmono⟩, hstr.1,
      hu.1, hu.2.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyt⟩ := hu.2.2.1 x hx
      exact ⟨y, hy, hu.1 y (connectedComponentIn_subset _ _ hy), hyt⟩
    · intro D hDc hDQ f hf hsol hbd
      obtain ⟨G, ⟨_, hG, hsub⟩, ⟨_, _, hsup⟩⟩ := hsol
      refine hu.2.2.2 D hDc hDQ f hf ⟨G, hG, ?_⟩ hbd
      intro φ hφ hc hφD
      obtain ⟨χ, hχ, hχc, hχD, hχrange, U, _, hU, _, hχone⟩ :=
        exists_smooth_cutoff_eq_one D.isOpen hc hφD
      obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
      let ψ : (Fin n → ℝ) → ℝ := fun x => max M 0 * χ x
      have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul hχ
      have hψc : HasCompactSupport ψ := hχc.mul_left
      have hψD : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) :=
        tsupport_mul_subset_right.trans hχD
      have hψ0 : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (le_max_right _ _) (hχrange x).1
      have hadd0 : ∀ x, 0 ≤ (φ + ψ) x := by
        intro x
        by_cases hx : x ∈ tsupport φ
        · have hbnd : -max M 0 ≤ φ x :=
            (neg_le_neg ((hM x).trans (le_max_left _ _))).trans (neg_abs_le _)
          change 0 ≤ φ x + max M 0 * χ x
          rw [hχone x (hU hx), mul_one]
          linarith only [hbnd]
        · change 0 ≤ φ x + ψ x
          rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
          exact hψ0 x
      have haddD := (tsupport_add φ ψ).trans (Set.union_subset hφD hψD)
      have eψ := le_antisymm (hsub ψ hψ hψc hψD hψ0).2 (hsup ψ hψ hψc hψD hψ0).2
      have eadd := le_antisymm (hsub (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
        (hsup (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
      have hfint := integrable_flux
        (Positive.SR4_memLpLoc_flux (hνΛ.1.trans_le hνΛ.2).le
          (structureOn_mono hstr (subset_closure.trans hDQ))
          (memLpLoc_gradient_sub_one hp hG.2.1)) hφ hc hφD
      have he : (fun x => dot (b x (G x)) (fun i => fderiv ℝ (φ + ψ) x (Pi.single i 1))) =
          fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) +
            dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
        funext x
        rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
        exact dot_add_right _ _ _
      rw [he, integral_add hfint (hsup ψ hψ hψc hψD hψ0).1, eψ, add_zero] at eadd
      exact eadd
  exact hsuper

private theorem exists_constant_tails {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h)
    (hc : HasCompactSupport (deriv h)) :
    ∃ M : ℝ, 0 < M ∧ (∀ t ≤ -M, h t = h (-M)) ∧ (∀ t, M ≤ t → h t = h M) := by
  obtain ⟨a, ha⟩ := hc.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  let M := max (max b (-a)) 0 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have haM : -M < a := by
    dsimp only [M]
    linarith only [(le_max_right b (-a)).trans (le_max_left (max b (-a)) (0 : ℝ))]
  have hbM : b < M := by
    dsimp only [M]
    linarith only [(le_max_left b (-a)).trans (le_max_left (max b (-a)) (0 : ℝ))]
  have hd {t : ℝ} (ht : t ≤ -M ∨ M ≤ t) : deriv h t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht'
    rcases ht with h₁ | h₂
    · exact (not_le_of_gt (h₁.trans_lt haM)) (ha ht')
    · exact (not_le_of_gt (hbM.trans_le h₂)) (hb ht')
  have hconst {x y : ℝ} (hxy : x ≤ y) (hdxy : ∀ t ∈ Set.Icc x y, deriv h t = 0) : h y = h x := by
    have hFTC := (hh.lipschitzOnWith.absolutelyContinuousOnInterval (a := x) (b :=
        y)).integral_deriv_eq_sub
    have hzero : (∫ t in x..y, deriv h t) = 0 := by
      calc (∫ t in x..y, deriv h t) = ∫ t in x..y, (0 : ℝ) :=
            intervalIntegral.integral_congr (fun t ht => hdxy t (Set.uIcc_of_le hxy ▸ ht))
        _ = 0 := intervalIntegral.integral_zero
    exact sub_eq_zero.mp (hFTC.symm.trans hzero)
  exact ⟨M, hM, (fun t ht => (hconst ht (fun _ hx => hd (Or.inl hx.2))).symm),
    fun t ht => hconst ht (fun _ hx => hd (Or.inr hx.1))⟩

private theorem ae_of_diffuse_qe {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) {m : Measure Q}
    (hm : ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m E = 0)
    {P : (Fin n → ℝ) → Prop} (hq : QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) P) :
    ∀ᵐ y : Q ∂m, P (y : Fin n → ℝ) := by
  refine Capacity.ae_of_qe_of_diffuse hp (Q : Set (Fin n → ℝ)) Q.isOpen.measurableSet hm
    (P₀ := fun x => P x) ?_
  refine isPolar_mono ?_ hq
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y.2, hy⟩

/-- `thm:potential#test`. The KKT testing identity splits
into the diffuse integral and the upper tail of the test profile on the polar carrier. The
diffuse integral can be written with any full representative having the prescribed symmetric
caps. All four terms of either identity are integrable. -/
theorem thm_potential.test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u)
    (μ : Measure Q) (hμ : Positive.IsRieszMeasure Q b u μ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ μd μc : Measure Q, μ = μd + μc →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0) →
      ∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
      ∀ (h : ℝ → ℝ) (K : NNReal), LipschitzWith K h → HasCompactSupport (deriv h) →
        ∃ hInf : ℝ, Tendsto h atTop (𝓝 hInf) ∧
          let F₁ := fun x => deriv h (u x).toReal * φ x * dot (b x (G x)) (G x)
          let F₂ := fun x => h (u x).toReal *
            dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
          let Fd := fun y : Q => h (u y).toReal * φ y
          let A := (∫ x in (Q : Set (Fin n → ℝ)), F₁ x) + (∫ x in (Q : Set (Fin n → ℝ)), F₂ x)
          IntegrableOn F₁ (Q : Set (Fin n → ℝ)) ∧ IntegrableOn F₂ (Q : Set (Fin n → ℝ)) ∧
          Integrable Fd μd ∧ Integrable (fun y : Q => φ y) μc ∧
          (A = (∫ y : Q, Fd y ∂μd) + hInf * ∫ y : Q, φ y ∂μc) ∧
          (∀ ut : (Fin n → ℝ) → EReal,
            (∀ (k : ℝ) (hk : 0 < k),
              IsQuasiContinuousOn p (Q : Set (Fin n → ℝ))
                (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) ∧
              (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)
                =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (u x).toReal)) →
            Integrable (fun y : Q => h (ut y).toReal * φ y) μd ∧
            A = (∫ y : Q, h (ut y).toReal * φ y ∂μd) + hInf * ∫ y : Q, φ y ∂μc) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro μd μc hsplit hdiff hcar G hG φ hφ hφc hφQ h K hh hder
  have hp1 : 1 < p := by linarith
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  obtain ⟨M, hM, hMinus, hPlus⟩ := exists_constant_tails hh hder
  have hlim : Tendsto h atTop (𝓝 (h M)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun t ht => (hPlus t ht).symm)
  obtain ⟨hF₁, hF₂, hIF, hcore⟩ := Testing.KT3_integral_test_core Q p ν Λ b u G μ
    hp hpn hνΛ.1 (hνΛ.1.trans_le hνΛ.2) hstr hmono hsuper ⟨hμ, hG⟩
    φ hφ hφc hφQ h K hh (h (-M)) (h M) ⟨M, hM, hMinus, hPlus⟩
  obtain ⟨_, _, ⟨_, _, hfinite⟩, hidentify⟩ := finite_rep Q p hp hpn ν Λ b hb u hu G hG
  have huFinite : ∀ᵐ y : Q ∂μd, u y ≠ ⊤ ∧ u y ≠ ⊥ := by
    refine ae_of_diffuse_qe hp1 Q hdiff (P := fun x => u x ≠ ⊤ ∧ u x ≠ ⊥)
      (Testing.KT2_qe_mono hp1 hfinite ?_)
    rintro x _ ⟨he, ht, hbot⟩
    rw [he]
    exact ⟨ht, hbot⟩
  have hcPole := polar_carrier Q p hp hpn b ⟨ν, Λ, hb⟩ u hu μ hμ μd μc hsplit hdiff hcar
  have huPole : ∀ᵐ y : Q ∂μc, u y = ⊤ :=
    ae_iff.mpr (by simpa only [lt_top_iff_ne_top] using hcPole)
  let F : Q → ℝ := fun y =>
    (if u y = ⊤ then h M else if u y = ⊥ then h (-M) else h (u y).toReal) * φ y
  let H : Q → ℝ := fun y => h (u y).toReal * φ y
  have hFd : F =ᵐ[μd] H := huFinite.mono fun y hy => by simp only [F, H, hy.1, hy.2, ite_false]
  have hFc : F =ᵐ[μc] fun y => h M * φ y := huPole.mono fun y hy => by
    simp only [F, hy, ite_true]
  have hdle : μd ≤ μ := hsplit ▸ Measure.le_add_right le_rfl
  have hcle : μc ≤ μ := hsplit ▸ Measure.le_add_left le_rfl
  have hH : Integrable H μd := (hIF.mono_measure hdle).congr hFd
  let : IsLocallyFiniteMeasure μ := hμ.2.2.1
  let : IsLocallyFiniteMeasure μc := Measure.isLocallyFiniteMeasure_of_le hcle
  have hφμc : Integrable (fun y : Q => φ y) μc :=
    (hφ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_val hφc hφQ)
  have he := Testing.integral_split_of_ae_eq μd μc F H (fun y => φ y) (h M) hH hφμc hFd hFc
  have hEq := hcore.trans (hsplit.symm ▸ he)
  refine ⟨h M, hlim, hF₁, hF₂, hH, hφμc, hEq, ?_⟩
  intro z hz
  have hzAE := ae_of_diffuse_qe hp1 Q hdiff (hidentify z hz)
  have hzI : H =ᵐ[μd] fun y : Q => h (z y).toReal * φ y := by
    filter_upwards [hzAE] with y hy
    change h (u y).toReal * φ y = h (z y).toReal * φ y
    rw [hy]
  refine ⟨hH.congr hzI, hEq.trans ?_⟩
  rw [integral_congr_ae hzI]

end PLaplace.Paper

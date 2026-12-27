/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.LinearAlgebra.FreeModule.Determinant
public import LeanPool.MandelbrotLocalConnectivity.TnHA

/-! # The tuning data, package H, II: `Tun.Deform`

* `Cq.hres`: a conjugacy that is conformal almost everywhere on the little filled Julia set keeps
  the class of the restriction;
* `deform : Tun.Deform`: **a conjugacy of `f_{c₁}` to another parameter `f_{c₂}` that is conformal
  almost everywhere on the little set gives an open set of parameters of the copy with the same
  class**. No hypotheses.

Proof. The Beltrami disk (`TnE.disc`) for `H` is a holomorphic family `c (t)`, `|t| < r₀`, `r₀ >
1`, with `c 0 = c₁`, `c 1 = c₂ ≠ c₁`, and conjugacies `k t` of `f_{c₁}` to `f_{c (t)}`. So `c` is
open, and every parameter near `c₁` is a `c (t)`.
The wake is open; `k t` maps rays to rays and the little set to the little set, so `c (t)` is in
the copy and the restriction of `f_{c (t)}^n` has the class of that of `f_{c₁}^n`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnH
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.WakeD MLC.Tn
  MLC.Gehr NoWanderingDomains
open MLC.Tun (Po Kn HRes)
open MLC.Btt (Phi)

variable {n : ℕ} {t t' : ℝ} {r c b : ℂ} {k : ℂ ≃ₜ ℂ}

/-- **The class of the restriction does not change** -/
theorem Cq.hres (H : Cq c b k) (P : Po n t t' r) (hc : c ∈ Tun.Co n t t' r) (hr : c ≠ r)
    (hr' : b ≠ r) (hw : b ∈ WP Phi t t' r) {K : ℝ} (hk : IsQCGeometric k K)
    (hd : ∀ᵐ z, z ∈ Kn c n → DifferentiableAt ℂ k z) {y : M} (h : HRes c n y) :
    HRes b n y := by
  have hn := npos P
  obtain ⟨U, V, hQ, h0, h1, hh⟩ := h
  obtain ⟨U', V', β, hQ', h0', h1', -⟩ := resOff n t t' r P b (H.co P hc hr hr' hw) hr'
  have e := kn_of hn hQ h0 h1
  have e' := kn_of hn hQ' h0' h1'
  have hkn := H.kn P hc hr hr' hw
  refine ⟨U', V', hQ', h0', h1', ?_⟩
  rw [← e', ← hkn]
  rw [← e] at hh
  have hKm : MeasurableSet (Kn c n) := by rw [e]; exact hQ.isCompact_Kf.measurableSet
  obtain ⟨N, h, H₁, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hh
  have hsymm := Str.symm_geometric hk
  obtain ⟨β', -, hb⟩ := isQCAnalytic_of_isQCGeometric hk.1 hk
  obtain ⟨L, hL⟩ := Str.mqc_symm hb
  have hmaps : MapsTo k.symm (k '' N) N := by rintro _ ⟨x, hx, rfl⟩; rwa [k.symm_apply_apply]
  have hNo : IsOpen (k '' N) := k.isOpenMap _ a1
  obtain ⟨L', hL'⟩ :=
    Str.comp (⟨a1, a3, a4, a5⟩ : MQc N h H₁) (Str.mono hL hNo (subset_univ _)) hmaps
  have hdet := TnE.ae_det hsymm
  have a6' := (ae_restrict_iff' a1.measurableSet).1 a6
  have a9' := (ae_restrict_iff' hKm).1 a9
  have hKm' : MeasurableSet (k '' Kn c n) := (k.toMeasurableEquiv.measurableSet_image).2 hKm
  refine
    ⟨k '' N, fun w => h (k.symm w), L', hNo, image_mono a2, hL'.cont, hL'.inj, hL'.met, ?_,
      ?_, ?_, ?_⟩
  · refine (ae_restrict_iff' hNo.measurableSet).2 ?_
    filter_upwards [hdet, TnE.ae_symm hk a6'] with w b1 b2 hw
    have b3 := b2 (hmaps hw)
    have b4 : DifferentiableAt ℝ h (k.symm w) :=
      by
      by_contra h4
      rw [fderiv_zero_of_not_differentiableAt h4, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero''] at b3;
      exact lt_irrefl _ b3
    rw [show (fun w => h (k.symm w)) = h ∘ k.symm from rfl, fderiv_comp w b4 b1.1,
      Str.det_comp]
    exact mul_pos b3 b1.2
  · rintro _ ⟨x, hx, rfl⟩ h2
    rw [← H.iter] at h2 ⊢
    obtain ⟨x', hx', e2⟩ := h2
    change h (k.symm (k _)) = f y (h (k.symm (k x)))
    rw [k.symm_apply_apply, k.symm_apply_apply]
    exact a7 x hx (k.injective e2 ▸ hx')
  · rw [← a8, image_image]; exact image_congr fun x _ => by rw [k.symm_apply_apply]
  · refine (ae_restrict_iff' hKm').2 ?_
    filter_upwards [TnE.ae_symm hk a9', TnE.ae_symm hk hd, TnE.ae_symm hk (TnE.ae_det hk),
      hdet] with w b1 b2 b3 b4 hw
    have hx : k.symm w ∈ Kn c n := by obtain ⟨x, hx, rfl⟩ := hw; rwa [k.symm_apply_apply]
    have c1 := b1 hx
    have c2 := (b2 hx).hasDerivAt
    have c3 : deriv k (k.symm w) ≠ 0 := fun h0 =>
      by
      obtain ⟨-, -, t3⟩ := RingD.fderiv_hol c2
      rw [t3, h0, norm_zero] at b3
      simp at b3
    have c4 : HasDerivAt k.symm (deriv k (k.symm w))⁻¹ w :=
      c2.of_local_left_inverse k.symm.continuous.continuousAt c3
        (Eventually.of_forall fun u => k.apply_symm_apply u)
    exact c1.comp w c4.differentiableAt

/-- **`Tun.Deform`**, package H -/
theorem deform : Tun.Deform := fun n t t' r P c₁ hc₁ c₂ hr hne y hy ⟨H, ⟨K, hK⟩, hdyn, hol,
    hinf, hd⟩ => by
  have hn := npos P
  have hM := hc₁.1
  have him := TnE.glob_img hdyn
  -- the second parameter is in `M`
  have h0 : H 0 = 0 := by
    have h1 : H (f c₁ (H.symm 0)) = c₂ := by rw [hdyn, H.apply_symm_apply]; simp [f]
    have h2 : H (f c₁ (-H.symm 0)) = c₂ := by rw [show f c₁ (-H.symm 0) = f c₁ (H.symm 0)
        by simp [f], h1]
    rw [hdyn] at h2
    have h3 : H (-H.symm 0) = 0 := by simpa [f] using h2
    have h4 : -H.symm 0 = H.symm 0 := H.injective (by rw [h3, H.apply_symm_apply])
    have h5 : H.symm 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h4
    have h6 := H.apply_symm_apply 0
    rwa [h5] at h6
  have hM₂ : c₂ ∈ M := by
    change (0 : ℂ) ∈ FJ c₂
    rw [← him]; exact ⟨0, hM, h0⟩
  obtain ⟨r₀, c, k, hr₀, cd, c0, c1, hk⟩ := TnE.disc (O := univ) hM hM₂ hK isOpen_univ
      (subset_univ _) (fun z _ => hdyn z) him
  -- the family is open at `c₁`
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have hopen : 𝓝 c₁ ≤ map c (𝓝 0) := by
    have han := cd.analyticOnNhd isOpen_ball
    rcases (han 0 h0b).eventually_constant_or_nhds_le_map_nhds with h | h
    · refine absurd ?_ hne
      have := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := c 0))
          (convex_ball _ _).isPreconnected h0b h (show (1 : ℂ) ∈ ball (0 : ℂ)
          r₀ by rw [mem_ball_zero_iff, norm_one]; exact hr₀)
      rw [← c0, ← c1]; exact this.symm
    · rwa [c0] at h
  refine hopen ?_
  have hcc : Tendsto c (𝓝 0) (𝓝 c₁) := by have := (cd.continuousOn.continuousAt
      (isOpen_ball.mem_nhds h0b)).tendsto; rwa [c0] at this
  have hwo : IsOpen (WP Phi t t' r) := (Crossing.isClosed_cut itf.ext P.lands
      P.lands').isOpen_compl.connectedComponentIn
  rw [mem_map]
  filter_upwards [isOpen_ball.mem_nhds h0b, hcc.eventually (isOpen_ne.mem_nhds hr),
      hcc.eventually (hwo.mem_nhds (copy_wake P hc₁ hr))] with s s1 s2 s3
  obtain ⟨k1, ⟨K', k2⟩, k3, k4, k5, k6, k7⟩ := hk s s1
  have Q : Cq c₁ (c s) (k s) := ⟨hM, k1, k3, k4, k5, k6⟩
  refine ⟨Q.co P hc₁ hr s2 s3, s2, Q.hres P hc₁ hr s2 s3 k2 ?_ hy⟩
  obtain ⟨U, V, hQ, a0, a1, -⟩ := hy
  have hKm : MeasurableSet (Kn c₁ n) := by rw [kn_of hn hQ a0 a1]; exact
      hQ.isCompact_Kf.measurableSet
  filter_upwards [k7, (ae_restrict_iff' hKm).1 hd] with z z1 z2 hz
  refine z1 ?_ (z2 hz)
  exact TnE.fj_iff.1 ((kn_iff P hc₁ hr).1 hz).1

end MLC.TnH

/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFF
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.StrH
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.AnalyticDependence

/-!
# The multiplier of a neutral fixed point is a quasiconformal invariant

`mult_eq`: `h` is quasiconformal near the fixed point `x` of `F`, preserves orientation, and
conjugates `F` to `g`; if the multiplier of `F` at `x`, or that of `g` at `h x`, has modulus `1`,
then the two are equal.
(Naishul's theorem says this for topological conjugacies. For rotation numbers of Cremer points no
other part of the theory is needed.)

Proof. Let `b` be the Beltrami coefficient of `h` near `x` and `E t` the principal solution of the
coefficient `t b`, holomorphic in `t` for `|t| < r₀`, `r₀ > 1` ([AB60]). As `h ∘ F = g ∘ h`, the
coefficient is invariant under `F`, so `E t ∘ F ∘ (E t)⁻¹` is holomorphic (`Fam`).
At `t = 0` it is conformally conjugate to `F`, at `t = 1` to `g`. By `Fam.mult_const` its
multiplier does not depend on `t`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.TnF
open MLC.Gehr MLC.Str MLC.BersR MLC.Mr NoWanderingDomains

variable {F g h : ℂ → ℂ} {x μ μ' : ℂ} {N : Set ℂ} {H : ℝ}

/-- a holomorphic map with nonzero derivative is injective near the point -/
lemma inj_near (hF : Differentiable ℂ F) (hμ : deriv F x ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ InjOn F V :=
  by
  have h1 : HasStrictDerivAt F (deriv F x) x := (hF.analyticAt x).hasStrictDerivAt
  have h2 := h1.eventually_left_inverse hμ
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h2
  exact
    ⟨V, hVo, hxV, fun a ha b hb e => by
      rw [← show _ = a from hV ha, ← show _ = b from hV hb, e]⟩

/-- the Beltrami coefficient of the conjugacy is invariant -/
lemma coeff_inv {z : ℂ} (hF : Differentiable ℂ F) (hg : Differentiable ℂ g)
    (h1 : DifferentiableAt ℝ h z) (d1 : 0 < (fderiv ℝ h z).det)
    (h2 : DifferentiableAt ℝ h (F z)) (d2 : 0 < (fderiv ℝ h (F z)).det)
    (he : (fun u => h (F u)) =ᶠ[𝓝 z] fun u => g (h u)) :
    dzbar h (F z) / dz h (F z) * starRingEnd ℂ (deriv F z) =
      dzbar h z / dz h z * deriv F z :=
  by
  obtain ⟨a1, a2⟩ := comp_right (F := h) (G := F) (z := z) h2 (hF z).hasDerivAt
  have b1 : ∀ v, fderiv ℝ (fun u => g (h u)) z v = deriv g (h z) * fderiv ℝ h z v :=
    comp_left (hg _) h1
  have e : fderiv ℝ (fun u => h (F u)) z = fderiv ℝ (fun u => g (h u)) z := he.fderiv_eq
  have c1 : dz (fun u => h (F u)) z = deriv g (h z) * dz h z := by simp only [dz, e, b1]; ring
  have c2 : dzbar (fun u => h (F u)) z = deriv g (h z) * dzbar h z := by
    simp only [dzbar, e, b1]; ring
  rw [a1] at c1; rw [a2] at c2
  have n1 := dz_ne_zero d1; have n2 := dz_ne_zero d2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff n2 n1, c2]
  linear_combination -(dzbar h z) * c1

/-- a conformal change of coordinates does not change the multiplier -/
lemma mult_conf {φ G₁ G₂ : ℂ → ℂ} {p a b : ℂ} (hφ : DifferentiableAt ℂ φ p)
    (hφ0 : deriv φ p ≠ 0) (h1 : HasDerivAt G₁ a p) (hp : G₁ p = p)
    (h2 : HasDerivAt G₂ b (φ p)) (he : (fun w => φ (G₁ w)) =ᶠ[𝓝 p] fun w => G₂ (φ w)) :
    a = b :=
  by
  have e1 : HasDerivAt (fun w => φ (G₁ w)) (deriv φ p * a) p :=
    by
    have : HasDerivAt φ (deriv φ p) (G₁ p) := by rw [hp]; exact hφ.hasDerivAt
    exact this.comp p h1
  have e2 : HasDerivAt (fun w => G₂ (φ w)) (b * deriv φ p) p := h2.comp p hφ.hasDerivAt
  have := (e1.congr_of_eventuallyEq he.symm).unique e2
  exact mul_left_cancel₀ hφ0 (by rw [this, mul_comm])

/-- **The multiplier of a neutral fixed point is a quasiconformal invariant.** -/
theorem mult_eq (hh : MQc N h H) (hdet : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) (hF :
    Differentiable ℂ F) (hg : Differentiable ℂ g) (hxN : x ∈ N) (hx : F x = x) (hconj : ∀ z ∈ N,
    F z ∈ N → h (F z) = g (h z)) (hμ0 : deriv F x ≠ 0)
    (h1 : ‖deriv F x‖ = 1 ∨ ‖deriv g (h x)‖ = 1) : deriv g (h x) = deriv F x := by
  classical
  obtain ⟨V₁, v1, v2, v3⟩ := inj_near hF hμ0
  set B : Set ℂ := N ∩ ball x 1 with hB
  have hBo : IsOpen B := hh.isOpen.inter isOpen_ball
  have hxB : x ∈ B := ⟨hxN, mem_ball_self one_pos⟩
  set V : Set ℂ := V₁ ∩ B ∩ F ⁻¹' B with hV
  have hVo : IsOpen V := (v1.inter hBo).inter (hBo.preimage hF.continuous)
  have hxV : x ∈ V := ⟨⟨v2, hxB⟩, by rw [mem_preimage, hx]; exact hxB⟩
  have hVi : InjOn F V := v3.mono fun z hz => hz.1.1
  have hVB : V ⊆ B := fun z hz => hz.1.2
  have hF' : ∀ z ∈ V, deriv F z ≠ 0 := fun z hz => Koebe.deriv_ne_zero_of_injOn hVo
      hF.differentiableOn hVi hz
  -- the coefficient
  obtain ⟨k, hk0, hk1, hk⟩ := coeff_le hh hdet
  obtain ⟨b, hb, hbk⟩ := exists_beltrami (μ := B.indicator fun z => dzbar h z / dz h z)
      ((coeff_meas h).indicator hBo.measurableSet) hk0 hk1 (by
    filter_upwards [hk, hdet] with z h1 h2
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, norm_div, div_le_iff₀ (norm_pos_iff.2 (dz_ne_zero (h2 hz.1)))];
        exact h1 hz.1
    · rw [indicator_of_notMem hz, norm_zero]; exact hk0)
  obtain ⟨E, hE, hEa⟩ := mrmt_holomorphic_dependence_principal b (R := ‖x‖ + 1) fun z hz => by
    rw [hb, indicator_of_notMem]
    intro h
    have h1 := mem_ball_iff_norm.1 h.2
    have h2 := norm_add_le (z - x) x
    rw [sub_add_cancel] at h2; linarith
  obtain ⟨r₀, hr1, hr2⟩ : ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ t ∈ ball (0 : ℂ) r₀, ‖t‖ * b.normInf < 1 := by
    have h2 : b.normInf < 1 := b.normInf_lt_one
    have h3 : 0 ≤ b.normInf := b.normInf_nonneg
    refine ⟨2 / (1 + b.normInf), by rw [lt_div_iff₀ (by linarith)]; linarith, fun t ht => ?_⟩
    have h4 := mem_ball_zero_iff.1 ht
    rw [lt_div_iff₀ (by linarith)] at h4
    nlinarith [norm_nonneg t]
  have hq : ∀ t (ht : t ∈ ball (0 : ℂ) r₀), ∃ D : ℂ ≃ₜ ℂ, (D : ℂ → ℂ) = E t ∧ IsQCAnalytic D
      (b.scale t (hr2 t ht)) := fun t ht => by
    have h2 := (hE t (hr2 t ht)).isQCAnalytic
    exact ⟨h2.1.1.homeomorph _, rfl, h2⟩
  -- null sets have null preimages under `F`
  have hFq : MQc V F 2 := of_hol hVo hF.differentiableOn hVi
  have hnull : ∀ p : ℂ → Prop, (∀ᵐ z, p z) → ∀ᵐ z, z ∈ V → p (F z) := fun p hp => by
    obtain ⟨g₁, g2⟩ := Two.inv_holo hVo hF.differentiableOn hVi
    have h3 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((g2.restrictScalars ℝ).mono (inter_subset_right (s := {z | ¬ p z}))) (measure_mono_null
        inter_subset_left (ae_iff.1 hp))
    refine measure_mono_null (fun z hz => ?_) h3
    rw [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hz
    have h4 := g₁ _ (mem_image_of_mem F hz.1)
    exact ⟨F z, ⟨hz.2, mem_image_of_mem F hz.1⟩, hVi h4.1 hz.1 h4.2⟩
  have hcoef : ∀ᵐ z, z ∈ V → b.μ (F z) * starRingEnd ℂ (deriv F z) = b.μ z * deriv F z := by
    have h2 : ∀ᵐ z, z ∈ N → DifferentiableAt ℝ h z ∧ 0 < (fderiv ℝ h z).det := by
      filter_upwards [hh.ae_diff, hdet] with z a1 a2 hz using ⟨a1 hz, a2 hz⟩
    filter_upwards [h2, hnull _ h2] with z a1 a2 hz
    have e1 := a1 (hVB hz).1; have e2 := a2 hz hz.2.1
    rw [hb, indicator_of_mem (hVB hz), indicator_of_mem (show F z ∈ B from hz.2)]
    refine coeff_inv hF hg e1.1 e1.2 e2.1 e2.2 ?_
    filter_upwards [hVo.mem_nhds hz] with u hu using hconj u (hVB hu).1 hu.2.1
  -- the conjugate of `F` by `E t`
  have hG : ∀ t (ht : t ∈ ball (0 : ℂ) r₀) (D : ℂ ≃ₜ ℂ), (D : ℂ → ℂ) = E t → IsQCAnalytic D
      (b.scale t (hr2 t ht)) → DifferentiableOn ℂ (fun w => D (F (D.symm w))) (D '' V) :=
      fun t ht D hDE hD => by
    obtain ⟨S, hS⟩ := mqc_global hD
    obtain ⟨S', hS'⟩ := comp hS hFq (mapsTo_univ _ _)
    refine Str.hol_quot hD hS' ?_
    have h3 : ∀ᵐ z, DifferentiableAt ℝ D z ∧ dzbar D z = (t * b.μ z) * dz D z := by
      filter_upwards [IsQCAnalytic.ae_differentiableAt hD, hD.2.2] with z a1 a2 using ⟨a1, a2⟩
    filter_upwards [hnull _ h3, hcoef] with z a1 a2 hz
    obtain ⟨c1, c2⟩ := comp_right (F := D) (G := F) (z := z) (a1 hz).1 (hF z).hasDerivAt
    change dzbar (fun u => D (F u)) z = (t * b.μ z) * dz (fun u => D (F u)) z
    rw [c1, c2, (a1 hz).2]; linear_combination (t * dz D (F z)) * a2 hz
  have hGi : ∀ D : ℂ ≃ₜ ℂ, InjOn (fun w => D (F (D.symm w))) (D '' V) := by
    rintro D _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    simp only [D.symm_apply_apply] at e
    rw [hVi hz hz' (D.injective e)]
  let lam : ℂ → ℂ := fun t => if ht : t ∈ ball (0 : ℂ) r₀ then deriv (fun w => (hq t ht).choose (F
      ((hq t ht).choose.symm w))) (E t x) else 1
  have hlam : ∀ t (ht : t ∈ ball (0 : ℂ) r₀), ∃ D : ℂ ≃ₜ ℂ, (D : ℂ → ℂ) = E t ∧ IsQCAnalytic D
      (b.scale t (hr2 t ht)) ∧ HasDerivAt (fun w => D (F (D.symm w))) (lam t) (D x) ∧ lam t ≠ 0 :=
      fun t ht => by
    obtain ⟨d1, d2⟩ := (hq t ht).choose_spec
    have hop : IsOpen ((hq t ht).choose '' V) := (hq t ht).choose.isOpenMap _ hVo
    have hmem : (hq t ht).choose x ∈ (hq t ht).choose '' V := mem_image_of_mem _ hxV
    have e : lam t = deriv (fun w => (hq t ht).choose (F ((hq t ht).choose.symm w)))
        ((hq t ht).choose x) := by simp only [lam, dite_eq_left ht]; rw [d1]
    refine ⟨_, d1, d2, ?_, ?_⟩
    · rw [e]; exact ((hG t ht _ d1 d2).differentiableAt (hop.mem_nhds hmem)).hasDerivAt
    · rw [e]; exact Koebe.deriv_ne_zero_of_injOn hop (hG t ht _ d1 d2) (hGi _) hmem
  have hEh : ∀ t (ht : t ∈ ball (0 : ℂ) r₀), IsHomeomorph (E t) := fun t ht => (hE t (hr2 t
      ht)).isHomeomorph
  have hinjF : ∀ᶠ z in 𝓝[≠] x, F z ≠ x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hVo.mem_nhds hxV)] with z h2 h3 h4
    exact h2 (hVi h3 hxV (by rw [h4, hx]))
  have Q : Fam E F x r₀ lam := by
    refine ⟨hr1, fun z t ht => ((hEa z t (hr2 t ht)).differentiableAt).differentiableWithinAt,
        fun t ht => (hEh t ht).injective, fun t ht => (hEh t ht).continuous,
        hF.continuous.continuousAt, hx, hinjF, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨D, d1, -, d3, -⟩ := hlam t ht
      refine ⟨_, by rw [← d1]; exact d3, Eventually.of_forall fun z => ?_⟩
      rw [← d1]; simp only [D.symm_apply_apply]
    · obtain ⟨D, -, -, -, d4⟩ := hlam t ht; exact d4
  -- comparison with a map of the same coefficient
  have hcmp : ∀ t (ht : t ∈ ball (0 : ℂ) r₀) (h₁ g₁ : ℂ → ℂ) (S ν : ℝ) (β : ℂ), MQc B h₁ S → (∀ᵐ
      z, z ∈ B → dzbar h₁ z = t * b.μ z * dz h₁ z) → HasDerivAt g₁ β (h₁ x) → (∀ z ∈ V, h₁ (F z) =
      g₁ (h₁ z)) → lam t = β := fun t ht h₁ g₁ S _ β k1 k2 k3 k4 => by
    obtain ⟨D, d1, d2, d3, -⟩ := hlam t ht
    have hop : IsOpen (D '' B) := D.isOpenMap _ hBo
    have hmem : D x ∈ D '' B := mem_image_of_mem _ hxB
    have m1 : DifferentiableOn ℂ (fun w => h₁ (D.symm w)) (D '' B) := Str.hol_quot d2 k1 k2
    have m2 : InjOn (fun w => h₁ (D.symm w)) (D '' B) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
      simp only [D.symm_apply_apply] at e
      rw [k1.inj hz hz' e]
    refine mult_conf (φ := fun w => h₁ (D.symm w)) (G₁ := fun w => D (F (D.symm w))) (G₂ := g₁)
        (m1.differentiableAt (hop.mem_nhds hmem)) (Koebe.deriv_ne_zero_of_injOn hop m1 m2 hmem)
        d3 (by simp only [D.symm_apply_apply, hx]) (by simpa only [D.symm_apply_apply] using k3) ?_
    filter_upwards [(D.isOpenMap _ hVo).mem_nhds (mem_image_of_mem D hxV)] with w hw
    obtain ⟨z, hz, rfl⟩ := hw
    simp only [D.symm_apply_apply]; exact k4 z hz
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (one_pos.trans hr1)
  have h11 : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr1
  have l0 : lam 0 = deriv F x := hcmp 0 h00 id F 2 0 _ (of_hol hBo differentiableOn_id (injOn_id _))
    (Eventually.of_forall fun z _ => by rw [zero_mul, zero_mul]; exact dz_hol differentiableAt_id)
    (hF x).hasDerivAt fun z _ => rfl
  have l1 : lam 1 = deriv g (h x) := hcmp 1 h11 h g H 0 _ (mono hh hBo inter_subset_left) (by
    filter_upwards [hdet] with z a1 hz
    rw [one_mul, hb, indicator_of_mem hz, div_mul_cancel₀ _ (dz_ne_zero (a1 hz.1))])
        (hg _).hasDerivAt fun z hz => hconj z (hVB hz).1 hz.2.1
  rw [← l0, ← l1]
  exact Q.mult_const (Near.schottky Uz.planeUnif) (by rwa [l0, l1])

end MLC.TnF

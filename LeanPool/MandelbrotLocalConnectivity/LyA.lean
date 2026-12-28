/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnHA

/-! # Boundary parameters, I: no deformation on the filled Julia set

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P2.
* `glob`: a quadratic-like map of class `y` has a hybrid conjugacy to `f_y` that is a
  homeomorphism of the plane;
* `rigid`: for `y ∈ ∂M`, an invariant Beltrami coefficient `μ` on the filled Julia set of `f_y` is
  the coefficient of a quasiconformal homeomorphism that is the identity outside the filled Julia
  set (the parameter of the Beltrami disk is constant, by the open mapping theorem);
* `rigid_g`: the same for a quadratic-like map of class `y`;
* `affine_off`, `noDef`: so a quasiconformal conjugacy of `g` to a holomorphic map that is
  conformal outside the filled Julia set is affine there. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

variable {g : ℂ → ℂ} {U V : Set ℂ}

/-- a global homeomorphism that conjugates `g` to `f_y` near the filled Julia set -/
structure Gl (g : ℂ → ℂ) (U : Set ℂ) (y : ℂ) (H : ℂ ≃ₜ ℂ) (O : Set ℂ) : Prop where
  qc : ∃ K, IsQCGeometric H K
  openO : IsOpen O
  sub : Kf g U ⊆ O
  le : O ⊆ U
  dyn : ∀ z ∈ O, H (g z) = f y (H z)
  img : H '' Kf g U = FJ y
  zero : H 0 = 0
  hol : ∀ᵐ z, z ∈ Kf g U → DifferentiableAt ℂ H z

lemma Gl.hyb {y : ℂ} {H : ℂ ≃ₜ ℂ} {O : Set ℂ} (G : Gl g U y H O) (hQ : QL g U V) :
    Hyb g (Kf g U) y := by
  obtain ⟨K, hK⟩ := G.qc
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  obtain ⟨L, hL⟩ := mqc_global hb
  have hM := mono hL G.openO (subset_univ _)
  exact
    ⟨O, H, L, G.openO, G.sub, hM.cont, hM.inj, hM.met,
      ae_restrict_of_ae ((ae_det hK).mono fun z hz => hz.2), fun z hz _ => G.dyn z hz,
      G.img, (ae_restrict_iff' hQ.isCompact_Kf.measurableSet).2 G.hol⟩

/--
a univalent map of the disk extends from a smaller disk to a quasiconformal homeomorphism of the
plane
-/
lemma conf_ext {φ : ℂ → ℂ} {K' : Set ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) (hK : IsCompact K') (hK1 : K' ⊆ ball 0 1) :
    ∃ (s : ℝ) (Φ : ℂ ≃ₜ ℂ),
      s < 1 ∧ K' ⊆ ball 0 s ∧ (∃ K, IsQCGeometric Φ K) ∧ ∀ w ∈ ball (0 : ℂ) s, Φ w = φ w :=
  by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K' ⊆ ball 0 r :=
    by
    obtain ⟨r, hr, h⟩ := exists_lt_subset_ball hK.isClosed hK1
    exact
      ⟨max r (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hr (by norm_num),
        h.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨r₁, h1, h2⟩ := exists_between hr1
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrn : ∀ t : ℂ, ‖(r : ℂ) * t‖ = r * ‖t‖ := fun t => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
  have hm : ∀ t ∈ ball (0 : ℂ) (r₁ / r), (r : ℂ) * t ∈ ball (0 : ℂ) r₁ := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢; rw [lt_div_iff₀ hr0] at ht; rw [hrn]; linarith
  have hs : ball (0 : ℂ) r₁ ⊆ ball 0 1 := ball_subset_ball h2.le
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
      (hd.continuousOn.mono (closedBall_subset_ball h2))
  obtain ⟨Ω, c, hc, -, ⟨K, q⟩, a1, -⟩ :=
    extend (R := r₁ / r) (ρ := C + 1) (m := fun t => φ (r * t)) ((one_lt_div hr0).2 h1)
      (hd.comp (by fun_prop) fun t ht => hs (hm t ht))
      (fun a ha b hb e => mul_left_cancel₀ hrc (hi (hs (hm a ha)) (hs (hm b hb)) e))
      fun t ht => (hC _ (ball_subset_closedBall (hm t ht))).trans_lt (lt_add_one C)
  have ha : c / (r : ℂ) ≠ 0 := div_ne_zero hc hrc
  obtain ⟨K₁, q1⟩ := geometric_mul ha
  refine ⟨r, (Homeomorph.mulLeft₀ _ ha).trans Ω, hr1, hr, ⟨_, q.comp q1⟩, fun w hw => ?_⟩
  have h3 := a1 (w / r) (by
        rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
        exact mem_ball_zero_iff.1 hw)
  rw [mul_div_cancel₀ _ hrc] at h3
  rw [Homeomorph.trans_apply, ← h3]
  congr 1
  change c / r * w = c * (w / r); ring

/-- **a global straightening** -/
theorem glob0 (hQ : QL g U V) (h0 : 0 ∈ Kf g U) :
    ∃ (y : M) (H : ℂ ≃ₜ ℂ) (O : Set ℂ), Gl g U y H O :=
  by
  obtain ⟨φ, χ, L, A, O, B⟩ := exists_model hQ
  obtain ⟨h, y, ⟨H, hH⟩, hd, hdyn, hz, hhol⟩ := B.mod.straighten
  have hK := B.image_Kf hQ
  have him := B.mod.image_K hdyn
  set K' := {w | ∀ n, (Qm L)^[n] w ∈ A} with hK'
  have hχK : χ '' Kf g U = K' := by
    rw [hK, image_image]
    exact
      (image_congr (s := K') (g := fun w => w) fun w hw => B.left w (B.sub (hw 0))).trans
        (image_id' _)
  have hK'c : IsCompact K' := by
    rw [← hχK]; exact
      hQ.isCompact_Kf.image_of_continuousOn
        (B.dχ.continuousOn.mono fun z hz => hQ.subset (hz 0))
  have hφi : InjOn φ (ball 0 1) := fun a ha b hb e => by
    rw [← B.left a ha, ← B.left b hb, e]
  obtain ⟨s, Φ, hs1, hKs, ⟨K₁, q1⟩, hΦ⟩ := conf_ext B.dφ hφi hK'c fun w hw => B.sub (hw 0)
  have hsb : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball hs1.le
  have hstep : ∀ {w}, w ∈ K' → Qm L w ∈ K' := fun {w} hw n => by
    rw [← Function.iterate_succ_apply]; exact hw (n + 1)
  have hQc : Continuous (Qm L) := L.continuous.pow 2
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric q1.1 q1
  obtain ⟨K₂, q2⟩ : ∃ K₂, IsQCGeometric h K₂ :=
    by
    obtain ⟨b, D, ψ, hD, h1, h2, h3⟩ := factor hH (hd.mono fun z hz _ => hz.2)
    rw [image_univ, D.surjective.range_eq] at h1 h2
    obtain ⟨a, c, ha, hac⟩ :=
      eq_affine_of_differentiable_of_injective (differentiableOn_univ.1 h1)
        (injOn_univ.1 h2)
    refine ⟨b.K, ?_⟩
    have := isQCGeometric_affine_comp (d := c) (geometric hD) ha
    convert this using 1
    funext z; rw [h3 z (mem_univ z), hac, Function.comp, affineMap_apply]
  have hy : (y : ℂ) ∈ M :=
    by
    have h1 : h (χ 0) ∈ h '' K' :=
      mem_image_of_mem h (by rw [← hχK]; exact mem_image_of_mem χ h0)
    rw [him, B.zero, hz] at h1; exact h1
  have hKΦ : Kf g U = Φ '' K' := by
    rw [hK]
    exact image_congr fun w hw => (hΦ w (hKs hw)).symm
  set N := ball (0 : ℂ) s ∩ A ∩ Qm L ⁻¹' ball 0 s with hN
  have hNo : IsOpen N := (isOpen_ball.inter B.mod.openA).inter (isOpen_ball.preimage hQc)
  refine
    ⟨⟨y, hy⟩, Φ.symm.trans h, Φ '' N, ⟨_, q2.comp (symm_geometric q1)⟩, Φ.isOpenMap _ hNo,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKΦ]; exact image_mono fun w hw => ⟨⟨hKs hw, hw 0⟩, hKs (hstep hw)⟩
  · rintro _ ⟨w, hw, rfl⟩; rw [hΦ w hw.1.1]; exact B.into w hw.1.2
  · rintro _ ⟨w, hw, rfl⟩
    simp only [Homeomorph.trans_apply, Φ.symm_apply_apply]
    rw [hΦ w hw.1.1, (B.dyn w hw.1.2).2, ← hΦ _ hw.2, Φ.symm_apply_apply, hdyn]
  · rw [hKΦ, image_image]; simp only [Homeomorph.trans_apply, Φ.symm_apply_apply]; exact him
  · have h1 : χ 0 ∈ K' := by rw [← hχK]; exact mem_image_of_mem χ h0
    have h2 : Φ (χ 0) = 0 := by rw [hΦ _ (hKs h1), B.right 0 (hQ.subset (h0 0))]
    have h3 : Φ.symm 0 = χ 0 := by rw [Homeomorph.symm_apply_eq, h2]
    rw [Homeomorph.trans_apply, h3, B.zero, hz]
  · filter_upwards [ae_symm q1 hhol] with z h1 hz'
    rw [hKΦ] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    rw [Φ.symm_apply_apply] at h1
    have hwb := hKs hw
    have hd1 : HasDerivAt Φ (deriv φ w) w :=
      ((B.dφ.differentiableAt
              (isOpen_ball.mem_nhds (hsb hwb))).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hwb] with u hu using hΦ u hu)
    have h3 : HasDerivAt Φ.symm (deriv φ w)⁻¹ (Φ w) :=
      HasDerivAt.of_local_left_inverse Φ.symm.continuous.continuousAt
        (by rwa [Φ.symm_apply_apply])
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball B.dφ hφi (hsb hwb))
        (Eventually.of_forall Φ.apply_symm_apply)
    exact
      DifferentiableAt.comp (g := h) (f := Φ.symm) (Φ w)
        (by rw [Φ.symm_apply_apply]; exact h1 hw) h3.differentiableAt

/-- **the global straightening of a map of class `y`** -/
theorem glob {y : M} (hQ : QL g U V) (h : Cls y g U) :
    ∃ (H : ℂ ≃ₜ ℂ) (O : Set ℂ), Gl g U y H O :=
  by
  obtain ⟨y', H, O, G⟩ := glob0 hQ h.1
  have e : y' = y := strUnique _ _ _ _ _ hQ ⟨h.1, h.2.1, G.hyb hQ⟩ h
  exact ⟨H, O, e ▸ G⟩

/-! ## 2. Rigidity on the filled Julia set -/

/--
**an invariant coefficient on the filled Julia set of a boundary parameter does not move the
complement**
-/
theorem rigid {y : ℂ} {μ : ℂ → ℂ} {κ : ℝ} (hy : y ∈ frontier M) (hm : Measurable μ)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hb : ∀ᵐ z, ‖μ z‖ ≤ κ) (h0 : ∀ z ∉ FJ y, μ z = 0)
    (hinv : ∀ᵐ z, μ (f y z) * conj (2 * z) = μ z * (2 * z)) :
    ∃ k : ℂ ≃ₜ ℂ,
      (∃ K, IsQCGeometric k K) ∧
        (∀ z ∉ FJ y, k z = z) ∧
          k '' FJ y = FJ y ∧
            ∀ᵐ z,
              DifferentiableAt ℝ k z ∧ 0 < (fderiv ℝ k z).det ∧ dzbar k z = μ z * dz k z :=
  by
  have hyM : y ∈ M := isClosed_M.frontier_subset hy
  obtain ⟨r₀, c, k, hr, hc, hk⟩ := disk hyM hm hκ0 hκ hb h0 hinv
  have hcM : ∀ t ∈ ball (0 : ℂ) r₀, c t ∈ M := fun t ht =>
    by
    obtain ⟨-, a2, a3, -⟩ := hk t ht
    have h1 : k t 0 ∈ k t '' FJ y := mem_image_of_mem _ hyM
    rw [glob_img a3, a2] at h1; exact h1
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have h1r : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr
  have hc0 : c 0 = y :=
    by
    obtain ⟨⟨L, a1⟩, a2, a3, -, -, a6⟩ := hk 0 h0r
    refine
      (eq_of_hyb hyM (hcM 0 h0r) a1 isOpen_univ (subset_univ _) (fun z _ => a3 z)
          (glob_img a3) ?_).symm
    filter_upwards [a6] with z hz _ using
      hol_of_dz hz.1 (by rw [hz.2.2, zero_mul, zero_mul])
  have hc1 : c 1 = y :=
    by
    rcases
      (hc.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball _ _).isPreconnected with
      ⟨w, hw⟩ | h
    · rw [hw 1 h1r, ← hw 0 h0r, hc0]
    · exfalso
      refine
        hy.2 (mem_interior.2 ⟨c '' ball 0 r₀, ?_, h _ Subset.rfl isOpen_ball, 0, h0r, hc0⟩)
      rintro _ ⟨t, ht, rfl⟩; exact hcM t ht
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk 1 h1r
  rw [hc1] at a3
  have Q : TnH.Cq y y (k 1) := ⟨hyM, hyM, a2, a3, a4, a5⟩
  refine
    ⟨k 1, a1, fun z hz => ?_, glob_img a3,
      a6.mono fun z hz => ⟨hz.1, hz.2.1, by rw [hz.2.2, one_mul]⟩⟩
  have hz' : 0 < Gr y z :=
    (FinOrb.Gr_nonneg y z).lt_of_ne' fun h => hz (by rw [FJ_eq]; exact h)
  obtain ⟨b1, b2⟩ := Bo_spec hyM hz'
  rw [← b2, Q.yb b1]

/-- the derivative of a conformal map with positive Jacobian -/
lemma deriv_ne {H : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ H z)
    (hd : 0 < (fderiv ℝ H z).det) : deriv H z ≠ 0 := fun h0 =>
  by
  obtain ⟨-, -, t3⟩ := RingD.fderiv_hol h.hasDerivAt
  rw [t3, h0, norm_zero] at hd
  simp at hd

lemma Gl.iff {y : ℂ} {H : ℂ ≃ₜ ℂ} {O : Set ℂ} (G : Gl g U y H O) {z : ℂ} :
    H z ∈ FJ y ↔ z ∈ Kf g U := by rw [← G.img]; exact H.injective.mem_set_image

/-- what holds almost everywhere holds almost everywhere at the image point -/
lemma ae_img {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) {P : ℂ → Prop} (hP : ∀ᵐ x, P x) :
    ∀ᵐ z, P (D z) :=
  by
  have := ae_symm (D := D.symm) (symm_geometric hD) hP
  simpa using this

/-- what holds almost everywhere holds almost everywhere at the image under `g` -/
lemma Gl.ae_g {y : ℂ} {H : ℂ ≃ₜ ℂ} {O : Set ℂ} (G : Gl g U y H O) {P : ℂ → Prop}
    (hP : ∀ᵐ x, P x) : ∀ᵐ z, z ∈ O → P (g z) :=
  by
  obtain ⟨K, hK⟩ := G.qc
  filter_upwards [ae_img hK (ae_f (x := y) (ae_symm hK hP))] with z hz hzO
  rwa [← G.dyn z hzO, H.symm_apply_apply] at hz

/-- **an invariant coefficient on the filled Julia set does not move the complement**, for a
quadratic-like map -/
theorem rigid_g {y : ℂ} {H : ℂ ≃ₜ ℂ} {O : Set ℂ} {ν : ℂ → ℂ} {κ : ℝ} (hQ : QL g U V)
    (G : Gl g U y H O) (hy : y ∈ frontier M) (hm : Measurable ν) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hb : ∀ᵐ z, ‖ν z‖ ≤ κ)
    (h0 : ∀ z ∉ Kf g U, ν z = 0) (hinv : ∀ᵐ z, z ∈ Kf g U → ν (g z) * conj (deriv g z) =
        ν z * deriv g z) :
    ∃ X : ℂ ≃ₜ ℂ, (∃ K, IsQCGeometric X K) ∧ (∀ z ∉ Kf g U, X z = z) ∧ ∀ᵐ z, DifferentiableAt ℝ X
        z ∧ 0 < (fderiv ℝ X z).det ∧ dzbar X z = ν z * dz X z := by
  obtain ⟨K, hK⟩ := G.qc
  have hdet := ae_det hK
  have hKc : IsClosed (Kf g U) := hQ.isCompact_Kf.isClosed
  -- `H` is conformal with nonzero derivative
  have hH : ∀ᵐ z, z ∈ Kf g U → DifferentiableAt ℂ H z ∧ deriv H z ≠ 0 := by
    filter_upwards [G.hol, hdet] with z h1 h2 hz using ⟨h1 hz, deriv_ne (h1 hz) h2.2⟩
  set a : ℂ → ℂ := fun w => deriv H (H.symm w) with ha
  set μ : ℂ → ℂ := fun w => ν (H.symm w) * (a w / conj (a w)) with hμ
  have ham : Measurable a := (measurable_deriv H).comp H.symm.continuous.measurable
  have hμm : Measurable μ := (hm.comp H.symm.continuous.measurable).mul (ham.div
      (continuous_conj.measurable.comp ham))
  have hinv' : ∀ᵐ z, z ∈ Kf g U → μ (f y (H z)) * conj (2 * H z) = μ (H z) * (2 * H z) := by
    have h00 : ∀ᵐ z : ℂ, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
    filter_upwards [hH, G.ae_g hH, hinv, ae_img hK h00] with z b1 b2 b3 b4 hz
    have hzO := G.sub hz
    obtain ⟨c1, c2⟩ := b1 hz
    obtain ⟨d1, d2⟩ := b2 hzO (Kf_maps hz)
    have hgd : DifferentiableAt ℂ g z := hQ.diff.differentiableAt (hQ.isOpen.mem_nhds (hz 0))
    have e : deriv H (g z) * deriv g z = 2 * H z * deriv H z := by
      have e1 := d1.hasDerivAt.comp z hgd.hasDerivAt
      have e2 := (df (x := y) (H z)).comp z c1.hasDerivAt
      exact e1.unique (e2.congr_of_eventuallyEq (by
        filter_upwards [G.openO.mem_nhds hzO] with u hu using G.dyn u hu))
    have hg0 : deriv g z ≠ 0 := fun h => by
      rw [h, mul_zero] at e; exact mul_ne_zero (mul_ne_zero two_ne_zero b4) c2 e.symm
    have hcg := (map_ne_zero (starRingEnd ℂ)).2 hg0
    have hcH := (map_ne_zero (starRingEnd ℂ)).2 c2
    have hcw := (map_ne_zero (starRingEnd ℂ)).2 b4
    have e3 : deriv H (g z) = 2 * H z * deriv H z / deriv g z := by rw [eq_div_iff hg0, e]
    simp only [hμ, ha, ← G.dyn z hzO, H.symm_apply_apply]
    rw [e3]
    simp only [map_mul, map_div₀, map_ofNat]
    have b5 := b3 hz
    field_simp
    linear_combination b5
  obtain ⟨k, ⟨L, hk⟩, k1, k2, k3⟩ := rigid (y := y) (μ := μ) hy hμm hκ0 hκ (by
      filter_upwards [ae_symm hK hb] with w hw
      rw [hμ]; dsimp only
      rw [norm_mul, norm_div, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans hw)
    (fun w hw => by
      have : ν (H.symm w) = 0 := h0 _ fun h => hw (by
        rw [← G.iff, H.apply_symm_apply] at h
        exact h)
      rw [hμ]; dsimp only; rw [this, zero_mul])
    (by
      filter_upwards [ae_symm hK hinv'] with w hw
      rw [H.apply_symm_apply] at hw
      by_cases h : w ∈ FJ y
      · exact hw (by rwa [← G.iff, H.apply_symm_apply])
      · have e1 : ∀ u ∉ FJ y, μ u = 0 := fun u hu => by
          have : ν (H.symm u) = 0 := h0 _ fun h => hu (by
            rw [← G.iff, H.apply_symm_apply] at h
            exact h)
          rw [hμ]; dsimp only; rw [this, zero_mul]
        rw [e1 w h, e1 _ fun h' => h (fj_iff.1 h'), zero_mul, zero_mul])
  set X : ℂ ≃ₜ ℂ := H.trans (k.trans H.symm) with hX
  have hXq : IsQCGeometric X (K * (L * K)) := (symm_geometric hK).comp (hk.comp hK)
  have hXo : ∀ z ∉ Kf g U, X z = z := fun z hz => by
    change H.symm (k (H z)) = z
    rw [k1 _ fun h => hz (G.iff.1 h), H.symm_apply_apply]
  refine ⟨X, ⟨_, hXq⟩, hXo, ?_⟩
  have hHs : ∀ᵐ w, w ∈ FJ y → ∃ d, HasDerivAt H.symm d w := by
    filter_upwards [ae_symm hK hH] with w hw hwJ
    obtain ⟨b1, b2⟩ := hw (by rwa [← G.iff, H.apply_symm_apply])
    refine ⟨_, HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt b1.hasDerivAt b2
        (Eventually.of_forall H.apply_symm_apply)⟩
  filter_upwards [ae_det hXq, hH, ae_img hK k3, ae_img hK (ae_img hk hHs)] with z b1 b2 b3 b4
  refine ⟨b1.1, b1.2, ?_⟩
  by_cases hz : z ∈ Kf g U
  · obtain ⟨c1, c2⟩ := b2 hz
    obtain ⟨d1, d2, d3⟩ := b3
    have hJ : H z ∈ FJ y := G.iff.2 hz
    obtain ⟨d, hd⟩ := b4 (by rw [← k2]; exact mem_image_of_mem k hJ)
    obtain ⟨e1, e2⟩ := comp_right (F := k) (G := H) (z := z) d1 c1.hasDerivAt
    have e0 : DifferentiableAt ℝ (fun u => k (H u)) z := d1.comp z (c1.restrictScalars ℝ)
    have e3 : ∀ v, fderiv ℝ X z v = d * fderiv ℝ (fun u => k (H u)) z v := fun v => by
      have := comp_left (F := H.symm) (G := fun u => k (H u)) (z := z) hd.differentiableAt e0 v
      rwa [hd.deriv] at this
    have e4 : dz X z = d * dz (fun u => k (H u)) z := by simp only [dz, e3]; ring
    have e5 : dzbar X z = d * dzbar (fun u => k (H u)) z := by simp only [dzbar, e3]; ring
    have hcH := (map_ne_zero (starRingEnd ℂ)).2 c2
    rw [e4, e5, e1, e2, d3]
    simp only [hμ, ha, H.symm_apply_apply]
    field_simp
  · rw [h0 z hz, zero_mul]
    refine dz_hol ((differentiableAt_id (𝕜 := ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hKc.isOpen_compl.mem_nhds hz] with u hu using hXo u hu

/-- **a conjugacy that is conformal outside the filled Julia set is affine there** -/
theorem affine_off {y : M} {g₁ : ℂ → ℂ} {N : Set ℂ} {X : ℂ ≃ₜ ℂ} {K : ℝ}
    (hy : (y : ℂ) ∈ frontier M) (hQ : QL g U V) (h : Cls y g U) (hX : IsQCGeometric X K)
    (hN : IsOpen N) (hKN : Kf g U ⊆ N) (hg₁ : DifferentiableOn ℂ g₁ (X '' N))
    (hdyn : ∀ z ∈ N, X (g z) = g₁ (X z)) (hhol : DifferentiableOn ℂ X (Kf g U)ᶜ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∉ Kf g U, X z = a * z + b :=
  by
  obtain ⟨H, O, G⟩ := glob hQ h
  have hKc : IsClosed (Kf g U) := hQ.isCompact_Kf.isClosed
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hX.1 hX
  have hd := ae_det hX
  set ν : ℂ → ℂ := (Kf g U).indicator fun z => dzbar X z / dz X z with hν
  obtain ⟨X₀, ⟨K₀, q₀⟩, x1, x2⟩ :=
    rigid_g (ν := ν) hQ G hy ((coeff_meas X).indicator hKc.measurableSet) b.normInf_nonneg
      b.normInf_lt_one
      (by
        filter_upwards [hd, ae_bd hb] with z h1 h2
        by_cases hz : z ∈ Kf g U
        · rw [hν, indicator_of_mem hz, norm_div,
            div_le_iff₀ (norm_pos_iff.2 (dz_ne_zero h1.2))];
          exact h2
        · rw [hν, indicator_of_notMem hz, norm_zero]; exact b.normInf_nonneg)
      (fun z hz => indicator_of_notMem hz _)
      (by
        filter_upwards [hd, G.ae_g hd] with z h1 h2 hz
        obtain ⟨h2, h3⟩ := h2 (G.sub hz)
        rw [hν, indicator_of_mem hz, indicator_of_mem (Kf_maps hz)]
        have hgd : HasDerivAt g (deriv g z) z :=
          (hQ.diff.differentiableAt (hQ.isOpen.mem_nhds (hz 0))).hasDerivAt
        have hg₁d : DifferentiableAt ℂ g₁ (X z) :=
          hg₁.differentiableAt ((X.isOpenMap _ hN).mem_nhds (mem_image_of_mem X (hKN hz)))
        obtain ⟨a1, a2⟩ := comp_right (F := X) (G := g) (z := z) h2 hgd
        have b1 : ∀ v, fderiv ℝ (fun u => g₁ (X u)) z v = deriv g₁ (X z) * fderiv ℝ X z v :=
          comp_left hg₁d h1.1
        have e : fderiv ℝ (fun u => X (g u)) z = fderiv ℝ (fun u => g₁ (X u)) z :=
          by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hN.mem_nhds (hKN hz)] with u hu using hdyn u hu
        have c1 : dz (fun u => X (g u)) z = deriv g₁ (X z) * dz X z := by
          simp only [dz, e, b1]; ring
        have c2 : dzbar (fun u => X (g u)) z = deriv g₁ (X z) * dzbar X z := by
          simp only [dzbar, e, b1]; ring
        rw [a1] at c1; rw [a2] at c2
        have n1 := dz_ne_zero h1.2; have n2 := dz_ne_zero h3
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff n2 n1, c2]
        linear_combination -(dzbar X z) * c1)
  obtain ⟨b₀, -, hb₀⟩ := isQCAnalytic_of_isQCGeometric q₀.1 q₀
  obtain ⟨L, hL⟩ := mqc_global hb
  have h1 :=
    hol_quot hb₀ hL
      (by
        filter_upwards [x2, hb₀.2.2, hd] with z c1 c2 c3 _
        have e : b₀.μ z = ν z :=
          mul_right_cancel₀ (dz_ne_zero c1.2.1) (c2.symm.trans c1.2.2)
        rw [e]
        by_cases hz : z ∈ Kf g U
        · rw [hν, indicator_of_mem hz, div_mul_cancel₀ _ (dz_ne_zero c3.2)]
        · rw [hν, indicator_of_notMem hz, zero_mul]
          exact dz_hol (hhol.differentiableAt (hKc.isOpen_compl.mem_nhds hz)))
  rw [image_univ, X₀.surjective.range_eq] at h1
  obtain ⟨a, c, ha, hac⟩ :=
    eq_affine_of_differentiable_of_injective (differentiableOn_univ.1 h1)
      (X.injective.comp X₀.symm.injective)
  refine ⟨a, c, ha, fun z hz => ?_⟩
  have h2 := congrFun hac z
  rwa [show X₀.symm z = z by rw [Homeomorph.symm_apply_eq, x1 z hz]] at h2

end MLC.Ly

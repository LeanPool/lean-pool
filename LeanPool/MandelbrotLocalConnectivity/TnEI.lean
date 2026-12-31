/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEC
public import LeanPool.MandelbrotLocalConnectivity.McMB

/-! # Continuity of the straightening, V: from quadratic-like maps to pairs

Paper proof: `notes-review/TunCont-proof.md`, Lemma Z.
* `root`: a holomorphic map near `t²` with critical point `0` is `P (s w) = P 0 + w²` with `s`
  holomorphic, injective and near the identity;
* `res`: so a quadratic-like map near a given one has a quadratic-like restriction that is a pair
  in the coordinate `χ` of the target of the given map, up to an affine map; a conjugacy of the
  pair gives the class.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit MLC.FinOrb NoWanderingDomains
open MLC.HC (QL Kf Hyb Cls)

/-- **the square root coordinate** -/
theorem root {a₁ a₂ ε : ℝ} (h2 : 0 < a₂) (h12 : a₂ < a₁) (hε : 0 < ε) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ P : ℂ → ℂ,
          DifferentiableOn ℂ P (ball 0 a₁) →
            deriv P 0 = 0 →
              (∀ t ∈ ball (0 : ℂ) a₁, ‖P t - t ^ 2‖ ≤ δ) →
                ∃ s : ℂ → ℂ,
                  DifferentiableOn ℂ s (ball 0 a₂) ∧
                    InjOn s (ball 0 a₂) ∧
                      MapsTo s (ball 0 a₂) (ball 0 a₁) ∧
                        s 0 = 0 ∧
                          (∀ w ∈ ball (0 : ℂ) a₂, P (s w) = P 0 + w ^ 2) ∧
                            ∀ w ∈ ball (0 : ℂ) a₂, ‖s w - w‖ ≤ ε :=
  by
  obtain ⟨a₄, g1, g2⟩ := exists_between h12
  obtain ⟨a₃, g3, g4⟩ := exists_between g1
  have h3 : 0 < a₃ := h2.trans g3
  have h4 : 0 < a₄ := h3.trans g4
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ :
    ∃ η : ℝ,
      0 < η ∧
        η ≤ 1 / 8 ∧ a₃ * (η / (a₄ - a₃)) ≤ 1 / 8 ∧ η * a₃ ≤ a₃ - a₂ ∧ a₃ * (2 * η) ≤ ε :=
    by
    refine
      ⟨min (1 / 8) (min ((a₄ - a₃) / (8 * a₃)) (min ((a₃ - a₂) / a₃) (ε / (2 * a₃)))), ?_,
        min_le_left _ _, ?_, ?_, ?_⟩
    · have : 0 < a₄ - a₃ := by linarith
      have : 0 < a₃ - a₂ := by linarith
      positivity
    · have h5 : 0 < a₄ - a₃ := by linarith
      have :=
        ((min_le_right (1 / 8 : ℝ) _).trans (min_le_left _ _) :
          min (1 / 8) (min ((a₄ - a₃) / (8 * a₃)) (min ((a₃ - a₂) / a₃) (ε / (2 * a₃)))) ≤
            (a₄ - a₃) / (8 * a₃))
      rw [← mul_div_assoc, div_le_iff₀ h5]
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · have :=
        ((min_le_right (1 / 8 : ℝ) _).trans ((min_le_right _ _).trans (min_le_left _ _)) :
          min (1 / 8) (min ((a₄ - a₃) / (8 * a₃)) (min ((a₃ - a₂) / a₃) (ε / (2 * a₃)))) ≤
            (a₃ - a₂) / a₃)
      rwa [le_div_iff₀ h3] at this
    · have :=
        ((min_le_right (1 / 8 : ℝ) _).trans ((min_le_right _ _).trans (min_le_right _ _)) :
          min (1 / 8) (min ((a₄ - a₃) / (8 * a₃)) (min ((a₃ - a₂) / a₃) (ε / (2 * a₃)))) ≤
            ε / (2 * a₃))
      rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨η * a₄ ^ 2 / 2, by positivity, fun P hP hP0 hPb => ?_⟩
  have ho :=
    ball_mem_nhds (0 : ℂ)
      (h4.trans g2)
        -- the quotient `(P t - P 0) / t² - 1`
  set E : ℂ → ℂ := fun t => P t - P 0 - t ^ 2 with hE
  have hEd : DifferentiableOn ℂ E (ball 0 a₁) := (hP.sub_const _).sub (by fun_prop)
  have hE0 : E 0 = 0 := by simp [hE]
  have hE1 : deriv E 0 = 0 :=
    by
    have h5 :=
      ((hP.differentiableAt ho).hasDerivAt.sub_const (P 0)).sub (hasDerivAt_pow 2 (0 : ℂ))
    rw [show E = _ from rfl]
    refine h5.deriv.trans ?_
    rw [hP0]; simp
  set u := dslope (dslope E 0) 0 with hu
  have hud : DifferentiableOn ℂ u (ball 0 a₁) :=
    (Complex.differentiableOn_dslope ho).2 ((Complex.differentiableOn_dslope ho).2 hEd)
  have hut : ∀ t, u t * t ^ 2 = E t := fun t =>
    by
    have e1 : ∀ t, t * dslope E 0 t = E t := fun t => by
      have hdslope := sub_smul_dslope E 0 t
      rwa [sub_zero, smul_eq_mul, hE0, sub_zero] at hdslope
    have e2 : t * u t = dslope E 0 t :=
      by
      have := sub_smul_dslope (dslope E 0) 0 t
      rwa [sub_zero, smul_eq_mul, dslope_same, hE1, sub_zero] at this
    rw [← e1 t, ← e2]; ring
  have hub : ∀ t ∈ closedBall (0 : ℂ) a₄, ‖u t‖ ≤ η := fun t ht =>
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) a₄) isBounded_ball
        ((hud.mono (closedBall_subset_ball g2)).diffContOnCl_ball subset_rfl)
        (fun z hz => ?_) (by rwa [closure_ball _ h4.ne'])
    rw [frontier_ball _ h4.ne', mem_sphere_zero_iff_norm] at hz
    have h5 := congrArg norm (hut z)
    rw [norm_mul, norm_pow, hz] at h5
    have h6 : ‖E z‖ ≤ η * a₄ ^ 2 :=
      by
      have e : E z = (P z - z ^ 2) - (P 0 - 0 ^ 2) := by simp only [hE]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have i1 : ‖P z - z ^ 2‖ ≤ η * a₄ ^ 2 / 2 :=
        hPb z (mem_ball_zero_iff.2 (hz.trans_lt g2))
      have i2 : ‖P 0 - 0 ^ 2‖ ≤ η * a₄ ^ 2 / 2 := hPb 0 (mem_ball_self (h4.trans g2))
      exact (add_le_add i1 i2).trans (le_of_eq (by ring))
    rw [← h5] at h6
    exact
      le_of_mul_le_mul_right h6
        (by positivity)
          -- the logarithm
  set g : ℂ → ℂ := fun t => -(1 / 2) * log (1 + u t) with hg
  have hgb : ∀ t ∈ closedBall (0 : ℂ) a₄, ‖g t‖ ≤ η := fun t ht =>
    by
    have h5 := hub t ht
    have h6 := norm_log_one_add_half_le_self (z := u t) (by linarith)
    have h7 : ‖g t‖ = 1 / 2 * ‖log (1 + u t)‖ := by simp only [hg]; rw [norm_mul]; norm_num
    rw [h7]; linarith [norm_nonneg (u t)]
  have hsl : ∀ t ∈ closedBall (0 : ℂ) a₄, 1 + u t ∈ slitPlane := fun t ht =>
    mem_slitPlane_of_norm_lt_one (by linarith [hub t ht])
  have hgd : DifferentiableOn ℂ g (closedBall 0 a₄) :=
    ((((hud.mono (closedBall_subset_ball g2)).const_add 1)).clog hsl).const_mul _
  have h34 : closedBall (0 : ℂ) a₃ ⊆ ball 0 a₄ := closedBall_subset_ball g4
  obtain ⟨T, T1, T2, T3⟩ :=
    Cusp.exists_inv_mul_exp (g := g) (ρ := a₃) (G := η / (a₄ - a₃)) (κ := 0) (η := η) h3
      (hgd.mono ((ball_subset_closedBall.trans h34).trans ball_subset_closedBall))
      (fun t ht =>
        by
        have h5 : closedBall t (a₄ - a₃) ⊆ closedBall 0 a₄ :=
          closedBall_subset_closedBall'
            (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.1 ht])
        refine ⟨by
            rw [ofReal_zero, sub_zero]
            exact hgb t (h34.trans ball_subset_closedBall (ball_subset_closedBall ht)), ?_⟩
        refine
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
            ((hgd.mono h5).diffContOnCl_ball subset_rfl) fun z hz =>
            hgb z (h5 (sphere_subset_closedBall hz)))
      hη1 hη2
  have hr : ball (0 : ℂ) a₂ ⊆ ball 0 (a₃ * Real.exp (-(0 + η))) :=
    ball_subset_ball (by have := Real.add_one_le_exp (-(0 + η)); nlinarith)
  have hT4 : ∀ w ∈ ball (0 : ℂ) a₂, T w ∈ closedBall (0 : ℂ) a₄ := fun w hw =>
    ball_subset_closedBall (h34 (ball_subset_closedBall (T2 (hr hw))))
  refine
    ⟨T, T1.mono hr, fun x hx y hy e => ?_, fun w hw => closedBall_subset_ball g2 (hT4 w hw),
      ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [← T3 x (hr hx), ← T3 y (hr hy), e]
  · exact (mul_eq_zero.1 (T3 0 (hr (mem_ball_self h2)))).resolve_right (exp_ne_zero _)
  · have h5 := T3 w (hr hw)
    have h6 : exp (-g (T w)) ^ 2 = 1 + u (T w) := by
      have he : ((2 : ℕ) : ℂ) * -g (T w) = log (1 + u (T w)) := by
        simp only [hg]
        push_cast
        ring
      rw [← Complex.exp_natCast_mul, he, exp_log (slitPlane_ne_zero (hsl _ (hT4 w hw)))]
    have h7 := hut (T w)
    have h8 : w ^ 2 = T w ^ 2 * (1 + u (T w)) := by rw [← h6, ← mul_pow, h5]
    rw [h8]
    simp only [hE] at h7
    linear_combination -h7
  · have h5 := T3 w (hr hw)
    have h6 := hgb _ (hT4 w hw)
    have h7 := norm_exp_sub_one_le (x := -g (T w)) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h7
    have h8 : T w - w = -(T w * (exp (-g (T w)) - 1)) := by rw [mul_sub, h5]; ring
    rw [h8, norm_neg, norm_mul]
    refine le_trans ?_ hη4
    exact
      mul_le_mul (mem_ball_zero_iff.1 (T2 (hr hw))).le (h7.trans (by linarith))
        (norm_nonneg _) h3.le

/-! ## 2. The filled Julia set and the class in the coordinate -/

section
variable {g ψ φ χ p : ℂ → ℂ} {W X : Set ℂ} {c₀ : ℂ} {R ρ K : ℝ}

/-- the coordinate form of a quadratic-like map -/
structure Co (g ψ φ χ p : ℂ → ℂ) (W X : Set ℂ) (R ρ : ℝ) : Prop where
  ql : QL g W X
  src : Unif ψ W 0
  tgt : Unif φ X (g 0)
  dyn : ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)
  dχ : DifferentiableOn ℂ χ X
  mχ : MapsTo χ X (ball 0 1)
  left : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w
  right : ∀ z ∈ X, φ (χ z) = z
  eq : ∀ w ∈ ball (0 : ℂ) 1, χ (ψ w) = p w
  pair : Pair p R ρ

namespace Co

lemma mψ (S : Co g ψ φ χ p W X R ρ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ψ w ∈ W := by
  rw [← S.src.image]; exact mem_image_of_mem ψ hw

lemma φp (S : Co g ψ φ χ p W X R ρ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : φ (p w) = ψ w := by
  rw [← S.eq w hw]; exact S.right _ (S.ql.subset (S.mψ hw))

lemma pm (S : Co g ψ φ χ p W X R ρ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    p w ∈ ball (0 : ℂ) 1 := by rw [← S.eq w hw]; exact S.mχ (S.ql.subset (S.mψ hw))

/-- the filled Julia set in the coordinate -/
lemma kf (S : Co g ψ φ χ p W X R ρ) : χ '' Kf g W = Kp p ∧ Kf g W ⊆ ψ '' Dk ρ :=
  by
  have h1 :
    ∀ z ∈ Kf g W,
      ∃ w : ℕ → ℂ,
        (∀ i, w i ∈ ball (0 : ℂ) 1 ∧ p (w (i + 1)) = w i ^ 2) ∧ ψ (w 0) = z :=
    fun z hz =>
    by
    have h2 : ∀ n, ∃ w ∈ ball (0 : ℂ) 1, ψ w = g^[n] z := fun n => by
      have := hz n; rwa [← S.src.image] at this
    choose w hw hw' using h2
    refine ⟨w, fun i => ⟨hw i, ?_⟩, hw' 0⟩
    have h3 : φ (w i ^ 2) = φ (p (w (i + 1))) := by
      rw [← S.dyn _ (hw i), S.φp (hw _), hw', hw', Function.iterate_succ_apply']
    exact (S.tgt.inj (HC.sq_mem_ball (hw i)) (S.pm (hw _)) h3).symm
  refine ⟨?_, fun z hz => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h1 z hz
      exact ⟨w, hw, (S.eq _ (hw 0).1).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ψ (w 0), fun n => ?_, S.eq _ (hw 0).1⟩
      have h2 : g^[n] (ψ (w 0)) = ψ (w n) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, S.dyn _ (hw n).1, ← (hw n).2,
            S.φp (hw _).1]
      change g^[n] (ψ (w 0)) ∈ W
      rw [h2]; exact S.mψ (hw n).1
  · obtain ⟨w, hw, rfl⟩ := h1 z hz
    exact mem_image_of_mem ψ (S.pair.dkc (hw 1).1 (hw 0).2)

lemma zero (S : Co g ψ φ χ p W X R ρ) (h0 : 0 ∈ Kf g W) : p 0 ∈ Kp p := by
  rw [← S.kf.1]
  exact ⟨0, h0, by rw [← S.eq 0 (mem_ball_self one_pos), S.src.zero]⟩

/-- **a conjugacy of the pair gives the class** -/
theorem cls (S : Co g ψ φ χ p W X R ρ) (h0 : 0 ∈ Kf g W) {h : ℂ ≃ₜ ℂ} {y : ℂ} (hy : y ∈ M)
    (C : Cj p ρ K h y) (L : Hl p h) : Cls y g W :=
  by
  obtain ⟨hK, hKN⟩ := S.kf
  have hXo : IsOpen X := HC.isOpen_unif S.tgt
  have hχi : InjOn χ X := fun a ha b hb e => by rw [← S.right a ha, ← S.right b hb, e]
  have hDb : Dk ρ ⊆ ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (S.pair.dk hw)
  set N := ψ '' Dk ρ with hN
  have hNo : IsOpen N :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_Dk
      (S.src.diff.continuousOn.mono hDb) (S.src.inj.mono hDb) rfl
  have hNX : N ⊆ X := by rintro _ ⟨w, hw, rfl⟩; exact S.ql.subset (S.mψ (hDb hw))
  have hhK : (fun z => h (χ z)) '' Kf g W = FJ y := by rw [← C.img, ← hK, image_image]
  have hKX : Kf g W ⊆ X := hKN.trans hNX
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric C.qc.1 C.qc
  obtain ⟨H, hH⟩ := mqc_global hb
  obtain ⟨H', hM⟩ := comp hH (of_hol hNo (S.dχ.mono hNX) (hχi.mono hNX)) (mapsTo_univ _ _)
  have hdχ : ∀ z ∈ X, HasDerivAt χ (deriv χ z) z ∧ deriv χ z ≠ 0 := fun z hz' =>
    ⟨(S.dχ.differentiableAt (hXo.mem_nhds hz')).hasDerivAt,
      Koebe.deriv_ne_zero_of_injOn hXo S.dχ hχi hz'⟩
  have hae : ∀ {P : ℂ → Prop}, (∀ᵐ w, P w) → ∀ᵐ z, z ∈ X → P (χ z) := fun {P} hP =>
    by
    have h1 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((S.tgt.diff.restrictScalars ℝ).mono (inter_subset_right (s := {w | ¬P w})))
        (measure_mono_null inter_subset_left (ae_iff.1 hP))
    refine measure_mono_null ?_ h1
    intro z hz
    obtain ⟨hzV, hz⟩ := Classical.not_imp.1 hz
    exact ⟨χ z, ⟨hz, S.mχ hzV⟩, S.right z hzV⟩
  have hcon : IsConnected (Kf g W) :=
    by
    have h1 : Kf g W = φ '' (h.symm '' FJ y) :=
      by
      rw [← C.img, image_image h.symm]
      simp only [h.symm_apply_apply, image_id']
      rw [← hK, image_image]
      exact ((image_congr fun z hz => S.right z (hKX hz)).trans (image_id' _)).symm
    have h2 : h.symm '' FJ y ⊆ ball 0 1 :=
      by
      rw [← C.img, image_image]
      simp only [h.symm_apply_apply, image_id']
      rw [← hK]; rintro _ ⟨z, hz, rfl⟩; exact S.mχ (hKX hz)
    refine ⟨⟨0, h0⟩, ?_⟩
    rw [h1]
    have h3 : IsPreconnected (FJ y) :=
      by
      have h4 : (0 : ℂ) ∈ FJ y := hy
      rw [FJ_eq] at h4 ⊢; exact McL.K_conn h4
    exact
      (h3.image _ h.symm.continuous.continuousOn).image _ (S.tgt.diff.continuousOn.mono h2)
  refine
    ⟨h0, hcon, N, fun z => h (χ z), H', hNo, hKN, hM.cont, hM.inj, hM.met, ?_,
      fun z hz' _ => ?_, hhK, ?_⟩
  · rw [ae_restrict_iff' hNo.measurableSet]
    filter_upwards [hae (ae_det C.qc)] with z h1 hz'
    obtain ⟨h2, h3⟩ := h1 (hNX hz')
    obtain ⟨h4, h5⟩ := hdχ z (hNX hz')
    obtain ⟨t1, -, t3⟩ := RingD.fderiv_hol h4
    rw [show fderiv ℝ (fun z => h (χ z)) z = _ from
        (h2.hasFDerivAt.comp z t1.hasFDerivAt).fderiv,
      det_comp, t3]
    have := norm_pos_iff.2 h5
    positivity
  · obtain ⟨w, hw, rfl⟩ := hz'
    change h (χ (g (ψ w))) = f y (h (χ (ψ w)))
    rw [S.dyn w (hDb hw), S.left _ (HC.sq_mem_ball (hDb hw)), S.eq w (hDb hw), C.dyn w hw]
  · rw [ae_restrict_iff' S.ql.isCompact_Kf.measurableSet]
    filter_upwards [hae L] with z h1 hz'
    have h2 : χ z ∈ Kp p := by rw [← hK]; exact mem_image_of_mem χ hz'
    exact (h1 (hKX hz') h2).comp z (hdχ z (hKX hz')).1.differentiableAt

end Co

/-! ## 3. The restriction -/

/-- **the restriction of a quadratic-like map in the coordinate `χ` of the disk `V`** -/
theorem res {V V' : Set ℂ} {s : ℂ → ℂ} {v : ℂ} {a a₁ a₂ r₀ δ : ℝ} (hψ : Unif ψ V' 0)
    (hφ : Unif φ V c₀) (hV : V' ⊆ V) (c1 : DifferentiableOn ℂ χ V) (c3 : ∀ w ∈ ball (0 : ℂ) 1,
    χ (φ w) = w) (c4 : ∀ z ∈ V, φ (χ z) = z)
    (hr : ∀ t ∈ ball (0 : ℂ) 1, ‖χ (ψ t)‖ ≤ r₀) (ha : 0 < a) (ha2 : a < a₂) (ha1 : a₁ < 1)
        (hρ : ρ < 1) (hδ : r₀ + δ ≤ ρ * a ^ 2) (hδ1 : a ^ 2 + δ ≤ 1)
    (hg : ∀ t ∈ ball (0 : ℂ) a₁, g (ψ t) ∈ V) (s1 : DifferentiableOn ℂ s (ball 0 a₂))
        (s2 : InjOn s (ball 0 a₂)) (s3 : MapsTo s (ball 0 a₂) (ball 0 a₁)) (s4 : s 0 = 0)
        (s5 : ∀ w ∈ ball (0 : ℂ) a₂, χ (g (ψ (s w))) = v + w ^ 2) (hv : ‖v‖ ≤ δ) :
    ∃ ψ' φ' χ' W X, Co g ψ' φ' χ' (fun w => (χ (ψ (s (a * w))) - v) / a ^ 2) W X (a₂ / a)
        ρ ∧ W ⊆ ψ '' ball 0 a₁ := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have han : ∀ w : ℂ, ‖(a : ℂ) * w‖ = a * ‖w‖ := fun w => by rw [norm_mul, norm_real,
      Real.norm_of_nonneg ha.le]
  have m1 : MapsTo (fun w : ℂ => (a : ℂ) * w) (ball 0 (a₂ / a)) (ball 0 a₂) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [han]; rwa [lt_div_iff₀' ha] at hw
  have m1' : MapsTo (fun w : ℂ => (a : ℂ) * w) (closedBall 0 1) (ball 0 a₂) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff, han]; nlinarith
  have hR : 1 < a₂ / a := by rwa [one_lt_div ha]
  have m2 : ball (0 : ℂ) a₁ ⊆ ball 0 1 := ball_subset_ball ha1.le
  have mψ : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ V' := fun t ht => by
    rw [← hψ.image]
    exact mem_image_of_mem ψ ht
  have mφ : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ V := fun t ht => by
    rw [← hφ.image]
    exact mem_image_of_mem φ ht
  have hδ0 : 0 ≤ δ := (norm_nonneg v).trans hv
  -- the target disk
  have hb2 : ∀ w ∈ ball (0 : ℂ) 1, v + a ^ 2 * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ha.le]
    nlinarith [sq_pos_of_pos ha]
  have hk1 : DifferentiableOn ℂ (fun w : ℂ => ψ (s (a * w))) (ball 0 (a₂ / a)) :=
      hψ.diff.comp (s1.comp (by fun_prop) m1) fun w hw => m2 (s3 (m1 hw))
  have hk2 : InjOn (fun w : ℂ => ψ (s (a * w))) (ball 0 (a₂ / a)) := fun x hx y hy e =>
      mul_left_cancel₀ hac (s2 (m1 hx) (m1 hy) (hψ.inj (m2 (s3 (m1 hx))) (m2 (s3 (m1 hy))) e))
  have hkV : ∀ w ∈ ball (0 : ℂ) (a₂ / a), ψ (s (a * w)) ∈ V := fun w hw => hV (mψ _ (m2 (s3 (m1
      hw))))
  have hχi : InjOn χ V := fun a ha b hb e => by rw [← c4 a ha, ← c4 b hb, e]
  have hkb : ∀ w ∈ ball (0 : ℂ) (a₂ / a), ‖(χ (ψ (s (a * w))) - v) / a ^ 2‖ ≤ ρ := fun w hw => by
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ (by positivity)]
    exact (norm_sub_le _ _).trans (by linarith [hr _ (m2 (s3 (m1 hw)))])
  have hP : Pair (fun w => (χ (ψ (s (a * w))) - v) / a ^ 2) (a₂ / a) ρ := by
    refine ⟨hR, hρ, ((c1.comp hk1 hkV).sub_const v).div_const _, fun x hx y hy e => ?_, hkb⟩
    have e1 : χ (ψ (s (a * x))) = χ (ψ (s (a * y))) := sub_left_injective ((div_left_inj₀
        (pow_ne_zero 2 hac)).1 e)
    exact hk2 hx hy (hχi (hkV x hx) (hkV y hy) e1)
  have h1R : closedBall (0 : ℂ) 1 ⊆ ball 0 (a₂ / a) := closedBall_subset_ball hR
  have h1b : ball (0 : ℂ) 1 ⊆ ball 0 (a₂ / a) := ball_subset_closedBall.trans h1R
  have hg0 : g 0 = φ v := by
    have h1 := s5 0 (mem_ball_self (ha.trans ha2))
    have h2 := hg _ (s3 (mem_ball_self (ha.trans ha2)))
    rw [s4, hψ.zero] at h1 h2
    rw [← c4 _ h2, h1]; congr 1; ring
  have hdy : ∀ t ∈ ball (0 : ℂ) 1, g (ψ (s (a * t))) = φ (v + a ^ 2 * t ^ 2) := fun t ht => by
    rw [← c4 _ (hg _ (s3 (m1 (h1b ht)))), s5 _ (m1 (h1b ht))]; congr 1; ring
  have huW : Unif (fun w : ℂ => ψ (s (a * w))) ((fun w : ℂ => ψ (s (a * w))) '' ball 0 1) 0 :=
      ⟨hk1.mono h1b, hk2.mono h1b, rfl, by simp only [mul_zero, s4, hψ.zero]⟩
  have huX : Unif (fun w : ℂ => φ (v + a ^ 2 * w)) ((fun w : ℂ => φ (v + a ^ 2 * w)) '' ball 0 1)
      (g 0) :=
    ⟨hφ.diff.comp (by fun_prop) hb2, fun x hx y hy e => mul_left_cancel₀ (pow_ne_zero 2 hac)
        (add_left_cancel (hφ.inj (hb2 x hx) (hb2 y hy) e)), rfl, by simp only [mul_zero, add_zero,
        hg0]⟩
  -- the points of the closed source are in the target
  have hcl : (fun w : ℂ => ψ (s (a * w))) '' closedBall 0 1 ⊆ (fun w : ℂ => φ (v + a ^ 2 * w))
      '' ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(χ (ψ (s (a * w))) - v) / a ^ 2, mem_ball_zero_iff.2 ((hkb w (h1R hw)).trans_lt hρ), ?_⟩
    change φ (v + a ^ 2 * ((χ (ψ (s (a * w))) - v) / a ^ 2)) = ψ (s (a * w))
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hac), add_sub_cancel, c4 _ (hkV w (h1R hw))]
  have hcc : IsCompact ((fun w : ℂ => ψ (s (a * w))) '' closedBall 0 1) := (isCompact_closedBall _
      _).image_of_continuousOn (hk1.continuousOn.mono h1R)
  have hcs : closure ((fun w : ℂ => ψ (s (a * w))) '' ball 0 1) ⊆ (fun w : ℂ => ψ (s (a * w)))
      '' closedBall 0 1 := closure_minimal (image_mono ball_subset_closedBall) hcc.isClosed
  have hXV : (fun w : ℂ => φ (v + a ^ 2 * w)) '' ball 0 1 ⊆ V :=
      by rintro _ ⟨w, hw, rfl⟩; exact mφ _ (hb2 w hw)
  refine ⟨_, _, fun z => (χ z - v) / a ^ 2, _, _, ⟨⟨⟨_, _, huW, huX, fun t ht => hdy t ht⟩,
      hcc.of_isClosed_subset isClosed_closure hcs, hcs.trans hcl⟩, huW, huX, fun t ht => hdy t ht,
      ((c1.mono hXV).sub_const v).div_const _, ?_, ?_, ?_, fun w _ => rfl, hP⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    change (χ (φ (v + a ^ 2 * w)) - v) / a ^ 2 ∈ ball (0 : ℂ) 1
    rwa [c3 _ (hb2 w hw), add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 hac)]
  · intro w hw
    rw [c3 _ (hb2 w hw), add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 hac)]
  · intro z hz
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hac), add_sub_cancel, c4 _ (hXV hz)]
  · rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem ψ (s3 (m1 (h1b hw)))

end

/-! ## 4. Sequences -/

/-- one choice for all `ε` -/
lemma pick {α : Type*} [Nonempty α] {G : ℕ → α → Prop} {d : α → ℝ → Prop}
    (hd : ∀ q e e', e ≤ e' → d q e → d q e')
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ q, G n q ∧ d q ε) :
    ∃ q : ℕ → α, (∀ᶠ n in atTop, G n (q n)) ∧ ∀ ε > 0, ∀ᶠ n in atTop, d (q n) ε :=
  by
  set A : ℕ → Set ℝ := fun n => {e | 0 < e ∧ ∃ q, G n q ∧ d q e} with hA
  have hb : ∀ n, BddBelow (A n) := fun n => ⟨0, fun e he => he.1.le⟩
  have h1 : ∀ n, ∃ q, (A n).Nonempty → G n q ∧ d q (sInf (A n) + 1 / (n + 1)) := fun n =>
    by
    by_cases hn : (A n).Nonempty
    · obtain ⟨e, ⟨-, q, h2, h3⟩, h4⟩ :=
        exists_lt_of_csInf_lt hn
          (lt_add_of_pos_right (sInf (A n)) (by positivity : (0 : ℝ) < 1 / (n + 1)))
      exact ⟨q, fun _ => ⟨h2, hd _ _ _ h4.le h3⟩⟩
    · exact ⟨Classical.arbitrary α, fun h => absurd h hn⟩
  choose q hq using h1
  refine ⟨q, (h 1 one_pos).mono fun n hn => (hq n ⟨1, one_pos, hn⟩).1, fun ε hε => ?_⟩
  filter_upwards [h (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)] with n h2 h3
  have h4 : ε / 2 ∈ A n := ⟨half_pos hε, h2⟩
  have h5 := csInf_le (hb n) h4
  exact hd _ _ _ (by linarith) (hq n ⟨_, h4⟩).2

/-- the critical point of a quadratic-like map -/
lemma deriv_ql {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) : deriv g 0 = 0 :=
  by
  have hd := h.diff
  have hU := h.isOpen
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn := isOpen_ball.mem_nhds h0
  have h4 : (0 : ℂ) ∈ U := HC.mem_unif h1
  have a1 := (h1.diff.differentiableAt hn).hasDerivAt
  have a2 : HasDerivAt g (deriv g 0) (ψ 0) := by rw [h1.zero]; exact (hd.differentiableAt
      (hU.mem_nhds h4)).hasDerivAt
  have a3 : HasDerivAt φ (deriv φ 0) ((0 : ℂ) ^ 2) := by
    rw [zero_pow two_ne_zero]
    exact (h2.diff.differentiableAt hn).hasDerivAt
  have a4 :=
    (a2.comp (0 : ℂ) a1).unique
      ((HasDerivAt.comp (h := fun s : ℂ => s ^ 2) (0 : ℂ) a3
            (hasDerivAt_pow 2 (0 : ℂ))).congr_of_eventuallyEq
        (by filter_upwards [hn] with t ht using h3 t ht))
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero] at a4
  exact
    (mul_eq_zero.1 a4).resolve_right
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball h1.diff h1.inj h0)

/-- the class depends on the filled Julia set only -/
lemma cls_res {g : ℂ → ℂ} {U V W X : Set ℂ} {y : ℂ} (h : QL g U V) (h' : QL g W X)
    (hs : W ⊆ U) : (0 ∈ Kf g U → 0 ∈ Kf g W) ∧ (Cls y g W → Cls y g U) :=
  by
  have e := McM.mcm511 g U V W X h h' hs
  exact ⟨fun h => by rwa [e], fun h => by rw [Cls] at h ⊢; rwa [e] at h⟩

/-- the data of the limit map: the coordinate `χ` of its target, and the radii -/
structure Bs (g₀ ψ φ χ : ℂ → ℂ) (V' V : Set ℂ) (c₀ : ℂ) (r₀ a a₁ a₂ ρ δ₀ : ℝ) : Prop where
  src : Unif ψ V' 0
  tgt : Unif φ V c₀
  sub : V' ⊆ V
  dχ : DifferentiableOn ℂ χ V
  left : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w
  right : ∀ z ∈ V, φ (χ z) = z
  bd : ∀ t ∈ ball (0 : ℂ) 1, ‖χ (ψ t)‖ ≤ r₀
  ha : 0 < a
  a2 : a < a₂
  a21 : a₂ < a₁
  a1 : a₁ < 1
  hρ : ρ < 1
  pos : 0 < δ₀
  e1 : r₀ + δ₀ ≤ ρ * a ^ 2
  e2 : a ^ 2 + δ₀ ≤ 1
  dyn : ∀ t ∈ ball (0 : ℂ) 1, g₀ (ψ t) ∈ V ∧ χ (g₀ (ψ t)) = t ^ 2

/-- a uniform estimate near a compact subset of an open set -/
lemma unif_near {χ : ℂ → ℂ} {V C : Set ℂ} (hV : IsOpen V) (hχ : ContinuousOn χ V)
    (hC : IsCompact C) (hCV : C ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x ∈ C, ∀ x', dist x x' < ε → x' ∈ V ∧ ‖χ x' - χ x‖ ≤ δ :=
  by
  obtain ⟨ε₀, f1, f2⟩ := hC.exists_thickening_subset_open hV hCV
  obtain ⟨ε₂, i5, i6⟩ :=
    Metric.mem_uniformity_dist.1
      (hC.uniformContinuousAt_of_continuousAt χ
        (fun z hz => hχ.continuousAt (hV.mem_nhds (hCV hz)))
        (Metric.dist_mem_uniformity hδ))
  refine
    ⟨min ε₀ ε₂, lt_min f1 i5, fun x hx x' h =>
      ⟨f2
          (Metric.mem_thickening_iff.2
            ⟨x, hx, by rw [dist_comm]; exact h.trans_le (min_le_left _ _)⟩),
        ?_⟩⟩
  have m3 := i6 (h.trans_le (min_le_right _ _)) hx
  simp only [mem_ofPred_eq] at m3
  rw [dist_comm, dist_eq_norm] at m3
  exact m3.le

/-- one map near the limit map -/
lemma near1 {g g₀ ψ φ χ : ℂ → ℂ} {U' U V' V : Set ℂ} {c₀ : ℂ} {r₀ a a₁ a₂ ρ δ₀ : ℝ}
    (B : Bs g₀ ψ φ χ V' V c₀ r₀ a a₁ a₂ ρ δ₀) (hQ : QL g U' U) {ε ε₁ δ δ₁ : ℝ}
    (i2 :
      ∀ x ∈ closedBall (0 : ℂ) a₁,
        ∀ y ∈ closedBall (0 : ℂ) a₁,
          dist x y < ε₁ → dist (χ (ψ x)) (χ (ψ y)) < ε * a ^ 2 / 2)
    (i1 : 0 < ε₁)
    (i4 :
      ∀ P : ℂ → ℂ,
        DifferentiableOn ℂ P (ball 0 a₁) →
          deriv P 0 = 0 →
            (∀ t ∈ ball (0 : ℂ) a₁, ‖P t - t ^ 2‖ ≤ δ₁) →
              ∃ s : ℂ → ℂ,
                DifferentiableOn ℂ s (ball 0 a₂) ∧
                  InjOn s (ball 0 a₂) ∧
                    MapsTo s (ball 0 a₂) (ball 0 a₁) ∧
                      s 0 = 0 ∧
                        (∀ w ∈ ball (0 : ℂ) a₂, P (s w) = P 0 + w ^ 2) ∧
                          ∀ w ∈ ball (0 : ℂ) a₂, ‖s w - w‖ ≤ ε₁ / 2)
    (j1 : δ ≤ δ₁) (j2 : δ ≤ δ₀) (j3 : δ ≤ ε * a ^ 2 / 2) (n1 : ψ '' closedBall 0 a₁ ⊆ U')
    (l1 : ∀ t ∈ closedBall (0 : ℂ) a₁, g (ψ t) ∈ V ∧ ‖χ (g (ψ t)) - t ^ 2‖ ≤ δ) :
    ∃ q : ℂ → ℂ,
      (∃ ψ' φ' χ' W X, Co g ψ' φ' χ' q W X (a₂ / a) ρ ∧ W ⊆ U') ∧
        ∀ w ∈ ball (0 : ℂ) (a₂ / a), ‖q w - (χ (ψ (id (a * w))) - 0) / a ^ 2‖ ≤ ε :=
  by
  have ha := B.ha; have b3 := B.a2; have b4 := B.a21; have b2 := B.a1
  have e1 := B.e1; have e2 := B.e2
  have hVo : IsOpen V := HC.isOpen_unif B.tgt
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha2 : 0 < a ^ 2 := by positivity
  have b12 : ball (0 : ℂ) a₂ ⊆ ball 0 a₁ := ball_subset_ball b4.le
  have b1D : closedBall (0 : ℂ) a₁ ⊆ ball 0 1 := closedBall_subset_ball b2
  set P : ℂ → ℂ := fun t => χ (g (ψ t)) with hP
  have hbb : ball (0 : ℂ) a₁ ⊆ closedBall 0 a₁ := ball_subset_closedBall
  have mU : ∀ t ∈ ball (0 : ℂ) a₁, ψ t ∈ U' := fun t ht => n1 (mem_image_of_mem ψ (hbb ht))
  have hPd : DifferentiableOn ℂ P (ball 0 a₁) :=
    B.dχ.comp (hQ.diff.comp (B.src.diff.mono (hbb.trans b1D)) mU) fun t ht =>
      (l1 t (hbb ht)).1
  have h0a : (0 : ℂ) ∈ ball (0 : ℂ) a₁ := mem_ball_self (ha.trans (b3.trans b4))
  have hP0 : deriv P 0 = 0 :=
    by
    have o1 := (B.src.diff.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
    have o2 : HasDerivAt g (deriv g (ψ 0)) (ψ 0) :=
      (hQ.diff.differentiableAt (hQ.isOpen.mem_nhds (mU 0 h0a))).hasDerivAt
    have o3 := (B.dχ.differentiableAt (hVo.mem_nhds (l1 0 (hbb h0a)).1)).hasDerivAt
    have o4 := (o3.comp (0 : ℂ) (o2.comp (0 : ℂ) o1)).deriv
    rw [B.src.zero, deriv_ql hQ, zero_mul, mul_zero] at o4
    exact o4
  obtain ⟨s, s1, s2, s3, s4, s5, s6⟩ := i4 P hPd hP0 fun t ht => (l1 t (hbb ht)).2.trans j1
  have hv : ‖P 0‖ ≤ δ := by have := (l1 0 (hbb h0a)).2; rwa [zero_pow two_ne_zero, sub_zero] at this
  obtain ⟨ψ', φ', χ', W, X, S, hW⟩ :=
    res (g := g) (ψ := ψ) (φ := φ) (χ := χ) (V := V) (V' := V') (s := s) (v := P 0) (ρ := ρ)
      (δ := δ) B.src B.tgt B.sub B.dχ B.left B.right B.bd ha b3 b2 B.hρ (by linarith)
      (by linarith) (fun t ht => (l1 t (hbb ht)).1) s1 s2 s3 s4 s5 hv
  refine
    ⟨_, ⟨ψ', φ', χ', W, X, S, hW.trans (by rintro _ ⟨t, ht, rfl⟩; exact mU t ht)⟩,
      fun w hw => ?_⟩
  have hw' : (a : ℂ) * w ∈ ball (0 : ℂ) a₂ := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]; rwa [lt_div_iff₀' ha] at hw
  have u1 :=
    i2 _ (hbb (s3 hw')) _ (hbb (b12 hw'))
      (by rw [dist_eq_norm]; exact (s6 _ hw').trans_lt (by linarith))
  rw [dist_eq_norm] at u1
  have u2 :
    (χ (ψ (s (a * w))) - P 0) / a ^ 2 - (χ (ψ (id (a * w))) - 0) / a ^ 2 =
      ((χ (ψ (s (a * w))) - χ (ψ (a * w))) - P 0) / a ^ 2 :=
    by simp only [id]; ring
  rw [u2, norm_div, norm_pow, norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ ha2]
  exact (norm_sub_le _ _).trans (by linarith)

/-- the maps near the limit map -/
lemma near {g : ℕ → ℂ → ℂ} {g₀ ψ φ χ : ℂ → ℂ} {U' U : ℕ → Set ℂ} {V' V : Set ℂ} {c₀ : ℂ}
    {r₀ a a₁ a₂ ρ δ₀ : ℝ} (B : Bs g₀ ψ φ χ V' V c₀ r₀ a a₁ a₂ ρ δ₀)
    (hQ : ∀ n, QL (g n) (U' n) (U n)) (hQ₀ : QL g₀ V' V)
    (hC :
      ∀ C ⊆ V', IsCompact C → (∀ᶠ n in atTop, C ⊆ U' n) ∧ TendstoUniformlyOn g g₀ atTop C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ q : ℂ → ℂ,
        (∃ ψ' φ' χ' W X, Co (g n) ψ' φ' χ' q W X (a₂ / a) ρ ∧ W ⊆ U' n) ∧
          ∀ w ∈ ball (0 : ℂ) (a₂ / a), ‖q w - (χ (ψ (id (a * w))) - 0) / a ^ 2‖ ≤ ε :=
  by
  have ha := B.ha
  have b1D : closedBall (0 : ℂ) a₁ ⊆ ball 0 1 := closedBall_subset_ball B.a1
  have mψ : MapsTo ψ (ball 0 1) V' := fun w hw => by
    rw [← B.src.image]
    exact mem_image_of_mem ψ hw
  have hCc : IsCompact (ψ '' closedBall 0 a₁) :=
    (isCompact_closedBall _ _).image_of_continuousOn (B.src.diff.continuousOn.mono b1D)
  have hCV : ψ '' closedBall 0 a₁ ⊆ V' := by rintro _ ⟨t, ht, rfl⟩; exact mψ (b1D ht)
  obtain ⟨hC1, hC2⟩ := hC _ hCV hCc
  have hk : ContinuousOn (fun t => χ (ψ t)) (closedBall 0 a₁) :=
    (B.dχ.continuousOn.comp B.src.diff.continuousOn fun t ht => B.sub (mψ ht)).mono b1D
  obtain ⟨ε₁, i1, i2⟩ :=
    Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hk) (ε * a ^ 2 / 2)
      (by positivity)
  obtain ⟨δ₁, i3, i4⟩ := root (ha.trans B.a2) B.a21 (half_pos i1)
  obtain ⟨δ, j0, j1, j2, j3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₀ ∧ δ ≤ ε * a ^ 2 / 2 :=
    ⟨min δ₁ (min δ₀ (ε * a ^ 2 / 2)), lt_min i3 (lt_min B.pos (by positivity)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε₂, i5, i6⟩ :=
    unif_near (HC.isOpen_unif B.tgt) B.dχ.continuousOn
      (hCc.image_of_continuousOn (hQ₀.diff.continuousOn.mono hCV))
      (by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact (B.dyn t (b1D ht)).1) j0
  filter_upwards [hC1, Metric.tendstoUniformlyOn_iff.1 hC2 ε₂ i5] with n n1 n2
  refine near1 B (hQ n) i2 i1 i4 j1 j2 j3 n1 fun t ht => ?_
  have m2 :=
    i6 _ (mem_image_of_mem g₀ (mem_image_of_mem ψ ht)) _ (n2 _ (mem_image_of_mem ψ ht))
  rwa [(B.dyn t (b1D ht)).2] at m2

/-- **Lemma Z: quadratic-like maps that converge are pairs that converge** -/
theorem pairs {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {U' U : ℕ → Set ℂ} {V' V : Set ℂ} (hQ : ∀ n, QL (g n)
    (U' n) (U n)) (h0 : ∀ n, 0 ∈ Kf (g n) (U' n)) (hQ₀ : QL g₀ V' V) (h00 : 0 ∈ Kf g₀ V')
    (hC : ∀ C ⊆ V', IsCompact C → (∀ᶠ n in atTop, C ⊆ U' n) ∧ TendstoUniformlyOn g g₀ atTop C) :
    ∃ (p : ℂ → ℂ) (R ρ : ℝ) (q : ℕ → ℂ → ℂ), Pair p R ρ ∧ p 0 ∈ Kp p ∧ (∀ (y : M) K (h : ℂ ≃ₜ ℂ),
        Cj p ρ K h y → Hl p h → Cls y g₀ V') ∧ Cv q p R ∧
      ∀ᶠ n in atTop, Pair (q n) R ρ ∧ q n 0 ∈ Kp (q n) ∧ ∀ (y : M) K (h : ℂ ≃ₜ ℂ), Cj (q n)
          ρ K h y → Hl (q n) h → Cls y (g n) (U' n) := by
  have hQ₀' := hQ₀
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hUc, hUV⟩ := hQ₀'
  obtain ⟨χ, c1, c2, c3, c4⟩ := h2.exists_inv
  have hVo : IsOpen V := HC.isOpen_unif h2
  have mφ : MapsTo φ (ball 0 1) V := fun w hw => by rw [← h2.image]; exact mem_image_of_mem φ hw
  have mψ : MapsTo ψ (ball 0 1) V' := fun w hw => by rw [← h1.image]; exact mem_image_of_mem ψ hw
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hUV' : V' ⊆ V := subset_closure.trans hUV
  have h0U : (0 : ℂ) ∈ V' := by rw [← h1.zero]; exact mψ h0D
  -- the radii
  obtain ⟨x, hx, hxm⟩ := hUc.exists_isMaxOn ⟨0, subset_closure h0U⟩
      (continuous_norm.comp_continuousOn (c1.continuousOn.mono hUV))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = ‖χ x‖ := ⟨_, rfl⟩
  have hr1 : r₀ < 1 := by rw [hr₀]; exact mem_ball_zero_iff.1 (c2 (hUV hx))
  have hr0 : 0 ≤ r₀ := by rw [hr₀]; exact norm_nonneg _
  have hr : ∀ t ∈ ball (0 : ℂ) 1, ‖χ (ψ t)‖ ≤ r₀ :=
    fun t ht => by rw [hr₀]; exact hxm (subset_closure (mψ ht))
  obtain ⟨a, ha, ha1, har⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ r₀ < a ^ 2 := by
    have h5 : Real.sqrt ((r₀ + 1) / 2) ^ 2 = (r₀ + 1) / 2 := Real.sq_sqrt (by linarith)
    have h6 : 0 < Real.sqrt ((r₀ + 1) / 2) := Real.sqrt_pos.2 (by linarith)
    exact ⟨_, h6, by nlinarith, by linarith⟩
  obtain ⟨a₁, b1, b2⟩ := exists_between ha1
  obtain ⟨a₂, b3, b4⟩ := exists_between b1
  have ha2 : 0 < a ^ 2 := by positivity
  have ha21 : a ^ 2 < 1 := by nlinarith
  obtain ⟨ρ, d1, d2⟩ := exists_between ((div_lt_one ha2).2 har)
  rw [div_lt_iff₀ ha2] at d1
  obtain ⟨δ₀, e0, e1, e2⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ r₀ + δ₀ ≤ ρ * a ^ 2 ∧ a ^ 2 + δ₀ ≤ 1 := by
    refine ⟨min (ρ * a ^ 2 - r₀) (1 - a ^ 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · linarith [min_le_left (ρ * a ^ 2 - r₀) (1 - a ^ 2)]
    · linarith [min_le_right (ρ * a ^ 2 - r₀) (1 - a ^ 2)]
  have b12 : ball (0 : ℂ) a₂ ⊆ ball 0 a₁ := ball_subset_ball b4.le
  have b1D : closedBall (0 : ℂ) a₁ ⊆ ball 0 1 := closedBall_subset_ball b2
  have h3V : ∀ t ∈ ball (0 : ℂ) 1, g₀ (ψ t) ∈ V ∧ χ (g₀ (ψ t)) = t ^ 2 := fun t ht => by
    rw [h3 t ht]; exact ⟨mφ (HC.sq_mem_ball ht), c3 _ (HC.sq_mem_ball ht)⟩
  -- the limit
  obtain ⟨ψ₀, φ₀, χ₀, W₀, X₀, S₀, hW₀⟩ := res (g := g₀) (ψ := ψ) (φ := φ) (χ := χ) (V := V) (V' :=
      V') (s := id) (v := 0) (ρ := ρ) (δ := δ₀) h1 h2 hUV' c1 c3 c4 hr ha b3 b2 d2 e1 e2 (fun t ht
      => (h3V t (b1D (ball_subset_closedBall ht))).1) differentiableOn_id (fun _ _ _ _ e => e)
      b12 rfl
    (fun w hw => by rw [zero_add]; exact (h3V w (b1D (ball_subset_closedBall (b12 hw)))).2)
        (by rw [norm_zero]; exact e0.le)
  have hW₀' : W₀ ⊆ V' := hW₀.trans (by rintro _ ⟨t, ht, rfl⟩; exact mψ (b1D
      (ball_subset_closedBall ht)))
  have k0 := (cls_res (y := 0) hQ₀ S₀.ql hW₀').1 h00
  set p : ℂ → ℂ := fun w => (χ (ψ (id (a * w))) - 0) / a ^ 2 with hp
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∃ q : ℂ → ℂ, (∃ ψ' φ' χ' W X, Co (g n) ψ' φ' χ' q W X (a₂ /
      a) ρ ∧ W ⊆ U' n) ∧ ∀ w ∈ ball (0 : ℂ) (a₂ / a), ‖q w - p w‖ ≤ ε :=
    fun ε hε => near ⟨h1, h2, hUV', c1, c3, c4, hr, ha, b3, b4, b2, d2, e0, e1, e2, h3V⟩
        hQ hQ₀ hC hε
  obtain ⟨q, q1, q2⟩ := pick (α := ℂ → ℂ) (G := fun n q => ∃ ψ' φ' χ' W X, Co (g n)
      ψ' φ' χ' q W X (a₂ / a) ρ ∧ W ⊆ U' n) (d := fun q ε => ∀ w ∈ ball (0 : ℂ) (a₂ / a),
      ‖q w - p w‖ ≤ ε) (fun q e e' h h' w hw => (h' w hw).trans h) key
  refine ⟨p, a₂ / a, ρ, q, S₀.pair, S₀.zero k0, fun y K h C L => (cls_res hQ₀ S₀.ql hW₀').2
      (S₀.cls k0 y.property C L), ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [q2 (ε / 2) (half_pos hε)] with n hn w hw
    rw [dist_comm, dist_eq_norm]; exact (hn w hw).trans_lt (by linarith)
  · filter_upwards [q1] with n hn
    obtain ⟨ψ', φ', χ', W, X, S, hW⟩ := hn
    have k1 := (cls_res (y := 0) (hQ n) S.ql hW).1 (h0 n)
    exact ⟨S.pair, S.zero k1, fun y K h C L => (cls_res (hQ n) S.ql hW).2 (S.cls k1 y.property C L)⟩

end MLC.TnE

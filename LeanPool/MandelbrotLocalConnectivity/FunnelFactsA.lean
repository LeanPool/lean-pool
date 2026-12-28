/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs

/-! ## 1. Orientation -/

@[expose] public section

section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate ContDiff

namespace MLC.FunnelFacts
open MLC.Annul MLC.Harnack MLC.Pseudo MLC.CoverFacts
open MLC.ArmLoop (wind)
open MLC.Funnel hiding ex ex_inj ex_surj

lemma real_lin (A : ℂ →L[ℝ] ℂ) (v : ℂ) : A v = (A 1 - I * A I) / 2 * v + (A 1 + I * A I)
    / 2 * conj v := by
  have h1 : A v = v.re * A 1 + v.im * A I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [re_add_im]]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have h2 : (v : ℂ) = v.re + v.im * I := (re_add_im v).symm
  have h3 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  rw [h1, h3]
  conv_rhs => rw [h2]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
  linear_combination ((v.im : ℂ) * A I) * I_sq

lemma det_ab (A : ℂ →L[ℝ] ℂ) : A.det = ‖(A 1 - I * A I) / 2‖ ^ 2 - ‖(A 1 + I * A I) / 2‖ ^ 2 := by
  rw [det_eq, norm_div, norm_div, div_pow, div_pow]
  simp only [Complex.sq_norm, normSq_apply]
  simp; ring

/-- a logarithm in the normalization of `ex`, on the slit plane -/
noncomputable def lg (v : ℂ) : ℂ := I * log v / (2 * π)

lemma ex_lg {v : ℂ} (hv : v ≠ 0) : ex (lg v) = v := ex_lo hv

lemma lg_cont {T : Type*} [TopologicalSpace T] {C : Set T} {g : T → ℂ} (hg : ContinuousOn g C)
    (hs : ∀ x ∈ C, g x ∈ slitPlane) : ContinuousOn (fun x => lg (g x)) C :=
  (continuousOn_const.mul (hg.clog hs)).div_const _

lemma ex_mul (z w : ℂ) : ex (z + w) = ex z * ex w := by unfold ex; rw [mul_add, exp_add]

lemma ex_neg' (z : ℂ) : ex (-z) = (ex z)⁻¹ := by unfold ex; rw [mul_neg, exp_neg]

lemma half_conv {T : ℝ} : Convex ℝ {z : ℂ | z.im < T} := convex_halfSpace_im_lt T

/-- **A homeomorphism of the plane with positive Jacobian at one point preserves the
orientation**: the image of a circle around `q` has winding number one about the image of `q`. -/
lemma homeo_turn (w : ℂ ≃ₜ ℂ) {p : ℂ} (hw : DifferentiableAt ℝ w p) (hdet : 0 < (fderiv ℝ w
    p).det) (q : ℂ) :
    ∃ F : ℂ → ℂ, Continuous F ∧ (∀ z, ex (F z) = w (q + ex z) - w q) ∧ ∀ z, F (z + 1) = F z + 1 :=
        by
  have hn := neg_ne_zero.2 tpi
  have hex : Continuous ex := ex_diff.continuous
  have hsc : IsSimplyConnected (univ : Set (ℂ × ℂ)) := by
    have : ContractibleSpace (univ : Set (ℂ × ℂ)) := (convex_univ (𝕜 := ℝ)).contractibleSpace
        univ_nonempty
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℂ × ℂ) (U := univ)
      hsc isOpen_univ
    (g := fun x => w (x.1 + ex x.2) - w x.1) (by have := w.continuous; exact (by fun_prop :
        Continuous fun x : ℂ × ℂ => w (x.1 + ex x.2) - w x.1).continuousOn) (by
      rintro ⟨x, -, hx⟩
      have := w.injective (sub_eq_zero.1 hx)
      exact ex_ne x.2 (by simpa using this))
  have hL : Continuous L := continuousOn_univ.1 h1
  obtain ⟨Λ, hΛc, hΛe⟩ : ∃ Λ : ℂ × ℂ → ℂ, Continuous Λ ∧ ∀ x, ex (Λ x) = w (x.1 + ex x.2) - w x.1 :=
    ⟨fun x => L x / -(2 * π * I), hL.div_const _,
      fun x => by rw [ex, mul_div_cancel₀ _ hn]; exact h2 (mem_univ x)⟩
  clear h2 h1 hL L
  -- the period
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ x : ℂ × ℂ, Λ (x.1, x.2 + 1) = Λ x + N := by
    obtain ⟨N, hN⟩ := ex_eq.1 (show ex (Λ (0, 0)) = ex (Λ (0, 0 + 1)) by rw [hΛe, hΛe, ex_add_one])
    refine ⟨N, fun x => ?_⟩
    have c1 : Continuous fun x : ℂ × ℂ => -(2 * π * I) * Λ (x.1, x.2 + 1) := continuous_const.mul
        (hΛc.comp (by fun_prop))
    have c2 : Continuous fun x : ℂ × ℂ => -(2 * π * I) * Λ x := continuous_const.mul hΛc
    have c3 : ∀ x : ℂ × ℂ, exp (-(2 * π * I) * Λ (x.1, x.2 + 1)) = exp (-(2 * π * I) * Λ x) :=
        fun x => by
      have e1 := hΛe (x.1, x.2 + 1)
      rw [ex_add_one, ← hΛe x] at e1; exact e1
    have h3 : -(2 * π * I) * Λ (x.1, x.2 + 1) - -(2 * π * I) * Λ (0, 0 + 1) = -(2 * π * I)
        * Λ x - -(2 * π * I) * Λ (0, 0) :=
      ArmLoop.log_unique (S := (univ : Set (ℂ × ℂ))) isPreconnected_univ c1.continuousOn
          c2.continuousOn (fun x _ => c3 x) (mem_univ (0, 0)) (mem_univ x)
    rw [← mul_sub, ← mul_sub] at h3
    linear_combination mul_left_cancel₀ hn h3 + hN
  -- near `p`
  set A := fderiv ℝ w p with hA
  set α := (A 1 - I * A I) / 2 with hα
  set β := (A 1 + I * A I) / 2 with hβ
  have hab : ‖β‖ < ‖α‖ := by
    rw [det_ab] at hdet
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα0 : 0 < ‖α‖ := (norm_nonneg _).trans_lt hab
  have hαn : α ≠ 0 := norm_pos_iff.1 hα0
  have h3 := hw.hasFDerivAt.isLittleO
  have h4 := h3.def (show 0 < (‖α‖ - ‖β‖) / 2 by linarith)
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  set T := Real.log δ / (2 * π) with hT
  have hsm : ∀ z : ℂ, z.im < T → ‖ex z‖ < δ := fun z hz => by
    rw [ex_norm, ← Real.lt_log_iff_exp_lt hδ]
    rw [hT, lt_div_iff₀ (by positivity)] at hz; linarith
  set g₁ : ℂ → ℂ := fun z => (w (p + ex z) - w p) / (α * ex z) with hg₁
  have hslit : ∀ z ∈ {z : ℂ | z.im < T}, g₁ z ∈ slitPlane := fun z hz => by
    have h6 := h5 (y := p + ex z) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hsm z hz)
    rw [add_sub_cancel_left, ← hA, real_lin A (ex z), ← hα, ← hβ] at h6
    have hen := norm_pos_iff.2 (ex_ne z)
    have h7 : ‖w (p + ex z) - w p - α * ex z‖ < ‖α * ex z‖ := by
      have e : w (p + ex z) - w p - α * ex z = (w (p + ex z) - w p - (α * ex z + β * conj (ex z)))
          + β * conj (ex z) := by ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      nlinarith
    have h8 : g₁ z = 1 + (w (p + ex z) - w p - α * ex z) / (α * ex z) := by
      have : α * ex z ≠ 0 := mul_ne_zero hαn (ex_ne z)
      simp only [hg₁]; rw [one_add_div this]; congr 1; ring
    rw [h8]
    exact mem_slitPlane_of_norm_lt_one (by rw [norm_div, div_lt_one
        (norm_pos_iff.2 (mul_ne_zero hαn (ex_ne z)))]; exact h7)
  have hg₁c : Continuous g₁ := by
    have := w.continuous
    exact (by fun_prop : Continuous fun z => w (p + ex z) - w p).div (by fun_prop)
        fun z => mul_ne_zero hαn (ex_ne z)
  set M : ℂ → ℂ := fun z => z + lg α + lg (g₁ z) with hM
  have hMc : ContinuousOn M {z : ℂ | z.im < T} := (by fun_prop : Continuous fun z : ℂ => z + lg
      α).continuousOn.add (lg_cont hg₁c.continuousOn hslit)
  have hMe : ∀ z ∈ {z : ℂ | z.im < T}, ex (Λ (p, z)) = ex (M z) := fun z hz => by
    have h0 := slitPlane_ne_zero (hslit z hz)
    rw [hΛe]; simp only [hM]; rw [ex_mul, ex_mul, ex_lg hαn, ex_lg h0]
    have : α * ex z ≠ 0 := mul_ne_zero hαn (ex_ne z)
    simp only [hg₁]; rw [mul_comm (ex z) α, mul_div_cancel₀ _ this]
  have hz₀ : (((T - 1 : ℝ) : ℂ) * I) ∈ {z : ℂ | z.im < T} := by simp
  obtain ⟨n, hn'⟩ := int_diff half_conv.isPreconnected (f := fun z => Λ (p, z)) (g := M)
      (by fun_prop) hMc hMe ⟨_, hz₀⟩
  have hz₁ : (((T - 1 : ℝ) : ℂ) * I) + 1 ∈ {z : ℂ | z.im < T} := by simp
  have e1 := hn' _ hz₀
  have e2 := hn' _ hz₁
  have e3 := hN (p, (((T - 1 : ℝ) : ℂ) * I))
  have e4 : g₁ ((((T - 1 : ℝ) : ℂ) * I) + 1) = g₁ (((T - 1 : ℝ) : ℂ) * I) := by simp only [hg₁,
      ex_add_one]
  simp only [hM, e4] at e1 e2 e3
  have hN1 : (N : ℂ) = 1 := by linear_combination e2 - e1 - e3
  exact ⟨fun z => Λ (q, z), by fun_prop, fun z => hΛe (q, z), fun z => (hN (q, z)).trans (by rw
      [hN1])⟩

/-- the exterior map has winding number one -/
lemma ext_turn {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) {q : ℂ} (hq : q ∈ K) :
    ∃ F : ℂ → ℂ, ContinuousOn F {z | 0 < z.im} ∧ (∀ z ∈ {z : ℂ | 0 < z.im}, ex (F z) = φ (ex z)
        - q) ∧ ∀ z ∈ {z : ℂ | 0 < z.im}, F (z + 1) = F z + 1 := by
  have hp : 0 < 2 * π := by positivity
  have hU1 : ∀ z ∈ {z : ℂ | 0 < z.im}, 1 < ‖ex z‖ :=
    fun z hz => by rw [ex_norm, Real.one_lt_exp_iff]; exact mul_pos hp hz
  have hne : ∀ z ∈ {z : ℂ | 0 < z.im}, φ (ex z) - q ≠ 0 := fun z hz h => X.φ_notMem _ (hU1 z hz)
      (by rwa [sub_eq_zero.1 h])
  have hI : (I : ℂ) ∈ {z : ℂ | 0 < z.im} := by simp
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have hadd : ∀ z ∈ {z : ℂ | 0 < z.im}, z + 1 ∈ {z : ℂ | 0 < z.im} := fun z hz => by simpa using hz
  obtain ⟨F, f1, f2, -⟩ := ex_lift hconv (g := fun z => φ (ex z) - q) ((X.φ_diff.continuousOn.comp
      ex_diff.continuous.continuousOn hU1).sub continuousOn_const) hne hI (ex_lo (hne _ hI))
  obtain ⟨N, hN⟩ := int_diff hconv.isPreconnected (f := fun z => F (z + 1)) (g := F)
      (f1.comp (by fun_prop) hadd) f1 (fun z hz => by rw [f2 _ (hadd z hz), f2 z hz, ex_add_one])
      ⟨_, hI⟩
  -- the inverted map at `0`
  set g : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (φ ζ⁻¹ - q)⁻¹ with hg
  have g0 : g 0 = 0 := by simp [hg]
  have gn : ∀ ζ ≠ 0, g ζ = (φ ζ⁻¹ - q)⁻¹ := fun ζ h => by simp [hg, h]
  have hinv : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) 1 → ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ h h0 => by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 h)
  have hgd : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → DifferentiableAt ℂ g ζ := fun ζ h h0 => by
    have h1 := X.φ_diff.differentiableAt (Ext.isOpen_ext.mem_nhds (hinv ζ h h0))
    have h2 : DifferentiableAt ℂ (fun ζ => (φ ζ⁻¹ - q)⁻¹) ζ := ((h1.comp ζ
        (differentiableAt_inv h0)).sub_const q).inv fun h' => X.φ_notMem _ (hinv ζ h h0)
        (by have h2 : φ ζ⁻¹ - q = 0 := h'; rw [sub_eq_zero.1 h2]; exact hq)
    exact h2.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds h0] with y hy using gn y hy)
  have hgc : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, g0]
    have h1 : Tendsto (fun ζ : ℂ => φ ζ⁻¹ - q) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
      have h2 := X.φ_inf.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
      exact tendsto_sub_const_cobounded q |>.comp h2
    refine (tendsto_inv₀_cobounded.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (gn ζ hζ).symm
  have hga : AnalyticAt ℂ g 0 := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin] with ζ h1 h2 using hgd ζ h1 h2) hgc
  have hgD : DifferentiableOn ℂ g (ball 0 1) := fun ζ h => by
    by_cases h0 : ζ = 0
    · rw [h0]; exact hga.differentiableAt.differentiableWithinAt
    · exact (hgd ζ h h0).differentiableWithinAt
  have hgn : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → g ζ ≠ 0 := fun ζ h h0 h1 => by
    rw [gn ζ h0, inv_eq_zero] at h1
    exact X.φ_notMem _ (hinv ζ h h0) (by rw [sub_eq_zero.1 h1]; exact hq)
  have hgi : InjOn g (ball 0 1) := fun ζ h ζ' h' e => by
    by_cases h0 : ζ = 0
    · by_contra h1; exact hgn ζ' h' (fun h2 => h1 (h0.trans h2.symm)) (by rw [← e, h0, g0])
    by_cases h0' : ζ' = 0
    · exact absurd (by rw [e, h0', g0]) (hgn ζ h h0)
    rw [gn ζ h0, gn ζ' h0', inv_inj, sub_left_inj] at e
    exact inv_injective (X.inj (hinv ζ h h0) (hinv ζ' h' h0') e)
  have hd0 : deriv g 0 ≠ 0 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hgD hgi (mem_ball_self
      one_pos)
  set k := dslope g 0 with hk
  have k0 : k 0 = deriv g 0 := dslope_same g 0
  have hkD : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds (0
      : ℂ) one_pos)).2 hgD
  have hkg : ∀ ζ, g ζ = ζ * k ζ := fun ζ => by have := sub_smul_dslope g 0 ζ; rw
      [sub_zero, g0, sub_zero, smul_eq_mul] at this; exact this.symm
  have hkc : ContinuousAt (fun ζ => k ζ / k 0) 0 := (hkD.continuousOn.continuousAt (ball_mem_nhds
      (0 : ℂ) one_pos)).div_const _
  have hk0 : k 0 ≠ 0 := by rw [k0]; exact hd0
  have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), k ζ / k 0 ∈ slitPlane := hkc.eventually (isOpen_slitPlane.mem_nhds
      (by beta_reduce; rw [div_self hk0]; exact one_mem_slitPlane))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (ball_mem_nhds (0 : ℂ) one_pos))
  set T := max 0 (Real.log (1 / δ) / (2 * π)) with hT
  have hsm : ∀ z ∈ {z : ℂ | T < z.im}, ‖ex (-z)‖ < δ := fun z hz => by
    have h3 : Real.log (1 / δ) / (2 * π) < z.im := (le_max_right _ _).trans_lt hz
    rw [ex_norm, ← Real.lt_log_iff_exp_lt hδ]
    rw [div_lt_iff₀ hp, one_div, Real.log_inv] at h3; simp only [neg_im]; linarith
  have hsub : {z : ℂ | T < z.im} ⊆ {z : ℂ | 0 < z.im} := fun z hz => show 0 < z.im from
      (le_max_left _ _).trans_lt hz
  have h3 : ∀ z ∈ {z : ℂ | T < z.im}, k (ex (-z)) / k 0 ∈ slitPlane ∧ ex (-z) ∈ ball (0 : ℂ) 1 :=
      fun z hz => h2 (by rw [dist_zero_right]; exact hsm z hz)
  set M : ℂ → ℂ := fun z => z - lg (k 0) - lg (k (ex (-z)) / k 0) with hM
  have hMc : ContinuousOn M {z : ℂ | T < z.im} := (continuousOn_id.sub continuousOn_const).sub
      (lg_cont ((hkD.continuousOn.comp (ex_diff.continuous.comp continuous_neg).continuousOn
    fun z hz => (h3 z hz).2).div_const _) fun z hz => (h3 z hz).1)
  have hconv' : Convex ℝ {z : ℂ | T < z.im} := convex_halfSpace_im_gt T
  have hz₀ : (((T + 1 : ℝ) : ℂ) * I) ∈ {z : ℂ | T < z.im} := by simp
  have hz₁ : (((T + 1 : ℝ) : ℂ) * I) + 1 ∈ {z : ℂ | T < z.im} := by simp
  obtain ⟨n, hn⟩ := int_diff hconv'.isPreconnected (f := F) (g := M) (f1.mono hsub)
      hMc (fun z hz => by
    have e0 := slitPlane_ne_zero (h3 z hz).1
    have e1 : g (ex (-z)) = (φ (ex z) - q)⁻¹ := by rw [gn _ (ex_ne _), ex_neg', inv_inv]
    rw [f2 z (hsub hz), ← inv_inv (φ (ex z) - q), ← e1, hkg]
    simp only [hM]
    rw [sub_eq_add_neg, sub_eq_add_neg, ex_mul, ex_mul, ex_neg' (lg _), ex_neg' (lg _), ex_lg hk0,
        ex_lg e0, ex_neg', mul_inv, inv_inv, mul_assoc, ← mul_inv, mul_div_cancel₀ _ hk0]) ⟨_, hz₀⟩
  have e1 := hn _ hz₀
  have e2 := hn _ hz₁
  have e3 := hN _ (hsub hz₀)
  have e4 : ex (-((((T + 1 : ℝ) : ℂ) * I) + 1)) = ex (-(((T + 1 : ℝ) : ℂ) * I)) := by rw [ex_neg',
      ex_neg', ex_add_one]
  simp only [hM, e4] at e1 e2
  have hN1 : (N : ℂ) = 1 := by linear_combination e2 - e1 - e3
  exact ⟨F, f1, f2, fun z hz => by rw [hN z hz, hN1]⟩
/-- the annular cover at `K` has winding number one about the points of `K` -/
lemma AC_turn {K Y : Set ℂ} {P : ℂ → ℂ} {m : ℝ} (A : AC K Y P m) {φ Θ : ℂ → ℂ} (X : Ext K φ Θ)
    (hd : Disjoint K Y) (hKY : IsOpen (K ∪ Y)) {q : ℂ} (hq : q ∈ K) :
    ∃ F : ℂ → ℂ, ContinuousOn F (S m) ∧ (∀ z ∈ S m, ex (F z) = P z - q) ∧ ∀ z ∈ S m, F (z + 1) =
        F z + 1 := by
  have hp : 0 < 2 * π := by positivity
  have hne : ∀ z ∈ S m, P z - q ≠ 0 := fun z hz h => disjoint_left.1 hd hq (by
      rw [← sub_eq_zero.1 h]; exact A.maps hz)
  have hz₁ := mid_mem A.h_pos
  obtain ⟨F, f1, f2, -⟩ := ex_lift (convex_S m) (g := fun z => P z - q) (A.diff.continuousOn.sub
      continuousOn_const) hne hz₁ (ex_lo (hne _ hz₁))
  obtain ⟨N, hN⟩ := int_diff (convex_S m).isPreconnected (f := fun z => F (z + 1)) (g := F)
      (f1.comp (by fun_prop) fun z hz => add_one_mem hz) f1
    (fun z hz => by rw [f2 _ (add_one_mem hz), f2 z hz, A.period z hz]) ⟨_, hz₁⟩
  obtain ⟨ρ, hρ, hfar⟩ := X.far hKY subset_union_left
  set μ := ρ / (2 * π) with hμ
  have hμ0 : 0 < μ := by positivity
  have hS1 : ∀ z ∈ S μ, 1 < ‖ex z‖ := fun z hz => by
    rw [ex_norm, Real.one_lt_exp_iff]
    exact mul_pos hp hz.1
  have hSl : ∀ t : ℝ, ∀ z : ℂ, z.im < t / (2 * π) → ‖ex z‖ < Real.exp t := fun t z hz => by
    rw [ex_norm, Real.exp_lt_exp]; rw [lt_div_iff₀ hp] at hz; linarith
  have hEd : DifferentiableOn ℂ (fun z => φ (ex z)) (S μ) := X.φ_diff.comp
      ex_diff.differentiableOn hS1
  obtain ⟨J, hJ, hJe⟩ := A.lift_LM hd hμ0 (E := fun z => φ (ex z)) hEd.continuousOn
    (fun z hz => (hfar _ (hS1 z hz) (hSl _ z hz.2)).resolve_left (X.φ_notMem _ (hS1 z hz)))
        (fun z hz => by rw [ex_add_one])
    (fun O hO hKO => by
      obtain ⟨ρ', hρ', h1⟩ := X.far hO hKO
      exact ⟨ρ' / (2 * π), by positivity, fun z hz h => h1 _ (hS1 z hz) (hSl _ z h)⟩)
    ⟨1, one_pos, fun z hz w hw _ _ h => ex_eq.1 (X.inj (hS1 z hz) (hS1 w hw) h)⟩
    (fun t ht => by
      set t' := min t μ
      have ht' : 0 < t' := lt_min ht hμ0
      have he : 1 < Real.exp (2 * π * t') := Real.one_lt_exp_iff.2 (by positivity)
      refine ⟨interior {u | u ∉ K → ‖Θ u‖ < 1 + (Real.exp (2 * π * t') - 1)}, isOpen_interior,
          fun x hx => mem_interior_iff_mem_nhds.2 (X.near hx (by linarith)), fun u hu huK => ?_⟩
      have h1 := interior_subset hu huK
      have h2 := X.Θ_norm u huK
      have h0 : Θ u ≠ 0 := norm_pos_iff.1 (one_pos.trans h2)
      have h3 := ex_lo h0
      rw [add_sub_cancel, ← h3, ex_norm, Real.exp_lt_exp, mul_lt_mul_iff_right₀ hp] at h1
      rw [← h3, ex_norm, Real.one_lt_exp_iff] at h2
      exact ⟨lo (Θ u), ⟨pos_of_mul_pos_right h2 hp.le, h1.trans_le (min_le_right _ _)⟩,
          h1.trans_le (min_le_left _ _), by rw [h3, X.φ_Θ u huK]⟩)
    ⟨1, one_pos, hEd.mono inter_subset_left⟩
  obtain ⟨F', q1, q2, q3⟩ := ext_turn X hq
  have hSU : S μ ⊆ {z : ℂ | 0 < z.im} := fun z hz => hz.1
  have hz₂ := mid_mem hμ0
  obtain ⟨n, hn⟩ := int_diff (convex_S μ).isPreconnected (f := fun z => F (J z)) (g := F')
      (f1.comp hJ.cont hJ.maps) (q1.mono hSU) (fun z hz => by
    rw [f2 _ (hJ.maps hz), hJe z hz, q2 z (hSU hz)]) ⟨_, hz₂⟩
  have e1 := hn _ hz₂
  have e2 := hn _ (add_one_mem hz₂)
  beta_reduce at e1 e2
  rw [hJ.period _ hz₂, q3 _ (hSU hz₂)] at e2
  have e3 := hN _ (hJ.maps hz₂)
  have hN1 : (N : ℂ) = 1 := by linear_combination e2 - e1 - e3
  exact ⟨F, f1, f2, fun z hz => by rw [hN z hz, hN1]⟩

/-! ## 2. Maps of a cylinder to the plane that wrap its lower end around a continuum -/

/-- `E` is a continuous open map of the cylinder `A_m` to `Y` that is an isomorphism of the lower
end with a collar of `K` -/
structure TM (K Y : Set ℂ) (E : ℂ → ℂ) (m : ℝ) : Prop where
  m_pos : 0 < m
  cont : ContinuousOn E (S m)
  maps : MapsTo E (S m) Y
  period : ∀ z ∈ S m, E (z + 1) = E z
  low : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S m, z.im < ε → E z ∈ O
  inj : ∃ ε > 0, ∀ z ∈ S m, ∀ w ∈ S m, z.im < ε → w.im < ε → E z = E w → ∃ n : ℤ, w = z + n
  onto : ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ S m, z.im < t ∧ E z = u
  opn : ∀ O ⊆ S m, IsOpen O → IsOpen (E '' O)

lemma TM.per {K Y : Set ℂ} {E : ℂ → ℂ} {m : ℝ} (T : TM K Y E m) {z : ℂ} (hz : z ∈ S m) (n : ℤ)
    : E (z + n) = E z := by
  have := per_int (f := E) (c := 0) (fun z hz => by rw [T.period z hz, add_zero])
      hz n; rwa [mul_zero, add_zero] at this

lemma TM.of_AC {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) : TM K Y P h :=
  ⟨A.h_pos, A.diff.continuousOn, A.maps, A.period, A.low, A.inj, A.onto, fun O hO ho =>
      isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨z, hz, rfl⟩
    rw [← (A.strict (hO hz)).map_nhds_eq (A.deriv_ne z (hO hz))]; exact image_mem_map (ho.mem_nhds
        hz))⟩
/-- **Factorization of a smooth quasiregular map of a cylinder.** As `CoverFacts.stoilow`, but for
a map to the base of an annular cover; no map is assumed to be holomorphic near the lower end. -/
theorem stoilowY (hU : PlaneUnif) (hR : ExtRiemann) (hM : SmoothMRMT)
    {κ H h : ℝ} (hκ : 1 ≤ κ) {K₀ Y₀ : Set ℂ} {P₀ E : ℂ → ℂ} (A₀ : AC K₀ Y₀ P₀ h)
    (hd₀ : Disjoint K₀ Y₀) (L : TM K₀ Y₀ E H)
    (hEs : ContDiffOn ℝ ∞ E (S H)) (hEd : ∀ z ∈ S H, 0 < (fderiv ℝ E z).det ∧ QR κ (fderiv ℝ E z)) :
    ∃ m χ J, Qs κ H m χ ∧ LM J m h ∧ DifferentiableOn ℂ J (S m) ∧ ∀ z ∈ S H, P₀ (J (χ z))
      = E z := by
  have hH := L.m_pos
  set g : ℂ → ℂ := fun v => E (lo v) with hg
  have hge : ∀ z ∈ S H, g (ex z) = E z := fun z hz => by
    obtain ⟨n, hn⟩ := ex_eq.1 (ex_lo (ex_ne z)).symm
    change E (lo (ex z)) = E z; rw [hn]; exact L.per hz n
  have hgd : ∀ v ∈ Ra H, ContDiffAt ℝ ∞ g v ∧ 0 < (fderiv ℝ g v).det ∧ QR κ (fderiv ℝ g v) :=
    fun v hv => by
    have hv0 := Ra_ne hv
    have hz := lo_mem hv
    -- a local logarithm
    set l : ℂ → ℂ := fun u => lo (u / v) + lo v with hl
    have l1 : AnalyticAt ℂ l v := by
      have h1 : AnalyticAt ℂ (fun u : ℂ => u / v) v := analyticAt_id.div_const
      have h2 : AnalyticAt ℂ (fun u : ℂ => log (u / v)) v :=
        h1.clog (by rw [div_self hv0]; exact one_mem_slitPlane)
      exact ((analyticAt_const.mul h2).div_const).add analyticAt_const
    have l2 : l v = lo v := by simp [hl, lo, div_self hv0]
    have l3 : ∀ u ≠ 0, ex (l u) = u := fun u hu => by
      have h1 : ex (lo (u / v) + lo v) = ex (lo (u / v)) * ex (lo v) := by
        unfold ex
        rw [mul_add, exp_add]
      simp only [hl]; rw [h1, ex_lo (div_ne_zero hu hv0), ex_lo hv0, div_mul_cancel₀ _ hv0]
    have l4 : deriv l v ≠ 0 := fun h0 => by
      have h1 := (ex_strict (l v)).hasDerivAt.comp v l1.differentiableAt.hasDerivAt
      have h2 : HasDerivAt (ex ∘ l) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hv0] with u hu using l3 u hu)
      rw [h0, mul_zero] at h1
      exact zero_ne_one (h1.unique h2)
    have hz' : l v ∈ S H := by rw [l2]; exact hz
    refine comp_dil (P := fun u => u) (W := E) (Q := l)
      analyticAt_id (by rw [deriv_id'']; exact one_ne_zero)
      l1 l4 (hEs.contDiffAt ((isOpen_S H).mem_nhds hz')) (hEd _ hz') ?_
    filter_upwards [l1.continuousAt.preimage_mem_nhds ((isOpen_S H).mem_nhds hz'),
      isOpen_ne.mem_nhds hv0] with u hu hu0
    rw [← hge _ hu, l3 u hu0]
  obtain ⟨w, w1, w2, w3⟩ := hM κ (Ra H) g hκ (Ra_open H) (fun v hv =>
    (hgd v hv).1.contDiffWithinAt) fun v hv => (hgd v hv).2
  -- the ring domain
  set R := Real.exp (2 * π * H) with hRdef
  have hR1 : 1 < R := Real.one_lt_exp_iff.2 (by positivity)
  set K : Set ℂ := w '' closedBall 0 1 with hK
  set Y : Set ℂ := w '' Ra H with hY
  have hKY : Disjoint K Y := (disjoint_image_iff w.injective).2 (disjoint_left.2 fun v hv h => by
    rw [mem_closedBall_zero_iff] at hv
    exact (not_lt_of_ge hv) h.1)
  have hKYe : K ∪ Y = w '' ball 0 R := by
    rw [hK, hY, ← image_union]; congr 1; ext v
    simp only [Set.mem_union, mem_closedBall_zero_iff, mem_ball_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact h.2
    · intro h
      rcases le_or_gt ‖v‖ 1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
  have hKYo : IsOpen (K ∪ Y) := by rw [hKYe]; exact w.isOpenMap _ isOpen_ball
  have hYeq : (K ∪ (K ∪ Y)ᶜ)ᶜ = Y := by
    ext v; simp only [mem_compl_iff, Set.mem_union]
    have : v ∈ K → v ∉ Y := fun h h' => disjoint_left.1 hKY h h'
    tauto
  have hYc : IsConnected Y := by
    rw [hY, Ra_eq]
    exact (((convex_S H).isConnected ⟨_,
      mid_mem hH⟩).image _ ex_diff.continuous.continuousOn).image _ w.continuous.continuousOn
  have hKc : IsCompact K := (isCompact_closedBall 0 1).image w.continuous
  have hKcompl : IsPreconnected Kᶜ := by
    have h1 : Kᶜ = w '' (ex '' {z | 0 < z.im}) := by
      rw [hK, ← image_compl_eq w.bijective]; congr 1; ext v
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      constructor
      · intro h
        have h0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
        refine ⟨lo v, ?_, ex_lo h0⟩
        rw [← ex_lo h0, ex_norm, Real.one_lt_exp_iff] at h
        exact pos_of_mul_pos_right h (by positivity)
      · rintro ⟨z, hz, rfl⟩
        rw [ex_norm, Real.one_lt_exp_iff]; exact mul_pos (by positivity) hz
    rw [h1]
    exact ((convex_halfSpace_im_gt 0).isPreconnected.image _
      ex_diff.continuous.continuousOn).image _ w.continuous.continuousOn
  obtain ⟨Φ, Θ, X⟩ := hR K hKc ((isConnected_closedBall zero_le_one).image _
    w.continuous.continuousOn) hKcompl (disk_nontrivial.image w.injective)
  obtain ⟨P, m, A⟩ := exists_AC hU X hKc (disk_nontrivial.image w.injective)
    hKYo.isClosed_compl (disjoint_left.2 fun v hv h => h (Or.inl hv)) (by rw [hYeq]; exact hYc)
    (by
      rw [hYeq]
      exact ((isCompact_closedBall 0 R).image w.continuous).isBounded.subset
        (image_mono fun v hv => mem_closedBall_zero_iff.2 hv.2.le))
  rw [hYeq] at A
  have B := round_AC hH
  -- the lift of `w⁻¹ ∘ P`
  have hwP : ∀ z ∈ S m, w.symm (P z) ∈ Ra H := fun z hz => by
    obtain ⟨v, hv, he⟩ := A.maps hz
    rw [← he, w.symm_apply_apply]; exact hv
  obtain ⟨b, hb, hbe⟩ := B.surj _ (hwP _ (mid_mem A.h_pos))
  obtain ⟨j, j1, j2, j3, -⟩ := B.lift _ (convex_S m) (fun z => w.symm (P z))
    (w.symm.continuous.comp_continuousOn A.diff.continuousOn) hwP _ (mid_mem A.h_pos) b hb hbe
  have hV : ∀ z ∈ S m, w (ex (j z)) = P z := fun z hz => by rw [j3 z hz, w.apply_symm_apply]
  have hjn : ∀ z ∈ S m, ∀ z' ∈ S H, w (ex z') = P z → ∃ n : ℤ, j z = z' + n :=
    fun z hz z' _ h => ex_eq.1 (w.injective (h.trans (hV z hz).symm))
  -- heights
  have hlowV : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → w (ex z) ∈ O :=
    fun O hO hKO =>
    B.low (w ⁻¹' O) (hO.preimage w.continuous) fun v hv => hKO ⟨v, hv, rfl⟩
  have hlowV' : ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ S H, w (ex z) ∈ O → z.im < t :=
    fun t ht => by
    refine ⟨w '' ball 0 (Real.exp (2 * π * t)), w.isOpenMap _ isOpen_ball,
      image_mono (closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))), fun z hz h => ?_⟩
    obtain ⟨v, hv, he⟩ := h
    rw [w.injective he, mem_ball_zero_iff, ex_norm, Real.exp_lt_exp,
      mul_lt_mul_iff_right₀ (by positivity)] at hv
    exact hv
  have hjlow : ∀ t > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (j z).im < t := fun t ht => by
    obtain ⟨O, o1, o2, o3⟩ := hlowV' t ht
    obtain ⟨d, hd, k⟩ := A.low O o1 o2
    exact ⟨d, hd, fun z hz h => o3 _ (j2 hz) (by rw [hV z hz]; exact k z hz h)⟩
  have hE : ∀ z ∈ S m, E (j z) = g (w.symm (P z)) := fun z hz => by rw [← j3 z hz, hge _ (j2 hz)]
  have hEh : DifferentiableOn ℂ (fun z => E (j z)) (S m) := (w3.comp A.diff A.maps).congr hE
  obtain ⟨J, J1, J2⟩ := A₀.lift_LM hd₀ A.h_pos hEh.continuousOn (fun z hz => L.maps (j2 hz))
    (fun z hz => by rw [hE _ (add_one_mem hz), hE z hz, A.period z hz])
    (fun O hO hKO => by
      obtain ⟨d, hd, k'⟩ := L.low O hO hKO
      obtain ⟨d', hd', k''⟩ := hjlow d hd
      exact ⟨d', hd', fun z hz h => k' _ (j2 hz) (k'' z hz h)⟩)
    (by
      obtain ⟨ε, hε, k⟩ := L.inj
      obtain ⟨d, hd, k'⟩ := hjlow ε hε
      obtain ⟨e, he, k''⟩ := A.inj
      refine ⟨min d e, lt_min hd he, fun z hz z' hz' h1 h2 h =>
        k'' z hz z' hz' (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) ?_⟩
      obtain ⟨n, hn⟩ := k _ (j2 hz) _ (j2 hz') (k' z hz (h1.trans_le (min_le_left _ _)))
        (k' z' hz' (h2.trans_le (min_le_left _ _))) h
      rw [← hV z hz, ← hV z' hz', hn, ex_add])
    (fun t ht => by
      obtain ⟨O, o1, o2, o3⟩ := A.onto t ht
      obtain ⟨s, hs, k⟩ := hlowV O o1 o2
      obtain ⟨O', q1, q2, q3⟩ := L.onto s hs
      refine ⟨O', q1, q2, fun u hu hu' => ?_⟩
      obtain ⟨z₁, hz₁, hzs, rfl⟩ := q3 u hu hu'
      obtain ⟨z, hz, hzt, he⟩ := o3 _ (k z₁ hz₁ hzs) fun h => disjoint_left.1 hKY h ⟨_,
        ex_mem.2 hz₁, rfl⟩
      obtain ⟨n, hn⟩ := hjn z hz z₁ hz₁ he.symm
      exact ⟨z, hz, hzt, by rw [hn, L.per hz₁]⟩)
    ⟨1, one_pos, hEh.mono inter_subset_left⟩
  have hJd : DifferentiableOn ℂ J (S m) := A₀.lift_diff (isOpen_S m) hEh J1.cont J1.maps J2
  -- the orientation
  have hz₁ := mid_mem A.h_pos
  have h0K : w 0 ∈ K := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have hRne : (ex (((H / 2 : ℝ) : ℂ) * I)) ∈ Ra H := ex_mem.2 (mid_mem hH)
  obtain ⟨F₁, a1, a2, a3⟩ := homeo_turn w ((w1.contDiffAt ((Ra_open H).mem_nhds
    hRne)).differentiableAt (by simp)) (w2 _ hRne).1 0
  obtain ⟨F₂, b1, b2, b3⟩ := AC_turn A X hKY hKYo h0K
  obtain ⟨N, hN⟩ := int_diff (convex_S m).isPreconnected (f := fun z => F₁ (j z)) (g := F₂)
    (a1.comp_continuousOn j1) b1 (fun z hz => by
    rw [a2, zero_add, hV z hz, b2 z hz]) ⟨_, hz₁⟩
  have hF₁ : ∀ z : ℂ, ∀ n : ℤ, F₁ (z + n) = F₁ z + n := fun z n => by
    have hzS : z ∈ S (|z.im| + 1) ∨ True := Or.inr trivial
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => push_cast at ih ⊢; rw [← add_assoc, a3, ih]; ring
    | pred n ih =>
      have := a3 (z + (-n - 1 : ℤ))
      push_cast at this ih ⊢
      rw [show z + (-(n : ℂ) - 1) + 1 = z + -n by ring, ih] at this
      linear_combination -this
  have hjp : ∀ z ∈ S m, j (z + 1) = j z + 1 := fun z hz => by
    obtain ⟨n, hn⟩ := hjn _ (add_one_mem hz) (j z) (j2 hz) (by rw [A.period z hz, hV z hz])
    have h1 := hN _ (add_one_mem hz)
    have h2 := hN _ hz
    beta_reduce at h1 h2
    rw [hn, hF₁, b3 z hz] at h1
    have h3 : (n : ℂ) = 1 := by linear_combination h1 - h2
    rw [hn, h3]
  obtain ⟨χ, x1, x2, x3, x4⟩ := ring_homeo (V := fun z => w (ex z))
    A hKY (w.continuous.comp ex_diff.continuous).continuousOn (fun z hz => ⟨_, ex_mem.2 hz, rfl⟩)
    (fun z _ z' _ h => ex_eq.1 (w.injective h)) j1 j2 hjp hV hlowV hlowV'
  have hχ : ∀ z ∈ S H, ContDiffAt ℝ ∞ χ z ∧ 0 < (fderiv ℝ χ z).det ∧ QR κ (fderiv ℝ χ z) :=
    fun z hz =>
    lift_dil (by simp) le_rfl (P := P) (Q := ex) (W := w)
      (A.diff.analyticAt ((isOpen_S m).mem_nhds (x1.maps hz))) (A.deriv_ne _ (x1.maps hz))
      (ex_diff.analyticAt z)
      (by rw [(ex_strict z).hasDerivAt.deriv]; exact ex_d z)
        (w1.contDiffAt ((Ra_open H).mem_nhds (ex_mem.2 hz))) (w2 _ (ex_mem.2 hz))
        (x1.cont.continuousAt ((isOpen_S H).mem_nhds hz))
      (Filter.eventually_of_mem ((isOpen_S H).mem_nhds hz) x2)
  exact ⟨m, χ, J, ⟨x1, fun z hz => (hχ z hz).1.contDiffWithinAt, fun z hz => (hχ z hz).2⟩,
    J1, hJd, fun z hz => by rw [J2 _ (x1.maps hz), x4 z hz]⟩

end MLC.FunnelFacts
end

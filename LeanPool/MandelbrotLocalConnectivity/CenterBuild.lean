/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterConfig
public import LeanPool.MandelbrotLocalConnectivity.DiskModel

/-!
# `Center.Data` and `Center.Basins` from the configuration at the center: [Jas26b, Section 6.1-6.3]

`exists_data`: for every configuration at a center there are the based disks, inverse lifts, ends
and cusp heights that
`MLC/Center*.lean` work with, with an absolute constant. Inputs: uniformization and Gauss-Bonnet
(ACCEPTED), and the fields of `Config`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb.Config
variable {C : ℝ} {K : Config C} (M : Models K)

/-- the covering of the based disk at the vertex of `D_i` -/
noncomputable def Models.q (i : ℤ) : ℍ → ℂ := M.p (i % K.nm)
/-- its base point -/
noncomputable def Models.a (i : ℤ) : ℍ := ii (M.y (i % K.nm))

lemma Models.q_congr {i j : ℤ} (h : (K.nm : ℤ) ∣ j - i) : M.q j = M.q i :=
  per (fun i => by simp [Models.q]) h
lemma Models.a_congr {i j : ℤ} (h : (K.nm : ℤ) ∣ j - i) : M.a j = M.a i :=
  per (fun i => by simp [Models.a]) h
lemma Models.cov_q (i : ℤ) : Cov K.Y (M.q i) := (M.cusp _).toCov

lemma Models.q_a (i : ℤ) : M.q i (M.a i) = K.v i := by
  rw [q, a, M.foot]
  exact (per K.v_per ⟨i / K.nm, by rw [Int.emod_def]; ring⟩ : K.v i = K.v (i % K.nm)).symm
/-- the coordinates at the ends in the based disks, and the inverse lifts -/
structure Frame where
  /-- The coordinate changes from arm half-planes to the based half-planes. -/
  g : ℤ → ℍ → ℍ
  /-- The inverse coordinate changes to the arm half-planes. -/
  k : ℤ → ℍ → ℍ
  /-- The disk-coordinate endpoints of the lifted arms. -/
  η : ℤ → ℂ
  /-- The inverse-iterate lifts between based half-planes. -/
  J : ℤ → ℕ → ℍ → ℍ
  η_per : ∀ i, η (i + K.n) = η i
  J_per : ∀ i, J (i + K.nm) = J i
  hg : ∀ i, Hol (up (g i))
  hk : ∀ i, Hol (up (k i))
  qg : ∀ i z, M.q i (g i z) = M.p i z
  pk : ∀ i z, M.p i (k i z) = M.q i z
  g_base : ∀ i, g i (ii (M.y i)) = M.a i
  kg : ∀ i z, k i (g i z) = z
  gk : ∀ i z, g i (k i z) = z
  norm_η : ∀ i, ‖η i‖ = 1
  rot : ∀ i z, ycay (M.a i) (g i z) = η i * ycay (ii (M.y i)) z
  hJ : ∀ i m, Hol (up (J i m))
  Jq : ∀ i m z, (f K.c)^[m] (M.q (i - m) (J i m z)) = M.q i z
  Ja : ∀ i m, J i m (M.a i) = M.a (i - m)

lemma v_iter (i : ℤ) (m : ℕ) : (f K.c)^[m] (K.v (i - m)) = K.v i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, K.v_step,
      show i - ((m + 1 : ℕ) : ℤ) + 1 = i - m by push_cast; ring, ih]

theorem exists_frame : Nonempty (Frame M) :=
  by
  have h1 :
    ∀ i,
      ∃ A : (ℍ → ℍ) × (ℍ → ℍ) × ℂ,
        Hol (up A.1) ∧
          Hol (up A.2.1) ∧
            (∀ z, M.q i (A.1 z) = M.p i z) ∧
              (∀ z, M.p i (A.2.1 z) = M.q i z) ∧
                A.1 (ii (M.y i)) = M.a i ∧
                  (∀ z, A.2.1 (A.1 z) = z) ∧
                    (∀ z, A.1 (A.2.1 z) = z) ∧
                      ‖A.2.2‖ = 1 ∧
                        ∀ z, ycay (M.a i) (A.1 z) = A.2.2 * ycay (ii (M.y i)) z :=
    fun i =>
    by
    obtain ⟨g, k, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ :=
      (M.cusp i).toCov.exists_iso (M.cov_q i) (a := ii (M.y i)) (b := M.a i)
        (by rw [M.q_a, M.foot])
    obtain ⟨η, b1, b2⟩ := MLC.FinOrb.rot a1 a8 (ii (M.y i))
    exact
      ⟨⟨g, k, η⟩, a1, a2, a3, a4, a5, a6, a7, b1, fun z => by have := b2 z; rwa [a5] at this⟩
  have hq : ∀ i, M.q (i + K.n) = M.q i := fun i => M.q_congr ⟨K.k, by simp [n]; ring⟩
  have ha : ∀ i, M.a (i + K.n) = M.a i := fun i => M.a_congr ⟨K.k, by simp [n]; ring⟩
  obtain ⟨F, hF, h2⟩ :=
    periodize (n := K.n) h1 (fun i A h => by rwa [hq, ha, M.p_per, M.y_per] at h)
      fun i A h => by rwa [hq, ha, M.p_per, M.y_per]
  have h3 :
    ∀ i,
      ∃ J : ℕ → ℍ → ℍ,
        ∀ m,
          Hol (up (J m)) ∧
            (∀ z, (f K.c)^[m] (M.q (i - m) (J m z)) = M.q i z) ∧
              J m (M.a i) = M.a (i - m) :=
    fun i =>
    by
    choose J hJ using fun m : ℕ =>
      exists_inv (M.cov_q i) (M.cov_q (i - m)) K.c_nmem K.f_Y m (a := M.a i) (b :=
        M.a (i - m)) (by rw [M.q_a, M.q_a, v_iter])
    exact ⟨J, hJ⟩
  have hq' : ∀ i, M.q (i + K.nm) = M.q i := fun i => M.q_congr ⟨1, by ring⟩
  have ha' : ∀ i, M.a (i + K.nm) = M.a i := fun i => M.a_congr ⟨1, by ring⟩
  have hs : ∀ (i : ℤ) (m : ℕ), i + K.nm - m = i - m + K.nm := fun i m => by ring
  obtain ⟨J, hJ, h4⟩ :=
    periodize (n := K.nm) h3
      (fun i A h m => by have := h m; rwa [hs, hq', ha', hq', ha'] at this) fun i A h m =>
      by have := h m; rwa [hs, hq', ha', hq', ha']
  exact
    ⟨⟨fun i => (F i).1, fun i => (F i).2.1, fun i => (F i).2.2, J, fun i => by
        simp only [hF], hJ, fun i => (h2 i).1, fun i => (h2 i).2.1, fun i => (h2 i).2.2.1,
        fun i => (h2 i).2.2.2.1, fun i => (h2 i).2.2.2.2.1, fun i => (h2 i).2.2.2.2.2.1,
        fun i => (h2 i).2.2.2.2.2.2.1, fun i => (h2 i).2.2.2.2.2.2.2.1, fun i =>
        (h2 i).2.2.2.2.2.2.2.2, fun i m => (h4 i m).1, fun i m => (h4 i m).2.1, fun i m =>
        (h4 i m).2.2⟩⟩

variable {M} (F : Frame M)

/-- the inverse lift in the based disks -/
noncomputable def Frame.I (i : ℤ) (m : ℕ) : ℂ → ℂ := dF (F.J i m) (M.a i)

/-- the inverse lift in the coordinates at the ends -/
theorem Frame.model (i : ℤ) (m : ℕ) :
    ∃ (Jh : ℍ → ℍ) (h : ℂ → ℂ),
      DifferentiableOn ℂ h (ball 0 1) ∧
        (∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (h t).im) ∧
          (∀ z : ℍ,
              (Jh z : ℂ) = z / (2 ^ K.cnt i m : ℕ) + h (ee (z / (2 ^ K.cnt i m : ℕ)))) ∧
            (∀ z, Jh (M.L i z) = M.L (i - m) (dv (2 ^ K.cnt i m) z)) ∧
              ∀ z,
                F.I i m (F.η i * ycay (ii (M.y i)) z) =
                  F.η (i - m) * ycay (ii (M.y (i - m))) (Jh z) :=
  by
  have he : 0 < 2 ^ K.cnt i m := by positivity
  set Jh : ℍ → ℍ := F.k (i - m) ∘ F.J i m ∘ F.g i with hJh
  have hJ : Hol (up Jh) := (F.hk _).up_comp ((F.hJ i m).up_comp (F.hg i))
  have h1 :=
    intertwine (Q := M.p (i - m)) (p := M.p i) (P := (f K.c)^[m]) (B := K.B i) (B' :=
      K.B (i - m)) (J := Jh) (L := M.L i) (L' := M.L (i - m)) (a := ii (M.y i)) (a' :=
      ii (M.y (i - m))) he ((differentiable_f K.c).iterate m) (M.cusp _).hol
      (M.cusp i).toCov.dh_ne hJ
      (fun z => by simp only [hJh, Function.comp_apply]; rw [F.pk, F.Jq, F.qg])
      (by simp only [hJh, Function.comp_apply]; rw [F.g_base, F.Ja, ← F.g_base, F.kg])
      (M.hol i) (M.lift i) (M.hol _) (M.lift _) (fun t ht => K.B_iter m i t ht) (M.lim i)
      (M.lim _)
  obtain ⟨h, h2, h3, h4⟩ :=
    form_of_intertwine he hJ (M.hol i) (M.diff i) (M.form i) (M.diff (i - m))
      (M.form (i - m)) h1
  refine ⟨Jh, h, h2, h3, h4, h1, fun z => ?_⟩
  rw [← F.rot, ← F.rot, I, dF_ycay, F.Ja]
  simp only [hJh, Function.comp_apply]; rw [F.gk]

variable (M) in
/-- the based disk at the vertex of `D_i`, as a map -/
noncomputable def Models.P (i : ℤ) (u : ℂ) : ℂ := M.q i (UpperHalfPlane.ofComplex (cay (M.a i) u))

lemma Models.P_ycay (i : ℤ) (z : ℍ) : M.P i (ycay (M.a i) z) = M.q i z := by
  rw [P, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma Frame.P_end {i j : ℤ} (h : (K.nm : ℤ) ∣ j - i) (z : ℍ) :
    M.P i (F.η j * ycay (ii (M.y j)) z) = M.p j z := by
  rw [← F.rot, M.a_congr h, M.P_ycay, ← M.q_congr h, F.qg]

/-- the disk and the half-plane -/
noncomputable def diskHomeo (a : ℍ) : ball (0 : ℂ) 1 ≃ₜ ℍ
    where
  toFun u := ⟨cay a u, cay_im a (mem_ball_zero_iff.1 u.property)⟩
  invFun z := ⟨ycay a z, by simpa using norm_ycay_lt a z⟩
  left_inv
    u :=
    Subtype.ext
      (by
        obtain ⟨z, hz⟩ := ycay_surj a (mem_ball_zero_iff.1 u.property)
        have : (⟨cay a u, cay_im a (mem_ball_zero_iff.1 u.property)⟩ : ℍ) = z :=
          UpperHalfPlane.ext (by change cay a u = z; rw [← hz, cay_ycay])
        simp only [this]; exact hz)
  right_inv z := UpperHalfPlane.ext (cay_ycay a z)
  continuous_toFun :=
    by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have h : ContinuousOn (cay a) (ball 0 1) := fun u hu =>
      (diff_cay a (by simpa using hu)).continuousAt.continuousWithinAt
    exact h.domRestrict
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold ycay
    exact
      (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (UpperHalfPlane.continuous_coe.sub continuous_const) fun z => conj_sub_ne z a

lemma Models.diskCov (i : ℤ) : DiskCov K.Y (M.P i) (K.v i) where
  diff := fun u hu => by
    have hu' : ‖u‖ < 1 := by simpa using hu
    have h1 := M.cov_q i |>.hol ⟨cay (M.a i) u, cay_im _ hu'⟩
    exact (DifferentiableAt.comp u h1 (diff_cay (M.a i) hu')).differentiableWithinAt
  zero := by rw [P, cay_zero, UpperHalfPlane.ofComplex_apply, M.q_a]
  cov := by
    have h1 := (M.cov_q i).cov.comp_homeomorph (diskHomeo (M.a i))
    convert h1 using 1
    funext u
    change M.P i u = M.q i (diskHomeo (M.a i) u)
    rw [P]; congr 1
    exact UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ (mem_ball_zero_iff.1 u.property))
  maps := fun z _ => (M.cov_q i).maps _

/-- the lifted arms in the based disk -/
lemma Frame.armLift {i j : ℤ} (h : (K.nm : ℤ) ∣ j - i) : ArmLift (M.P i) (K.B j) (F.η j) :=
  by
  have hy := M.y_pos j
  have hpi := Real.pi_pos
  set s : ℝ → ℝ := fun t => -Real.log t / (2 * π) with hs
  have hs0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < s t := fun t ht =>
    div_pos (neg_pos.2 (Real.log_neg ht.1 ht.2)) (by positivity)
  have hee : ∀ t ∈ Ioo (0 : ℝ) 1, ee (ii (s t)) = t := fun t ht =>
    by
    rw [ee_ii (hs0 t ht)]; congr 1
    rw [show -(2 * π * s t) = Real.log t by simp only [hs]; field_simp, Real.exp_log ht.1]
  have hsc : ContinuousOn s (Ioo 0 1) :=
    (Real.continuousOn_log.mono fun t (ht : t ∈ Ioo (0 : ℝ) 1) => ht.1.ne').neg.div_const _
  have hyc : Continuous (ycay (ii (M.y j))) :=
    by
    unfold ycay
    exact
      (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (UpperHalfPlane.continuous_coe.sub continuous_const) fun z => conj_sub_ne z _
  have hLc := (M.hol j).upc
  refine
    ⟨fun t => F.η j * ycay (ii (M.y j)) (M.L j (ii (s t))), ?_, fun t ht => ⟨?_, ?_⟩, ?_,
      ?_⟩
  · exact
      continuousOn_const.mul
        ((hyc.comp hLc).comp_continuousOn (continuousOn_ii.comp hsc hs0))
  · rw [norm_mul, F.norm_η, one_mul]; exact norm_ycay_lt _ _
  · rw [F.P_end h, M.lift, hee t ht]
  · have h1 : Tendsto s (𝓝[<] 1) (𝓝[>] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt s 1 := ((Real.continuousAt_log one_ne_zero).neg.div_const _)
        have h2 := this.tendsto
        rw [show s 1 = 0 by simp [hs]] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t h2 h3
        exact hs0 t ⟨h3, h2⟩
    have h2 := (hyc.tendsto (ii (M.y j))).comp ((M.lim j).comp h1)
    rw [ycay_self] at h2
    simpa using h2.const_mul (F.η j)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hst : Tendsto s (𝓝[>] 0) atTop :=
      ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
        (by positivity))
    have hb : Tendsto (fun t => 2 * M.y j * (s t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hst).const_mul (2 * M.y j)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t h2 h3
    have hst0 := hs0 t ⟨h2, h3⟩
    set z := M.L j (ii (s t)) with hz
    have him : s t ≤ (z : ℂ).im :=
      by
      rw [hz, M.form, add_im, coe_ii hst0]
      have := M.im j _ (by simpa using ee_mem (ii (s t)))
      rw [coe_ii hst0] at this
      simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
        le_add_iff_nonneg_right, ge_iff_le]
      exact this
    obtain ⟨h4, h5, -, -⟩ := Center.Data.cay_add (F.norm_η j) hy (hst0.trans_le him)
    rw [cay_eq hy] at h5
    have h6 : s t ≤ ‖(z : ℂ) + Complex.I * M.y j‖ :=
      by
      refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
      simp only [add_im, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]; linarith
    rw [norm_sub_rev, ← div_eq_mul_inv, le_div_iff₀ hst0, ← h5]
    exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)

end MLC.FinOrb.Config

/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterDyn
public import LeanPool.MandelbrotLocalConnectivity.ArcOrder
public import LeanPool.MandelbrotLocalConnectivity.Shorten
public import LeanPool.MandelbrotLocalConnectivity.Delay

/-! # The setting of [Jas26b, Section 9] for a configuration at a center

`Short.Dyn` is constructed from `Config`. Its NEW field is Lemma 6.1(a), proved in
`MLC/CenterInj.lean`. ACCEPTED: the Böttcher coordinate at `∞`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb
open MLC.Short MLC.ArcOrder

/-- change of the base point and rotation: `ycay b (rb a b η z) = η ycay a z` -/
noncomputable def rb (a b : ℍ) (η : ℂ) (z : ℍ) : ℍ :=
  if h : ‖η * ycay a z‖ < 1 then ⟨cay b (η * ycay a z), cay_im b h⟩ else b

lemma rb_lt (a : ℍ) {η : ℂ} (hη : ‖η‖ = 1) (z : ℍ) : ‖η * ycay a z‖ < 1 := by
  rw [norm_mul, hη, one_mul]; exact norm_ycay_lt a z

lemma ycay_rb (a b : ℍ) {η : ℂ} (hη : ‖η‖ = 1) (z : ℍ) : ycay b (rb a b η z) = η * ycay a z := by
  rw [rb, dite_eq_left (rb_lt a hη z)]; exact ycay_cay b (rb_lt a hη z)

lemma rb_hol (a b : ℍ) {η : ℂ} (hη : ‖η‖ = 1) : Hol (up (rb a b η)) :=
  by
  refine
    hol_of (g := fun z => cay b (η * ((z - a) / (z - conj (a : ℂ))))) (fun z => ?_) fun z =>
      ?_
  · have h1 := ((hd_ycay a z).differentiableAt).const_mul η
    have h4 :
      DifferentiableAt ℂ (cay b) ((fun w : ℂ => η * ((w - a) / (w - conj (a : ℂ)))) z) :=
      diff_cay b (rb_lt a hη z)
    exact h4.comp (z : ℂ) h1
  · rw [up_apply, rb, dite_eq_left (rb_lt a hη z)]; rfl

lemma rb_rb (a b : ℍ) (z : ℍ) : rb b a 1 (rb a b 1 z) = z :=
  ycay_inj a (by rw [ycay_rb _ _ (by simp), ycay_rb _ _ (by simp), one_mul, one_mul])

/-- The motion between based half-plane coordinates as a homeomorphism. -/
noncomputable def rbHomeo (a b : ℍ) : ℍ ≃ₜ ℍ where
  toFun := rb a b 1
  invFun := rb b a 1
  left_inv := rb_rb a b
  right_inv := rb_rb b a
  continuous_toFun := (rb_hol a b (by simp)).upc
  continuous_invFun := (rb_hol b a (by simp)).upc

lemma Cov.rebase {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) (a b : ℍ) : Cov Y (p ∘ rb a b 1) where
  hol := h.hol.comp (rb_hol a b (by simp))
  cov := h.cov.comp_homeomorph (rbHomeo a b)
  maps := fun z => h.maps _
  surj := fun y hy => by
    obtain ⟨z, rfl⟩ := h.surj y hy
    exact ⟨rb b a 1 z, by rw [Function.comp_apply, rb_rb]⟩

/-- the escape rate in the Böttcher coordinate at `∞` -/
lemma Gr_boettcher {c : ℂ} {Φ : ℂ → ℂ} (h : Boettcher c Φ) {w : ℂ} (hw : 1 < ‖w‖) :
    Gr c (Φ w) = Real.log ‖w‖ :=
  by
  have hit : ∀ j : ℕ, (f c)^[j] (Φ w) = Φ (w ^ 2 ^ j) ∧ 1 < ‖w ^ 2 ^ j‖ := fun j => by
    induction j with
    | zero => simpa using hw
    | succ j
      ih =>
      have e : w ^ 2 ^ (j + 1) = (w ^ 2 ^ j) ^ 2 := by rw [← pow_mul, pow_succ]
      refine ⟨by rw [Function.iterate_succ_apply', ih.1, h.step _ ih.2, e], ?_⟩
      rw [e, norm_pow]; exact one_lt_pow₀ ih.2 two_ne_zero
  have hlog := Real.log_pos hw
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hu : Tendsto (fun j : ℕ => ‖w ^ 2 ^ j‖) atTop atTop :=
    by
    have h3 : Tendsto (fun j : ℕ => Real.exp ((2 : ℝ) ^ j * Real.log ‖w‖)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (h2.atTop_mul_const hlog)
    refine h3.congr fun j => ?_
    rw [norm_pow,
      show (2 : ℝ) ^ j * Real.log ‖w‖ = ((2 ^ j : ℕ) : ℝ) * Real.log ‖w‖ by push_cast; rfl,
      Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have h4 : Tendsto (fun j : ℕ => ‖Φ (w ^ 2 ^ j) / w ^ 2 ^ j‖) atTop (𝓝 1) :=
    by
    have := (h.norm.comp (tendsto_norm_atTop_iff_cobounded.1 hu)).norm
    simpa using this
  have h5 :
    Tendsto (fun j : ℕ => Real.log ‖Φ (w ^ 2 ^ j) / w ^ 2 ^ j‖ / 2 ^ j + Real.log ‖w‖) atTop
      (𝓝 (0 + Real.log ‖w‖)) :=
    by
    refine Tendsto.add_const _ ?_
    have h6 := (Real.continuousAt_log one_ne_zero).tendsto.comp h4
    rw [Real.log_one] at h6
    exact h6.div_atTop h2
  rw [zero_add] at h5
  refine tendsto_nhds_unique (Gr_tendsto c (Φ w)) (h5.congr' ?_)
  filter_upwards [h4.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    hu.eventually_gt_atTop 2] with j a1 a2
  have h0 : 0 < ‖w ^ 2 ^ j‖ := by linarith
  have h7 : 1 < ‖Φ (w ^ 2 ^ j)‖ := by rw [norm_div, lt_div_iff₀ h0] at a1; linarith
  rw [(hit j).1, Lp, max_eq_right h7.le, norm_div, Real.log_div (by linarith) h0.ne',
    norm_pow, Real.log_pow]
  push_cast; field_simp; ring

/-- the external rays, parametrized by depth -/
noncomputable def eray (Φ : ℂ → ℂ) (ϑ d : ℝ) : ℂ := Φ (exp (((2 : ℝ) ^ (-d) : ℝ) + 2 * π * ϑ * I))

lemma eray_norm (ϑ d : ℝ) :
    ‖exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * ϑ * I)‖ = Real.exp ((2 : ℝ) ^ (-d)) := by
  rw [norm_exp]; congr 1; simp [mul_re]

lemma eray_lt (ϑ d : ℝ) : 1 < ‖exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * ϑ * I)‖ := by
  rw [eray_norm, Real.one_lt_exp_iff]; positivity

namespace Config
variable {C : ℝ}

lemma Gr_w (K : Config C) (i : ℤ) : Gr K.c (K.w i) = 0 := by
  have h1 : ∀ m : ℕ, (f K.c)^[m] (K.w i) = K.w (i + m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, K.w_step]; push_cast; rw [add_assoc]
  have h2 := Gr_iter K.c (K.w i) (K.k * K.nm)
  rw [h1, K.w_per] at h2
  have h3 : (1 : ℝ) < 2 ^ (K.k * K.nm) := one_lt_pow₀ one_lt_two K.n_pos.ne'
  nlinarith [Gr_nonneg K.c (K.w i)]

/-- the basins lie in the filled Julia set -/
lemma Gr_B (K : Config C) (i : ℤ) {b : ℂ} (hb : ‖b‖ < 1) : Gr K.c (K.B i b) = 0 :=
  by
  have hF1 : ∀ b : ℂ, ‖b‖ < 1 → (f K.c)^[K.k * K.nm] (K.B i b) = K.B i (b ^ 2) :=
    fun b hb => by
    have a1 := K.B_iter (K.k * K.nm) i b hb
    rwa [K.cnt_n, pow_one, show K.B (i - (K.k * K.nm : ℕ)) = K.B i by
      have := K.B_per (i - (K.k * K.nm : ℕ));
        rw [sub_add_cancel] at this; exact this.symm] at
      a1
  have h1 : ∀ j : ℕ, Gr K.c (K.B i b) ≤ Gr K.c (K.B i (b ^ 2 ^ j)) := fun j => by
    induction j with
    | zero => simp
    | succ j
      ih =>
      have hbj : ‖b ^ 2 ^ j‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hb (by positivity)
      rw [show b ^ 2 ^ (j + 1) = (b ^ 2 ^ j) ^ 2 by rw [← pow_mul, pow_succ], ← hF1 _ hbj,
        Gr_iter]
      have h3 : (1 : ℝ) ≤ 2 ^ (K.k * K.nm) := one_le_pow₀ one_le_two
      nlinarith [Gr_nonneg K.c (K.B i (b ^ 2 ^ j))]
  have h2 : Tendsto (fun j : ℕ => b ^ 2 ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h3 :
    Tendsto (fun j : ℕ => Gr K.c (K.B i (b ^ 2 ^ j))) atTop (𝓝 (Gr K.c (K.B i 0))) :=
    ((MLC.Delay.Gr_continuous K.c).tendsto _).comp
      ((((K.B_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt.tendsto).comp
        h2)
  rw [K.B_zero, K.Gr_w] at h3
  exact le_antisymm (ge_of_tendsto' h3 h1) (Gr_nonneg _ _)

theorem exists_shortDyn (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hC : 1 ≤ C) :
    ∃ C' : ℝ,
      C ≤ C' ∧
        ∀ (K : Config C) (Φ : ℂ → ℂ),
          Boettcher K.c Φ →
            ∃ (D : Center.Data C') (Z : Short.Dyn D),
              D.k = K.k ∧
                D.nm = K.nm ∧
                  D.ν = K.ν ∧
                    D.ν' = K.ν' ∧
                      Z.c = K.c ∧
                        Z.w = K.w ∧ Z.B = K.B ∧ Z.ray = eray Φ ∧ ∀ i, Z.p i o = K.v i :=
  by
  obtain ⟨A, hA, h61⟩ := lemma_6_1a_all (C := C) hU hU' hGB hC
  set C₂ := max C A
  have hCC : C ≤ C₂ := le_max_left _ _
  obtain ⟨C', hC', hd⟩ := data_of (C := C₂) hU' hGB (hC.trans hCC)
  have hAC : A ≤ C' := (le_max_right _ _).trans hC'
  refine ⟨C', hCC.trans hC', fun K Φ hΦ => ?_⟩
  set K₂ := K.mono hC hCC
  obtain ⟨M⟩ := K₂.exists_models hU
  obtain ⟨F⟩ := exists_frame M
  obtain ⟨D, X, hDk, hDnm, hDν, hDν', -, -, -, -, hDI, hDη, hDy, hDτ, -⟩ := hd K₂ M F
  have hY : K₂.Y = (range K.w)ᶜ := by rw [Y, S_eq]; rfl
  have hn : D.k * D.nm = K.k * K.nm := by rw [hDk, hDnm]; rfl
  have hpM : ∀ (i : ℤ) (z : ℍ), M.q i (rb o (M.a i) 1 z) = M.P i (ycay o z) := fun i z => by
    rw [← M.P_ycay, ycay_rb _ _ (by simp), one_mul]
  have hpo : ∀ i, (M.q i ∘ rb o (M.a i) 1) o = K.v i := fun i => by
    rw [Function.comp_apply, hpM, ycay_self, ← ycay_self (M.a i), M.P_ycay, M.q_a]; rfl
  refine
    ⟨D, {
        c := K.c, w := K.w, w_zero := K.w_zero
        w_succ := fun i => (K.w_step i).symm
        w_per := fun i => by rw [hn]; exact K.w_per i
        w_ne := fun i j h => K.w_ne i j (by rwa [hn] at h)
        p := fun i => M.q i ∘ rb o (M.a i) 1
        p_cov := fun i => by rw [← hY]; exact (M.cov_q i).rebase _ _
        p_per := fun i =>
          by
          have h4 : (K₂.nm : ℤ) ∣ (i + D.nm) - i := ⟨1, by rw [hDnm]; ring⟩
          simp only [M.q_congr h4, M.a_congr h4]
        vertex := fun i j h => by
          rw [hpo, hpo] at h
          have := K.v_inj i j h.symm
          rw [hDnm]; exact this
        p_J := fun i m z =>
          by
          rw [Function.comp_apply, Function.comp_apply, hpM, hpM, Center.Data.ycay_J, hDI]
          exact F.lift_P i m (norm_ycay_lt o z)
        B := K.B, B_diff := K.B_diff, B_inj := K.B_inj, B_zero := K.B_zero
        B_per := fun i => by rw [hn]; exact K.B_per i
        B_disj := fun i j h a b ha hb he =>
          Set.disjoint_left.1 (K.B_disj i j (by rwa [hn] at h))
            ⟨a, mem_ball_zero_iff.2 ha, rfl⟩ ⟨b, mem_ball_zero_iff.2 hb, he.symm⟩
        B_dyn := fun i b hb => by simp only [hn]; exact K.B_step i b hb
        B_Gr := fun i b hb => K.Gr_B i hb
        Φ := fun i z => rb (ii (M.y i)) o (F.η i) (M.L i z)
        Φ_hol := fun i => (rb_hol _ _ (F.norm_η i)).up_comp (M.hol i)
        Φ_p := fun i z => by
          rw [Function.comp_apply, hpM, ycay_rb _ _ (F.norm_η i), F.P_end (by simp),
            M.lift];
          rfl
        Φ_zero := fun i => ?_
        Φ_arm := fun i s hs => ?_
        ray := eray Φ
        ray_cont := fun ϑ => ?_
        ray_Gr := fun ϑ d => by
          rw [eray, Gr_boettcher hΦ (eray_lt ϑ d), eray_norm, Real.log_exp]
        ray_dyn := fun ϑ d => ?_
        sep := fun i => ?_ }, hDk, hDnm, hDν, hDν', rfl, rfl, rfl, rfl, hpo⟩
  · have e :
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        rb (ii (M.y i)) o (F.η i) (M.L i (ii s)) =
          rb (ii (M.y i)) o (F.η i) (M.L i (Short.pt 0 s)) :=
      by
      filter_upwards [self_mem_nhdsWithin] with s hs
      congr 2
      exact UpperHalfPlane.ext (by rw [coe_ii hs, pt_coe hs]; apply Complex.ext <;> simp)
    refine Tendsto.congr' e ?_
    have h1 :
      Tendsto (fun s : ℝ => rb (ii (M.y i)) o (F.η i) (M.L i (ii s))) (𝓝[>] 0)
        (𝓝 (rb (ii (M.y i)) o (F.η i) (ii (M.y i)))) :=
      ((rb_hol _ _ (F.norm_η i)).upc.tendsto _).comp (M.lim i)
    have h2 : rb (ii (M.y i)) o (F.η i) (ii (M.y i)) = o :=
      ycay_inj o (by rw [ycay_rb _ _ (F.norm_η i), ycay_self, ycay_self, mul_zero])
    rwa [h2] at h1
  · have e : Short.pt 0 s = ii s :=
      UpperHalfPlane.ext (by rw [coe_ii hs, pt_coe hs]; apply Complex.ext <;> simp)
    rw [e, ycay_rb _ _ (F.norm_η i), (arm_eq F D hDη hDy hDτ i hs).2, Frame.pt]
  · refine hΦ.diff.continuousOn.comp_continuous ?_ fun d => eray_lt ϑ d
    have : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) :=
      continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero
    fun_prop
  · rw [eray, hΦ.step _ (eray_lt ϑ d), eray, ← exp_natCast_mul]
    congr 2
    rw [show -(d - 1) = -d + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]; push_cast;
    ring
  · obtain ⟨-, ⟨j, h1, h2⟩, -⟩ := h61 K i
    exact ⟨j, by rw [hn]; exact h1, h2.trans (by gcongr)⟩

end Config
end MLC.FinOrb

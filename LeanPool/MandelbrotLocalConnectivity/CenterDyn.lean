/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterInj
public import LeanPool.MandelbrotLocalConnectivity.ArmLoop

/-! # The setting of [Jas26b, Section 11] for a configuration at a center

`ArmLoop.Dyn` is constructed from `Config`. Its NEW fields are Lemma 6.1(a) and Lemma 6.9(d),
proved in `MLC/CenterInj.lean`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

/-- a larger constant -/
def Config.mono {C C₂ : ℝ} (hC : 1 ≤ C) (h : C ≤ C₂) (K : Config C) : Config C₂ :=
  { K with
    der := K.der.trans (by gcongr)
    der_k := by
      have hk0 : (0 : ℝ) < K.k := by have := K.two_le; exact_mod_cast (by omega : 0 < K.k)
      exact le_trans (by gcongr) K.der_k }

namespace Config
variable {C : ℝ}
open MLC.ArmLoop (Inj S₀)
open _root_.MLC.Cusp (spacing)

/--
PROVED where used (`SatConf.exists_config`; Riemann, Carathéodory; [Mil00b, Lemma 4.6]): the
closed basins at the center are closed disks, and the internal coordinates extend to
homeomorphisms of the closed disk. -/
def ClosedBasins (K : Config C) : Prop :=
  ∀ i,
    ∃ β : ℂ → ℂ,
      ContinuousOn β (closedBall 0 1) ∧ InjOn β (closedBall 0 1) ∧ EqOn β (K.B i) (ball 0 1)

lemma closedBall_sub {β : ℂ → ℂ} (h : ContinuousOn β (closedBall 0 1)) {s : Set ℂ}
    (hs : IsClosed s) (hb : ∀ b ∈ ball (0 : ℂ) 1, β b ∈ s) :
    ∀ b ∈ closedBall (0 : ℂ) 1, β b ∈ s := fun b hb' =>
  by
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hb' h
  exact
    hs.closure_subset_iff.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb x hx)
      (h.image_closure ⟨b, hb', rfl⟩)

theorem exists_armDyn (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hC : 1 ≤ C) :
    ∃ C' : ℝ,
      C ≤ C' ∧
        ∀ K : Config C,
          K.ClosedBasins →
            ∃ G : ArmLoop.Dyn C',
              G.D.k = K.k ∧
                G.D.nm = K.nm ∧
                  G.D.ν = K.ν ∧
                    G.D.ν' = K.ν' ∧
                      G.c = K.c ∧
                        G.w = K.w ∧
                          (∀ i, EqOn (G.β i) (K.B i) (ball 0 1)) ∧ G.β 1 1 = K.v 1 :=
  by
  obtain ⟨A, hA, h61⟩ := lemma_6_1a_all (C := C) hU hU' hGB hC
  obtain ⟨ρ, hρ, hρ1, h69⟩ := lemma_6_9d (C := C) hU hU' hGB hC
  set C₂ := max C (max (1 / ρ) (8 * A))
  have hCC : C ≤ C₂ := le_max_left _ _
  obtain ⟨C', hC', hd⟩ := data_of (C := C₂) hU' hGB (hC.trans hCC)
  have hρC : 1 / C' ≤ ρ :=
    by
    have h1 : 1 / ρ ≤ C' := ((le_max_left _ _).trans (le_max_right _ _)).trans hC'
    rw [one_div]; rw [one_div] at h1; exact inv_le_of_inv_le₀ hρ h1
  have hAC : 8 * A ≤ C' := ((le_max_right _ _).trans (le_max_right _ _)).trans hC'
  refine ⟨C', hCC.trans hC', fun K hcar => ?_⟩
  set K₂ := K.mono hC hCC
  obtain ⟨M⟩ := K₂.exists_models hU
  obtain ⟨F⟩ := exists_frame M
  obtain ⟨D, X, hDk, hDnm, hDν, hDν', -, -, -, -, hDI, hDη, hDy, hDτ, -⟩ := hd K₂ M F
  have hY : K₂.Y = (range K.w)ᶜ := by rw [Y, S_eq]; rfl
  have hYK : K.Y = (range K.w)ᶜ := by rw [Y, S_eq]
  have hn : D.k * D.nm = K.k * K.nm := by rw [hDk, hDnm]; rfl
  choose β h1 h2 h3 using hcar
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hβv : ∀ i, β i 1 = K.v i := fun i =>
    by
    have a1 : Tendsto (fun t : ℝ => β i t) (𝓝[<] 1) (𝓝 (β i 1)) :=
      by
      have a2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝[closedBall 0 1] 1) :=
        by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have :=
            (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1));
          simpa using this
        · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
          rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le];
          exact ht.2.le
      exact (h1 i 1 (by simp)).tendsto.comp a2
    refine tendsto_nhds_unique (a1.congr' ?_) (K.B_lim i)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact
      h3 i (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)
  have hInj : ∀ {z : ℂ}, Inj K.Y z ρ → Inj (range K.w)ᶜ z (1 / C') := fun {z} h P hP hP0 =>
    Set.InjOn.mono
      (show
        {u : ℂ | ‖u‖ < 1 ∧ MLC.ArmLoop.dd 0 u < 1 / C'} ⊆
          {u : ℂ | ‖u‖ < 1 ∧ MLC.ArmLoop.dd 0 u < ρ}
        from fun u hu => ⟨hu.1, lt_of_lt_of_le hu.2 hρC⟩)
      (h P (by rw [hYK]; exact hP) hP0)
  have hF1 : ∀ i, ∀ b ∈ ball (0 : ℂ) 1, (f K.c)^[K.k * K.nm] (β i b) = β i (b ^ 2) :=
    fun i b hb => by
    have hb' := mem_ball_zero_iff.1 hb
    have hb2 : b ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hb' two_ne_zero
    have a1 := K.B_iter (K.k * K.nm) i b hb'
    rw [K.cnt_n, pow_one, show K.B (i - (K.k * K.nm : ℕ)) = K.B i by
      have := K.B_per (i - (K.k * K.nm : ℕ));
        rw [sub_add_cancel] at this; exact this.symm] at a1
    rw [h3 i hb, h3 i hb2, a1]
  refine
    ⟨{  D := D, c := K.c, w := K.w
        w_one := by have := K.w_step 0; rw [K.w_zero] at this; simpa [f] using this.symm
        w_succ := fun i => (K.w_step i).symm
        w_eq := fun i j => ?_
        β := β, β_cont := h1, β_inj := h2
        β_diff := fun i => (K.B_diff i).congr fun b hb => h3 i hb
        β_zero := fun i => by rw [h3 i hb0, K.B_zero]
        β_F := fun i b hb => ?_
        β_w := fun i b hb hb0' => ?_
        pr := M.P 1
        pr_univ := by rw [← hY]; exact (M.cov_q 1).univ (M.a 1)
        pr_zero := by
          rw [hβv]
          have h := M.P_ycay 1 (M.a 1)
          rwa [ycay_self, M.q_a] at h
        pr_R := fun u hu => ?_
        pr_arm := fun s hs => ?_
        arm_zero := ?_
        inj_arm := fun b hb => ?_
        disk := fun i => ?_ }, hDk, hDnm, hDν, hDν', rfl, rfl, fun i => h3 i, hβv 1⟩
  · rw [hn]
    constructor
    · intro h; by_contra hne; exact K.w_ne j i hne h
    · intro h; exact per K.w_per h
  · rw [hn]
    have hsq : ContinuousOn (fun b : ℂ => β i (b ^ 2)) (closedBall 0 1) :=
      (h1 i).comp (by fun_prop) fun b hb => by
        rw [mem_closedBall_zero_iff] at hb ⊢
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hb
    have hFc : ContinuousOn (fun b : ℂ => (f K.c)^[K.k * K.nm] (β i b)) (closedBall 0 1) :=
      ((differentiable_f K.c).iterate _).continuous.comp_continuousOn (h1 i)
    have a1 :=
      closedBall_sub (hFc.sub hsq) (isClosed_singleton (x := (0 : ℂ)))
        (fun b hb => by rw [mem_singleton_iff]; exact sub_eq_zero.2 (hF1 i b hb)) b
        (mem_closedBall_zero_iff.2 hb)
    exact sub_eq_zero.1 (mem_singleton_iff.1 a1)
  · rintro ⟨j, hj⟩
    by_cases hij : ((K.k * K.nm : ℕ) : ℤ) ∣ j - i
    · have a1 : β i b = β i 0 := by rw [← hj, h3 i hb0, K.B_zero]; exact per K.w_per hij
      exact hb0' (h2 i (mem_closedBall_zero_iff.2 hb) (by simp) a1)
    · have hO : IsOpen (K.B j '' ball 0 1) :=
        MLC.Chart.isOpen_image_disk (K.B_diff j) (K.B_inj j)
      have a1 :=
        closedBall_sub (h1 i) hO.isClosed_compl
          (fun b hb h => by
            rw [h3 i hb] at h
            exact Set.disjoint_left.1 (K.B_disj i j hij) ⟨b, hb, rfl⟩ h)
          b (mem_closedBall_zero_iff.2 hb)
      exact a1 ⟨0, hb0, by rw [K.B_zero, hj]⟩
  · have a1 := F.lift_P 1 (K₂.k * K₂.nm) hu
    have a2 : M.P (1 - (K₂.k * K₂.nm : ℕ)) = M.P 1 :=
      by
      have h4 : (K₂.nm : ℤ) ∣ (1 - (K₂.k * K₂.nm : ℕ)) - 1 := ⟨-K₂.k, by push_cast; ring⟩
      funext u; rw [Models.P, Models.P, M.q_congr h4, M.a_congr h4]
    rw [a2] at a1
    have a3 : D.R 1 = F.I 1 (K₂.k * K₂.nm) := by
      change D.I 1 (D.k * D.nm) = _
      rw [hDI, hDk, hDnm]
    rw [a3, hDk, hDnm]; exact a1
  · obtain ⟨-, a1⟩ := arm_eq F D hDη hDy hDτ 1 hs
    have hlt : Real.exp (-(2 * π * s)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [mul_pos Real.pi_pos hs]
    rw [a1, Frame.pt, F.P_end (by simp), M.lift, ee_ii hs,
      h3 1
        (by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hlt)]
    rfl
  · have a1 :
      Tendsto (fun s : ℝ => F.η 1 * ycay (ii (M.y 1)) (M.L 1 (ii s))) (𝓝[>] 0)
        (𝓝 (F.η 1 * ycay (ii (M.y 1)) (ii (M.y 1)))) :=
      by
      refine Tendsto.const_mul _ (Tendsto.comp (g := ycay (ii (M.y 1))) ?_ (M.lim 1))
      exact
        (hd_ycay (ii (M.y 1)) (ii (M.y 1))).continuousAt.tendsto.comp
          (UpperHalfPlane.continuous_coe.tendsto (ii (M.y 1)))
    rw [ycay_self, mul_zero] at a1
    refine a1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using
      (arm_eq F D hDη hDy hDτ 1 hs).2.symm
  · obtain ⟨b1, b2, b3⟩ := h69 K 1
    rcases hb with hb | ⟨t, ht, rfl⟩
    · rw [h3 1 (by rw [mem_ball_zero_iff, hb]; norm_num)]; exact hInj (b1 b hb)
    · rcases ht.2.lt_or_eq with h | rfl
      · have ht' : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
          exact h
        rw [h3 1 ht']
        exact hInj (b2 t ht.1 h)
      · rw [ofReal_one, hβv]; exact hInj b3
  · obtain ⟨-, -, b3⟩ := h61 K i
    have himg : β i '' ball 0 (1 / 2) = K.B i '' ball 0 (1 / 2) :=
      Set.image_congr fun b hb => h3 i (ball_subset_ball (by norm_num) hb)
    rw [himg]
    refine (ball_subset_ball ?_).trans b3
    exact div_le_div_of_nonneg_left (Metric.infDist_nonneg) (by linarith) hAC

end Config
end MLC.FinOrb

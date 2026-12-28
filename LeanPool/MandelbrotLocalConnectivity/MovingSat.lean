/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Moving
public import LeanPool.MandelbrotLocalConnectivity.AreaMap
public import LeanPool.MandelbrotLocalConnectivity.SatRoot
public import LeanPool.MandelbrotLocalConnectivity.Thick

/-! # The setting of [Jas26b, Section 7] for an actual satellite component

`exists_movingSat`: the structure `Moving.Sat`, whose fields labelled NEW are Lemma 5.3(a), Lemma
4.1(b),(c) and, at the center, Lemmas 6.4 and 6.5, is
constructed from `AMap.SatCore`, `FinOrb.Comp` and the configuration at the center. -/

public section

open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate UpperHalfPlane

namespace MLC.MovSat
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.Moving

/-- based disks at the same point differ by a rotation -/
lemma based_rot {Y : Set ℂ} {α : ℂ} {pp P : ℂ → ℂ} (B : Based Y α pp) (B' : Based Y α P) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, P (ω * u) = pp u :=
  by
  obtain ⟨F, hF⟩ := exists_isLift B B' (Homeomorph.refl ℂ) (fun z hz => hz) rfl
  obtain ⟨G, hG, hGF, -⟩ := hF.inverse B B' (H := Homeomorph.refl ℂ) (fun z => Iff.rfl) rfl
  have hhol :
    ∀ {p₁ p₂ h H : ℂ → ℂ},
      Based Y α p₁ →
        Based Y α p₂ →
          IsLift p₁ p₂ H h → (∀ z, H z = z) → DifferentiableOn ℂ h (ball 0 1) :=
    fun {p₁ p₂ h H} b1 b2 hh hH =>
    hol_of_comp isOpen_ball hh.cont b1.diff
      (fun x hx => ⟨_, b2.deriv_ne (hh.maps x hx), b2.hasDerivAt (hh.maps x hx)⟩)
      fun x hx => by rw [hh.eq x hx, hH]
  have dF := hhol B B' hF fun _ => rfl
  have dG := hhol B' B hG fun _ => rfl
  have hFG : F ∘ (fun z : ℂ => z) = F := rfl
  have h1 : ‖deriv F 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball dF
      (fun x hx => by rw [hF.zero]; exact ball_subset_closedBall (hF.maps x hx)) one_pos
  have h2 : ‖deriv G 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball dG
      (fun x hx => by rw [hG.zero]; exact ball_subset_closedBall (hG.maps x hx)) one_pos
  have aF := (dF.differentiableAt (ball_mem_nhds (0 : ℂ) one_pos)).hasDerivAt
  have aG := (dG.differentiableAt (ball_mem_nhds (0 : ℂ) one_pos)).hasDerivAt
  have h3 : deriv G 0 * deriv F 0 = 1 :=
    by
    have h4 : HasDerivAt (G ∘ F) (deriv G 0 * deriv F 0) 0 :=
      HasDerivAt.comp _ (by rw [hF.zero]; exact aG) aF
    refine (h4.congr_of_eventuallyEq (f₁ := fun z => z) ?_).unique (hasDerivAt_id' 0)
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hGF z hz).symm
  have h5 : ‖deriv F 0‖ = 1 := by
    have := congrArg norm h3
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (deriv F 0), norm_nonneg (deriv G 0)]
  refine ⟨deriv F 0, h5, fun u hu => ?_⟩
  have h6 :=
    affine_of_mapsTo_ball_of_norm_dslope_eq_div dF (R₂ := 1)
      (fun x hx => by rw [hF.zero]; exact ball_subset_closedBall (hF.maps x hx)) zero_D
      (by rw [dslope_same, h5, div_one])
  have h7 := h6 hu
  simp only [hF.zero, dslope_same, zero_add, sub_zero, smul_eq_mul] at h7
  rw [mul_comm, ← h7]; exact hF.eq u hu

lemma dD_rot {ω : ℂ} (hω : ‖ω‖ = 1) (u v : ℂ) : dD (ω * u) (ω * v) = dD u v := by
  have h1 : conj (ω * v) * (ω * u) = conj v * u := by
    have : conj ω * ω = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hω]; simp
    rw [map_mul]; linear_combination (conj v * u) * this
  rw [dD, dD, MLC.Pick.φ, MLC.Pick.φ, h1, ← mul_sub, mul_div_assoc, norm_mul, hω, one_mul]

lemma dD_ycay (a x y : ℍ) : dD (ycay a x) (ycay a y) = dist x y :=
  by
  have hne : ∀ z w : ℍ, (z : ℂ) - conj (w : ℂ) ≠ 0 := fun z w h =>
    by
    have := congrArg Complex.im h
    simp at this; have := z.im_pos; have := w.im_pos; linarith
  have hne' : ∀ z w : ℍ, conj (z : ℂ) - (w : ℂ) ≠ 0 := fun z w h =>
    hne w z (by linear_combination -h)
  have h1 :
    MLC.Pick.φ (ycay a y) (ycay a x) =
      ((a - conj (y : ℂ)) / (y - conj (a : ℂ))) * ycay y x :=
    by
    have e1 := hne x a; have e2 := hne y a; have e3 := hne' y a; have e4 := hne x y;
    have e5 := hne a a
    have e6 : conj (ycay a y) = (conj (y : ℂ) - conj (a : ℂ)) / (conj (y : ℂ) - a) := by
      simp [ycay]
    have e7 :
      1 - conj (ycay a y) * ycay a x =
        (a - conj (a : ℂ)) * (conj (y : ℂ) - x) /
          ((conj (y : ℂ) - a) * (x - conj (a : ℂ))) :=
      by rw [e6, ycay]; field_simp; ring
    have e8 : conj (y : ℂ) - (x : ℂ) ≠ 0 := hne' y x
    rw [MLC.Pick.φ, e7, ycay, ycay, ycay]
    have e9 : (x : ℂ) - conj (y : ℂ) = -(conj (y : ℂ) - x) := by ring
    have e10 :
      ((x : ℂ) - a) / (x - conj (a : ℂ)) - (y - a) / (y - conj (a : ℂ)) =
        (a - conj (a : ℂ)) * (x - y) / ((x - conj (a : ℂ)) * (y - conj (a : ℂ))) :=
      by rw [div_sub_div _ _ e1 e2]; congr 1; ring
    rw [e9, e10]; field_simp; ring
  have h2 : ‖((a : ℂ) - conj (y : ℂ)) / ((y : ℂ) - conj (a : ℂ))‖ = 1 := by
    rw [norm_div, ← RCLike.norm_conj ((a : ℂ) - conj (y : ℂ)), map_sub, conj_conj,
      norm_sub_rev, div_self (norm_ne_zero_iff.2 (hne y a))]
  have h3 := dd_ycay y x
  rw [MLC.ArmLoop.dd, ← MLC.ArmLoop.pd_eq_φ] at h3
  rw [dD, h1, norm_mul, h2, one_mul, ← h3]
  simp [MLC.Pick.φ]

variable {C : ℝ}

lemma based_of (K : Config C) (M : Config.Models K) (i : ℤ) : Based K.Y (K.v i) (M.P i) :=
  have h := M.diskCov i
  ⟨h.diff, h.cov, fun u hu => h.maps u (mem_D.1 hu), h.zero⟩

private lemma marked_points_at_center {κ : ℝ} {ψ : ℂ → ℂ} {k nm : ℕ}
    (hcomp : Comp κ ψ (k * nm)) (hκ0 : 0 < κ) (K : Config C)
    (hKc : K.c = ψ 0) (hKk : K.k = k) (hKnm : K.nm = nm) :
    SatRoot.W ψ (k * nm) 0 = range K.w := by
  obtain ⟨z, hz⟩ := hcomp.att 0 (by simp)
  obtain ⟨i, hi⟩ := IsCycle.exists_of_mem (hz.mult_eq_zero.1 rfl)
  have h1 := isCycle_shift hz i
  rw [hi] at h1
  rw [(lemma_4_1_c hcomp hκ0).2 0 (by simp) 0 h1, ← K.S_eq]
  have hit : ∀ j : ℕ, (f (ψ 0))^[j] 0 = K.w j := fun j =>
    by
    rw [← hKc]
    induction j with
    | zero => simp [K.w_zero]
    | succ j ih => rw [iterate_succ_apply', ih, K.w_step]; push_cast; rfl
  congr 1
  rw [cyc, Config.S, Config.n, hKk, hKnm]
  exact Finset.image_congr fun j _ => hit j

/-- **Section 7 applies to every satellite component.** -/
theorem exists_movingSat (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) (hC : 1 ≤ C) :
    ∃ K₀ : Moving.Consts,
      ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
        SatCore κ εF ψp ψ nm k ξ V →
          Comp κ ψ (k * nm) →
            ∀ (K : Config C) (s : ℕ),
              K.c = ψ 0 →
                K.k = k →
                  K.nm = nm →
                    (∀ i, K.v i = lab (ψ 0) nm (V 0) (i + s)) →
                      ∃ S : Moving.Sat K₀,
                        S.k = k ∧
                          S.nm = nm ∧
                            S.ψ = ψ ∧
                              S.ξ = ξ ∧
                                S.W = SatRoot.W ψ (k * nm) ∧
                                  S.W 0 = range K.w ∧
                                    (∀ i, S.V i 0 = K.v i) ∧
                                      ∀ i μ,
                                        ‖μ‖ < 1 → S.V i μ = lab (ψ μ) nm (V μ) (i + s) :=
  by
  obtain ⟨cV, C₃, hcV, hcV2, hC₃, H⟩ := lemma_5_3 hS hB hP hκ hεF hFκ
  obtain ⟨a₁, k₁, ha₁, h65⟩ := Config.lemma_6_5 (C := C) hU' hGB hC
  obtain ⟨C', hCC', hdata⟩ := Config.data_of (C := C) hU' hGB hC
  obtain ⟨C₅, hC₅, h64⟩ := Center.Data.lemma_6_4 (hC.trans hCC')
  set c₉ := min cV (min εF (1 / 4))
  have hc1 : c₉ ≤ cV := min_le_left _ _
  have hc2 : c₉ ≤ εF := (min_le_right _ _).trans (min_le_left _ _)
  have hsub : ball (0 : ℂ) (1 + c₉) ⊆ ball 0 (1 + cV) := ball_subset_ball (by linarith)
  refine
    ⟨{  c₉ := c₉, cV := cV, CZ := C₃, a₁ := a₁, k₁ := k₁, C₅ := C₅
        c₉_pos := lt_min hcV (lt_min hεF (by norm_num)),
        c₉_le := (min_le_right _ _).trans (min_le_right _ _)
        cV_pos := hcV, cV_le := hcV2.le, one_le_CZ := hC₃, one_le_a₁ := by linarith },
      fun ψp ψ nm k ξ V D hcomp K s hKc hKk hKnm hKv => ?_⟩
  obtain ⟨G, Z, ⟨hG, hGV, hne, hZ, hmu, hZC, -, -, hZre⟩, -, -⟩ := H ψp ψ nm k ξ V D
  have hnm := D.nm_pos
  have hκ0 := hκ.1
  have hψ : DifferentiableOn ℂ ψ (ball 0 (1 + κ)) := D.chart.diff
  have hψ' : DifferentiableOn ℂ ψ (ball 0 (1 + c₉)) :=
    hψ.mono (ball_subset_ball (by linarith))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hcyc : ∀ μ ∈ ball (0 : ℂ) (1 + c₉), IsCycle (ψ μ) nm (G μ) (m nm (ψ μ) (G μ)) :=
    fun μ hμ => ⟨hnm, hG.per μ (hsub hμ), rfl⟩
  set VV : ℤ → ℂ → ℂ := fun i μ => lab (ψ μ) nm (G μ) (i + s) with hVV
  have hVv : ∀ i, VV i 0 = K.v i := fun i => by
    rw [hKv]; simp only [hVV]
    rw [hGV h0]
  -- The critical cycle.
  have hW0 := marked_points_at_center hcomp hκ0 K hKc hKk hKnm
  have hY : (SatRoot.W ψ (k * nm) 0)ᶜ = K.Y := by rw [hW0, Config.Y, K.S_eq]
  obtain ⟨M⟩ := K.exists_models hU
  obtain ⟨F⟩ := Config.exists_frame M
  obtain ⟨E, X, hEk, hEn, -, -, -, -, -, -, hEI, -⟩ := hdata K M F
  have hPn : ∀ i : ℤ, M.P (i - (k * nm : ℕ)) = M.P i := fun i =>
    by
    have h4 : (K.nm : ℤ) ∣ (i - (k * nm : ℕ)) - i := ⟨-k, by rw [hKnm]; push_cast; ring⟩
    funext u; rw [Config.Models.P, Config.Models.P, M.q_congr h4, M.a_congr h4]
  refine
    ⟨{  k := k, nm := nm, ψ := ψ, ξ := ξ, V := VV, W := SatRoot.W ψ (k * nm), Z := Z
        two_le := D.two_le, nm_pos := hnm, prim := D.prim
        ψ_diff := hψ'
        W_loc := fun μ₀ hμ h1 =>
          (lemma_4_1_c hcomp hκ0).1 μ₀ (by change ‖μ₀‖ < 1 + c₉ at hμ; linarith) h1
        V_diff := fun i => differentiableOn_iter hψ' (hG.diff.mono hsub) _
        V_dyn := fun i μ hμ => by
          simp only [hVV]
          rw [show i + 1 + (s : ℤ) = i + s + 1 by ring]; exact lab_step hnm (hcyc μ hμ).fix _
        V_per := fun i => by
          funext μ
          simp only [hVV]
          rw [show i + nm + (s : ℤ) = i + s + nm by ring]
          exact lab_per _ _ _ _
        V_inj := fun i j μ hμ h => by
          have h' := lab_inj (hcyc μ hμ) h.symm
          rwa [add_sub_add_right_eq_sub] at h'
        mult := fun i μ hμ =>
          by
          have h1 := lab_isCycle (hcyc μ hμ) (i + s)
          rw [show deriv (f (ψ μ))^[nm] (VV i μ) = m nm (ψ μ) (G μ) from h1.mult]
          exact hmu μ (hsub hμ)
        Z_diff := hZ.mono hsub
        Z_le := fun μ hμ => hZC μ (hsub hμ)
        Z_re := hZre
        dist := fun μ hμ h1 _ i j hij hj =>
          D.dist μ (by change ‖μ‖ < 1 + c₉ at hμ; linarith) h1 i j hij hj
        lemma64 := fun pp hper hb i I hI u hu => ?_
        lemma65 := fun hk pp hper hb a ha i u hu u' hu' he hne => ?_
        lemma65_inj := fun hk pp hper hb a ha i u hu u' hu' he => ?_
        lemma65' := fun hk pp hper hb a ha i j hij => ?_ }, rfl, rfl, rfl, rfl, rfl, hW0,
      hVv, fun i μ hμ => by simp only [hVV]; rw [hGV (mem_ball_zero_iff.2 hμ)]⟩
  · have hkr : (0 : ℝ) < k := by exact_mod_cast (by have := D.two_le; omega : 0 < k)
    have hr1 : 1 - 1 / (k : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have hr0 : 0 < 1 - 1 / (k : ℝ) :=
      by
      have : (1 : ℝ) < k := by exact_mod_cast (by have := D.two_le; omega : 1 < k)
      rw [sub_pos, div_lt_one hkr]; exact this
    have hbi := hb i
    rw [hY, hVv] at hbi
    obtain ⟨ω, hω, hrot⟩ := based_rot hbi (based_of K M i)
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
    have hsb : ball (0 : ℂ) (1 - 1 / k) ⊆ ball 0 1 := ball_subset_ball hr1
    have hωm : ∀ {r : ℝ} {x : ℂ}, x ∈ ball (0 : ℂ) r → ω * x ∈ ball (0 : ℂ) r :=
      fun {r x} hx => by rw [mem_ball_zero_iff] at hx ⊢; rwa [norm_mul, hω, one_mul]
    set J : ℂ → ℂ := F.I i (k * nm)
    have hJm : ∀ z : ℂ, ‖z‖ < 1 → ‖J z‖ < 1 := fun z _ => dF_lt _ _ _
    have hJd : DifferentiableOn ℂ J (ball 0 1) := fun u hu =>
      (hd_dF (F.hJ i _) _ (mem_ball_zero_iff.1 hu)).differentiableWithinAt
    have hJq : ∀ z : ℂ, ‖z‖ < 1 → (f (ψ 0))^[k * nm] (M.P i (J z)) = M.P i z := fun z hz =>
      by
      have h1 := F.lift_P i (k * nm) hz
      rwa [hPn, hKc] at h1
    set q : ℂ → ℂ := fun z => (f (ψ 0))^[k * nm] (M.P i z)
    have hqd : DifferentiableOn ℂ q (ball 0 1) :=
      ((differentiable_f (ψ 0)).iterate _).comp_differentiableOn (based_of K M i).diff
    have heq : EqOn (fun u => ω * I u) (fun u => J (ω * u)) (ball 0 (1 - 1 / k)) :=
      by
      have c1 : ContinuousOn (fun u => ω * I u) (ball 0 (1 - 1 / k)) :=
        hI.diff.continuousOn.const_smul ω
      have d2 : DifferentiableOn ℂ (fun u => J (ω * u)) (ball 0 (1 - 1 / k)) :=
        hJd.comp (by fun_prop) fun u hu => hsb (hωm hu)
      have e2 : ∀ u ∈ ball (0 : ℂ) (1 - 1 / k), q (J (ω * u)) = pp i u := fun u hu => by
        rw [← hrot u (hsb hu)]; exact hJq _ (mem_ball_zero_iff.1 (hsb (hωm hu)))
      refine
        uniq (q := q) (convex_ball _ _).isPreconnected c1 d2.continuousOn
          (fun u hu h1 => ?_) (fun u hu => ?_) (mem_ball_self hr0) ?_
      · rw [h1]
        have hu1 := hsb hu
        have hJu : J (ω * u) ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.2 (hJm _ (mem_ball_zero_iff.1 (hωm hu1)))
        have han : AnalyticAt ℂ q (J (ω * u)) := hqd.analyticAt (isOpen_ball.mem_nhds hJu)
        have hd1 :
          HasDerivAt (q ∘ fun u => J (ω * u))
            (deriv q (J (ω * u)) * deriv (fun u => J (ω * u)) u) u :=
          HasDerivAt.comp (h₂ := q) u han.differentiableAt.hasDerivAt
            (d2.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
        have hd2 := (hb i).hasDerivAt hu1
        have hd3 :=
          hd1.unique
            (hd2.congr_of_eventuallyEq
              (by filter_upwards [isOpen_ball.mem_nhds hu] with x hx using e2 x hx))
        have hd4 : deriv q (J (ω * u)) ≠ 0 := fun h =>
          (hb i).deriv_ne hu1 (by rw [← hd3, h, zero_mul])
        exact locInj_of_deriv han.hasStrictDerivAt hd4
      · simp only [e2 u hu]
        have h2 := hI.eq u hu
        change (f (ψ 0))^[k * nm] (M.P i (ω * I u)) = _
        rw [hrot _ (hI.maps hu)]; exact h2
      · simp only [hI.zero, mul_zero]; exact (dF_zero _ _).symm
    have h1 :=
      h64 E i (ω * u)
        (by rw [norm_mul, hω, one_mul, hEk, hKk]; exact (mem_ball_zero_iff.1 hu).le)
    rw [hEk, hEn, hEI, hKk, hKnm] at h1
    have h2 : J (ω * u) = ω * I u := (heq hu).symm
    change ‖J (ω * u) - ω * u‖ ≤ _ at h1
    rwa [h2, ← mul_sub, norm_mul, hω, one_mul] at h1
  · have hbi := hb i
    rw [hY, hVv] at hbi
    obtain ⟨ω, hω, hrot⟩ := based_rot hbi (based_of K M i)
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
    have hu1 : ‖u‖ < 1 - a / k := mem_ball_zero_iff.1 hu
    have ha0 : (0 : ℝ) ≤ a / k :=
      div_nonneg (by change a₁ ≤ a at ha; linarith) (Nat.cast_nonneg _)
    have hub : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
    obtain ⟨x, hx⟩ :=
      ycay_surj (M.a i) (u := ω * u) (by rw [norm_mul, hω, one_mul]; linarith)
    obtain ⟨y, hy⟩ :=
      ycay_surj (M.a i) (u := ω * u')
        (by rw [norm_mul, hω, one_mul]; exact mem_ball_zero_iff.1 hu')
    have h1 :=
      ((h65 K (by rw [hKk]; exact (Nat.cast_le (α := ℝ)).1 hk) M F a ha).1 i x
          (by rw [hx, norm_mul, hω, one_mul, hKk]; exact hu1.le)).1
    have h2 :=
      h1 y (by rw [← M.P_ycay, ← M.P_ycay, hx, hy, hrot u hub, hrot u' hu', he])
        (fun h => hne (by rw [h, hx] at hy; exact mul_left_cancel₀ hω0 hy))
    rw [← dD_rot hω, ← hx, ← hy, dD_ycay]; exact h2
  · have hbi := hb i
    rw [hY, hVv] at hbi
    obtain ⟨ω, hω, hrot⟩ := based_rot hbi (based_of K M i)
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
    have ha0 : (0 : ℝ) ≤ a / k :=
      div_nonneg (by change a₁ ≤ a at ha; linarith) (Nat.cast_nonneg _)
    have hu1 : ‖u‖ < 1 - a / k := mem_ball_zero_iff.1 hu
    have hu2 : ‖u'‖ < 1 - a / k := mem_ball_zero_iff.1 hu'
    have h1 := (h65 K (by rw [hKk]; exact (Nat.cast_le (α := ℝ)).1 hk) M F a ha).2.1 i
    rw [hKk] at h1
    refine
      mul_left_cancel₀ hω0
        (h1 (show ‖ω * u‖ ≤ _ by rw [norm_mul, hω, one_mul]; exact hu1.le)
          (show ‖ω * u'‖ ≤ _ by rw [norm_mul, hω, one_mul]; exact hu2.le) ?_)
    rw [hrot u (mem_ball_zero_iff.2 (by linarith)),
      hrot u' (mem_ball_zero_iff.2 (by linarith)), he]
  · have ha0 : (0 : ℝ) ≤ a / k :=
      div_nonneg (by change a₁ ≤ a at ha; linarith) (Nat.cast_nonneg _)
    have h1 :=
      (h65 K (by rw [hKk]; exact (Nat.cast_le (α := ℝ)).1 hk) M F a ha).2.2 i j
        (by rwa [hKnm])
    rw [hKk] at h1
    have himg : ∀ i, pp i '' ball 0 (1 - a / k) ⊆ M.P i '' {u | ‖u‖ ≤ 1 - a / k} := fun i =>
      by
      have hbi := hb i
      rw [hY, hVv] at hbi
      obtain ⟨ω, hω, hrot⟩ := based_rot hbi (based_of K M i)
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ < 1 - a / k := mem_ball_zero_iff.1 hu
      exact
        ⟨ω * u, by change ‖ω * u‖ ≤ _; rw [norm_mul, hω, one_mul]; exact hu1.le,
          hrot u (mem_ball_zero_iff.2 (by linarith))⟩
    exact h1.mono (himg i) (himg j)

end MLC.MovSat

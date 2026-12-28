/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverG

/-! ## 10. The domains `Ω_s` -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.FinOrb MLC.Delay MLC.Centers

lemma Om_bdd (c : ℂ) (s : ℝ) : Bornology.IsBounded (Om c s) :=
  by
  refine
    isBounded_closedBall.subset (t :=
      closedBall 0 (Real.exp ((2 : ℝ) ^ (-s) + Real.log (1 + ‖c‖)))) fun z hz =>
      mem_closedBall_zero_iff.2 ?_
  exact
    (norm_le_exp_Lp z).trans
      (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left (le_of_lt hz) _)))

lemma Om_hull (c : ℂ) (s : ℝ) :
    ∀ K ⊆ Om c s,
      IsCompact K →
        ∀ D,
          IsOpen D →
            D.Nonempty → Bornology.IsBounded D → frontier D ⊆ K → closure D ⊆ Om c s :=
  by
  intro K hK hKc D _ hDn hDb hf z hz
  obtain ⟨v, hv⟩ : (frontier D).Nonempty :=
    nonempty_frontier_iff.2 ⟨hDn, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hDb)⟩
  obtain ⟨m, hm, hmax⟩ := hKc.exists_isMaxOn ⟨v, hf hv⟩ (Gr_continuous c).continuousOn
  exact (Gr_max hDb (fun w hw => hmax (hf hw)) hz (Gr_nonneg c m)).trans_lt (hK hm)

/-- a point of the closure of a component lies in it, if it lies in the open set -/
lemma comp_closed {S : Set ℂ} (hS : IsOpen S) {x w : ℂ}
    (h : w ∈ closure (connectedComponentIn S x)) (hw : w ∈ S) :
    w ∈ connectedComponentIn S x :=
  by
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.1 h _ (hS.connectedComponentIn (x := w)) (mem_connectedComponentIn hw)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1];
  exact mem_connectedComponentIn hw

/-- the preimage of a bounded domain that contains the critical value is connected -/
lemma preimage_conn {c : ℂ} {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hc : c ∈ V) (hb : Bornology.IsBounded (f c ⁻¹' V)) : IsPreconnected (f c ⁻¹' V) :=
  by
  have hSo : IsOpen (f c ⁻¹' V) := hV.preimage (f_cont c)
  have key : ∀ x ∈ f c ⁻¹' V, (0 : ℂ) ∈ connectedComponentIn (f c ⁻¹' V) x := fun x hx =>
    by
    set W := connectedComponentIn (f c ⁻¹' V) x with hW
    have hxW : x ∈ W := mem_connectedComponentIn hx
    have hWS : W ⊆ f c ⁻¹' V := connectedComponentIn_subset _ _
    have h1 : V ⊆ f c '' W :=
      by
      refine
        hVc.subset_of_closure_inter_subset (f_open c _ hSo.connectedComponentIn)
          ⟨f c x, hx, mem_image_of_mem _ hxW⟩ ?_
      rintro v ⟨hv, hv'⟩
      have h2 : closure (f c '' W) ⊆ f c '' closure W :=
        closure_minimal (image_mono subset_closure)
          ((hb.subset hWS).isCompact_closure.image (f_cont c)).isClosed
      obtain ⟨u, hu, rfl⟩ := h2 hv
      exact ⟨u, comp_closed hSo hu hv', rfl⟩
    obtain ⟨u, hu, hu'⟩ := h1 hc
    have h3 : u = 0 := by unfold f at hu'; simpa using hu'
    rwa [h3] at hu
  refine
    isPreconnected_of_forall 0 fun x hx =>
      ⟨_, connectedComponentIn_subset _ x, key x hx, mem_connectedComponentIn hx,
        isPreconnected_connectedComponentIn⟩

/-- the minimum principle for `G_c`: a component of `Ω_s` contains a point where `G_c = 0`
-/
lemma Om_meets {c : ℂ} (h0 : Gr c 0 = 0) {s : ℝ} {x : ℂ} (hx : x ∈ Om c s) :
    ∃ z ∈ connectedComponentIn (Om c s) x, Gr c z = 0 :=
  by
  by_contra! hne
  set W := connectedComponentIn (Om c s) x with hW
  set L : ℝ := (2 : ℝ) ^ (-s) with hL
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hb : Bornology.IsBounded W := (Om_bdd c s).subset (connectedComponentIn_subset _ _)
  have hf : ∀ w ∈ frontier W, L ≤ Gr c w := fun w hw =>
    by
    by_contra! h
    have h1 := comp_closed (isOpen_Om c s) (frontier_subset_closure hw) h
    rw [(isOpen_Om c s).connectedComponentIn.frontier_eq] at hw
    exact hw.2 h1
  have hn0 : ∀ z ∈ closure W, Gr c z ≠ 0 := fun z hz h =>
    by
    have hzO : z ∈ Om c s := by rw [mem_Om, h]; positivity
    exact hne z (comp_closed (isOpen_Om c s) hz hzO) h
  have hn : ∀ j, ∀ z ∈ closure W, (f c)^[j] z ≠ 0 := fun j z hz h =>
    by
    have h1 := Gr_iter c z j
    rw [h, h0] at h1
    exact hn0 z hz ((mul_eq_zero.1 h1.symm).resolve_left (by positivity))
  have hxL : Gr c x < L := hx
  have hxG : 0 < Gr c x := lt_of_le_of_ne (Gr_nonneg c x) (hn0 x (subset_closure hxW)).symm
  have hLx : L ≤ Gr c x :=
    by
    refine
      le_of_pow (b := 1) one_pos (C := Real.log (1 + ‖c‖) + Real.log (1 + ‖c‖)) fun j => ?_
    rw [one_mul]
    by_cases hj : 2 ^ j * L ≤ Real.log (1 + ‖c‖)
    · have := log_c_nonneg c; have : 0 ≤ 2 ^ j * Gr c x := by positivity
      linarith
    push Not at hj
    set E := 2 ^ j * L - Real.log (1 + ‖c‖) with hE
    have hE0 : 0 < E := sub_pos.2 hj
    have h1 : ‖((f c)^[j] x)⁻¹‖ ≤ Real.exp (-E) :=
      by
      refine
        Complex.norm_le_of_forall_mem_frontier_norm_le (U := W) (f := fun z =>
          ((f c)^[j] z)⁻¹) hb ?_ (fun w hw => ?_) (subset_closure hxW)
      · exact
          ⟨(iter_diff c j).differentiableOn.inv fun z hz => hn j z (subset_closure hz),
            (iter_cont c j).continuousOn.inv₀ (hn j)⟩
      · have h2 : E ≤ Lp ((f c)^[j] w) :=
          by
          have h3 := Gr_le c ((f c)^[j] w)
          rw [Gr_iter] at h3
          have h4 : 2 ^ j * L ≤ 2 ^ j * Gr c w :=
            mul_le_mul_of_nonneg_left (hf w hw) (by positivity)
          linarith
        have h3 : Real.exp E ≤ ‖(f c)^[j] w‖ :=
          by
          rw [Lp, Real.le_log_iff_exp_le (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
          exact (le_max_iff.1 h2).resolve_left (not_le.2 (Real.one_lt_exp_iff.2 hE0))
        rw [norm_inv, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h3
    have h2 : Real.exp E ≤ ‖(f c)^[j] x‖ :=
      by
      rw [norm_inv, Real.exp_neg] at h1
      exact
        (inv_le_inv₀ (norm_pos_iff.2 (hn j x (subset_closure hxW))) (Real.exp_pos _)).1 h1
    have h3 : E ≤ Lp ((f c)^[j] x) := by
      rw [Lp, Real.le_log_iff_exp_le (lt_of_lt_of_le one_pos (le_max_left _ _))];
      exact h2.trans (le_max_right _ _)
    have h4 := Lp_le c ((f c)^[j] x)
    rw [Gr_iter] at h4; linarith
  linarith

lemma Om_pre (c : ℂ) (s : ℝ) : f c ⁻¹' Om c s = Om c (s + 1) := by
  ext z
  rw [mem_preimage, mem_Om, mem_Om, Gr_f, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]
  constructor <;> intro h <;> linarith

/-- **`Ω_s` is connected** if the critical point does not escape -/
theorem Om_conn {c : ℂ} (h0 : Gr c 0 = 0) (s : ℝ) : IsPreconnected (Om c s) := by
  -- for `s` near `-∞`
  obtain ⟨T, hT⟩ :
    ∃ T : ℕ, Real.log (1 + (1 + ‖c‖)) + Real.log (1 + ‖c‖) < (2 : ℝ) ^ (T : ℝ) :=
    by
    obtain ⟨T, hT⟩ :=
      pow_unbounded_of_one_lt (Real.log (1 + (1 + ‖c‖)) + Real.log (1 + ‖c‖))
        (one_lt_two (α := ℝ))
    exact ⟨T, by rwa [Real.rpow_natCast]⟩
  have base : ∀ s : ℝ, s ≤ -T → IsPreconnected (Om c s) := fun s hs =>
    by
    have hB : closedBall (0 : ℂ) (1 + ‖c‖) ⊆ Om c s := fun z hz =>
      by
      rw [mem_closedBall_zero_iff] at hz
      have h1 := Gr_le c z
      have h2 : Lp z ≤ Real.log (1 + (1 + ‖c‖)) :=
        by
        refine Lp_le_of (Real.log_nonneg (by linarith [norm_nonneg c])) ?_
        rw [Real.exp_log (by positivity)]; linarith
      have h3 : (2 : ℝ) ^ (T : ℝ) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      rw [mem_Om]; linarith
    refine isPreconnected_of_forall 0 fun x hx => ?_
    obtain ⟨z, hz, hz'⟩ := Om_meets h0 hx
    refine
      ⟨connectedComponentIn (Om c s) x ∪ closedBall 0 (1 + ‖c‖),
        union_subset (connectedComponentIn_subset _ _) hB,
        Or.inr (mem_closedBall_self (by positivity)), Or.inl (mem_connectedComponentIn hx),
        isPreconnected_connectedComponentIn.union z hz
          (mem_closedBall_zero_iff.2 (norm_le_of_Gr' hz'))
          (convex_closedBall _ _).isPreconnected⟩
  have hcG : Gr c c = 0 := by
    have := Gr_f c 0
    rw [h0, mul_zero] at this; simpa [f] using this
  have step : ∀ k : ℕ, ∀ s : ℝ, s ≤ -T + k → IsPreconnected (Om c s) :=
    by
    intro k
    induction k with
    | zero => intro s hs; exact base s (by simpa using hs)
    | succ k ih =>
      intro s hs
      have h1 := Om_pre c (s - 1)
      rw [sub_add_cancel] at h1
      rw [← h1]
      refine
        preimage_conn (isOpen_Om c _) (ih _ (by push_cast at hs; linarith))
          (by rw [mem_Om, hcG]; positivity) (by rw [h1]; exact Om_bdd c s)
  obtain ⟨k, hk⟩ := exists_nat_ge (s + T)
  exact step k s (by linarith)

/-- **`Delay.OmegaRiemann`** from the Riemann mapping theorem -/
theorem omegaRiemann (hRM : Ident.RiemannMapping) : OmegaRiemann :=
  by
  intro c h0 s w hw
  have h1 : connectedComponentIn (Om c s) w = Om c s :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      ((Om_conn h0 s).subset_connectedComponentIn hw subset_rfl)
  have :=
    exists_rm hRM (isOpen_Om c s) (Om_bdd c s) (Om_hull c s) (mem_connectedComponentIn hw)
  rwa [h1] at this

/-! ## 11. Jordan domains -/

/-- the boundary of `U` is a Jordan curve -/
def JordanBdry (U : Set ℂ) : Prop :=
  ∃ γ : sphere (0 : ℂ) 1 → ℂ, Continuous γ ∧ Injective γ ∧ range γ = frontier U

/--
PROVED (`Cara.caratheodory`; Carathéodory's theorem [Pommerenke, Boundary Behaviour of Conformal
Maps, Theorem 2.6]): a Riemann map of a bounded domain whose boundary is a Jordan curve extends to
an injective continuous
map of the closed disk. -/
def Caratheodory : Prop :=
  ∀ (φ : ℂ → ℂ) (U : Set ℂ) (w : ℂ),
    RiemannMap φ U w →
      Bornology.IsBounded U →
        JordanBdry U →
          ∃ g : ℂ → ℂ,
            ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1)

/--
PROVED (`HypJ.hypJordan`; Douady-Hubbard; [Milnor 2000, Periodic orbits, external rays and the
Mandelbrot set, Lemma 4.6]): the immediate basin of an attracting periodic point `w` of `z² + c`,
that is the component of the
interior of the filled Julia set that contains `w`, is bounded by a Jordan curve. -/
def HypJordan : Prop :=
  ∀ (c w : ℂ) (n : ℕ),
    0 < n →
      (f c)^[n] w = w →
        ‖deriv (f c)^[n] w‖ < 1 →
          JordanBdry (connectedComponentIn (interior {z | Gr c z = 0}) w)

lemma exists_ext (hC : Caratheodory) (hJ : HypJordan) {c w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hd : ‖deriv (f c)^[n] w‖ < 1) {φ : ℂ → ℂ}
    (H : RiemannMap φ (cp c w) w) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1) :=
  hC φ _ w H ((intK_bdd c).subset cp_sub) (hJ c w n hn hw hd)

/-- a coordinate of a return map with the normalized Blaschke product is a Riemann map of the
whole basin -/
theorem cb_image (hRM : Ident.RiemannMapping) {c μ : ℂ} {n : ℕ} {φ : ℂ → ℂ} (hn : 0 < n)
    (hμ : ‖μ‖ < 1) (h : AMap.CB c n μ φ) :
    (f c)^[n] (φ 0) = φ 0 ∧ deriv (f c)^[n] (φ 0) = μ ∧ RiemannMap φ (cp c (φ 0)) (φ 0) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hB0 : AMap.Bl μ 0 = 0 := by simp [AMap.Bl]
  have hw : (f c)^[n] (φ 0) = φ 0 := by rw [h.eqn 0 h00, hB0]
  have hdB : HasDerivAt (AMap.Bl μ) μ 0 := AMap.hasDerivAt_Bl_zero hμ
  have hφd := (h.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hμd : deriv (f c)^[n] (φ 0) = μ := by
    have e1 := ((iter_diff c n) (φ 0)).hasDerivAt.comp 0 hφd
    have e2 : HasDerivAt (fun b => φ (AMap.Bl μ b)) (deriv φ 0 * μ) 0 := by
      have h1 := hφd
      rw [← hB0] at h1
      have h2 := h1.comp 0 hdB
      rwa [hB0] at h2
    have h3 := e1.unique (e2.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds
        h00) h.eqn))
    exact mul_left_cancel₀ (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj h00)
        (by linear_combination h3)
  have hBm : ∀ j, ∀ b ∈ ball (0 : ℂ) 1, (AMap.Bl μ)^[j] b ∈ ball (0 : ℂ) 1 := fun j b hb => by
    induction j with
    | zero => exact hb
    | succ j ih => rw [iterate_succ_apply']; exact AMap.Bl_mem hμ ih
  have hit : ∀ j, ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n * j] (φ b) = φ ((AMap.Bl μ)^[j] b) :=
      fun j b hb => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, h.eqn _ (hBm j b hb),
        iterate_succ_apply']
  have hVo : IsOpen (φ '' ball 0 1) := inj_open h.diff h.inj subset_rfl isOpen_ball
  have hVK : φ '' ball 0 1 ⊆ intK c := by
    refine interior_maximal ?_ hVo
    rintro _ ⟨b, hb, rfl⟩
    have hb' := mem_ball_zero_iff.1 hb
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) ‖b‖).image_of_continuousOn
        (h.diff.continuousOn.mono (closedBall_subset_ball hb'))).isBounded.exists_norm_le
    refine Gr_zero_of hn (B := M) fun j => ?_
    rw [hit j b hb]
    refine hM _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_))
    refine (AMap.norm_Bl_iter hμ le_rfl hb' j).trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (Real.sqrt_nonneg _) (AMap.sqrt_lt_one hμ (norm_nonneg _) hb').le))
  have hwV : φ 0 ∈ φ '' ball 0 1 := mem_image_of_mem _ h00
  have hwK : φ 0 ∈ intK c := hVK hwV
  have hV1 : φ '' ball 0 1 ⊆ cp c (φ 0) := cp_max ((convex_ball _ _).isPreconnected.image _
      h.diff.continuousOn) hwV (mem_cp hwK) hVK
  refine ⟨hw, hμd, h.diff, h.inj, Subset.antisymm hV1 fun u hu => ?_, rfl⟩
  -- a compact connected set in the basin with `w` and `u`
  obtain ⟨G, H⟩ := exists_cp hRM (mem_cp hwK)
  obtain ⟨χ, B, R⟩ := exists_ret hw hwK H
  set ρ := ‖χ u‖ with hρ
  have hρ1 : ρ < 1 := mem_ball_zero_iff.1 (R.maps hu)
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  obtain ⟨q, q0, q1, q2⟩ := contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv, hμd]; exact hμ) hρ1
  set C := G '' closedBall 0 ρ with hC
  have hCc : IsPreconnected C := (convex_closedBall _ _).isPreconnected.image _
      (H.diff.continuousOn.mono hsub)
  have hwC : φ 0 ∈ C := ⟨0, mem_closedBall_self (norm_nonneg _), H.zero⟩
  have huC : u ∈ C := ⟨χ u, mem_closedBall_zero_iff.2 le_rfl, R.right u hu⟩
  -- `N` is a small neighborhood of `w`
  set N := φ '' ball 0 (1 / 2) with hN
  have hhalf : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hNo : IsOpen N := inj_open h.diff h.inj hhalf isOpen_ball
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ v ∈ C, (f c)^[n * k] v ∈ N := by
    have h1 : G ⁻¹' N ∈ 𝓝 (0 : ℂ) := (H.diff.differentiableAt (isOpen_ball.mem_nhds
        h00)).continuousAt.preimage_mem_nhds
      (by rw [H.zero]; exact hNo.mem_nhds ⟨0, mem_ball_self (by norm_num), rfl⟩)
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr q1
    refine ⟨k, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hb' := mem_closedBall_zero_iff.1 hb
    have h2 : ∀ j, (f c)^[n * j] (G b) = G (B^[j] b) ∧ B^[j] b ∈ ball (0 : ℂ) 1 := fun j => by
      induction j with
      | zero => exact ⟨rfl, hsub hb⟩
      | succ j ih =>
        exact ⟨by rw [Nat.mul_succ, add_comm, iterate_add_apply, ih.1, R.B_conj _ ih.2,
            iterate_succ_apply'], by rw [iterate_succ_apply']; exact R.B_maps ih.2⟩
    rw [(h2 k).1]
    refine hr' (mem_ball_zero_iff.2 ((contr_iter q0 q1 q2 hb' k).trans_lt ?_))
    exact (mul_le_of_le_one_right (pow_nonneg q0 k) (hb'.trans hρ1.le)).trans_lt hk
  -- the part of the disk that `Bl^k` maps to the ball of radius `1/2`
  have hBc : ContinuousOn (AMap.Bl μ) (closedBall 0 1) := fun b hb => (AMap.hasDerivAt_Bl hμ
      (mem_closedBall_zero_iff.1 hb)).continuousAt.continuousWithinAt
  have hBm' : MapsTo (AMap.Bl μ) (closedBall 0 1) (closedBall 0 1) := fun b hb => by
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h1 | h1
    · exact ball_subset_closedBall (AMap.Bl_mem hμ (mem_ball_zero_iff.2 h1))
    · exact mem_closedBall_zero_iff.2 (AMap.norm_Bl_eq hμ h1).le
  have hBkc : ContinuousOn (AMap.Bl μ)^[k] (closedBall 0 1) := hBc.iterate hBm' k
  have hBk1 : ∀ b : ℂ, ‖b‖ = 1 → ‖(AMap.Bl μ)^[k] b‖ = 1 := fun b hb => by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [iterate_succ_apply']
      refine AMap.norm_Bl_eq hμ ?_
      clear hk hBkc ih
      induction k with
      | zero => exact hb
      | succ k ih => rw [iterate_succ_apply']; exact AMap.norm_Bl_eq hμ ih
  obtain ⟨r, hr, hr'⟩ := proper_of hBkc hBk1 (ρ := 1 / 2) (by norm_num)
  have hrs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hcomp : IsClosed (φ '' closedBall 0 r) := ((isCompact_closedBall _ _).image_of_continuousOn
      (h.diff.continuousOn.mono hrs)).isClosed
  refine hCc.subset_of_closure_inter_subset hVo ⟨_, hwC, hwV⟩ ?_ huC
  rintro v ⟨hv, hvC⟩
  have h1 : v ∈ closure (φ '' closedBall 0 r) := by
    rw [_root_.mem_closure_iff]
    intro O hO hvO
    obtain ⟨v', ⟨h2, h3⟩, ⟨b, hb, rfl⟩⟩ := _root_.mem_closure_iff.1 hv _ (hO.inter (hNo.preimage
        (iter_cont c (n * k)))) ⟨hvO, hk v hvC⟩
    refine ⟨_, h2, mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hr' b (mem_ball_zero_iff.1
        hb).le ?_).le)⟩
    rw [mem_preimage, hit k b hb] at h3
    obtain ⟨b', hb', he⟩ := h3
    rw [← h.inj (hhalf hb') (hBm k b hb) he]; exact (mem_ball_zero_iff.1 hb').le
  rw [hcomp.closure_eq] at h1
  exact image_mono hrs h1

/--
**`AMap.JordanFact`** from the Riemann mapping theorem, Carathéodory's theorem and the theorem
that the basins of hyperbolic quadratic polynomials are Jordan domains
-/
theorem jordanFact (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) :
    AMap.JordanFact := by
  intro c μ n φ hn hμ h
  obtain ⟨h1, h2, h3⟩ := cb_image hRM hn hμ h
  exact exists_ext hC hJ hn h1 (by rw [h2]; exact hμ) h3

/-- **`Centers.CenterCoord`** from the same three theorems -/
theorem centerCoord (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) :
    CenterCoord := by
  intro c n hc
  have A := att_center hc
  have hn := A.pos
  obtain ⟨B, hB⟩ := centerBasins hRM c n hc
  have hfix : ∀ i, (f c)^[n] ((f c)^[i] 0) = (f c)^[i] 0 := fun i => by
    rw [← iterate_add_apply, add_comm, iterate_add_apply, A.fix]
  have key :
    ∀ i,
      ∃ g : ℂ → ℂ,
        i < n →
          ContinuousOn g (closedBall 0 1) ∧
            InjOn g (closedBall 0 1) ∧ EqOn g (B i) (ball 0 1) :=
    fun i => by
    by_cases hi : i < n
    · obtain ⟨g, hg⟩ := exists_ext hC hJ hn (hfix i) (A.mult i) (hB i hi).1
      exact ⟨g, fun _ => hg⟩
    · exact ⟨B i, fun h => absurd h hi⟩
  choose g hg using key
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have himg : ∀ i < n, g i '' ball 0 1 = basin c i := fun i hi => by
    rw [(hg i hi).2.2.image_eq, (hB i hi).1.image]
  refine
    ⟨g, fun i hi => ⟨(hg i hi).1, (hg i hi).2.1, (hB i hi).1.diff.congr (hg i hi).2.2⟩,
      himg, fun i hi => by rw [(hg i hi).2.2 (mem_ball_self one_pos), (hB i hi).1.zero],
      fun i hi => ?_, fun i hi j hj hij => by
      rw [himg i hi, himg j hj]
      exact cycle_disj hRM hn A.per A.mult hi hj hij⟩
  set σ : ℂ → ℂ := fun b => if i = 0 then b ^ 2 else b with hσ
  have hσc : Continuous σ := by simp only [hσ]; split_ifs <;> fun_prop
  have hσm : MapsTo σ (closedBall 0 1) (closedBall 0 1) := fun b hb =>
    by
    simp only [hσ]; split_ifs
    · rw [mem_closedBall_zero_iff] at hb ⊢; rw [norm_pow];
      exact pow_le_one₀ (norm_nonneg _) hb
    · exact hb
  have hσm' : ∀ b ∈ ball (0 : ℂ) 1, σ b ∈ ball (0 : ℂ) 1 := fun b hb =>
    by
    simp only [hσ]; split_ifs
    · rw [mem_ball_zero_iff] at hb ⊢; rw [norm_pow];
      exact pow_lt_one₀ (norm_nonneg _) hb two_ne_zero
    · exact hb
  have hm : (i + 1) % n < n := Nat.mod_lt _ hn
  have hE : EqOn (fun b => f c (g i b)) (fun b => g ((i + 1) % n) (σ b)) (closedBall 0 1) :=
    by
    rw [← hcl]
    refine
      EqOn.of_subset_closure (s := ball 0 1) (fun b hb => ?_)
        (by rw [hcl]; exact (f_cont c).comp_continuousOn (hg i hi).1)
        (by rw [hcl]; exact (hg _ hm).1.comp hσc.continuousOn hσm) subset_closure Subset.rfl
    rw [(hg i hi).2.2 hb, (hB i hi).2 b hb, (hg _ hm).2.2 (hσm' b hb)]
  exact fun b hb => hE hb

end MLC.CoverFacts

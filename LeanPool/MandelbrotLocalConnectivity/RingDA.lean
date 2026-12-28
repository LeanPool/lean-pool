/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QSmallA
public import LeanPool.MandelbrotLocalConnectivity.BersRD

/-! # The ring definition of quasiconformality, 1: images of rings, weak quasisymmetry

For the proof of `Annul.RingQc` from the definition `Centers.Qc` (paper proof:
`notes-review/RingQc-proof.md`).
* `chart_of_AC`, `sub_ring`: the image of a (compact sub)ring of a chart under a homeomorphism of
  the plane has a chart, and horizontal closed curves of the image come from closed curves that
  wind once.
* `wq`: a map that is quasiconformal in the sense of the moduli of rings is weakly quasisymmetric.
  -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.RingD
open MLC.CoverFacts MLC.MotionFacts MLC.FunnelFacts MLC.QcCompo
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack

/-! ## 1. Charts of images of rings -/

/-- `Centers.Qc` in terms of `Chart` -/
lemma qc_le {κ : ℝ} {h : ℂ ≃ₜ ℂ} (hh : Centers.Qc κ h) {e e' : ℂ → ℂ} {m m' : ℝ}
    (c : Chart e m) (c' : Chart e' m') (him : h '' (e '' Ra m) = e' '' Ra m') :
    m ≤ κ * m' ∧ m' ≤ κ * m :=
  by
  have hp : 0 < 2 * π := by positivity
  have key :=
    hh (rad m) (rad m') e e' (one_lt_rad c.pos) (one_lt_rad c'.pos) c.diff c.inj c'.diff
      c'.inj him
  rw [rad, rad, Real.log_exp, Real.log_exp] at key
  constructor
  · refine le_of_mul_le_mul_left ?_ hp; linarith [key.1]
  · refine le_of_mul_le_mul_left ?_ hp; linarith [key.2]

/-- a function of period one on a strip that is injective modulo one is a chart of a ring -/
lemma chart_of_per {P : ℂ → ℂ} {H : ℝ} (hH : 0 < H) (hP : DifferentiableOn ℂ P (S H))
    (hper : ∀ z ∈ S H, P (z + 1) = P z)
    (hinj : ∀ z ∈ S H, ∀ w ∈ S H, P z = P w → ∃ n : ℤ, w = z + n) :
    Chart (fun w => P (lo w)) H ∧ ∀ z ∈ S H, P (lo (ex z)) = P z :=
  by
  have h1 : ∀ z ∈ S H, P (lo (ex z)) = P z := fun z hz =>
    by
    obtain ⟨n, hn⟩ := ex_eq.1 (ex_lo (ex_ne z)).symm
    rw [hn];
    simpa using per_int (f := P) (c := 0) (fun z hz => by rw [hper z hz, add_zero]) hz n
  have hd : ∀ z ∈ S H, DifferentiableAt ℂ (fun w => P (lo w)) (ex z) := fun z hz =>
    by
    have h2 := ex_strict z
    have h0 := ex_d z
    have h3 := h2.to_localInverse h0
    have h4 : h2.localInverse ex _ _ h0 (ex z) = z :=
      (h2.hasStrictFDerivAt_equiv h0).localInverse_apply_image
    have h5 := (h2.hasStrictFDerivAt_equiv h0).eventually_right_inverse
    have h6 :=
      h3.hasDerivAt.continuousAt.eventually_mem (by rw [h4]; exact (isOpen_S H).mem_nhds hz)
    have h7 : DifferentiableAt ℂ (fun w => P (h2.localInverse ex _ _ h0 w)) (ex z) :=
      DifferentiableAt.comp (g := P) _
        (by rw [h4]; exact hP.differentiableAt ((isOpen_S H).mem_nhds hz))
        h3.hasDerivAt.differentiableAt
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [h5, h6] with v v1 v2
    change ex (h2.localInverse ex _ _ h0 v) = v at v1
    conv_lhs => rw [← v1]
    exact h1 _ v2
  refine ⟨⟨hH, fun w hw => ?_, fun w hw w' hw' he => ?_⟩, h1⟩
  · rw [Ra_eq] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact (hd z hz).differentiableWithinAt
  · have k1 := Ra_ne hw; have k2 := Ra_ne hw'
    obtain ⟨n, hn⟩ :=
      hinj _ (ex_mem.1 (by rwa [ex_lo k1])) _ (ex_mem.1 (by rwa [ex_lo k2])) he
    rw [← ex_lo k1, ← ex_lo k2, hn, ex_add]

/-- **the image of a ring is a ring** -/
theorem chart_of_AC {h : ℂ ≃ₜ ℂ} {e₁ P φ Θ : ℂ → ℂ} {m H : ℝ} (c₁ : Chart e₁ m)
    {K E : Set ℂ} (hKn : K.Nonempty) (hE : IsClosed E) (hd : Disjoint K E)
    (hY : (K ∪ E)ᶜ = h '' (e₁ '' Ra m)) (X : Ext K φ Θ) (A : AC K (K ∪ E)ᶜ P H) :
    ∃ (e' L : ℂ → ℂ) (n : ℤ),
      (n = 1 ∨ n = -1) ∧
        Chart e' H ∧
          e' '' Ra H = h '' (e₁ '' Ra m) ∧
            ContinuousOn L (S H) ∧
              MapsTo L (S H) (S m) ∧
                (∀ v ∈ S H, e' (ex v) = h (e₁ (ex (L v)))) ∧
                  ∀ v ∈ S H, L (v + 1) = L v + n :=
  by
  obtain ⟨-, L, n, hn, -, -, -, -, -, l1, l2, l3, l4, l5⟩ := lift_ring c₁ hKn hE hd hY X A
  have hnn : (n : ℂ) * n = 1 := by rcases hn with h | h <;> rw [h] <;> norm_num
  obtain ⟨k1, k2⟩ :=
    chart_of_per A.h_pos A.diff A.period fun v hv v' hv' he =>
      by
      rw [← l4 v hv, ← l4 v' hv'] at he
      obtain ⟨j, hj⟩ :=
        ex_eq.1 (c₁.inj (ex_mem.2 (l3 hv)) (ex_mem.2 (l3 hv')) (h.injective he))
      refine ⟨n * j, l2 hv' (add_int_mem hv _) ?_⟩
      rw [hj, per_int (f := L) (c := n) l5 hv]; push_cast;
      linear_combination (-(j : ℂ)) * hnn
  refine ⟨_, L, n, hn, k1, ?_, l1, l3, fun v hv => (k2 v hv).trans (l4 v hv).symm, l5⟩
  rw [Ra_eq, image_image, ← hY]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; beta_reduce; rw [k2 z hz]; exact A.maps hz
  · intro hy
    obtain ⟨z, hz, rfl⟩ := A.surj y hy
    exact ⟨z, hz, k2 z hz⟩

lemma rad_mul_mem {α β : ℝ} (w : ℂ) : (rad α : ℂ) * w ∈ Rg α β ↔ w ∈ Ra (β - α) :=
  by
  have hr := rad_pos α
  have hradd : rad β = rad α * Real.exp (2 * π * (β - α)) := by
    rw [rad, rad, ← Real.exp_add]; congr 1; ring
  change _ < _ ∧ _ < _ ↔ _ < _ ∧ _ < _
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, hradd, mul_lt_mul_iff_right₀ hr,
    lt_mul_iff_one_lt_right hr]

/--
the image of the compact subring between the heights `α` and `β`: the case where the ring is not
turned inside out
-/
lemma sub_side (hU : PlaneUnif) (hR : ExtRiemann) (h : ℂ ≃ₜ ℂ) {e : ℂ → ℂ} {M : ℝ}
    (c : Chart e M) {α β : ℝ} (h0 : 0 < α) (h1 : α < β) (h2 : β < M) {σ : ℂ ≃ₜ ℂ}
    (hσ : Side e M α σ) :
    ∃ (e' L : ℂ → ℂ) (H : ℝ) (n : ℤ),
      (n = 1 ∨ n = -1) ∧
        Chart e' H ∧
          e' '' Ra H = h '' (e '' Rg α β) ∧
            ContinuousOn L (S H) ∧
              (∀ v ∈ S H, α < (L v).im ∧ (L v).im < β) ∧
                (∀ v ∈ S H, e' (ex v) = h (e (ex (L v)))) ∧
                  (∀ v ∈ S H, L (v + 1) = L v + n) ∧ ∀ κ, Centers.Qc κ h → β - α ≤ κ * H :=
  by
  obtain ⟨K, E, k1, k2, k3, k4, k5, k6, k7⟩ := hσ.data c h0 h1 h2
  have hrc : (rad α : ℂ) ≠ 0 := by exact_mod_cast (rad_pos α).ne'
  have hsub := Rg_sub (α := α) (β := β) (M := M) h0 h2.le
  have himg : (fun w => e (rad α * w)) '' Ra (β - α) = e '' Rg α β :=
    by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, (rad_mul_mem w).2 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have h3 : (rad α : ℂ) * (w / rad α) = w := mul_div_cancel₀ _ hrc
      exact ⟨w / rad α, (rad_mul_mem _).1 (by rwa [h3]), by beta_reduce; rw [h3]⟩
  have c₁ : Chart (fun w => e (rad α * w)) (β - α) :=
    ⟨by linarith, c.diff.comp (by fun_prop) fun w hw => hsub ((rad_mul_mem w).2 hw),
      fun w hw w' hw' h =>
      mul_left_cancel₀ hrc
        (c.inj (hsub ((rad_mul_mem w).2 hw)) (hsub ((rad_mul_mem w').2 hw')) h)⟩
  have hb : Bornology.IsBounded (e '' Rg α β) :=
    by
    have h3 : IsCompact (closedBall (0 : ℂ) (rad β) ∩ (ball 0 (rad α))ᶜ) :=
      (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
    have h4 : closedBall (0 : ℂ) (rad β) ∩ (ball 0 (rad α))ᶜ ⊆ Ra M := fun w hw =>
      by
      have h5 := mem_closedBall_zero_iff.1 hw.1
      have h6 := not_lt.1 (mt mem_ball_zero_iff.2 hw.2)
      exact ⟨(one_lt_rad h0).trans_le h6, h5.trans_lt (rad_lt.2 h2)⟩
    refine
      (h3.image_of_continuousOn (c.diff.continuousOn.mono h4)).isBounded.subset
        (image_mono fun w hw => ⟨mem_closedBall_zero_iff.2 hw.2.le, fun h => ?_⟩)
    exact absurd (mem_ball_zero_iff.1 h) (not_lt.2 hw.1.le)
  have hY : (h '' K ∪ h '' E)ᶜ = h '' ((fun w => e (rad α * w)) '' Ra (β - α)) := by
    rw [himg, ← k7, ← image_union, image_compl_eq h.bijective]
  have hd' : Disjoint (h '' K) (h '' E) := (disjoint_image_iff h.injective).2 k6
  have hc : IsConnected (h '' ((fun w => e (rad α * w)) '' Ra (β - α))) :=
    (IsConnected.image ⟨⟨_, ex_mem.2 (mid_mem c₁.pos)⟩, Ra_conn _⟩ _
          c₁.diff.continuousOn).image
      _ h.continuous.continuousOn
  have hb' : Bornology.IsBounded (h '' ((fun w => e (rad α * w)) '' Ra (β - α))) := by
    rw [himg];
    exact
      ((hb.isCompact_closure.image h.continuous).isBounded).subset
        (image_mono subset_closure)
  obtain ⟨φ, Θ, X⟩ :=
    hR (h '' K) (k1.image h.continuous) (k2.image _ h.continuous.continuousOn)
      (by rw [← image_compl_eq h.bijective]; exact k4.image _ h.continuous.continuousOn)
      (k3.image h.injective)
  obtain ⟨P, H, A⟩ :=
    exists_AC hU X (k1.image h.continuous) (k3.image h.injective) (h.isClosedMap _ k5) hd'
      (by rw [hY]; exact hc) (by rw [hY]; exact hb')
  obtain ⟨e', L, n, hn, c', a1, a2, a3, a4, a5⟩ :=
    chart_of_AC c₁ (k2.nonempty.image h) (h.isClosedMap _ k5) hd' hY X A
  have him : ∀ v, (L v + α * I).im = (L v).im + α := fun v => by simp
  refine
    ⟨e', fun v => L v + α * I, H, n, hn, c', by rw [a1, himg], a2.add continuousOn_const,
      fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun κ hκ =>
      (qc_le hκ c₁ c' a1.symm).1⟩
  · have := a3 hv
    rw [him]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [a4 v hv, ex_shift]
  · beta_reduce; rw [a5 v hv]; ring

/-- **the image of a compact subring of a chart is a ring** -/
theorem sub_ring (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) (h : ℂ ≃ₜ ℂ)
    {e : ℂ → ℂ} {M : ℝ} (c : Chart e M) {α β : ℝ} (h0 : 0 < α) (h1 : α < β) (h2 : β < M) :
    ∃ (e' L : ℂ → ℂ) (H : ℝ) (n : ℤ),
      (n = 1 ∨ n = -1) ∧
        Chart e' H ∧
          e' '' Ra H = h '' (e '' Rg α β) ∧
            ContinuousOn L (S H) ∧
              (∀ v ∈ S H, α < (L v).im ∧ (L v).im < β) ∧
                (∀ v ∈ S H, e' (ex v) = h (e (ex (L v)))) ∧
                  (∀ v ∈ S H, L (v + 1) = L v + n) ∧ ∀ κ, Centers.Qc κ h → β - α ≤ κ * H :=
  by
  rcases cases hS c h0 h1 h2 with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact sub_side hU hR h c h0 h1 h2 hσ
  obtain ⟨c₂, -⟩ := c.flip
  obtain ⟨e', L, H, n, hn, c', a1, a2, a3, a4, a5, a6⟩ :=
    sub_side hU hR h c₂ (α := M - β) (β := M - α) (by linarith) (by linarith) (by linarith)
      hτ.flip
  have hex : ∀ z : ℂ, (rad M : ℂ) / ex z = ex (M * I - z) := fun z =>
    by
    rw [show (M : ℂ) * I - z = -z + M * I by ring, ex_shift, div_eq_mul_inv]; congr 1
    rw [ex, ex, ← exp_neg]; congr 1; ring
  have hr := rad_pos M
  have hrc : (rad M : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have him : ∀ v, (M * I - L v).im = M - (L v).im := fun v => by simp
  have hrd : ∀ x y : ℝ, rad (x - y) = rad x / rad y := fun x y => by
    rw [rad, rad, rad, ← Real.exp_sub]; congr 1; ring
  refine
    ⟨e', fun v => M * I - L v, H, -n, by omega, c', ?_, continuousOn_const.sub a2,
      fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun κ hκ => by linarith [a6 κ hκ]⟩
  · rw [a1]; congr 1
    have hn : ∀ w : ℂ, ‖(rad M : ℂ) / w‖ = rad M / ‖w‖ := fun w => by
      rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
    have hi : ∀ w : ℂ, (rad M : ℂ) / (rad M / w) = w := fun w => div_div_cancel₀ hrc
    have hm : ∀ a b : ℝ, ∀ w ∈ Rg (M - b) (M - a), (rad M : ℂ) / w ∈ Rg a b :=
      fun a b w hw => by
      have hw0 : 0 < ‖w‖ := (rad_pos _).trans hw.1
      have w1 := hw.1; have w2 := hw.2
      rw [hrd, div_lt_iff₀ (rad_pos _)] at w1
      rw [hrd, lt_div_iff₀ (rad_pos _)] at w2
      change _ < _ ∧ _ < _
      rw [hn]; exact ⟨(lt_div_iff₀ hw0).2 (by linarith), (div_lt_iff₀ hw0).2 (by linarith)⟩
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hm α β w hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rad M / w, hm (M - β) (M - α) w (by simpa using hw), by beta_reduce; rw [hi]⟩
  · have := a3 v hv; rw [him]; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [a4 v hv, hex]
  · beta_reduce; rw [a5 v hv]; push_cast; ring

/-! ## 2. Weak quasisymmetry -/

/-- **Weak quasisymmetry**, first form (`QcCompo.qSmall` is the case `κ = 3`, there from `RingQc`)
-/
theorem small (hU : PlaneUnif) (hR : ExtRiemann) {κ : ℝ} (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀
    h : ℂ ≃ₜ ℂ, Centers.Qc κ h → ∀ a b z : ℂ, ‖z - a‖ ≤ δ * ‖b - a‖ → ‖h z - h a‖ ≤ ‖h b - h a‖ /
    2 := by
  obtain ⟨H₀, hH₀, hT⟩ := thick (Near.schottky hU)
  set m := κ * H₀ with hm
  have hm0 : 0 < m := by positivity
  set δ := Real.exp (-(2 * π * m)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.pi_pos; nlinarith)
  have hδr : δ * rad m = 1 := by rw [hδ, rad, ← Real.exp_add]; simp
  refine ⟨δ, hδ0, hδ1, fun h hh a b z hz => ?_⟩
  by_cases hab : b = a
  · subst hab
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hz
    rw [hz]; simp
  set r := ‖b - a‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hδr0 : 0 < δ * r := by positivity
  have hne : ((δ * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδr0.ne'
  set e : ℂ → ℂ := fun w => a + (δ * r : ℝ) * w with he
  have c : Chart e m := ⟨hm0, by fun_prop, fun x _ y _ hxy => mul_left_cancel₀ hne
      (add_left_cancel hxy)⟩
  set K := closedBall a (δ * r) with hK
  set E := {w : ℂ | ‖w - a‖ ∈ Ici r} with hE
  have hEcl : IsClosed E := isClosed_Ici.preimage (by fun_prop)
  have hδr1 : δ * r < r := by
    have : δ < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith [mul_pos this hm0])
    nlinarith
  have hd : Disjoint K E := disjoint_left.2 fun w h1 h2 => by
    rw [mem_closedBall_iff_norm] at h1; have h2' : r ≤ ‖w - a‖ := h2; linarith
  have hKE : (K ∪ E)ᶜ = e '' Ra m := by
    ext w
    constructor
    · intro hw
      rw [mem_compl_iff, mem_union, not_or] at hw
      have h1 : δ * r < ‖w - a‖ := by have := hw.1; rwa [hK, mem_closedBall_iff_norm, not_le]
          at this
      have h2 : ‖w - a‖ < r := not_le.1 hw.2
      have h3 : ‖(w - a) / (δ * r : ℝ)‖ = ‖w - a‖ / (δ * r) := by rw [norm_div, norm_real,
          Real.norm_of_nonneg hδr0.le]
      refine ⟨(w - a) / (δ * r : ℝ), ⟨?_, ?_⟩, by simp only [he]; rw [mul_div_cancel₀ _ hne]; ring⟩
      · rw [h3, lt_div_iff₀ hδr0, one_mul]; exact h1
      · rw [h3, div_lt_iff₀ hδr0]; change _ < rad m * _
        calc _ < r := h2
          _ = rad m * (δ * r) := by linear_combination (-r) * hδr
    · rintro ⟨v, hv, rfl⟩
      have h3 : ‖e v - a‖ = δ * r * ‖v‖ := by simp only [he]; rw [add_sub_cancel_left, norm_mul,
          norm_real, Real.norm_of_nonneg hδr0.le]
      rw [mem_compl_iff, mem_union, not_or]
      constructor
      · rw [mem_closedBall_iff_norm, h3, not_le]; nlinarith [hv.1]
      · change ¬ r ≤ _
        rw [h3, not_le]
        calc δ * r * ‖v‖ < δ * r * rad m := by gcongr; exact hv.2
          _ = r := by linear_combination r * hδr
  have hb : Bornology.IsBounded (e '' Ra m) := by
    rw [← hKE]; refine isBounded_ball.subset (t := ball a r) fun w hw => ?_
    rw [mem_ball_iff_norm]; by_contra! h1; exact hw (Or.inr h1)
  have hKn : K.Nontrivial := ⟨a, mem_closedBall_self hδr0.le, a + (δ * r : ℝ), by rw
      [mem_closedBall_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hδr0.le],
    fun h => hne (by simpa using h.symm)⟩
  have hKc : IsPreconnected Kᶜ := by
    have : Kᶜ = {w : ℂ | ‖w - a‖ ∈ Ioi (δ * r)} := by ext w; rw
        [mem_compl_iff, hK, mem_closedBall_iff_norm, not_le]; rfl
    rw [this]; exact shell_conn a isPreconnected_Ioi fun x hx => hδr0.le.trans (le_of_lt hx)
  have hKi : IsConnected K := (convex_closedBall _ _).isConnected ⟨a, mem_closedBall_self hδr0.le⟩
  have hEc : IsPreconnected E := shell_conn a isPreconnected_Ici fun x hx => hr0.le.trans hx
  -- the image ring
  have hY : (h '' K ∪ h '' E)ᶜ = h '' (e '' Ra m) := by rw [← image_union, ← hKE,
      image_compl_eq h.bijective]
  have hd' : Disjoint (h '' K) (h '' E) := (disjoint_image_iff h.injective).2 hd
  have hE' : IsClosed (h '' E) := h.isClosedMap _ hEcl
  have hc : IsConnected (h '' (e '' Ra m)) :=
    (IsConnected.image ⟨⟨_, ex_mem.2 (mid_mem hm0)⟩, Ra_conn m⟩ _ c.diff.continuousOn).image _
        h.continuous.continuousOn
  have hb' : Bornology.IsBounded (h '' (e '' Ra m)) := ((hb.isCompact_closure.image
      h.continuous).isBounded).subset (image_mono subset_closure)
  have k1 := (isCompact_closedBall a (δ * r)).image h.continuous
  obtain ⟨φ, Θ, X⟩ := hR (h '' K) k1 (hKi.image _ h.continuous.continuousOn)
      (by rw [← image_compl_eq h.bijective]; exact hKc.image _ h.continuous.continuousOn)
      (hKn.image h.injective)
  obtain ⟨P, H, A⟩ := exists_AC hU X k1 (hKn.image h.injective) hE' hd' (by rw [hY]; exact hc)
      (by rw [hY]; exact hb')
  obtain ⟨e', L, n, hn, c', hc', -⟩ := chart_of_AC c (hKi.nonempty.image h) hE' hd' hY X A
  have h1 : m ≤ κ * H := (qc_le hh c c' hc'.symm).1
  refine hT (h '' K) (h '' E) φ Θ P H X hE' (hEc.image _ h.continuous.continuousOn)
      (fun hbb => ?_) hd' A (le_of_mul_le_mul_left h1 hκ) _ (mem_image_of_mem h
      (mem_closedBall_self hδr0.le))
    _ (mem_image_of_mem h (mem_closedBall_iff_norm.2 hz)) _ (mem_image_of_mem h (le_refl r))
  -- the outer set is unbounded
  have h2 : Bornology.IsBounded E := ((hbb.isCompact_closure.image
      h.symm.continuous).isBounded).subset fun w hw => ⟨h w, subset_closure (mem_image_of_mem h
      hw), h.symm_apply_apply w⟩
  obtain ⟨C, hC⟩ := h2.exists_norm_le
  have h3 := hC (a + ((r + |C| + ‖a‖ + 1 : ℝ) : ℂ)) (by
    change r ≤ _; rw [add_sub_cancel_left, norm_real]; exact le_trans (by
      have := abs_nonneg C; have := norm_nonneg a; linarith) (le_abs_self _))
  have h4 := norm_sub_le (a + ((r + |C| + ‖a‖ + 1 : ℝ) : ℂ)) a
  rw [add_sub_cancel_left, norm_real] at h4
  have h5 := le_abs_self (r + |C| + ‖a‖ + 1)
  rw [Real.norm_eq_abs] at h4
  linarith [le_abs_self C]

/--
**a map that is quasiconformal in the sense of the moduli of rings is weakly quasisymmetric**
-/
theorem wq (hU : PlaneUnif) (hR : ExtRiemann) {κ : ℝ} (hκ : 0 < κ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ h : ℂ ≃ₜ ℂ, Centers.Qc κ h → BersR.WQ h S :=
  by
  obtain ⟨δ, hδ, -, key⟩ := small hU hR hκ
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  refine ⟨(δ⁻¹ + 1) * δ⁻¹, by positivity, fun h hh a b z hbz hab => ?_⟩
  have h1 : ∀ p q c : ℂ, ‖p - c‖ < 2 * ‖q - c‖ → ‖h p - h c‖ ≤ δ⁻¹ * ‖h q - h c‖ :=
    fun p q c hpq => by
    by_contra! hcon
    have h2 :=
      key h.symm hh.symm (h c) (h p) (h q)
        (by rw [inv_mul_eq_div, div_lt_iff₀ hδ] at hcon; linarith)
    rw [h.symm_apply_apply, h.symm_apply_apply, h.symm_apply_apply] at h2
    linarith
  have hb := norm_pos_iff.2 (sub_ne_zero.2 hbz)
  rcases eq_or_ne a z with rfl | haz
  · rw [sub_self, norm_zero]; positivity
  have ha := norm_pos_iff.2 (sub_ne_zero.2 haz)
  set c := (z + a) / 2 with hc
  have e1 : ‖c - z‖ = ‖a - z‖ / 2 := by
    rw [show c - z = (a - z) / 2 by rw [hc]; ring, norm_div]; simp
  have e2 : ‖a - c‖ = ‖a - z‖ / 2 := by
    rw [show a - c = (a - z) / 2 by rw [hc]; ring, norm_div]; simp
  have e3 : ‖z - c‖ = ‖a - z‖ / 2 := by rw [norm_sub_rev, e1]
  have k1 := h1 c b z (by rw [e1]; linarith)
  have k2 := h1 a z c (by rw [e2, e3]; linarith)
  rw [norm_sub_rev (h z)] at k2
  have k3 := norm_sub_le_norm_sub_add_norm_sub (h a) (h c) (h z)
  calc
    ‖h a - h z‖ ≤ (δ⁻¹ + 1) * ‖h c - h z‖ := by linarith
    _ ≤ (δ⁻¹ + 1) * (δ⁻¹ * ‖h b - h z‖) := by gcongr
    _ = _ := by ring

end MLC.RingD

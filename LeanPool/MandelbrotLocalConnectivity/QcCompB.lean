/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QcCompA
public import LeanPool.MandelbrotLocalConnectivity.FunnelFactsA
public import LeanPool.MandelbrotLocalConnectivity.Transport123

/-! # `Transport.QcComp`, second part: the comparison of the moduli -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.QcCompo
open MLC.CoverFacts MLC.MotionFacts MLC.FunnelFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack

/--
The lift of `h ∘ e₁` to the annular cover `P` of the ring `h(e₁(A))` is a homeomorphism of strips
of degree `±1`; `G''` is its inverse.
-/
theorem lift_ring {h : ℂ ≃ₜ ℂ} {e₁ P φ Θ : ℂ → ℂ} {m H : ℝ} (c₁ : Chart e₁ m) {K E : Set ℂ}
    (hKn : K.Nonempty) (hE : IsClosed E) (hd : Disjoint K E)
    (hY : (K ∪ E)ᶜ = h '' (e₁ '' Ra m)) (X : Ext K φ Θ) (A : AC K (K ∪ E)ᶜ P H) :
    ∃ (G G'' : ℂ → ℂ) (n : ℤ),
      (n = 1 ∨ n = -1) ∧
        ContinuousOn G (S m) ∧
          InjOn G (S m) ∧
            MapsTo G (S m) (S H) ∧
              (∀ z ∈ S m, P (G z) = h (e₁ (ex z))) ∧
                (∀ z ∈ S m, G (z + 1) = G z + n) ∧
                  ContinuousOn G'' (S H) ∧
                    InjOn G'' (S H) ∧
                      MapsTo G'' (S H) (S m) ∧
                        (∀ v ∈ S H, h (e₁ (ex (G'' v))) = P v) ∧
                          ∀ v ∈ S H, G'' (v + 1) = G'' v + n :=
  by
  have hz₀ := mid_mem c₁.pos
  set z₀ : ℂ := ((m / 2 : ℝ) : ℂ) * I
  have m1 : MapsTo (fun z => h (e₁ (ex z))) (S m) (K ∪ E)ᶜ := fun z hz => by
    rw [hY]
    exact ⟨_, ⟨_, ex_mem.2 hz, rfl⟩, rfl⟩
  have hc1 : ContinuousOn (fun z => h (e₁ (ex z))) (S m) :=
    h.continuous.comp_continuousOn c₁.q_diff.continuousOn
  have m2 : MapsTo (fun v => h.symm (P v)) (S H) (e₁ '' Ra m) := fun v hv =>
    by
    have h1 := A.maps hv
    rw [hY] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    beta_reduce; rw [← hxe, h.symm_apply_apply]; exact hx
  obtain ⟨a, ha, hae⟩ := A.surj _ (m1 hz₀)
  obtain ⟨G, g1, g2, g3, g4⟩ := A.lift (S m) (convex_S m) _ hc1 m1 z₀ hz₀ a ha hae
  obtain ⟨L, l1, l2, l3, l4⟩ :=
    c₁.lift (g := fun v => h.symm (P v)) (convex_S H)
      (h.symm.continuous.comp_continuousOn A.diff.continuousOn) m2 ha hz₀
      (by rw [hae, h.symm_apply_apply])
  have l5 : ∀ v ∈ S H, h (e₁ (ex (L v))) = P v := fun v hv => by
    rw [l3 v hv, h.apply_symm_apply]
  have id1 : ∀ v ∈ S H, G (L v) = v :=
    A.uniq (convex_S H).isPreconnected (f := fun v => G (L v)) (g := fun v => v)
      (g1.comp l1 l2) continuousOn_id (g2.comp l2)
      (fun v hv => by rw [g3 _ (l2 hv), l5 v hv]) ha (by rw [l4, g4])
  have id2 : ∀ z ∈ S m, L (G z) = z :=
    c₁.uniq (convex_S m).isPreconnected (f := fun z => L (G z)) (g := fun z => z)
      (l1.comp g1 g2) continuousOn_id (l2.comp g2) (fun _ h => h)
      (fun z hz => h.injective (by rw [l5 _ (g2 hz), g3 z hz])) hz₀ (by rw [g4, l4])
  obtain ⟨n, hn⟩ :=
    c₁.shift (convex_S H).isPreconnected (f := fun v => L (v + 1)) (g := L)
      (l1.comp (by fun_prop) fun z hz => add_one_mem hz) l1
      (fun z hz => l2 (add_one_mem hz)) l2
      (fun v hv => h.injective (by rw [l5 _ (add_one_mem hv), l5 v hv, A.period v hv]))
      ⟨_, ha⟩
        -- the winding number about a point of `K`
  obtain ⟨q, hq⟩ := hKn
  have hdY : Disjoint K (K ∪ E)ᶜ := disjoint_left.2 fun x hx h => h (Or.inl hx)
  have hKY : IsOpen (K ∪ (K ∪ E)ᶜ) :=
    by
    have : K ∪ (K ∪ E)ᶜ = Eᶜ := by
      ext x
      have h1 : x ∈ K → x ∉ E := fun hx => disjoint_left.1 hd hx
      simp only [mem_union, mem_compl_iff]
      tauto
    rw [this]; exact hE.isOpen_compl
  obtain ⟨F, f1, f2, f3⟩ := AC_turn A X hdY hKY hq
  have hne : ∀ z ∈ S m, h (e₁ (ex z)) - q ≠ 0 := fun z hz h0 =>
    disjoint_left.1 hdY hq (by rw [← sub_eq_zero.1 h0]; exact m1 hz)
  obtain ⟨F₂, k1, k2, -⟩ :=
    ex_lift (convex_S m) (g := fun z => h (e₁ (ex z)) - q) (hc1.sub continuousOn_const) hne
      hz₀ (ex_lo (hne _ hz₀))
  obtain ⟨w, hw⟩ :=
    int_diff (convex_S m).isPreconnected (f := fun z => F₂ (z + 1)) (g := F₂)
      (k1.comp (by fun_prop) fun z hz => add_one_mem hz) k1
      (fun z hz => by rw [k2 _ (add_one_mem hz), k2 z hz, ex_add_one]) ⟨_, hz₀⟩
  obtain ⟨N, hN⟩ :=
    int_diff (convex_S H).isPreconnected (f := fun v => F₂ (L v)) (g := F) (k1.comp l1 l2)
      f1 (fun v hv => by rw [k2 _ (l2 hv), f2 v hv, l5 v hv]) ⟨_, ha⟩
  have hnw : n * w = 1 := by
    have h1 := hN _ ha
    have h2 := hN _ (add_one_mem ha)
    have h3 := hn _ ha
    beta_reduce  at h1 h2 h3
    rw [h3, per_int (f := F₂) (c := w) hw (l2 ha), f3 _ ha] at h2
    have h4 : ((n * w : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h2 - h1
    exact_mod_cast h4
  have hn1 := int_unit hnw
  have hnn : (n : ℂ) * n = 1 := by rcases hn1 with h | h <;> rw [h] <;> norm_num
  have hGn : ∀ z ∈ S m, G (z + 1) = G z + n := fun z hz =>
    by
    have h1 : L (G z + n) = z + 1 := by
      rw [per_int (f := L) (c := n) hn (g2 hz), id2 z hz, hnn]
    have h2 : G z + n ∈ S H := by simpa [S] using g2 hz
    rw [← h1, id1 _ h2]
  exact
    ⟨G, L, n, hn1, g1, fun z hz z' hz' h => by rw [← id2 z hz, h, id2 z' hz'], g2, g3, hGn,
      l1, fun v hv v' hv' h => by rw [← id1 v hv, h, id1 v' hv'], l2, l5, hn⟩

/--
the comparison for a bounded subring whose complement is a full continuum and a closed set
-/
theorem sub_le (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) {κ κ' : ℝ} {h h' : ℂ ≃ₜ ℂ}
    (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hh : Centers.Qc κ h) (hh' : Centers.Qc κ' h')
    {e₁ e' : ℂ → ℂ} {m m' : ℝ} (c₁ : Chart e₁ m) (c' : Chart e' m') {K E : Set ℂ}
    (k1 : IsCompact K) (k2 : IsConnected K) (k3 : K.Nontrivial) (k4 : IsPreconnected Kᶜ)
    (hE : IsClosed E) (hd : Disjoint K E) (hKE : (K ∪ E)ᶜ = e₁ '' Ra m)
    (hb : Bornology.IsBounded (e₁ '' Ra m)) {Φ : ℂ → ℂ} {k : ℤ} (hk : k = 1 ∨ k = -1)
    (p1 : ContinuousOn Φ (S m)) (p2 : MapsTo Φ (S m) (S m')) (p3 : InjOn Φ (S m))
    (p4 : ∀ z ∈ S m, e' (ex (Φ z)) = h' (h (e₁ (ex z))))
    (p5 : ∀ z ∈ S m, Φ (z + 1) = Φ z + k) : m ≤ κ * κ' * m' :=
  by
  have hY : (h '' K ∪ h '' E)ᶜ = h '' (e₁ '' Ra m) := by
    rw [← image_union, ← hKE, image_compl_eq h.bijective]
  have hd' : Disjoint (h '' K) (h '' E) := (disjoint_image_iff h.injective).2 hd
  have hE' : IsClosed (h '' E) := h.isClosedMap _ hE
  have hc : IsConnected (h '' (e₁ '' Ra m)) :=
    by
    have h1 : (Ra m).Nonempty := ⟨_, ex_mem.2 (mid_mem c₁.pos)⟩
    exact
      ((IsConnected.image ⟨h1, Ra_conn m⟩ _ c₁.diff.continuousOn)).image _
        h.continuous.continuousOn
  have hb' : Bornology.IsBounded (h '' (e₁ '' Ra m)) :=
    ((hb.isCompact_closure.image h.continuous).isBounded).subset (image_mono subset_closure)
  have k1' := k1.image h.continuous
  obtain ⟨φ, Θ, X⟩ :=
    hR (h '' K) k1' (k2.image _ h.continuous.continuousOn)
      (by rw [← image_compl_eq h.bijective]; exact k4.image _ h.continuous.continuousOn)
      (k3.image h.injective)
  obtain ⟨P, H, A⟩ :=
    exists_AC hU X k1' (k3.image h.injective) hE' hd' (by rw [hY]; exact hc)
      (by rw [hY]; exact hb')
  obtain ⟨G, L, n, hn, g1, g2, g3, g4, g5, l1, l2, l3, l4, l5⟩ :=
    lift_ring c₁ (k2.nonempty.image h) hE' hd' hY X A
  have h1 : m ≤ κ * H :=
    ringS hRQ hκ hh c₁.pos A.h_pos c₁.q_diff c₁.q_ne (fun z _ => Chart.q_per e₁ z) A.diff
      A.deriv_ne A.period g1 g2 g3 g4 hn g5
  have h2 : H ≤ κ' * m' :=
    by
    refine
      ringS hRQ hκ' hh' A.h_pos c'.pos A.diff A.deriv_ne A.period c'.q_diff c'.q_ne
        (fun z _ => Chart.q_per e' z) (G := fun v => Φ (L v)) (p1.comp l1 l3)
        (p3.comp l2 l3) (p2.comp l3) (fun v hv => by rw [p4 _ (l3 hv), l4 v hv]) (N :=
        n * k) ?_ fun v hv => ?_
    · rcases hn with rfl | rfl <;> rcases hk with rfl | rfl <;> norm_num
    · rw [l5 v hv, per_int (f := Φ) (c := k) p5 (l3 hv)]; push_cast; rfl
  calc
    m ≤ κ * H := h1
    _ ≤ κ * (κ' * m') := by gcongr
    _ = _ := by ring

lemma ex_shift (z : ℂ) (α : ℝ) : ex (z + α * I) = rad α * ex z := by
  rw [ex, ex, rad, ofReal_exp, ← exp_add]; congr 1; push_cast;
  linear_combination (-(2 * π * α : ℂ)) * I_sq

/--
the comparison for the ring between the heights `α` and `β`, when the ring is not turned inside out
-/
theorem side_le (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) {κ κ' : ℝ} {h h' : ℂ ≃ₜ ℂ}
    (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hh : Centers.Qc κ h) (hh' : Centers.Qc κ' h')
    {e e' : ℂ → ℂ} {M M' : ℝ} (c : Chart e M) (c' : Chart e' M')
    (hT : (h.trans h') '' (e '' Ra M) = e' '' Ra M') {α β : ℝ} (h0 : 0 < α) (h1 : α < β)
    (h2 : β < M) {σ : ℂ ≃ₜ ℂ} (hσ : Side e M α σ) : β - α ≤ κ * κ' * M' :=
  by
  obtain ⟨K, E, k1, k2, k3, k4, k5, k6, k7⟩ := hσ.data c h0 h1 h2
  obtain ⟨Φ, k, p1, p2, p3, p4, p5, p6⟩ := c.iso c' _ hT
  have hr := rad_pos α
  have hrc : (rad α : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrn : ∀ w : ℂ, ‖(rad α : ℂ) * w‖ = rad α * ‖w‖ := fun w => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
  have hradd : rad β = rad α * Real.exp (2 * π * (β - α)) := by
    rw [rad, rad, ← Real.exp_add]; congr 1; ring
  have hmem : ∀ w : ℂ, (rad α : ℂ) * w ∈ Rg α β ↔ w ∈ Ra (β - α) := fun w =>
    by
    change _ < _ ∧ _ < _ ↔ _ < _ ∧ _ < _
    rw [hrn, hradd, mul_lt_mul_iff_right₀ hr, lt_mul_iff_one_lt_right hr]
  have hsub := Rg_sub (α := α) (β := β) (M := M) h0 h2.le
  have himg : (fun w => e (rad α * w)) '' Ra (β - α) = e '' Rg α β :=
    by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, (hmem w).2 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have h3 : (rad α : ℂ) * (w / rad α) = w := mul_div_cancel₀ _ hrc
      exact ⟨w / rad α, (hmem _).1 (by rwa [h3]), by beta_reduce; rw [h3]⟩
  have c₁ : Chart (fun w => e (rad α * w)) (β - α) :=
    ⟨by linarith, c.diff.comp (by fun_prop) fun w hw => hsub ((hmem w).2 hw),
      fun w hw w' hw' h =>
      mul_left_cancel₀ hrc (c.inj (hsub ((hmem w).2 hw)) (hsub ((hmem w').2 hw')) h)⟩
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
  have hs : ∀ z ∈ S (β - α), z + α * I ∈ S M := fun z hz =>
    by
    have h3 : (z + α * I).im = z.im + α := by simp
    refine ⟨?_, ?_⟩ <;> rw [h3]
    · linarith [hz.1]
    · linarith [hz.2]
  refine
    sub_le hRQ hU hR hκ hκ' hh hh' c₁ c' k1 k2 k3 k4 k5 k6 (by rw [k7, himg])
      (by rw [himg]; exact hb) p5 (Φ := fun z => Φ (z + α * I)) (p1.comp (by fun_prop) hs)
      (fun z hz => p2 (hs z hz))
      (fun z hz z' hz' h => add_right_cancel (p3 (hs z hz) (hs z' hz') h)) (fun z hz => ?_)
      (fun z hz => ?_)
  · rw [p4 _ (hs z hz), ex_shift]; rfl
  · rw [← p6 _ (hs z hz)]; congr 1; ring

/-- the ring chart, turned inside out -/
lemma Chart.flip {e : ℂ → ℂ} {M : ℝ} (c : Chart e M) :
    Chart (fun w => e (rad M / w)) M ∧ (fun w => e (rad M / w)) '' Ra M = e '' Ra M :=
  by
  have hr := rad_pos M
  have hrc : (rad M : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ w ∈ Ra M, (rad M : ℂ) / w ∈ Ra M := fun w hw =>
    by
    have h0 : 0 < ‖w‖ := one_pos.trans hw.1
    change _ < _ ∧ _ < rad M
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
    exact ⟨(one_lt_div h0).2 hw.2, div_lt_self hr hw.1⟩
  have hi : ∀ w : ℂ, (rad M : ℂ) / (rad M / w) = w := fun w => div_div_cancel₀ hrc
  refine ⟨⟨c.pos, c.diff.comp (fun w hw => ?_) hm, fun w hw w' hw' h => ?_⟩, ?_⟩
  · exact
      ((differentiableAt_const _).div differentiableAt_id (Ra_ne hw)).differentiableWithinAt
  · rw [← hi w, c.inj (hm w hw) (hm w' hw') h, hi]
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hm w hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hm w hw, by beta_reduce; rw [hi]⟩

lemma Side'.flip {e : ℂ → ℂ} {M β : ℝ} {τ : ℂ ≃ₜ ℂ} (H : Side' e M β τ) :
    Side (fun w => e (rad M / w)) M (M - β) τ :=
  by
  have hr := rad_pos M
  have hrc : (rad M : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : rad M = rad (M - β) * rad β := by rw [rad, rad, rad, ← Real.exp_add]; congr 1; ring
  have hn : ∀ w : ℂ, ‖(rad M : ℂ) / w‖ = rad M / ‖w‖ := fun w => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
  have h1 := rad_pos (M - β)
  have h2 := rad_pos β
  have hi : ∀ w : ℂ, (rad M : ℂ) / (rad M / w) = w := fun w => div_div_cancel₀ hrc
  refine ⟨?_, fun w hw => H.up _ ?_, fun w hw => H.low _ ?_⟩
  · rw [H.circ]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact
        ⟨rad M / w, by
          rw [mem_sphere_zero_iff_norm, hn, hw, hs, mul_div_cancel_right₀ _ h2.ne'], by
          beta_reduce; rw [hi]⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact
        ⟨rad M / w, by
          rw [mem_sphere_zero_iff_norm, hn, hw, hs, mul_div_cancel_left₀ _ h1.ne'], rfl⟩
  · have h0 : 0 < ‖w‖ := one_pos.trans hw.1
    change _ < _ ∧ _ < _
    rw [hn]
    refine ⟨?_, div_lt_self hr hw.1⟩
    rw [lt_div_iff₀ h0, hs, mul_comm]; exact mul_lt_mul_of_pos_right hw.2 h2
  · have h0 : 0 < ‖w‖ := h1.trans hw.1
    change _ < _ ∧ _ < rad β
    rw [hn]
    refine ⟨(one_lt_div h0).2 hw.2, ?_⟩
    rw [div_lt_iff₀ h0, hs, mul_comm]; exact mul_lt_mul_of_pos_left hw.1 h2

theorem chart_le (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies)
    {κ κ' : ℝ} {h h' : ℂ ≃ₜ ℂ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hh : Centers.Qc κ h)
    (hh' : Centers.Qc κ' h') {e e' : ℂ → ℂ} {M M' : ℝ} (c : Chart e M) (c' : Chart e' M')
    (hT : (h.trans h') '' (e '' Ra M) = e' '' Ra M') : M ≤ κ * κ' * M' :=
  by
  have key : ∀ α β : ℝ, 0 < α → α < β → β < M → β - α ≤ κ * κ' * M' := fun α β h0 h1 h2 =>
    by
    rcases cases hS c h0 h1 h2 with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · exact side_le hRQ hU hR hκ hκ' hh hh' c c' hT h0 h1 h2 hσ
    · obtain ⟨c₂, hc₂⟩ := c.flip
      have :=
        side_le hRQ hU hR hκ hκ' hh hh' c₂ c' (by rw [hc₂]; exact hT) (α := M - β) (β :=
          M - α) (by linarith) (by linarith) (by linarith) hτ.flip
      linarith
  have hC : 0 < κ * κ' * M' := by have := c'.pos; positivity
  by_contra! hlt
  have :=
    key ((M - κ * κ' * M') / 3) (M - (M - κ * κ' * M') / 3) (by linarith) (by linarith)
      (by linarith)
  linarith

lemma ann_Ra {R : ℝ} (hR : 1 < R) : Koebe.ann 1 R = Ra (Real.log R / (2 * π)) :=
  by
  have h : Real.exp (2 * π * (Real.log R / (2 * π))) = R := by
    rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by linarith)]
  rw [Ra, h]; rfl

lemma comp_le (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies)
    {κ κ' : ℝ} {h h' : ℂ ≃ₜ ℂ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (hh : Centers.Qc κ h)
    (hh' : Centers.Qc κ' h') {R R' : ℝ} {e e' : ℂ → ℂ} (h1 : 1 < R) (h1' : 1 < R')
    (h2 : DifferentiableOn ℂ e (Koebe.ann 1 R)) (h3 : InjOn e (Koebe.ann 1 R))
    (h2' : DifferentiableOn ℂ e' (Koebe.ann 1 R')) (h3' : InjOn e' (Koebe.ann 1 R'))
    (hT : (h.trans h') '' (e '' Koebe.ann 1 R) = e' '' Koebe.ann 1 R') :
    Real.log R ≤ κ * κ' * Real.log R' :=
  by
  have hp : 0 < 2 * π := by positivity
  rw [ann_Ra h1] at h2 h3 hT
  rw [ann_Ra h1'] at h2' h3' hT
  have :=
    chart_le hRQ hU hR hS hκ hκ' hh hh' ⟨div_pos (Real.log_pos h1) hp, h2, h3⟩
      ⟨div_pos (Real.log_pos h1') hp, h2', h3'⟩ hT
  rwa [← mul_div_assoc, div_le_div_iff_of_pos_right hp] at this

/--
**Dilatations multiply under composition**, with the geometric definition of quasiconformality.
-/
theorem qcComp (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) :
    Transport.QcComp := fun κ κ' h h' hκ hκ' hh hh' R R' e e' h1 h1' h2 h3 h2' h3' hT =>
  by
  refine ⟨comp_le hRQ hU hR hS hκ hκ' hh hh' h1 h1' h2 h3 h2' h3' hT, ?_⟩
  rw [mul_comm κ κ']
  refine comp_le hRQ hU hR hS hκ' hκ hh'.symm hh.symm h1' h1 h2' h3' h2 h3 ?_
  rw [← hT, ← image_comp]
  convert image_id _
  ext x; simp

end MLC.QcCompo

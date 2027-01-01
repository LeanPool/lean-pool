/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhE
public import LeanPool.MandelbrotLocalConnectivity.TnEJ

/-! # Graphs of hybrid classes in a slice, I: restrictions near the base point, limits, completeness

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P9.
* `Good U Q T h`: `fn h` is quadratic-like over `Q`, its source is in `T`, and it is the full
  preimage of `Q` in `T`;
* `good_near`: for a slice about `h₀` there is a compact `T ⊆ Q` such that all `h` near `h₀` are
  good;
* `Good.zero_lim`: if `h k → h` and the critical points of the `h k` do not escape, that of `h`
  does not;
* `Good.cls_lim`: if `h k → h` and the classes converge to `y`, then `h` has class `y`;
* `complete`: the slice is a Banach space. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lg
open MLC.HC

/--
the restriction of `fn h` over `Q` is quadratic-like, and in the fixed set `T` its source is the
full preimage of `Q`
-/
structure Good (U Q T : Set ℂ) (h : Tan U) : Prop where
  ql : QL (fn h) (cs (fn h) U Q) Q
  sub : closure (cs (fn h) U Q) ⊆ T
  full : ∀ z ∈ T, fn h z ∈ Q → z ∈ cs (fn h) U Q

/--
a holomorphic function near `t²` on a disk: every point of the set `|F| < 1` is connected to `0`
in it
-/
lemma sublevel {F : ℂ → ℂ} {ρ ρ₁ ε : ℝ} (hρ : 1 < ρ) (hρ₁ : ρ < ρ₁) (hε : ε ≤ 1 / 4)
    (hε' : 1 + ε < ρ ^ 2) (hF : DifferentiableOn ℂ F (ball 0 ρ₁))
    (h : ∀ t ∈ ball (0 : ℂ) ρ₁, ‖F t - t ^ 2‖ < ε) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₁)
    (h1 : ‖F t‖ < 1) :
    ∃ W, IsPreconnected W ∧ (0 : ℂ) ∈ W ∧ t ∈ W ∧ W ⊆ {s ∈ ball (0 : ℂ) ρ₁ | ‖F s‖ < 1} :=
  by
  set S := {s ∈ ball (0 : ℂ) ρ₁ | ‖F s‖ < 1} with hS
  have hSo : IsOpen S := by
    have :=
      hF.continuousOn.norm.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := (1 : ℝ)));
    exact this
  have hB : ball (0 : ℂ) (1 / 2) ⊆ S := fun s hs =>
    by
    rw [mem_ball_zero_iff] at hs
    have h2 : s ∈ ball (0 : ℂ) ρ₁ := mem_ball_zero_iff.2 (by linarith)
    refine ⟨h2, ?_⟩
    have h3 := h s h2
    have h4 := norm_le_norm_sub_add (F s) (s ^ 2)
    rw [norm_pow] at h4; nlinarith [norm_nonneg s]
  have hSρ : S ⊆ closedBall 0 ρ := fun s hs =>
    by
    rw [mem_closedBall_zero_iff]; by_contra hcon
    have h3 := h s hs.1
    have h4 := norm_le_norm_sub_add (s ^ 2) (F s)
    rw [norm_pow, norm_sub_rev] at h4
    have h5 : ρ ^ 2 ≤ ‖s‖ ^ 2 := pow_le_pow_left₀ (by linarith) (not_le.1 hcon).le 2
    have := hs.2; linarith
  set W := connectedComponentIn S t with hW
  have htS : t ∈ S := ⟨ht, h1⟩
  have hWo : IsOpen W := hSo.connectedComponentIn
  have hWS : W ⊆ S := connectedComponentIn_subset _ _
  have hcl : closure W ⊆ ball (0 : ℂ) ρ₁ :=
    (closure_minimal (hWS.trans hSρ) isClosed_closedBall).trans (closedBall_subset_ball hρ₁)
  have hfr : ∀ s ∈ frontier W, 1 ≤ ‖F s‖ := fun s hs =>
    by
    by_contra hcon
    have hsS : s ∈ S := ⟨hcl hs.1, not_le.1 hcon⟩
    obtain ⟨u, hu1, hu2⟩ :=
      mem_closure_iff.1 hs.1 _ hSo.connectedComponentIn (mem_connectedComponentIn hsS)
    have e1 := connectedComponentIn_eq hu1
    have e2 := connectedComponentIn_eq hu2
    have : s ∈ W := by rw [hW, e2, ← e1]; exact mem_connectedComponentIn hsS
    exact hs.2 (by rwa [hWo.interior_eq])
  obtain ⟨u, hu1, hu2⟩ : (W ∩ ball (0 : ℂ) (1 / 2)).Nonempty :=
    by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hne : ∀ s ∈ closure W, F s ≠ 0 := fun s hs h0 =>
      by
      have hs2 : (1 : ℝ) / 2 ≤ ‖s‖ :=
        by
        have : closure W ⊆ (ball (0 : ℂ) (1 / 2))ᶜ :=
          closure_minimal
            (fun x hx hx' =>
              (hcon ▸ (⟨hx, hx'⟩ : x ∈ W ∩ ball 0 (1 / 2)) : x ∈ (∅ : Set ℂ)))
            isOpen_ball.isClosed_compl
        have := this hs; rwa [mem_compl_iff, mem_ball_zero_iff, not_lt] at this
      have h3 := h s (hcl hs)
      rw [h0, zero_sub, norm_neg, norm_pow] at h3; nlinarith
    have hd : DiffContOnCl ℂ (fun s => (F s)⁻¹) W :=
      ⟨(hF.mono (subset_closure.trans hcl)).inv fun s hs => hne s (subset_closure hs),
        (hF.continuousOn.mono hcl).inv₀ hne⟩
    have h5 :=
      norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball.subset (subset_closure.trans hcl)) hd (C := 1)
        (fun s hs => by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfr s hs))
        (subset_closure (mem_connectedComponentIn htS))
    rw [norm_inv] at h5
    have h6 := norm_pos_iff.2 (hne t (subset_closure (mem_connectedComponentIn htS)))
    exact absurd ((inv_le_one₀ h6).1 h5) (not_le.2 h1)
  exact
    ⟨W ∪ ball 0 (1 / 2),
      isPreconnected_connectedComponentIn.union u hu1 hu2 (convex_ball _ _).isPreconnected,
      .inr (mem_ball_self (by norm_num)), .inl (mem_connectedComponentIn htS),
      union_subset hWS hB⟩

/--
**near the base point of a slice all maps have restrictions over `Q`, controlled by one compact
set**
-/
theorem good_near {y : ℂ} {U Q : Set ℂ} {h₀ : Tan U} (S : Slice y U Q h₀) :
    ∃ T, IsCompact T ∧ T ⊆ Q ∧ ∀ᶠ h in 𝓝 h₀, Good U Q T h :=
  by
  obtain ⟨V, hV⟩ := S.src
  have hU := hV.isOpen
  obtain ⟨ψ, φ, R, N, -⟩ := Dh.collar hV S.diskQ S.subQ (S.ql.mapsTo S.ql.zero_mem) S.ql.2.2
  have hR := N.hR
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  obtain ⟨ρ₁, ⟨a1, a2⟩, a3⟩ : ∃ ρ₁ : ℝ, (ρ₁ < R ∧ ρ₁ ^ 2 < R) ∧ 1 < ρ₁ :=
    by
    have c1 : ∀ᶠ x : ℝ in 𝓝[>] 1, x < R ∧ x ^ 2 < R :=
      (nhdsWithin_le_nhds (a := (1 : ℝ)))
        ((eventually_lt_nhds hR).and
          ((continuous_pow 2).continuousAt.eventually_lt continuousAt_const
            (by simpa using hR)))
    exact (c1.and self_mem_nhdsWithin).exists
  obtain ⟨ρ, b1, b2⟩ := exists_between a3
  have hsubR : closedBall (0 : ℂ) ρ₁ ⊆ ball 0 R := closedBall_subset_ball a1
  have hψU : ∀ t ∈ ball (0 : ℂ) R, ψ t ∈ U := fun t ht =>
    hQU (N.sub (mem_image_of_mem _ ht))
  have hsq : ∀ t ∈ closedBall (0 : ℂ) ρ₁, ‖t ^ 2‖ < R := fun t ht =>
    by
    rw [mem_closedBall_zero_iff] at ht
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_lt a2
  obtain ⟨hφo, Φ, hΦd, hΦm, hΦl, hΦr⟩ := inv_R N.φd N.φi
  obtain ⟨ε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 1 + ε < ρ ^ 2 :=
    ⟨min (1 / 4) ((ρ ^ 2 - 1) / 2), lt_min (by norm_num) (by nlinarith), min_le_left _ _, by
      have := min_le_right (1 / 4) ((ρ ^ 2 - 1) / 2); nlinarith⟩
  have key :=
    tube (l := 𝓝 h₀) (isCompact_closedBall (0 : ℂ) ρ₁) (P := fun h t =>
      fn h (ψ t) ∈ φ '' ball 0 R ∧ ‖Φ (fn h (ψ t)) - t ^ 2‖ < ε) fun t ht =>
      by
      have ht' := hsubR ht
      have e1' : fn h₀ (ψ t) = φ (t ^ 2) := N.eq t (mem_ball_zero_iff.1 ht') (hsq t ht)
      have htq : t ^ 2 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hsq t ht)
      have c0 :
        Tendsto (fun q : Tan U × ℂ => fn h₀ (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 (fn h₀ (ψ t))) :=
        by
        have : ContinuousAt (fun s => fn h₀ (ψ s)) t :=
          ((((fn_diff h₀).1.differentiableAt (hU.mem_nhds (hψU t ht'))).comp t
              (N.ψd.differentiableAt (isOpen_ball.mem_nhds ht')))).continuousAt
        exact this.tendsto.comp tendsto_snd
      have c1 :
        Tendsto (fun q : Tan U × ℂ => fn q.1 (ψ q.2) - fn h₀ (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 0) :=
        by
        refine squeeze_zero_norm' (a := fun q => ‖q.1 - h₀‖) ?_ ?_
        · filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds ht')] with q hq
          exact fn_sub_le _ _ (subset_closure (hψU _ hq))
        · have : Tendsto (fun h : Tan U => ‖h - h₀‖) (𝓝 h₀) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
          exact this.comp tendsto_fst
      have c2 :
        Tendsto (fun q : Tan U × ℂ => fn q.1 (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 (φ (t ^ 2))) :=
        by
        have := c1.add c0
        rw [zero_add, e1'] at this
        exact this.congr fun q => by ring
      have hmem : φ (t ^ 2) ∈ φ '' ball 0 R := mem_image_of_mem _ htq
      have c3 :
        Tendsto (fun q : Tan U × ℂ => Φ (fn q.1 (ψ q.2)) - q.2 ^ 2) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 0) :=
        by
        have h1 :=
          ((hΦd.differentiableAt (hφo.mem_nhds hmem)).continuousAt.tendsto.comp c2).sub
            (((continuous_pow 2).tendsto t).comp (tendsto_snd (f := 𝓝 h₀)))
        rw [hΦl _ htq, sub_self] at h1; exact h1
      exact
        (c2.eventually_mem (hφo.mem_nhds hmem)).and
          (c3.norm.eventually_lt_const (by simpa using e1))
  have hρR : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball (b2.trans a1)
  refine
    ⟨ψ '' closedBall 0 ρ,
      (isCompact_closedBall _ _).image_of_continuousOn (N.ψd.continuousOn.mono hρR),
      (image_mono hρR).trans N.sub, ?_⟩
  filter_upwards [key, N.continued hU S.subQ (fun _ _ => rfl) b1] with h hh hc
  refine ⟨hc.1, hc.2.trans (image_mono ball_subset_closedBall), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hz
  have hbR : ball (0 : ℂ) ρ₁ ⊆ ball 0 R := ball_subset_ball a1.le
  have ht₁ : t ∈ ball (0 : ℂ) ρ₁ := closedBall_subset_ball b2 ht
  have hh' :
    ∀ s ∈ ball (0 : ℂ) ρ₁, fn h (ψ s) ∈ φ '' ball 0 R ∧ ‖Φ (fn h (ψ s)) - s ^ 2‖ < ε :=
    fun s hs => hh s (ball_subset_closedBall hs)
  have hd : DifferentiableOn ℂ (fun s => Φ (fn h (ψ s))) (ball 0 ρ₁) :=
    hΦd.comp ((fn_diff h).1.comp (N.ψd.mono hbR) fun s hs => hψU s (hbR hs)) fun s hs =>
      (hh' s hs).1
  have h1 : ‖Φ (fn h (ψ t))‖ < 1 := by
    rw [← N.im] at hz
    obtain ⟨x, hx, e⟩ := hz
    rw [← e, hΦl x (ball_subset_ball hR.le hx)]; exact mem_ball_zero_iff.1 hx
  obtain ⟨W, w1, w2, w3, w4⟩ := sublevel b1 b2 e2 e3 hd (fun s hs => (hh' s hs).2) ht₁ h1
  have hWc : ContinuousOn ψ W := N.ψd.continuousOn.mono fun s hs => hbR (w4 hs).1
  refine
    (w1.image ψ hWc).subset_connectedComponentIn ⟨0, w2, N.ψ0⟩ ?_ (mem_image_of_mem ψ w3)
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hψU s (hbR (w4 hs).1), ?_⟩
  rw [← N.im, ← hΦr _ (hh' s (w4 hs).1).1]
  exact mem_image_of_mem φ (mem_ball_zero_iff.2 (w4 hs).2)

variable {U Q T : Set ℂ}

/-- evaluation is jointly continuous -/
lemma eval_lim {h : ℕ → Tan U} {k : Tan U} (hU : IsOpen U) (hl : Tendsto h atTop (𝓝 k))
    {w : ℕ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ U) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => fn (h n) (w n)) atTop (𝓝 (fn k w₀)) :=
  by
  have h1 : Tendsto (fun n => fn k (w n)) atTop (𝓝 (fn k w₀)) :=
    ((fn_diff k).1.continuousOn.continuousAt (hU.mem_nhds hw₀)).tendsto.comp hw
  have h2 : Tendsto (fun n => fn (h n) (w n) - fn k (w n)) atTop (𝓝 0) :=
    by
    refine
      squeeze_zero_norm' (a := fun n => ‖h n - k‖) ?_
        (tendsto_iff_norm_sub_tendsto_zero.1 hl)
    filter_upwards [hw.eventually_mem (hU.mem_nhds hw₀)] with n hn using
      fn_sub_le _ _ (subset_closure hn)
  simpa using h2.add h1

/-- iterates converge along an orbit that stays in the domain -/
lemma iter_lim {h : ℕ → Tan U} {k : Tan U} (hU : IsOpen U) (hl : Tendsto h atTop (𝓝 k))
    (z : ℂ) :
    ∀ n,
      (∀ i < n, (fn k)^[i] z ∈ U) →
        Tendsto (fun j => (fn (h j))^[n] z) atTop (𝓝 ((fn k)^[n] z)) :=
  fun n => by
  induction n with
  | zero => exact fun _ => by simp
  | succ n ih =>
    intro hn
    simp only [Function.iterate_succ_apply']
    exact
      eval_lim hU hl (hn n (Nat.lt_succ_self n))
        (ih fun i hi => hn i (hi.trans (Nat.lt_succ_self n)))

/-- **the critical point does not escape under the limit map** -/
theorem Good.zero_lim {h : ℕ → Tan U} {k : Tan U} (hU : IsOpen U) (hQU : Q ⊆ U)
    (hT : IsCompact T) (hTQ : T ⊆ Q) (hG : Good U Q T k) (hh : ∀ n, Good U Q T (h n))
    (hl : Tendsto h atTop (𝓝 k)) (h0 : ∀ n, 0 ∈ Kf (fn (h n)) (cs (fn (h n)) U Q)) :
    0 ∈ Kf (fn k) (cs (fn k) U Q) :=
  by
  have key : ∀ n, (fn k)^[n] 0 ∈ T := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      exact
        hT.isClosed.mem_of_tendsto (iter_lim hU hl 0 n fun i hi => hQU (hTQ (ih i hi)))
          (.of_forall fun j => (hh j).sub (subset_closure (h0 j n)))
  exact fun n =>
    hG.full _ (key n)
      (by have := hTQ (key (n + 1)); rwa [Function.iterate_succ_apply'] at this)

/-- **continuity of the straightening in the slice** -/
theorem Good.cls_lim {h : ℕ → Tan U} {k : Tan U} (hU : IsOpen U) (hQU : Q ⊆ U)
    (hT : IsCompact T) (hTQ : T ⊆ Q) (hG : Good U Q T k) (hh : ∀ n, Good U Q T (h n))
    (hl : Tendsto h atTop (𝓝 k)) {y : ℕ → M} {y₀ : M} (hy : Tendsto y atTop (𝓝 y₀))
    (hc : ∀ n, Cls (y n) (fn (h n)) (cs (fn (h n)) U Q)) : Cls y₀ (fn k) (cs (fn k) U Q) :=
  by
  have hcsU : cs (fn k) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hun : ∀ C ⊆ closure U, TendstoUniformlyOn (fun n => fn (h n)) (fn k) atTop C :=
    fun C hC => by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hl ε hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (fn_sub_le _ _ (hC hz)).trans_lt (by rwa [← dist_eq_norm])
  refine
    TnE.clsLim y y₀ (fun n => fn (h n)) (fn k) _ _ _ _ hy (fun n => (hh n).ql) hc hG.ql
      (Good.zero_lim hU hQU hT hTQ hG hh hl fun n => (hc n).1) fun C hC hCc =>
      ⟨?_, hun C (hC.trans (hcsU.trans subset_closure))⟩
        -- a compact part of the source stays in the source
  have hQo : IsOpen Q := by obtain ⟨⟨-, φ, -, h2, -⟩, -⟩ := hG.ql; exact isOpen_unif h2
  have h1 : IsCompact (fn k '' C) :=
    hCc.image_of_continuousOn ((fn_diff k).1.continuousOn.mono (hC.trans hcsU))
  obtain ⟨δ, hδ, h2⟩ :=
    h1.exists_thickening_subset_open hQo
      (by rintro _ ⟨z, hz, rfl⟩; exact hG.ql.mapsTo (hC hz))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hun C (hC.trans (hcsU.trans subset_closure))) δ hδ] with
    n hn z hz
  exact
    (hh n).full z (hG.sub (subset_closure (hC hz)))
      (h2
        (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, by rw [dist_comm]; exact hn z hz⟩))

/-- the third order bound of the functions of a slice -/
lemma cubic {ρ : ℝ} (hU : IsOpen U) (hρ : 0 < ρ) (hρU : ball 0 ρ ⊆ U) (h : Tan U) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) : ‖(fn h z - z ^ 2) - fn h 0‖ ≤ 2 * ‖h‖ / ρ ^ 3 * ‖z‖ ^ 3 :=
  by
  have h00 : (0 : ℂ) ∈ U := hρU (mem_ball_self hρ)
  have hv : ∀ w ∈ U, ‖fn h w - w ^ 2‖ ≤ ‖h‖ := fun w hw => by
    rw [fn_of h (subset_closure hw), add_sub_cancel_right]; exact h.val.norm_coe_le_norm _
  have hd : DifferentiableOn ℂ (fun w => fn h w - w ^ 2) (ball 0 ρ) :=
    ((fn_diff h).1.mono hρU).sub (by fun_prop)
  have h7 : (fun w => (fn h w - w ^ 2) - (fn h 0 - 0 ^ 2)) =O[𝓝 0] fun w : ℂ => w ^ 3 :=
    (fn_nrm hU h00 h).congr_left fun w => by ring
  have h8 :
    (fun w => (fn h w - w ^ 2) - (fn h 0 - 0 ^ 2)) =o[𝓝 0] fun w : ℂ => ‖w - 0‖ ^ 2 :=
    by
    have :=
      h7.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num : 2 < 3) (𝕜 := ℂ))
    simpa using this.norm_right
  have h9 :=
    Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := 2 * ‖h‖) hd
      (fun w hw => by
        rw [mem_closedBall, dist_eq_norm]
        have := hv w (hρU hw); have := hv 0 h00
        exact (norm_sub_le _ _).trans (by linarith))
      h8 hz
  rw [dist_eq_norm, dist_zero_right] at h9
  have e : fn h 0 - (0 : ℂ) ^ 2 = fn h 0 := by ring
  rw [e] at h9
  refine h9.trans_eq ?_
  rw [div_pow]; ring

/-- **the slice is a Banach space** -/
theorem complete (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) : CompleteSpace (Tan U) :=
  by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hcl : IsClosed (Tan U : Set (BoundedContinuousFunction (closure U) ℂ)) :=
    by
    refine IsSeqClosed.isClosed fun h k hh hk => ?_
    let H : ℕ → Tan U := fun n => ⟨h n, hh n⟩
    let F : ℂ → ℂ := fun z => open Classical in if hz : z ∈ closure U then k ⟨z, hz⟩ else 0
    have hF : ∀ z (hz : z ∈ closure U), F z = k ⟨z, hz⟩ := fun z hz => by
      simp only [F, dite_eq_left hz]
    have hval : ∀ n z (hz : z ∈ closure U), fn (H n) z - z ^ 2 = h n ⟨z, hz⟩ :=
      fun n z hz => by rw [fn_of _ hz, add_sub_cancel_right]
    have huni : TendstoUniformlyOn (fun n z => fn (H n) z - z ^ 2) F atTop (closure U) :=
      by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hk ε hε] with n hn z hz
      have h5 :=
        (BoundedContinuousFunction.dist_coe_le_dist (f := h n) (g := k) ⟨z, hz⟩).trans_lt hn
      rw [hF z hz, hval n z hz, dist_comm]; exact h5
    have hFd : DifferentiableOn ℂ F U :=
      (huni.mono subset_closure).tendstoLocallyUniformlyOn.differentiableOn
        (.of_forall fun n => (fn_diff (H n)).1.sub (by fun_prop)) hU
    have hFc : ContinuousOn F (closure U) :=
      by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (map_continuous k).congr fun z => (hF z z.property).symm
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto h hk).exists_norm_le
    refine
      ⟨F, ⟨hFd, hFc⟩, fun z => (hF z z.property).symm,
        Asymptotics.IsBigO.of_bound (2 * B / ρ ^ 3) ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    have h1 :=
      (huni.tendsto_at (subset_closure (hρU hz))).sub (huni.tendsto_at (subset_closure h0))
    refine le_of_tendsto h1.norm (.of_forall fun n => ?_)
    have h2 := cubic hU hρ hρU (H n) hz
    have h3 : ‖H n‖ ≤ B := hB _ (mem_range_self n)
    rw [norm_pow]
    calc
      ‖(fn (H n) z - z ^ 2) - (fn (H n) 0 - 0 ^ 2)‖ = ‖(fn (H n) z - z ^ 2) - fn (H n) 0‖ :=
        by congr 2; ring
      _ ≤ _ := h2.trans (by gcongr)
  exact hcl.completeSpace_coe

end MLC.Lg

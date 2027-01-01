/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MotionFacts

/-!
# Dilatations multiply under composition: `Transport.QcComp`

`qcComp` derives `Transport.QcComp` (with the geometric definition `Centers.Qc`) from the ACCEPTED
`Annul.RingQc`, `CoverFacts.PlaneUnif`, `Annul.ExtRiemann` and
`Annul.Schoenflies`, all of which the top theorem has anyway.

Let `h'(h(e(A))) = e'(A')` with round annuli `A`, `A'`. A compact subring `e(A₁)` of `e(A)` is
bounded, and its complement is a full continuum `K` and a closed set `E`
(`side`, `cases`, `Side.data`). `CoverFacts.exists_AC` uniformizes the ring `h(e(A₁))` by a strip
`S H` with a covering `P`. The map `h ∘ e` lifts to a homeomorphism of strips
of degree `±1` (`sub_le`), and `RingQc`, applied to `h` and to `h'`, gives `mod A₁ ≤ κ H ≤ κ κ'
mod A'`. Then `A₁` grows to `A`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.QcCompo
open MLC.CoverFacts MLC.MotionFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack

/-! ## 1. Ring charts and lifts -/

/-- `e` is an injective holomorphic map of the round annulus of modulus `M` -/
structure Chart (e : ℂ → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  diff : DifferentiableOn ℂ e (Ra M)
  inj : InjOn e (Ra M)

namespace Chart
variable {e : ℂ → ℂ} {M : ℝ} (c : Chart e M)
include c

lemma nhds {w : ℂ} (hw : w ∈ Ra M) : map e (𝓝 w) = 𝓝 (e w) :=
  ((c.diff.analyticAt ((Ra_open M).mem_nhds hw)).hasStrictDerivAt).map_nhds_eq
    (MLC.Koebe.deriv_ne_zero_of_injOn (Ra_open M) c.diff c.inj hw)

lemma inv_cont : ContinuousOn (invFunOn e (Ra M)) (e '' Ra M) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  have h0 : ∀ v ∈ Ra M, invFunOn e (Ra M) (e v) = v := fun v hv => c.inj.leftInvOn_invFunOn hv
  intro N hN
  rw [h0 w hw] at hN
  have h1 := image_mem_map (m := e) (inter_mem hN ((Ra_open M).mem_nhds hw))
  rw [c.nhds hw] at h1
  refine mem_map.2 (mem_of_superset h1 ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_preimage, h0 v hv.2]; exact hv.1

lemma q_diff : DifferentiableOn ℂ (fun z => e (ex z)) (S M) :=
  c.diff.comp ex_diff.differentiableOn fun _ hz => ex_mem.2 hz

lemma q_ne : ∀ z ∈ S M, deriv (fun z => e (ex z)) z ≠ 0 :=
  comp_d (isOpen_S M) (Ra_open M) c.diff
    (fun _ hw => MLC.Koebe.deriv_ne_zero_of_injOn (Ra_open M) c.diff c.inj hw)
    ex_diff.differentiableOn
    (fun z _ => by rw [(ex_strict z).hasDerivAt.deriv]; exact ex_d z) fun _ hz =>
    ex_mem.2 hz

omit c in
lemma q_per (e : ℂ → ℂ) (z : ℂ) : e (ex (z + 1)) = e (ex z) := by rw [ex_add_one]

lemma lift {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C)
    (hm : MapsTo g C (e '' Ra M)) {y₀ a : ℂ} (hy : y₀ ∈ C) (ha : a ∈ S M)
    (he : e (ex a) = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G C ∧ MapsTo G C (S M) ∧ (∀ y ∈ C, e (ex (G y)) = g y) ∧ G y₀ = a :=
  by
  have h1 : ∀ y ∈ C, invFunOn e (Ra M) (g y) ∈ Ra M := fun y hy => invFunOn_mem (hm hy)
  have h2 : ∀ y ∈ C, e (invFunOn e (Ra M) (g y)) = g y := fun y hy => invFunOn_eq (hm hy)
  obtain ⟨G, g1, g2, g3⟩ :=
    ex_lift hC (g := fun y => invFunOn e (Ra M) (g y)) (c.inv_cont.comp hg hm)
      (fun y hy => Ra_ne (h1 y hy)) hy (a := a)
      (by rw [← he]; exact (c.inj.leftInvOn_invFunOn (ex_mem.2 ha)).symm)
  exact
    ⟨G, g1, fun y hy => ex_mem.1 (by rw [g2 y hy]; exact h1 y hy), fun y hy => by
      rw [g2 y hy, h2 y hy], g3⟩

lemma shift {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ} (hf : ContinuousOn f C)
    (hg : ContinuousOn g C) (hfm : MapsTo f C (S M)) (hgm : MapsTo g C (S M))
    (h : ∀ z ∈ C, e (ex (f z)) = e (ex (g z))) (hn : C.Nonempty) :
    ∃ N : ℤ, ∀ z ∈ C, f z = g z + N :=
  int_diff hC hf hg (fun z hz => c.inj (ex_mem.2 (hfm hz)) (ex_mem.2 (hgm hz)) (h z hz)) hn

lemma uniq {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ} (hf : ContinuousOn f C)
    (hg : ContinuousOn g C) (hfm : MapsTo f C (S M)) (hgm : MapsTo g C (S M))
    (h : ∀ z ∈ C, e (ex (f z)) = e (ex (g z))) {z₀ : ℂ} (h0 : z₀ ∈ C) (h1 : f z₀ = g z₀) :
    ∀ z ∈ C, f z = g z :=
  by
  obtain ⟨N, hN⟩ := c.shift hC hf hg hfm hgm h ⟨_, h0⟩
  have h2 := hN _ h0
  have h3 : (N : ℂ) = 0 := by linear_combination h1 - h2
  intro z hz; rw [hN z hz, h3, add_zero]

/--
A homeomorphism of the plane that carries a ring to a ring lifts to a homeomorphism of the strips,
of degree `±1`.
-/
theorem iso {e' : ℂ → ℂ} {M' : ℝ} (c' : Chart e' M') (T : ℂ ≃ₜ ℂ)
    (hT : T '' (e '' Ra M) = e' '' Ra M') :
    ∃ (Φ : ℂ → ℂ) (k : ℤ),
      ContinuousOn Φ (S M) ∧
        MapsTo Φ (S M) (S M') ∧
          InjOn Φ (S M) ∧
            (∀ z ∈ S M, e' (ex (Φ z)) = T (e (ex z))) ∧
              (k = 1 ∨ k = -1) ∧ ∀ z ∈ S M, Φ (z + 1) = Φ z + k :=
  by
  have hz₀ := mid_mem c.pos
  set z₀ : ℂ := ((M / 2 : ℝ) : ℂ) * I
  have m1 : MapsTo (fun z => T (e (ex z))) (S M) (e' '' Ra M') := fun z hz => by
    rw [← hT]
    exact ⟨_, ⟨_, ex_mem.2 hz, rfl⟩, rfl⟩
  have m2 : MapsTo (fun z => T.symm (e' (ex z))) (S M') (e '' Ra M) := fun z hz =>
    by
    obtain ⟨x, hx, hxe⟩ : e' (ex z) ∈ T '' (e '' Ra M) := by
      rw [hT]
      exact ⟨_, ex_mem.2 hz, rfl⟩
    beta_reduce; rw [← hxe, T.symm_apply_apply]; exact hx
  obtain ⟨u, hu, hue⟩ := m1 hz₀
  have ha := lo_mem hu
  have hae : e' (ex (lo u)) = T (e (ex z₀)) := by rw [ex_lo (Ra_ne hu)]; exact hue
  obtain ⟨Φ, f1, f2, f3, f4⟩ :=
    c'.lift (convex_S M) (T.continuous.comp_continuousOn c.q_diff.continuousOn) m1 hz₀ ha
      hae
  obtain ⟨Ψ, g1, g2, g3, g4⟩ :=
    c.lift (convex_S M') (T.symm.continuous.comp_continuousOn c'.q_diff.continuousOn) m2 ha
      hz₀ (by simp only [Function.comp]; rw [hae, T.symm_apply_apply])
  have hid : ∀ z ∈ S M, Ψ (Φ z) = z :=
    c.uniq (convex_S M).isPreconnected (f := fun z => Ψ (Φ z)) (g := fun z => z)
      (g1.comp f1 f2) continuousOn_id (g2.comp f2) (fun _ h => h)
      (fun z hz => by
        have h1 := g3 _ (f2 hz); have h2 := f3 z hz
        simp only [Function.comp] at h1 h2
        rw [h1, h2, T.symm_apply_apply])
      hz₀ (by rw [f4, g4])
  obtain ⟨k, hk⟩ :=
    c'.shift (convex_S M).isPreconnected (f := fun z => Φ (z + 1)) (g := Φ)
      (f1.comp (by fun_prop) fun z hz => add_one_mem hz) f1
      (fun z hz => f2 (add_one_mem hz)) f2
      (fun z hz => by
        have h1 := f3 _ (add_one_mem hz); have h2 := f3 z hz
        simp only [Function.comp] at h1 h2
        rw [h1, h2, ex_add_one])
      ⟨_, hz₀⟩
  obtain ⟨l, hl⟩ :=
    c.shift (convex_S M').isPreconnected (f := fun z => Ψ (z + 1)) (g := Ψ)
      (g1.comp (by fun_prop) fun z hz => add_one_mem hz) g1
      (fun z hz => g2 (add_one_mem hz)) g2
      (fun z hz => by
        have h1 := g3 _ (add_one_mem hz); have h2 := g3 z hz
        simp only [Function.comp] at h1 h2
        rw [h1, h2, ex_add_one])
      ⟨_, ha⟩
  have hkl : k * l = 1 := by
    have h1 := hid _ (add_one_mem hz₀)
    have h2 := hk _ hz₀
    beta_reduce  at h2
    rw [h2, per_int (f := Ψ) (c := l) hl (f2 hz₀), hid _ hz₀] at h1
    have h3 : ((k * l : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h1
    exact_mod_cast h3
  exact
    ⟨Φ, k, f1, f2, fun z hz z' hz' h => by rw [← hid z hz, h, hid z' hz'], f3, int_unit hkl,
      hk⟩

end Chart

/-! ## 2. The complement of a compact subring -/

/-- the radius of height `α` -/
noncomputable def rad (α : ℝ) : ℝ := Real.exp (2 * π * α)

lemma rad_pos (α : ℝ) : 0 < rad α := Real.exp_pos _
lemma rad_lt {α β : ℝ} : rad α < rad β ↔ α < β := by
  have : 0 < 2 * π := by positivity
  rw [rad, rad, Real.exp_lt_exp, mul_lt_mul_iff_right₀ this]
lemma one_lt_rad {α : ℝ} (h : 0 < α) : 1 < rad α := Real.one_lt_exp_iff.2 (by positivity)

/-- the round ring between the heights `α` and `β` -/
def Rg (α β : ℝ) : Set ℂ := {w | rad α < ‖w‖ ∧ ‖w‖ < rad β}

lemma ex_Rg {α β : ℝ} {z : ℂ} : ex z ∈ Rg α β ↔ α < z.im ∧ z.im < β := by
  change rad α < ‖ex z‖ ∧ ‖ex z‖ < rad β ↔ _
  rw [ex_norm]; exact and_congr rad_lt rad_lt

lemma Rg_conn (α β : ℝ) : IsPreconnected (Rg α β) :=
  by
  have h : Rg α β = ex '' {z : ℂ | α < z.im ∧ z.im < β} :=
    by
    ext w
    constructor
    · intro hw
      have h0 : w ≠ 0 := norm_pos_iff.1 ((rad_pos α).trans hw.1)
      exact ⟨lo w, ex_Rg.1 (by rwa [ex_lo h0]), ex_lo h0⟩
    · rintro ⟨z, hz, rfl⟩; exact ex_Rg.2 hz
  rw [h]
  exact
    (((convex_Ioo α β).linear_preimage Complex.imLm).isPreconnected).image _
      ex_diff.continuous.continuousOn

lemma Ra_conn (α : ℝ) : IsPreconnected (Ra α) := by
  rw [Ra_eq]; exact (convex_S α).isPreconnected.image _ ex_diff.continuous.continuousOn

lemma dich {A : Set ℂ} (hA : IsPreconnected A) {f : ℂ → ℂ} (hf : ContinuousOn f A)
    (h : ∀ x ∈ A, ‖f x‖ ≠ 1) : (∀ x ∈ A, ‖f x‖ < 1) ∨ ∀ x ∈ A, 1 < ‖f x‖ :=
  by
  by_contra! hc
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hc
  obtain ⟨z, hz, h3⟩ := hA.intermediate_value hy hx hf.norm ⟨h2, h1⟩
  exact h z hz h3

/--
`σ` carries the unit circle to the image of the circle of height `α`, and the inner ring to the
inside.
-/
structure Side (e : ℂ → ℂ) (M α : ℝ) (σ : ℂ ≃ₜ ℂ) : Prop where
  circ : σ '' sphere 0 1 = e '' sphere 0 (rad α)
  low : ∀ w ∈ Ra α, ‖σ.symm (e w)‖ < 1
  up : ∀ w ∈ Rg α M, 1 < ‖σ.symm (e w)‖

/-- the same, with the outer ring inside -/
structure Side' (e : ℂ → ℂ) (M α : ℝ) (σ : ℂ ≃ₜ ℂ) : Prop where
  circ : σ '' sphere 0 1 = e '' sphere 0 (rad α)
  low : ∀ w ∈ Ra α, 1 < ‖σ.symm (e w)‖
  up : ∀ w ∈ Rg α M, ‖σ.symm (e w)‖ < 1

lemma sphere_Ra {α M : ℝ} (h0 : 0 < α) (h1 : α < M) : sphere (0 : ℂ) (rad α) ⊆ Ra M :=
  fun w hw => by
  rw [mem_sphere_zero_iff_norm] at hw
  exact ⟨by rw [hw]; exact one_lt_rad h0, by rw [hw]; exact rad_lt.2 h1⟩

lemma Ra_sub {α M : ℝ} (h1 : α < M) : Ra α ⊆ Ra M := fun _ hw => ⟨hw.1, hw.2.trans (rad_lt.2 h1)⟩
lemma Rg_sub {α β M : ℝ} (h0 : 0 < α) (h1 : β ≤ M) : Rg α β ⊆ Ra M := fun _ hw =>
  ⟨(one_lt_rad h0).trans hw.1, hw.2.trans_le (Real.exp_le_exp.2 (by gcongr))⟩

lemma Ra_split {α M : ℝ} {w : ℂ} (hw : w ∈ Ra M) :
    w ∈ Ra α ∨ w ∈ sphere (0 : ℂ) (rad α) ∨ w ∈ Rg α M :=
  by
  rcases lt_trichotomy ‖w‖ (rad α) with h | h | h
  · exact Or.inl ⟨hw.1, h⟩
  · exact Or.inr (Or.inl (mem_sphere_zero_iff_norm.2 h))
  · exact Or.inr (Or.inr ⟨h, hw.2⟩)

theorem side (hS : Schoenflies) {e : ℂ → ℂ} {M : ℝ} (c : Chart e M) {α : ℝ} (h0 : 0 < α)
    (h1 : α < M) : ∃ σ, Side e M α σ ∨ Side' e M α σ :=
  by
  have him : ∀ t : ℝ, ((t : ℂ) + α * I).im = α := fun t => by simp
  have hn : ∀ t : ℝ, ‖ex (t + α * I)‖ = rad α := fun t => by rw [ex_norm, him, rad]
  have hm : ∀ t : ℝ, ex (t + α * I) ∈ Ra M := fun t =>
    sphere_Ra h0 h1 (mem_sphere_zero_iff_norm.2 (hn t))
  have hexc := ex_diff.continuous
  obtain ⟨σ, hσ⟩ :=
    hS (fun t => e (ex (t + α * I)))
      (c.diff.continuousOn.comp (by fun_prop) fun t _ => hm t)
      (by
        have := ex_add_one ((0 : ℝ) + α * I)
        rw [← this]; congr 2; push_cast; ring)
      (fun s hs t ht h =>
        by
        obtain ⟨n, hn⟩ := ex_eq.1 (c.inj (hm s) (hm t) h)
        have h2 := congrArg re hn
        simp only [add_re, ofReal_re, intCast_re] at h2
        have h3 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
        have h4 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
        have h5 : n = 0 := by
          have h6 : n < 1 := by exact_mod_cast h3
          have h7 : -1 < n := by exact_mod_cast h4
          omega
        rw [h5] at h2; simpa using h2.symm)
  have hJ : (fun t : ℝ => e (ex (t + α * I))) '' Icc 0 1 = e '' sphere 0 (rad α) :=
    by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨_, mem_sphere_zero_iff_norm.2 (hn t), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact rad_pos α)
      have h2 : (lo w).im = α := by
        have h3 := ex_norm (lo w)
        rw [ex_lo hw0, hw, rad, Real.exp_eq_exp] at h3
        exact (mul_left_cancel₀ (by positivity) h3).symm
      refine ⟨Int.fract (lo w).re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      beta_reduce; congr 1
      rw [← ex_lo hw0]
      refine ex_eq.2 ⟨⌊(lo w).re⌋, ?_⟩
      rw [ex_lo hw0]
      apply Complex.ext
      · simp [Int.fract_add_floor]
      · simp [h2]
  rw [hJ] at hσ
  have hoff : ∀ w ∈ Ra M, w ∉ sphere (0 : ℂ) (rad α) → ‖σ.symm (e w)‖ ≠ 1 :=
    fun w hw hws h =>
    by
    have h2 : e w ∈ σ '' sphere 0 1 :=
      ⟨_, mem_sphere_zero_iff_norm.2 h, σ.apply_symm_apply _⟩
    rw [hσ] at h2
    obtain ⟨v, hv, h3⟩ := h2
    exact hws (c.inj (sphere_Ra h0 h1 hv) hw h3 ▸ hv)
  have hc : ContinuousOn (fun w => σ.symm (e w)) (Ra M) :=
    σ.symm.continuous.comp_continuousOn c.diff.continuousOn
  have s1 := Ra_sub h1
  have s2 := Rg_sub h0 (le_refl M)
  have d1 :=
    dich (Ra_conn α) (hc.mono s1) fun w hw =>
      hoff w (s1 hw) fun h => hw.2.ne (mem_sphere_zero_iff_norm.1 h)
  have d2 :=
    dich (Rg_conn α M) (hc.mono s2) fun w hw =>
      hoff w (s2 hw) fun h =>
        hw.1.ne'
          (mem_sphere_zero_iff_norm.1 h)
            -- a point of the circle
  have hp : ((rad α : ℝ) : ℂ) ∈ sphere (0 : ℂ) (rad α) := by
    rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg (rad_pos α).le]
  have hpM := sphere_Ra h0 h1 hp
  have hcirc : ∀ w ∈ sphere (0 : ℂ) (rad α), ‖σ.symm (e w)‖ = 1 := fun w hw =>
    by
    obtain ⟨v, hv, h3⟩ : e w ∈ σ '' sphere 0 1 := by rw [hσ]; exact ⟨w, hw, rfl⟩
    rw [← h3, σ.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 hv
  have hN : (fun w => σ.symm (e w)) '' Ra M ∈ 𝓝 (σ.symm (e (rad α))) :=
    by
    have h2 :=
      image_mem_map (m := σ.symm) (image_mem_map (m := e) ((Ra_open M).mem_nhds hpM))
    rw [c.nhds hpM, σ.symm.map_nhds_eq, image_image] at h2; exact h2
  have hp1 := hcirc _ hp
  refine ⟨σ, ?_⟩
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
  · exfalso
    have h2 : σ.symm (e (rad α)) ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
      rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff,
        mem_ball_zero_iff, hp1];
      exact lt_irrefl _
    obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := mem_closure_iff_nhds.1 h2 _ hN
    refine h3 (mem_closedBall_zero_iff.2 ?_)
    rcases Ra_split (α := α) hw with h | h | h
    exacts [(d1 w h).le, (hcirc w h).le, (d2 w h).le]
  · exact Or.inl ⟨hσ, d1, d2⟩
  · exact Or.inr ⟨hσ, d1, d2⟩
  · exfalso
    have h2 : σ.symm (e (rad α)) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hp1]
    obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := mem_closure_iff_nhds.1 h2 _ hN
    refine absurd (mem_ball_zero_iff.1 h3) (not_lt.2 ?_)
    rcases Ra_split (α := α) hw with h | h | h
    exacts [(d1 w h).le, (hcirc w h).ge, (d2 w h).le]

/-- The ring cannot be turned out at the lower circle and turned in at the upper one. -/
theorem cases (hS : Schoenflies) {e : ℂ → ℂ} {M : ℝ} (c : Chart e M) {α β : ℝ} (h0 : 0 < α)
    (h1 : α < β) (h2 : β < M) : (∃ σ, Side e M α σ) ∨ ∃ τ, Side' e M β τ :=
  by
  obtain ⟨σ, hσ | hσ⟩ := side hS c h0 (h1.trans h2)
  · exact Or.inl ⟨σ, hσ⟩
  obtain ⟨τ, hτ | hτ⟩ := side hS c (h0.trans h1) h2
  swap; · exact Or.inr ⟨τ, hτ⟩
  exfalso
  have hV : ∀ v : ℂ, 1 < ‖v‖ → ‖τ.symm (σ v)‖ ≠ 1 := fun v hv h =>
    by
    have h3 : σ v ∈ τ '' sphere 0 1 :=
      ⟨_, mem_sphere_zero_iff_norm.2 h, τ.apply_symm_apply _⟩
    rw [hτ.circ] at h3
    obtain ⟨w, hw, h4⟩ := h3
    rw [mem_sphere_zero_iff_norm] at hw
    have h5 := hσ.up w ⟨by rw [hw]; exact rad_lt.2 h1, by rw [hw]; exact rad_lt.2 h2⟩
    rw [h4, σ.symm_apply_apply] at h5; linarith
  rcases
    dich (out_conn 1 one_pos) (f := fun v => τ.symm (σ v))
      (τ.symm.continuous.comp σ.continuous).continuousOn hV with
    h | h
  · have h3 : (univ : Set ℂ) ⊆ σ '' closedBall 0 1 ∪ τ '' closedBall 0 1 := fun x _ =>
      by
      by_cases hx : 1 < ‖σ.symm x‖
      · right
        have := h _ hx
        beta_reduce  at this; rw [σ.apply_symm_apply] at this
        exact ⟨_, mem_closedBall_zero_iff.2 this.le, τ.apply_symm_apply x⟩
      · left; exact ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hx), σ.apply_symm_apply x⟩
    exact
      noncompact_univ ℂ
        ((((isCompact_closedBall _ _).image σ.continuous).union
              ((isCompact_closedBall _ _).image τ.continuous)).of_isClosed_subset
          isClosed_univ h3)
  · have hz : ((α / 2 : ℝ) : ℂ) * I ∈ S α := mid_mem h0
    have h3 := ex_mem.2 hz
    have h4 := h _ (hσ.low _ h3)
    beta_reduce  at h4; rw [σ.apply_symm_apply] at h4
    exact absurd (hτ.low _ (Ra_sub h1 h3)) (not_lt.2 h4.le)

/-- the two parts of the complement of the ring between the heights `α` and `β` -/
theorem Side.data {e : ℂ → ℂ} {M : ℝ} (c : Chart e M) {α β : ℝ} (h0 : 0 < α) (h1 : α < β)
    (h2 : β < M) {σ : ℂ ≃ₜ ℂ} (H : Side e M α σ) :
    ∃ K E : Set ℂ,
      IsCompact K ∧
        IsConnected K ∧
          K.Nontrivial ∧
            IsPreconnected Kᶜ ∧ IsClosed E ∧ Disjoint K E ∧ (K ∪ E)ᶜ = e '' Rg α β :=
  by
  have hK : ∀ x, x ∈ σ '' closedBall 0 1 ↔ ‖σ.symm x‖ ≤ 1 := fun x =>
    ⟨by rintro ⟨v, hv, rfl⟩; rw [σ.symm_apply_apply]; exact mem_closedBall_zero_iff.1 hv,
      fun h => ⟨_, mem_closedBall_zero_iff.2 h, σ.apply_symm_apply x⟩⟩
  have hdis : ∀ w ∈ Rg α β, e w ∉ σ '' closedBall 0 1 := fun w hw h =>
    by
    have := H.up w ⟨hw.1, hw.2.trans (rad_lt.2 h2)⟩
    linarith [(hK _).1 h]
  have hopen : IsOpen (σ '' closedBall 0 1 ∪ e '' Rg α β) :=
    by
    have h3 : σ '' closedBall 0 1 ∪ e '' Rg α β = σ '' ball 0 1 ∪ e '' Ra β :=
      by
      ext x
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
        · rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
          · exact Or.inl ⟨v, mem_ball_zero_iff.2 h, rfl⟩
          · right
            have h4 : σ v ∈ e '' sphere 0 (rad α) := by
              rw [← H.circ]
              exact ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩
            exact image_mono (sphere_Ra h0 h1) h4
        · exact Or.inr ⟨w, Rg_sub h0 le_rfl hw, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Or.inl ⟨v, ball_subset_closedBall hv, rfl⟩
        · rcases Ra_split (α := α) hw with h | h | h
          · exact Or.inl ((hK _).2 (H.low w h).le)
          · left
            have h4 : e w ∈ σ '' sphere 0 1 := by rw [H.circ]; exact ⟨w, h, rfl⟩
            exact image_mono sphere_subset_closedBall h4
          · exact Or.inr ⟨w, h, rfl⟩
    rw [h3]
    refine (σ.isOpenMap _ isOpen_ball).union (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    rw [← c.nhds (Ra_sub h2 hw)]; exact image_mem_map ((Ra_open β).mem_nhds hw)
  refine
    ⟨σ '' closedBall 0 1, (σ '' closedBall 0 1 ∪ e '' Rg α β)ᶜ,
      (isCompact_closedBall _ _).image σ.continuous,
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _
        σ.continuous.continuousOn,
      disk_nontrivial.image σ.injective, ?_, hopen.isClosed_compl,
      disjoint_left.2 fun x hx h => h (Or.inl hx), ?_⟩
  · have h3 : (σ '' closedBall 0 1)ᶜ = σ '' {v | 1 < ‖v‖} :=
      by
      ext x
      rw [mem_compl_iff, hK, not_le]
      exact
        ⟨fun h => ⟨_, h, σ.apply_symm_apply x⟩, by
          rintro ⟨v, hv, rfl⟩
          rw [σ.symm_apply_apply]
          exact hv⟩
    rw [h3]; exact (out_conn 1 one_pos).image _ σ.continuous.continuousOn
  · ext x
    rw [compl_union, compl_compl]
    constructor
    · rintro ⟨h3, h4 | h4⟩
      · exact absurd h4 h3
      · exact h4
    · rintro ⟨w, hw, rfl⟩; exact ⟨hdis w hw, Or.inr ⟨w, hw, rfl⟩⟩

end MLC.QcCompo

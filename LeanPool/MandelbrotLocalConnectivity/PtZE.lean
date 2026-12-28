/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PlaneRestA
public import LeanPool.MandelbrotLocalConnectivity.CaraC
public import LeanPool.MandelbrotLocalConnectivity.SdH
public import LeanPool.MandelbrotLocalConnectivity.PtZC

/-! # The turn between two accesses is at most one

Package B5 of `notes-review/PartB-blueprint.md`, for the field `turn` of `Bus.Rnds`
(MLC/BuH.lean), with `m = 1`.

The base point `0` of the disk is not in a hole, so a loop at `0` in the disk without the holes
lifts through `p` from `0`. If it is simple, its index about a point `y₀` of a hole is `0` or `±1`
(`PlaneRest.jordanIndex`), and this is the change
of a logarithm of `p - y₀` along the lift. The loop: up a ray at the cusp, along the potential
`1/2`, down another ray at the cusp. It is simple in the plane, so it is simple in the disk.

* `turn_path`: the statement for a simple loop, `p ∘ w`, with `w → 0` at its end only;
* `lpA`, `lpP`: the loop, in angle and potential; `lp_inj`;
* `turn_rays`: the form for `Bus.Rnds`, with one logarithm for all pairs of accesses;
* `turn_sheet`: **the turn between two accesses with the angles `φ < θ < φ + 1`**. `V` = the lift
  to the strip `S hX` of the sheet of the rays between them; `β` = the lift of the first access
  from `0`, `lam` = the lift of the outer cover that belongs
  to the second one. The hypothesis on `Im V` says that the sheet comes down to the bush on the
  first ray. Without a sheet the statement is false: two lifts can differ by any number of turns.
  -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Btt (Rb)
open MLC.FinOrb (Gr)

noncomputable section
namespace MLC.Pt

lemma jordanIdx : ArmLoop.JordanIndex :=
  PlaneRest.jordanIndex Sd.riemannMapping (Cara.caratheodory schoenflies) schoenflies

/-- **the change of the logarithm along the lift of a simple loop is at most one turn** -/
theorem turn_path {p Lg : ℂ → ℂ} (hL : ContinuousOn Lg (ball 0 1)) {y₀ : ℂ} (hLe : ∀ u ∈ ball (0 :
    ℂ) 1, exp (Lg u) = p u - y₀) {w : ℝ → ℂ} (w1 : ContinuousOn w (Ioo 0 1)) (w2 : MapsTo w (Ioo 0
    1) (ball 0 1)) (w3 : Tendsto w (𝓝[<] 1) (𝓝 0))
    (wi : InjOn (fun s => p (w s)) (Ioo 0 1)) (wn : ∀ s ∈ Ioo (0 : ℝ) 1, p (w s) ≠ p 0)
        {β : ℝ → ℂ} {δ : ℝ} (hδ : δ ≤ 1) (b1 : ContinuousOn β (Ioo 0 δ)) (b2 : MapsTo β (Ioo 0 δ)
        (ball 0 1)) (b3 : Tendsto β (𝓝[>] 0) (𝓝 0))
    (b4 : ∀ s ∈ Ioo 0 δ, p (β s) = p (w s)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 δ) : ‖Lg (β s₀)
        - Lg (w s₀)‖ ≤ 2 * π := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsub : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hδ
  set Δ := Lg (β s₀) - Lg (w s₀) with hΔ
  have hw : ContinuousOn (fun s => Lg (w s)) (Ioo 0 1) := hL.comp w1 w2
  have hb : ContinuousOn (fun s => Lg (β s)) (Ioo 0 δ) := hL.comp b1 b2
  have e1 : ∀ s ∈ Ioo 0 δ, Lg (β s) = Lg (w s) + Δ := fun s hs => by
    have := log_unique isPreconnected_Ioo hb (hw.mono hsub) (fun s hs => by rw [hLe _ (b2 hs),
        hLe _ (w2 (hsub hs)), b4 s hs]) hs hs₀
    rw [hΔ]; linear_combination -this
  have eΔ : exp Δ = 1 := by
    rw [hΔ, exp_sub, hLe _ (b2 hs₀), hLe _ (w2 (hsub hs₀)), b4 s₀ hs₀, div_self]
    rw [← hLe _ (w2 (hsub hs₀))]; exact exp_ne_zero _
  -- the logarithm along the loop
  set L : ℝ → ℂ := fun s => if s ≤ 0 then Lg 0 else if s < 1 then Lg (w s) + Δ else Lg 0 + Δ with
      hLd
  have L0 : L 0 = Lg 0 := by simp [hLd]
  have L1 : L 1 = Lg 0 + Δ := by simp [hLd]
  have Lm : ∀ s ∈ Ioo (0 : ℝ) 1, L s = Lg (w s) + Δ := fun s hs => by simp only [hLd]; rw
      [ite_eq_right (not_le.2 hs.1), ite_eq_left hs.2]
  have Lg0 : Tendsto Lg (𝓝 0) (𝓝 (Lg 0)) := (hL 0 b0).continuousAt (isOpen_ball.mem_nhds b0)
  have Lc : ContinuousOn L (Icc 0 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h0
    · refine ContinuousWithinAt.mono (t := Ici 0) ?_ Icc_subset_Ici_self
      rw [← insert_Ioi, continuousWithinAt_insert_self]
      change Tendsto _ _ (𝓝 (L 0)); rw [L0]
      exact (Lg0.comp b3).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (hs₀.1.trans hs₀.2)] with s hs
        rw [Lm s (hsub hs), ← e1 s hs]
        rfl)
    rcases hs.2.eq_or_lt with rfl | h1
    · refine ContinuousWithinAt.mono (t := Iic 1) ?_ Icc_subset_Iic_self
      rw [← insert_Iio, continuousWithinAt_insert_self]
      change Tendsto _ _ (𝓝 (L 1)); rw [L1]
      exact ((Lg0.comp w3).add_const Δ).congr' (by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs; rw [Lm s hs]; rfl)
    · have h5 : Ioo (0 : ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨h0, h1⟩
      exact (((hw.continuousAt h5).add_const Δ).congr (by filter_upwards [h5] with s hs using (Lm
          s hs).symm)).continuousWithinAt
  -- the loop
  set J : ℝ → ℂ := fun s => exp (L s) + y₀ with hJ
  have Jm : ∀ s ∈ Ioo (0 : ℝ) 1, J s = p (w s) :=
    fun s hs => by simp only [hJ]; rw [Lm s hs, exp_add, eΔ, mul_one, hLe _ (w2 hs)]; ring
  have J0 : J 0 = p 0 := by simp only [hJ]; rw [L0, hLe 0 b0]; ring
  have J1 : J 1 = p 0 := by simp only [hJ]; rw [L1, exp_add, eΔ, mul_one, hLe 0 b0]; ring
  have Ji : InjOn J (Ico 0 1) := by
    intro s hs s' hs' e
    rcases hs.1.eq_or_lt with rfl | h0 <;> rcases hs'.1.eq_or_lt with rfl | h0'
    · rfl
    · rw [J0, Jm _ ⟨h0', hs'.2⟩] at e; exact absurd e.symm (wn _ ⟨h0', hs'.2⟩)
    · rw [J0, Jm _ ⟨h0, hs.2⟩] at e; exact absurd e (wn _ ⟨h0, hs.2⟩)
    · rw [Jm _ ⟨h0, hs.2⟩, Jm _ ⟨h0', hs'.2⟩] at e; exact wi ⟨h0, hs.2⟩ ⟨h0', hs'.2⟩ e
  obtain ⟨ε, hε, hi⟩ := jordanIdx J ((continuous_exp.comp_continuousOn Lc).add continuousOn_const)
      (by rw [J0, J1]) Ji
  have h1 := wind_eq (J := J) (q := y₀) Lc fun s _ => by simp [hJ]
  rw [L0, L1, add_sub_cancel_left] at h1
  have h2 : ‖wind J y₀‖ ≤ 1 := by
    rcases hi y₀ (fun s _ h => by simp [hJ] at h) with h | h
    · rw [h]; simp
    · rw [h]; rcases hε with rfl | rfl <;> simp
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, Complex.norm_ofNat, mul_one]
  exact mul_le_of_le_one_right (by positivity) h2

/-! ## The loop of two rays -/

/-- the angle along the loop -/
def lpA (φ θ s : ℝ) : ℝ := φ + (θ - φ) * max 0 (min 1 (3 * s - 1))
/-- the potential along the loop -/
def lpP (s : ℝ) : ℝ := min (1 / 2) (min s (1 - s))

lemma lpP_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : lpP s ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_min (by norm_num) (lt_min hs.1 (by linarith [hs.2])),
    (min_le_left _ _).trans_lt (by norm_num)⟩
lemma lpA_mem {φ θ : ℝ} (h : φ ≤ θ) (s : ℝ) : lpA φ θ s ∈ Icc φ θ := by
  have h1 : 0 ≤ max 0 (min 1 (3 * s - 1)) := le_max_left _ _
  have h2 : max 0 (min 1 (3 * s - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h3 : 0 ≤ θ - φ := by linarith
  unfold lpA; constructor <;> nlinarith
lemma lp_beg (φ θ : ℝ) {s : ℝ} (h2 : s ≤ 1 / 3) : lpA φ θ s = φ ∧ lpP s = s :=
  by
  rw [lpA, lpP, max_eq_left ((min_le_right _ _).trans (by linarith)),
    min_eq_left (by linarith : s ≤ 1 - s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩
lemma lp_end (φ θ : ℝ) {s : ℝ} (h1 : 2 / 3 ≤ s) : lpA φ θ s = θ ∧ lpP s = 1 - s :=
  by
  rw [lpA, lpP, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * s - 1), max_eq_right zero_le_one,
    min_eq_right (by linarith : 1 - s ≤ s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩

lemma lp_ne {φ θ : ℝ} (h : φ < θ) {s s' : ℝ} (hs : s < s') (h1 : lpA φ θ s = lpA φ θ s')
    (h2 : lpP s = lpP s') : False :=
  by
  have h3 : max 0 (min 1 (3 * s - 1)) = max 0 (min 1 (3 * s' - 1)) :=
    mul_left_cancel₀ (sub_pos.2 h).ne' (add_left_cancel h1)
  rcases le_or_gt s' (1 / 3) with a | a
  · rw [(lp_beg φ θ a).2, (lp_beg φ θ (hs.le.trans a)).2] at h2; exact hs.ne h2
  rcases le_or_gt (2 / 3) s with b | b
  · rw [(lp_end φ θ b).2, (lp_end φ θ (b.trans hs.le)).2] at h2; linarith
  have h4 : 0 < min 1 (3 * s' - 1) := lt_min one_pos (by linarith)
  rw [max_eq_right h4.le] at h3
  have h5 : min 1 (3 * s - 1) = min 1 (3 * s' - 1) :=
    by
    rcases max_choice 0 (min 1 (3 * s - 1)) with e | e
    · rw [e] at h3; linarith
    · rw [← e, h3]
  rw [min_eq_right (by linarith : 3 * s - 1 ≤ 1)] at h5
  rcases min_choice 1 (3 * s' - 1) with e | e <;> rw [e] at h5 <;> linarith

/-- **the loop of two rays is simple** -/
lemma lp_inj {c : ℂ} (hc : c ∈ M) {φ θ : ℝ} (h : φ < θ) (h1 : θ < φ + 1) :
    InjOn (fun s => Rb c (lpA φ θ s) (lpP s)) (Ioo 0 1) :=
  by
  intro s hs s' hs' e
  obtain ⟨e1, k, hk⟩ := (Btt.Rb_inj hc (lpP_mem hs).1 (lpP_mem hs').1).1 e
  have a1 := lpA_mem h.le s
  have a2 := lpA_mem h.le s'
  have hk0 : k = 0 :=
    by
    have h2 : (k : ℝ) < 1 := by linarith [a1.1, a1.2, a2.1, a2.2]
    have h3 : (-1 : ℝ) < k := by linarith [a1.1, a1.2, a2.1, a2.2]
    have h2' : k < 1 := by exact_mod_cast h2
    have h3' : -1 < k := by exact_mod_cast h3
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  rcases lt_trichotomy s s' with h4 | h4 | h4
  · exact (lp_ne h h4 hk.symm e1).elim
  · exact h4
  · exact (lp_ne h h4 hk e1.symm).elim

/-! ## The turn between two accesses -/

/-- **the turn between two accesses is at most one** -/
theorem turn_sheet {K : ℝ} {c : ℂ} (hc : c ∈ M) {p m m' i q : ℕ} {y : ℂ} {t : ℝ} [NeZero q]
    {σ : ℂ → ℂ} {D : Bus.Dsk K} (H : IsDsk c p m m' i y t q σ D) (hy : Gr c (cu c m y i) = 0)
    {φ θ : ℝ} (h : φ < θ) (h1 : θ < φ + 1)
    {V : ℝ × ℝ → ℂ} (V1 : ContinuousOn V (Icc φ θ ×ˢ Ioo 0 1)) (V2 : MapsTo V (Icc φ θ ×ˢ Ioo 0 1)
        (S D.hX)) (V3 : ∀ x ∈ Icc φ θ ×ˢ Ioo (0 : ℝ) 1, σ (D.R (V x)) = Rb c x.1 x.2)
        (V4 : Tendsto (fun u : ℝ => (V (φ, u)).im) (𝓝[>] 0) (𝓝 D.hX))
    {κ : ℝ → ℂ} {lam : ℂ → ℂ} (hl : Bus.Acs D.p D.R D.hX κ lam) (l0 : Tendsto (fun u : ℝ => lam (V
        (θ, u))) (𝓝[>] 0) (𝓝 0))
    {β : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (b1 : ContinuousOn β (Ioo 0 δ)) (b2 : MapsTo β (Ioo 0 δ)
        (ball 0 1)) (b3 : Tendsto β (𝓝[>] 0) (𝓝 0)) (b4 : ∀ u ∈ Ioo 0 δ, σ (D.p (β u)) = Rb c φ u)
    {y₀ : ℂ} {Lg : ℂ → ℂ} (hL : ContinuousOn Lg (ball 0 1)) (hLe : ∀ u ∈ ball (0 : ℂ) 1,
        exp (Lg u) = D.p u - y₀) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖Lg (β u) - Lg (lam (V (φ, u)))‖ ≤ 2 * π := by
  obtain ⟨X', E, hX, PX, h', P, h₀, P₀, u, v, a, ι, e, B, κ', o, s', -, rfl⟩ := H
  change ContinuousOn V _ at V1
  have W := B.wd
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hT : ∀ s ∈ Ioo (0 : ℝ) 1, (lpA φ θ s, lpP s) ∈ Icc φ θ ×ˢ Ioo (0 : ℝ) 1 :=
      fun s hs => ⟨lpA_mem h.le s, lpP_mem hs⟩
  -- the lift of the loop
  set w : ℝ → ℂ := fun s => lam (V (lpA φ θ s, lpP s)) with hw
  have pw : ∀ s ∈ Ioo (0 : ℝ) 1, σ (u (w s)) = Rb c (lpA φ θ s) (lpP s) := fun s hs => by
    have h2 := hl.eq _ (V2 (hT s hs))
    change u (w s) = _ at h2
    rw [h2]; exact V3 _ (hT s hs)
  have w1 : ContinuousOn w (Ioo 0 1) := hl.holo.continuousOn.comp (V1.comp (by
      unfold lpA lpP; fun_prop) hT) fun s hs => V2 (hT s hs)
  have w2 : MapsTo w (Ioo 0 1) (ball 0 1) := fun s hs => mem_ball1.2 (hl.maps _ (V2 (hT s hs)))
  have w3 : Tendsto w (𝓝[<] 1) (𝓝 0) := by
    have h4 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact mem_Ioi.2 (by linarith [mem_Iio.1 hs])⟩
      have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub
          continuous_id).tendsto _
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    exact (l0.comp h4).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 1 by norm_num)] with s hs
      simp only [hw, Function.comp, (lp_end φ θ hs.1.le).1, (lp_end φ θ hs.1.le).2])
  have wi : InjOn (fun s => u (w s)) (Ioo 0 1) := fun s hs s' hs' e => lp_inj hc h h1 hs hs' (by
    change Rb c _ _ = Rb c _ _
    rw [← pw s hs, ← pw s' hs']; exact congrArg σ e)
  have wn : ∀ s ∈ Ioo (0 : ℝ) 1, u (w s) ≠ u 0 := fun s hs e => by
    have h2 := pw s hs
    rw [e, W.base, B.cusp] at h2
    have h3 := Btt.Rb_gr hc (lpA φ θ s) (lpP_mem hs).1
    rw [← h2, hy] at h3
    exact (lpP_mem hs).1.ne h3
  -- on the first ray the sheet is the access
  obtain ⟨O, o1, o2, o3, o4⟩ := B.fill.near
  obtain ⟨ε, ε0, hε⟩ := B.fill.e_low O o1 o2
  have hh : 0 < hX := B.fill.ac.h_pos
  have pb : Tendsto (fun s => u (β s)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (W.bd.univ.diff.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt.tendsto
    rw [W.base] at h2; exact h2.comp b3
  have V4' : ∀ᶠ s in 𝓝[>] (0 : ℝ), hX - ε < (V (φ, s)).im := V4.eventually (lt_mem_nhds (show hX -
      ε < hX by linarith))
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), u (β s) = u (w s) := by
    filter_upwards [pb (o1.mem_nhds (o2 W.zero)), V4', Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (show (0
        : ℝ) < 1 / 3 by norm_num)] with s h2 h3 h4 h5
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨h5.1, h5.2.trans (by norm_num)⟩
    have h6 : (φ, s) ∈ Icc φ θ ×ˢ Ioo (0 : ℝ) 1 := ⟨left_mem_Icc.2 h.le, hs⟩
    have ew : w s = lam (V (φ, s)) := by simp only [hw, (lp_beg φ θ h5.2.le).1, (lp_beg φ θ
        h5.2.le).2]
    have h7 : u (w s) = E (hX * I - V (φ, s)) := by rw [ew]; exact hl.eq _ (V2 h6)
    have h8 : E (hX * I - V (φ, s)) ∈ O := hε _ (Bus.flip_mem (V2 h6)) (by simp; linarith)
    refine o4 h2 (h7 ▸ h8) ?_
    have h9 := pw s hs
    rw [(lp_beg φ θ h5.2.le).1, (lp_beg φ θ h5.2.le).2] at h9
    rw [h9]; exact b4 s h4
  obtain ⟨δ', d1, d2, d3⟩ := ev_Ioo ev (lt_min hδ (show (0 : ℝ) < 1 / 3 by norm_num))
  have d4 : δ' ≤ δ := d2.trans (min_le_left _ _)
  have d5 : δ' ≤ 1 / 3 := d2.trans (min_le_right _ _)
  filter_upwards [Ioo_mem_nhdsGT d1] with s hs
  have h2 := turn_path (p := u) hL hLe w1 w2 w3 wi wn (d5.trans (by norm_num)) (b1.mono
      (Ioo_subset_Ioo_right d4)) (b2.mono_left (Ioo_subset_Ioo_right d4)) b3 d3 hs
  simpa only [hw, (lp_beg φ θ (hs.2.le.trans d5)).1, (lp_beg φ θ (hs.2.le.trans d5)).2] using h2

/-- a point of a hole has a logarithm of `p - y₀` -/
lemma hole_log {K : ℝ} (D : Bus.Dsk K) {y₀ : ℂ} (hy : y₀ ∈ ⋃ j, D.Y j) :
    ∃ Lg : ℂ → ℂ,
      DifferentiableOn ℂ Lg (ball 0 1) ∧ ∀ u ∈ ball (0 : ℂ) 1, exp (Lg u) = D.p u - y₀ :=
  by
  have U := D.wd.bd.univ
  obtain ⟨g, g1, g2⟩ :=
    Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩ (f :=
      fun u => D.p u - y₀) (U.diff.sub_const y₀) fun u hu e =>
      (U.maps hu).2 (sub_eq_zero.1 e ▸ hy)
  exact ⟨g, g1, g2⟩

/--
**`turn` for the disks of `exists_parts`**: one point `y₀` of a hole and one logarithm, for any
two accesses with a sheet between them
-/
theorem turn_rays {K : ℝ} {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : Nc.Chain c (N + 2) n t t' ρ y) {i q : ℕ} [NeZero q] {σ : ℂ → ℂ} {D : Bus.Dsk K}
    (H : IsDsk c (n N) (n (N + 1)) (n (N + 2)) i (y (N + 1)) (t (N + 1)) q σ D) :
    ∃ y₀ ∈ ⋃ j, D.Y j,
      ∃ Lg : ℂ → ℂ,
        DifferentiableOn ℂ Lg (ball 0 1) ∧
          (∀ u ∈ ball (0 : ℂ) 1, exp (Lg u) = D.p u - y₀) ∧
            ∀ (φ θ : ℝ),
              φ < θ →
                θ < φ + 1 →
                  ∀ V : ℝ × ℝ → ℂ,
                    ContinuousOn V (Icc φ θ ×ˢ Ioo 0 1) →
                      MapsTo V (Icc φ θ ×ˢ Ioo 0 1) (S D.hX) →
                        (∀ x ∈ Icc φ θ ×ˢ Ioo (0 : ℝ) 1, σ (D.R (V x)) = Rb c x.1 x.2) →
                          Tendsto (fun u : ℝ => (V (φ, u)).im) (𝓝[>] 0) (𝓝 D.hX) →
                            ∀ (κ : ℝ → ℂ) (lam : ℂ → ℂ),
                              Bus.Acs D.p D.R D.hX κ lam →
                                Tendsto (fun u : ℝ => lam (V (θ, u))) (𝓝[>] 0) (𝓝 0) →
                                  ∀ (β : ℝ → ℂ) (δ : ℝ),
                                    0 < δ →
                                      ContinuousOn β (Ioo 0 δ) →
                                        MapsTo β (Ioo 0 δ) (ball 0 1) →
                                          Tendsto β (𝓝[>] 0) (𝓝 0) →
                                            (∀ u ∈ Ioo 0 δ, σ (D.p (β u)) = Rb c φ u) →
                                              ∀ᶠ u in 𝓝[>] (0 : ℝ),
                                                ‖Lg (β u) - Lg (lam (V (φ, u)))‖ ≤ 2 * π :=
  by
  have C' : Nc.Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  have hy : D.v ∈ ⋃ j, D.Y j := mem_iUnion.2 ⟨_, D.wd.crit⟩
  obtain ⟨Lg, g1, g2⟩ := hole_log D hy
  exact
    ⟨_, hy, Lg, g1, g2, fun φ θ h h1 V V1 V2 V3 V4 κ lam hl l0 β δ hδ b1 b2 b3 b4 =>
      turn_sheet (c_mem C) H (lit_gr C' (bsh_lit C' i (cu_mem C' i))) h h1 V1 V2 V3 V4 hl l0
        hδ b1 b2 b3 b4 g1.continuousOn g2⟩

end MLC.Pt

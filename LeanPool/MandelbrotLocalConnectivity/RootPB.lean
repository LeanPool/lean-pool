/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootPA
public import LeanPool.MandelbrotLocalConnectivity.StarRotC
public import LeanPool.MandelbrotLocalConnectivity.DynRE

/-!
# Perturbed parabolic points, II: the rays pass to the repelling point

Paper proof: notes-review/WakeRoot-proof.md, Section 3.4.
`Fam`: parameters `c → c₀` with fixed points `z → y` of `f_c^n`, of multiplier `1 + s`, `s ≠ 0` in
a small sector around the positive real axis, for which `f_c^n (z + u) = z + u (1 + s + a u^q +
small)`; `y` is a parabolic point of `f_{c₀}`, of multiplier `1`.
* `entry`: a periodic ray of `f_{c₀}` that lands at `y` arrives in a repelling direction;
* `gate`: **a periodic ray that lands at `y` for `c₀` exists, and lands at `z`, for the parameters
  of the family.**
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RootP
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.DynR

/-- the multiplier minus `1` -/
noncomputable def Ms (n : ℕ) (p : ℂ × ℂ) : ℂ := deriv (f p.1)^[n] p.2 - 1

/-- the parabolic point `y` of `f_{c₀}`, and the perturbed fixed points -/
structure Fam (c₀ y : ℂ) (n : ℕ) (a : ℂ) (q : ℕ) (l : Filter (ℂ × ℂ)) : Prop where
  hq : 0 < q
  ha : a ≠ 0
  fix₀ : (f c₀)^[n] y = y
  mult₀ : deriv (f c₀)^[n] y = 1
  err₀ :
    ∀ ε > 0,
      ∃ δ > 0,
        ∀ u : ℂ,
          ‖u‖ < δ → ‖(f c₀)^[n] (y + u) - y - u - u * (a * u ^ q)‖ ≤ ε * ‖u‖ * ‖a * u ^ q‖
  le : l ≤ 𝓝 (c₀, y)
  fix : ∀ᶠ p in l, (f p.1)^[n] p.2 = p.2
  pos : ∀ᶠ p in l, 0 < (Ms n p).re ∧ |(Ms n p).im| ≤ (Ms n p).re / 20
  err :
    ∀ ε > 0,
      ∃ δ > 0,
        ∀ᶠ p in l,
          ∀ u : ℂ,
            ‖u‖ < δ →
              ‖(f p.1)^[n] (p.2 + u) - p.2 - u - u * (Ms n p + a * u ^ q)‖ ≤
                ε * ‖u‖ * (‖Ms n p‖ + ‖a * u ^ q‖)

variable {c₀ y a : ℂ} {n q : ℕ} {l : Filter (ℂ × ℂ)} {Y : ℂ → ℂ → ℂ} {θ : ℝ}

/-- one step backwards, for a map with the given expansion -/
lemma step_of {η : ℝ}
    (hη :
      ∀ u s A : ℂ,
        u ≠ 0 →
          ‖s‖ < η →
            ‖a * u ^ q‖ < η →
              ‖A - s - a * u ^ q‖ ≤ η * (‖s‖ + ‖a * u ^ q‖) →
                ‖Wf a q u - Wf a q (u * (1 + A)) - q * (1 + s * Wf a q (u * (1 + A)))‖ ≤
                  1 / 100 * (1 + ‖s‖ * ‖Wf a q (u * (1 + A))‖))
    {u u' s : ℂ} (hu : u ≠ 0) (hs : ‖s‖ < η) (hx : ‖a * u ^ q‖ < η)
    (h : ‖u' - u - u * (s + a * u ^ q)‖ ≤ η * ‖u‖ * (‖s‖ + ‖a * u ^ q‖)) :
    ‖Wf a q u - Wf a q u' - q * (1 + s * Wf a q u')‖ ≤ 1 / 100 * (1 + ‖s‖ * ‖Wf a q u'‖) :=
  by
  have h1 : u' = u * (1 + (u' - u) / u) := by field_simp; ring
  have h2 : (u' - u) / u - s - a * u ^ q = (u' - u - u * (s + a * u ^ q)) / u := by
    field_simp; ring
  have h3 :=
    hη u s ((u' - u) / u) hu hs hx
      (by
        rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hu)]
        exact h.trans (le_of_eq (by ring)))
  rwa [← h1] at h3

/-- the term `a u^q` is small -/
lemma pow_small (a : ℂ) (hq : 0 < q) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u : ℂ, ‖u‖ < δ → ‖a * u ^ q‖ < η :=
  by
  have h : ContinuousAt (fun u : ℂ => a * u ^ q) 0 := by fun_prop
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 h η hη
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have := h1 (x := u) (by rwa [dist_zero_right])
  rwa [zero_pow hq.ne', mul_zero, dist_zero_right] at this

section
variable (hY : Boe Y)
include hY

/--
**A periodic ray that lands at the parabolic point arrives in a repelling direction.**
-/
theorem entry (F : Fam c₀ y n a q l) (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m)
    (hD : Def Y c₀ θ 0) (hw : Pseudo.Lands (dyr Y) c₀ θ y) (R : ℝ) :
    ∃ T > 0,
      ∀ t ∈ Ioc 0 T,
        dyr Y c₀ θ t - y ≠ 0 ∧
          R < (Wf a q (dyr Y c₀ θ t - y)).re ∧
            |(Wf a q (dyr Y c₀ θ t - y)).im| < (Wf a q (dyr Y c₀ θ t - y)).re :=
  by
  obtain ⟨η, hη, hb⟩ := back F.ha F.hq (ε := 1 / 100) (by norm_num)
  obtain ⟨δ₁, hδ₁, h1⟩ := pow_small a F.hq hη
  obtain ⟨δ₂, hδ₂, h2⟩ := F.err₀ η hη
  have hGy : Gr c₀ y = 0 := by
    have h2 := Gr_iter c₀ y n
    rw [F.fix₀] at h2
    have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
    nlinarith [Gr_nonneg c₀ y]
  let u : ℝ → ℂ := fun t => dyr Y c₀ θ t - y
  have hu0 : ∀ t, 0 < t → u t ≠ 0 := fun t ht e =>
    by
    have := dyr_gr hY hD le_rfl ht
    rw [sub_eq_zero.1 e, hGy] at this; linarith
  obtain ⟨t₀, ht₀, h3⟩ : ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ‖u t‖ < min δ₁ δ₂ :=
    by
    obtain ⟨T, hT, h⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.1 (hw (ball_mem_nhds y (lt_min hδ₁ hδ₂)))
    exact ⟨T, hT, fun t ht => mem_ball_iff_norm.1 (h ht)⟩
  have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h2n0 : (0 : ℝ) < 2 ^ n := by positivity
  let W : ℝ → ℂ := fun t =>
    Wf a q
      (u t)
  -- One step.
  have hst : ∀ t, 0 < t → 2 ^ n * t ≤ t₀ → ‖W t - W (2 ^ n * t) - q‖ ≤ 1 / 100 :=
    fun t ht ht' => by
    have h4 : t ∈ Ioc 0 t₀ := ⟨ht, by nlinarith⟩
    have h5 := h3 t h4
    have h6 := h2 (u t) (h5.trans_le (min_le_right _ _))
    have e : (f c₀)^[n] (y + u t) - y = u (2 ^ n * t) := by
      simp only [u, add_sub_cancel]; rw [dyr_per hD le_rfl ht hθ]
    rw [e] at h6
    have h7 :=
      step_of hb (hu0 t ht) (s := 0) (by rwa [norm_zero])
        (h1 _ (h5.trans_le (min_le_left _ _))) (u' := u (2 ^ n * t))
        (by rwa [norm_zero, zero_add, zero_add])
    simpa using h7
  have hit :
    ∀ (m : ℕ) t,
      0 < t → (2 ^ n) ^ m * t ≤ t₀ → ‖W t - W ((2 ^ n) ^ m * t) - m * q‖ ≤ m / 100 :=
    fun m => by
    induction m with
    | zero => intro t _ _; simp
    | succ m ih =>
      intro t ht ht'
      have e : ((2 : ℝ) ^ n) ^ (m + 1) * t = (2 ^ n) ^ m * (2 ^ n * t) := by ring
      rw [e] at ht' ⊢
      have h4 := ih (2 ^ n * t) (by positivity) ht'
      have h5 :=
        hst t ht
          (by
            have : (1 : ℝ) ≤ (2 ^ n) ^ m := one_le_pow₀ h2n.le
            have h6 : 0 < 2 ^ n * t := by positivity
            nlinarith)
      have h6 :=
        norm_add_le (W t - W (2 ^ n * t) - q)
          (W (2 ^ n * t) - W ((2 ^ n) ^ m * (2 ^ n * t)) - m * q)
      push_cast
      rw [show
          W t - W ((2 ^ n) ^ m * (2 ^ n * t)) - (m + 1) * q =
            (W t - W (2 ^ n * t) - q) +
              (W (2 ^ n * t) - W ((2 ^ n) ^ m * (2 ^ n * t)) - m * q)
          by ring]
      linarith
  -- A fundamental piece.
  have hWc : ContinuousOn W (Icc (t₀ / 2 ^ n) t₀) := fun t ht =>
    by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have h4 : ContinuousAt u t :=
      ((hD.ray le_rfl).cont.continuousAt (Ioi_mem_nhds ht0)).sub continuousAt_const
    exact
      ((continuousAt_const.mul (h4.pow q)).inv₀
          (mul_ne_zero F.ha (pow_ne_zero _ (hu0 t ht0)))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hWc
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * (|R| + 2 * |B| + 1))
  refine ⟨t₀ / (2 ^ n) ^ (m₀ + 1), by positivity, fun t ht => ⟨hu0 t ht.1, ?_⟩⟩
  have ht1 : (2 ^ n) ^ (m₀ + 1) * t ≤ t₀ := by
    have := (le_div_iff₀ (by positivity)).1 ht.2; linarith
  have ht0 := ht.1
  obtain ⟨m, hm1, hm2⟩ :=
    exists_nat_pow_near (x := t₀ / t) (y := 2 ^ n)
      (by
        rw [le_div_iff₀ ht0]
        have : (1 : ℝ) ≤ (2 ^ n) ^ (m₀ + 1) := one_le_pow₀ h2n.le
        nlinarith)
      h2n
  rw [le_div_iff₀ ht0] at hm1
  rw [div_lt_iff₀ ht0] at hm2
  have hmm : m₀ ≤ m := by
    by_contra! h
    have h4 : ((2 : ℝ) ^ n) ^ (m + 1) ≤ (2 ^ n) ^ (m₀ + 1) :=
      pow_le_pow_right₀ h2n.le (by omega)
    have := mul_le_mul_of_nonneg_right h4 ht0.le
    linarith
  have h4 := hit m t ht0 hm1
  have h5 :=
    hB ((2 ^ n) ^ m * t)
      ⟨by rw [div_le_iff₀ h2n0]; rw [pow_succ] at hm2; linarith, hm1⟩
  have h5 := h5.trans (le_abs_self B)
  have h6 : (m₀ : ℝ) ≤ m := by exact_mod_cast hmm
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast F.hq
  have h7 : (m : ℝ) ≤ m * q := le_mul_of_one_le_right (by positivity) hq1
  have r1 := (abs_le.1 ((abs_re_le_norm _).trans h4)).1
  have r2 := abs_le.1 ((abs_im_le_norm _).trans h4)
  have r3 := (abs_le.1 ((abs_re_le_norm _).trans h5)).1
  have r4 := abs_le.1 ((abs_im_le_norm _).trans h5)
  simp only [sub_re, sub_im, mul_re, mul_im, natCast_re, natCast_im, mul_zero,
    sub_zero, zero_mul, add_zero] at r1 r2
  have r5 := le_abs_self R; have r6 := abs_nonneg B; have r7 := abs_nonneg R
  change R < (W t).re ∧ |(W t).im| < (W t).re
  exact ⟨by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **The gate.** A periodic ray that lands at the parabolic point `y` of `f_{c₀}` lands at the
perturbed fixed point `z`, for the parameters `(c, z)` of a family `Fam`. -/
theorem gate (F : Fam c₀ y n a q l) (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) (hD : Def Y c₀ θ
  0) (hw : Pseudo.Lands (dyr Y) c₀ θ y) :
    ∀ᶠ p in l, Def Y p.1 θ 0 ∧ Pseudo.Lands (dyr Y) p.1 θ p.2 := by
  obtain ⟨η, hη, hb⟩ := back F.ha F.hq (ε := 1 / 100) (by norm_num)
  obtain ⟨δ₁, hδ₁, hx⟩ := pow_small a F.hq hη
  obtain ⟨δ₂, hδ₂, herr⟩ := F.err η hη
  -- the inverse branch
  have hd1 : deriv (f c₀)^[n] y ≠ 0 := by rw [F.mult₀]; exact one_ne_zero
  obtain ⟨k, hk1, hk2⟩ := imp (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c₀, y))
    (iter_hd n c₀ y) hd1
  simp only [F.fix₀] at hk1 hk2
  obtain ⟨ρ, hρ, hlow⟩ := lower (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c₀, y))
    (iter_hd n c₀ y) (m := 1 / 2) (by rw [F.mult₀, norm_one]; norm_num)
  set r := min ρ (min δ₁ δ₂ / 2) with hr
  have hr0 : 0 < r := lt_min hρ (half_pos (lt_min hδ₁ hδ₂))
  have horb := StarRot.orbit_ne (a := c₀) (n := n) (y := y) hd1
  have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, y), ∀ j ∈ Finset.range n, (f p.1)^[j] p.2 ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun j hj => (contDiff_iter
      j).continuous.continuousAt.eventually_ne (horb j (Finset.mem_range.1 hj))
  have hkc : ContinuousAt k (c₀, y) := hk2.self_of_nhds.1.continuousAt
  have hkp : ContinuousAt (fun p : ℂ × ℂ => (p.1, k p)) (c₀, y) := continuousAt_fst.prodMk hkc
  have hP : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, y), (AnalyticAt ℂ k p ∧ (f p.1)^[n] (k p) = p.2)
    ∧ k p ∈ ball y r ∧ ∀ j ∈ Finset.range n, (f p.1)^[j] (k p) ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝 (c₀, y), k p ∈ ball y r := hkc.preimage_mem_nhds (by
      rw [hk1]; exact ball_mem_nhds y hr0)
    refine hk2.and (h1.and ?_)
    refine hkp.eventually (p := fun p : ℂ × ℂ => ∀ j ∈ Finset.range n, (f p.1)^[j] p.2 ≠ 0) ?_
    change ∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, k (c₀, y)), _
    rw [hk1]; exact hne
  obtain ⟨r₁, hr₁, hP⟩ := Metric.eventually_nhds_iff_ball.1 hP
  set r₂ := min r₁ r with hr₂
  have hr₂0 : 0 < r₂ := lt_min hr₁ hr0
  -- the size of the region, and the piece of the ray
  obtain ⟨R, hR, hRs⟩ := small_of_large F.ha q (half_pos hr₂0)
  obtain ⟨T, hT, hent⟩ := entry hY F hn hθ hD hw R
  have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h2n0 : (0 : ℝ) < 2 ^ n := by positivity
  set s' := T / 2 ^ (n + 1) with hs'
  have hs0 : 0 < s' := by positivity
  have hsb : s' < T / 2 ^ n := by rw [hs', pow_succ, ← div_div]; exact half_lt_self (by positivity)
  have hbT : T / 2 ^ n < T := div_lt_self hT h2n
  let O : Set ℂ := {v | v ≠ 0 ∧ R < (Wf a q v).re ∧ |(Wf a q v).im| < (Wf a q v).re}
  have hO : IsOpen O := by
    have h1 : ContinuousOn (Wf a q) {v | v ≠ 0} := fun v hv => ((continuousAt_const.mul
      (continuousAt_id.pow q)).inv₀ (mul_ne_zero F.ha (pow_ne_zero _ hv))).continuousWithinAt
    have h2 : O = {v | v ≠ 0} ∩ Wf a q ⁻¹' {W | R < W.re ∧ |W.im| < W.re} := by ext v; rfl
    rw [h2]
    exact h1.isOpen_inter_preimage isOpen_ne ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_re))
  obtain ⟨ζ, hζ, hthick⟩ : ∃ ζ > 0, ∀ t ∈ Icc s' T, ∀ v : ℂ, ‖v - (dyr Y c₀ θ t - y)‖ < ζ → v ∈ O :=
    by
    have h1 : IsCompact ((fun t => dyr Y c₀ θ t - y) '' Icc s' T) :=
      isCompact_Icc.image_of_continuousOn (((hD.ray le_rfl).cont.mono fun t (ht : t ∈ Icc s' T)
      => hs0.trans_le ht.1).sub continuousOn_const)
    obtain ⟨ζ, hζ, h2⟩ := h1.exists_thickening_subset_open hO (by
      rintro _ ⟨t, ht, rfl⟩; exact hent t ⟨hs0.trans_le ht.1, ht.2⟩)
    exact ⟨ζ, hζ, fun t ht v hv => h2 (mem_thickening_iff.2 ⟨_, ⟨t, ht, rfl⟩, by rwa
      [dist_eq_norm]⟩)⟩
  have hMs : Tendsto (Ms n) l (𝓝 0) := by
    have h1 : ContinuousAt (Ms n) (c₀, y) := (deriv_cont n).continuousAt.sub continuousAt_const
    have h2 := h1.tendsto.mono_left F.le
    rwa [show Ms n (c₀, y) = 0 by rw [Ms, F.mult₀, sub_self]] at h2
  have hl1 : Tendsto Prod.fst l (𝓝 c₀) := (continuous_fst.tendsto (c₀, y)).mono_left F.le
  have hl2 : Tendsto Prod.snd l (𝓝 y) := (continuous_snd.tendsto (c₀, y)).mono_left F.le
  filter_upwards [F.fix, F.pos, herr, hMs.eventually (ball_mem_nhds (0 : ℂ) hη), hl1.eventually
    (near hY hD le_rfl hs0 T (half_pos hζ)), hl2.eventually (ball_mem_nhds y (half_pos hζ)),
    hl1.eventually (ball_mem_nhds c₀ hr₂0),
    hl2.eventually (ball_mem_nhds y (half_pos hr₂0))] with p hfx hps her hms hnear hzζ hcr hzr
  obtain ⟨c, z⟩ := p
  simp only at hfx hps her hms hnear hzζ hcr hzr ⊢
  rw [dist_zero_right] at hms
  rw [dist_eq_norm] at hzζ hzr
  set s := Ms n (c, z) with hsdef
  -- the region in the plane
  let G : ℝ → Set ℂ := fun ϱ => {w | w - z ≠ 0 ∧ Wf a q (w - z) ∈ Dm s.re ϱ}
  have hGb : ∀ ϱ, R ≤ ϱ → ∀ w ∈ G ϱ, w ∈ ball y r₂ := fun ϱ hϱ w hw => by
    have h1 := hRs _ (hϱ.trans (dm_norm hw.2))
    rw [mem_ball_iff_norm]
    have h2 := norm_add_le (w - z) (z - y)
    rw [sub_add_sub_cancel] at h2; linarith
  have hPc : ∀ w ∈ ball y r₂, _ := fun w hw => hP (c, w) (by
    rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_left _ _) hcr, ball_subset_ball
      (min_le_left _ _) hw⟩)
  have hlowc : ∀ w ∈ ball y ρ, ∀ w' ∈ ball y ρ, 1 / 2 * ‖w - w'‖ ≤ ‖(f c)^[n] w - (f c)^[n] w'‖ :=
    hlow c (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hcr)
  -- one step backwards
  have hback : ∀ ϱ, ∀ w ∈ ball y r, (f c)^[n] w ∈ G ϱ → w ∈ G (ϱ + 1 / 2) := fun ϱ w hw hw' => by
    have hu : w - z ≠ 0 := fun e => hw'.1 (by rw [sub_eq_zero.1 e, hfx, sub_self])
    have h1 : ‖w - z‖ < min δ₁ δ₂ := by
      have h2 := norm_sub_le (w - y) (z - y)
      rw [sub_sub_sub_cancel_right] at h2
      have h3 := mem_ball_iff_norm.1 hw
      have h4 : r ≤ min δ₁ δ₂ / 2 := min_le_right _ _
      have h5 : r₂ ≤ r := min_le_right _ _
      linarith
    have h2 := her (w - z) (h1.trans_le (min_le_right _ _))
    rw [add_sub_cancel] at h2
    exact ⟨hu, dm_step F.hq hps.1 hps.2 hw'.2 (step_of hb hu hms (hx _ (h1.trans_le (min_le_left _
      _))) h2)⟩
  have hkG : ∀ ϱ, R ≤ ϱ → ∀ w ∈ G ϱ, k (c, w) ∈ G (ϱ + 1 / 2) := fun ϱ hϱ w hw => by
    have h1 := hPc w (hGb ϱ hϱ w hw)
    exact hback ϱ _ h1.2.1 (by rw [h1.1.2]; exact hw)
  have hGm : ∀ ϱ ϱ', ϱ ≤ ϱ' → G ϱ' ⊆ G ϱ := fun ϱ ϱ' h w hw => ⟨hw.1, dm_mono h hw.2⟩
  -- the ray stays in the region
  have hstay : ∀ j : ℕ, Def Y c θ (s' / (2 ^ n) ^ j) ∧ ∀ t ∈ Ioc (s' / (2 ^ n) ^ j) T,
    dyr Y c θ t ∈ G R := fun j => by
    induction j with
    | zero =>
      rw [pow_zero, div_one]
      refine ⟨hnear.1, fun t ht => ?_⟩
      have h1 := hnear.2 t ⟨ht.1.le, ht.2⟩
      obtain ⟨g1, g2, g3⟩ := hthick t ⟨ht.1.le, ht.2⟩ (dyr Y c θ t - z) (by
        rw [show dyr Y c θ t - z - (dyr Y c₀ θ t - y) = (dyr Y c θ t - dyr Y c₀ θ t) - (z - y)
          by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith))
      exact ⟨g1, Or.inl ⟨g2.le, g3.le⟩⟩
    | succ j ih =>
      obtain ⟨hDc, hB⟩ := ih
      set σ := s' / (2 ^ n) ^ j with hσ
      have hσ0 : 0 < σ := by positivity
      have hσs : σ ≤ s' := div_le_self hs0.le (one_le_pow₀ h2n.le)
      rw [pow_succ, ← div_div]
      have e1 : (2 : ℝ) ^ n * (σ / 2 ^ n) = σ := mul_div_cancel₀ _ h2n0.ne'
      have hin : ∀ t ∈ Ioo (σ / 2 ^ n) (T / 2 ^ n), 2 ^ n * t ∈ Ioc σ T := fun t ht => by
        have h1 := (div_lt_iff₀ h2n0).1 ht.1; have h2 := (lt_div_iff₀ h2n0).1 ht.2
        exact ⟨by linarith, by linarith⟩
      have hPt : ∀ t ∈ Ioo (σ / 2 ^ n) (T / 2 ^ n), _ := fun t ht => hPc _ (hGb R le_rfl _ (hB _
        (hin t ht)))
      obtain ⟨m, hm⟩ := hθ
      have hq' : ContinuousOn (fun t : ℝ => k (c, dyr Y c θ (2 ^ n * t))) (Ioo (σ / 2 ^ n)
        (T / 2 ^ n)) := fun t ht => by
        have h1 := hin t ht
        have h2 : ContinuousAt (dyr Y c θ) (2 ^ n * t) := (hDc.ray hσ0.le).cont.continuousAt
          (Ioi_mem_nhds h1.1)
        have h3 : ContinuousAt (fun t : ℝ => (c, dyr Y c θ (2 ^ n * t))) t :=
          continuousAt_const.prodMk (ContinuousAt.comp (g := dyr Y c θ) (f := fun t : ℝ => 2 ^ n *
          t) h2 (by fun_prop))
        exact (ContinuousAt.comp (g := k) (f := fun t : ℝ => (c, dyr Y c θ (2 ^ n * t)))
          (hPt t ht).1.1.continuousAt h3).continuousWithinAt
      obtain ⟨h1, h2⟩ := extend hY (N := n) (a := σ / 2 ^ n) (b := T / 2 ^ n) (σ := σ) (q :=
        fun t => k (c, dyr Y c θ (2 ^ n * t))) (by positivity) (div_le_self hσ0.le h2n.le)
        (hσs.trans_lt hsb) hDc
        (by rw [e1, hm]; exact hDc.add m) hq' (fun t ht => by
          rw [hm, dyr_add hDc hσ0.le (hin t ht).1]; exact (hPt t ht).1.2)
        (fun t ht i hi => (hPt t ht).2.2 i (Finset.mem_range.2 hi)) (fun t ht => by
          have ht' : t ∈ Ioo (σ / 2 ^ n) (T / 2 ^ n) := ⟨(div_le_self hσ0.le h2n.le).trans_lt ht.1,
            ht.2⟩
          have h1 := hPt t ht'
          have h2 := hlowc _ (ball_subset_ball (min_le_left _ _) h1.2.1) _ (ball_subset_ball
            ((min_le_right _ _).trans (min_le_left _ _)) (hGb R le_rfl _ (hB t ⟨ht.1,
            (ht.2.trans hbT).le⟩)))
          rw [h1.1.2, dyr_per hDc hσ0.le ht.1 ⟨m, hm⟩, sub_self, norm_zero] at h2
          have h3 : ‖k (c, dyr Y c θ (2 ^ n * t)) - dyr Y c θ t‖ ≤ 0 := by linarith
          exact sub_eq_zero.1 (norm_le_zero_iff.1 h3))
      refine ⟨h1, fun t ht => ?_⟩
      by_cases h3 : t < T / 2 ^ n
      · rw [h2 t ⟨ht.1, h3⟩]; exact hGm _ _ (by linarith) (hkG R le_rfl _ (hB _ (hin t ⟨ht.1, h3⟩)))
      · exact hB t ⟨(hσs.trans_lt hsb).trans_le (not_lt.1 h3), ht.2⟩
  have hlev : ∀ t : ℝ, 0 < t → ∃ j : ℕ, s' / (2 ^ n) ^ j < t := fun t ht => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (s' / t) h2n
    exact ⟨j, by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ ht] at hj; linarith⟩
  have hDef : Def Y c θ 0 := Def.of_forall le_rfl fun t ht => by
    obtain ⟨j, hj⟩ := hlev t ht
    exact (hstay j).1.mono hj.le
  have hin : ∀ t ∈ Ioc 0 T, dyr Y c θ t ∈ G R := fun t ht => by
    obtain ⟨j, hj⟩ := hlev t ht.1
    exact (hstay j).2 t ⟨hj, ht.2⟩
  -- and goes to the fixed point
  have hdeep : ∀ j : ℕ, ∀ t ∈ Ioc 0 (T / (2 ^ n) ^ j), dyr Y c θ t ∈ G (R + j / 2) := fun j => by
    induction j with
    | zero => intro t ht; rw [pow_zero, div_one] at ht; simpa using hin t ht
    | succ j ih =>
      intro t ht
      have h1 : 2 ^ n * t ∈ Ioc 0 (T / (2 ^ n) ^ j) := by
        refine ⟨mul_pos h2n0 ht.1, ?_⟩
        have := ht.2
        rw [pow_succ, ← div_div, le_div_iff₀ h2n0] at this; linarith
      have h2 : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans (div_le_self hT.le (one_le_pow₀ h2n.le))⟩
      have h3 := hback (R + j / 2) _ (ball_subset_ball (min_le_right _ _) (hGb R le_rfl _ (hin t
        h2))) (by rw [dyr_per hDef le_rfl ht.1 hθ]; exact ih _ h1)
      convert h3 using 2; push_cast; ring
  refine ⟨hDef, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨R', -, hR'⟩ := small_of_large F.ha q hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * R')
  filter_upwards [Ioc_mem_nhdsGT (show 0 < T / (2 ^ n) ^ j by positivity)] with t ht
  rw [dist_eq_norm]
  exact hR' _ (le_trans (by linarith) (dm_norm (hdeep j t ht).2))

end

end MLC.RootP

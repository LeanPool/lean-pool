/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterShort

/-! # The sectors of [Jas26b, Lemma 9.3] and equation (8.1), for the configuration at a center

Three hypotheses labelled NEW in `MLC/Shorten.lean` are proved.

1. `sectors`: `Dyn.Sectors`, the first sentence of the proof of Lemma 9.3, for every `Short.Dyn`,
without further hypotheses. `path_off_arms`: after it leaves the
   arm the lifted path meets no lifted arm.
2. `inSector_of_adj`: if an external ray lands at the vertex and is adjacent to the arm of `D_i`
in the cyclic order around the vertex (`Adj`), its lift from `0`
   lies in the two sectors adjacent to the lifted arm. `adj_rays`: the `k` rays at a vertex of
   `Config` are adjacent to the arms in turn.
   `lemma_9_3a'`, `lemma_9_3b'`, `lemma_9_3c_pairs`, `lemma_9_3c_rays`: Lemma 9.3 without these
   hypotheses.
3. `eq81`: `Eq81`, that is (8.1), from `Delay.lemma_8_2`, with a constant chosen before the
component.

`lemma_9_3_center` and `section_9_center` state the results for `K : Config C` and the `Dyn` of
`Config.exists_shortDyn`.

**Method.** No Jordan curve theorem. Arcs from the origin of the disk are compared in the
coordinate `log` as in `MLC/ArcOrder.lean`. The ends of the lifted
arms are in increasing order, so the arms are (`below_of_end`). A path that starts between the two
neighbours of the arm of `D_i` and meets neither stays between
them, so the radius outwards meets one of them or ends between their ends (`sector_end`).

**A step that the proof in the paper does not mention.** The lifted path must not return to the
origin of the disk, so the landing point of the pair must differ from
the vertex. In the paper this follows from Lemma 5.2(d): the landing point has period `l n > n₋`.
`land_ne_vertex` proves it directly: the return map fixes the arm and
preserves the order of arcs at the vertex, so it cannot permute finitely many other internal rays
that land there, unless it fixes each.

**Hypotheses.** ACCEPTED: `CuspUniformization`, `Cusp.Uniformization`, `GaussBonnet`,
`Near.Schottky`; `ArcOrder.Boettcher`, `ArcOrder.VertexRays`; and
for (8.1) `Delay.BlaschkeModel`, `Delay.CenterBasins`, `Delay.OmegaRiemann`,
`Delay.BoettcherMotion`. NEW: nothing in this file; what the paper claims about the
component enters through the fields of `FinOrb.Config` and of `Delay.Sat` (through `Delay.Chain`).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.Sect
open MLC.FinOrb MLC.ArcOrder MLC.Short MLC.Center

/-! ## Arcs in the logarithmic coordinate -/

lemma below_congr {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g')
    (hd' : Arc d') (h : Dis g d) (e1 : ∀ᶠ s in atBot, g' s = g s)
    (e2 : ∀ᶠ s in atBot, d' s = d s) (hb : Below g d) : Below g' d' :=
  hb.map (G := id) (R := 0) hg hd hg' hd' h (fun z w _ _ => by simp) e1 e2

/-- an arc, continued by another path after the time `s₀` -/
lemma exists_extend {g : ℝ → ℂ} (hg : Arc g) (s₀ : ℝ) {L : ℝ → ℂ} (hL : Continuous L)
    (h0 : L 0 = g s₀) :
    ∃ g', Arc g' ∧ (∀ s ≤ s₀, g' s = g s) ∧ ∀ s, s₀ ≤ s → g' s = L (s - s₀) :=
  by
  have e1 : ∀ s ≤ s₀, g (min s s₀) + (L (max (s - s₀) 0) - L 0) = g s := fun s hs => by
    rw [min_eq_left hs, max_eq_right (by linarith), sub_self, add_zero]
  refine ⟨fun s => g (min s s₀) + (L (max (s - s₀) 0) - L 0), ⟨?_, ?_⟩, e1, fun s hs => ?_⟩
  · have := hg.cont; fun_prop
  · refine hg.bot.congr' ?_
    filter_upwards [eventually_le_atBot s₀] with s hs
    simp only [e1 s hs]
  · simp only [min_eq_right hs, max_eq_left (sub_nonneg.2 hs), h0]; ring

/-- the order of two arcs in the disk is that of their ends -/
lemma below_of_end {a b : ℝ → ℂ} (ha : Arc a) (hb : Arc b) (ha1 : ∀ s, (a s).re < 0)
    (hb1 : ∀ s, (b s).re < 0) (d : Dis a b) {x y : ℝ} (la : Tendsto a atTop (𝓝 (x * I)))
    (lb : Tendsto b atTop (𝓝 (y * I))) (hxy : x < y) : Below a b :=
  by
  have hre :
    ∀ {c : ℝ → ℂ} {z : ℝ} (r : ℝ),
      Tendsto c atTop (𝓝 (z * I)) → r < 0 → ∀ᶠ t in atTop, r < (c t).re :=
    fun {c z} r hc hr =>
    ((continuous_re.tendsto _).comp hc).eventually_const_lt (by simpa using hr)
  have him :
    ∀ {c : ℝ → ℂ} {z : ℝ},
      Tendsto c atTop (𝓝 (z * I)) → Tendsto (fun s => (c s).im) atTop (𝓝 z) :=
    fun {c z} hc => by
    have h1 := (continuous_im.tendsto _).comp hc
    rwa [show ((z : ℂ) * I).im = z by simp] at h1
  rcases below_or ha hb d with h | h
  · exact h
  · have :=
      h.le_end hb ha d.symm
        (fun s => by
          filter_upwards [hre _ lb (hb1 s), hre _ lb (ha1 s), hre _ la (hb1 s),
            hre _ la (ha1 s)] with t c1 c2 c3 c4 using ⟨c1, c2, c3, c4⟩)
        (him lb) (him la)
    linarith

/--
**The sector between two arcs of the disk.** `g` is an arc from the origin between the arcs `a`
and `b`, which end at the points `e^{ix}` and `e^{iy}` of
the circle. The radius from a point of `g` outwards meets `a` or `b`, or ends on the arc of the
circle between `e^{ix}` and `e^{iy}`.
-/
lemma sector_end {a g b : ℝ → ℂ} {x y : ℝ} (ha : Arc a) (hg : Arc g) (hb : Arc b)
    (ha1 : ∀ s, (a s).re < 0) (hg1 : ∀ s, (g s).re < 0) (hb1 : ∀ s, (b s).re < 0)
    (la : Tendsto a atTop (𝓝 (x * I))) (lb : Tendsto b atTop (𝓝 (y * I))) (d1 : Dis a g)
    (d2 : Dis g b) (b1 : Below a g) (b2 : Below g b) (s₀ : ℝ) :
    ∃ r : ℝ,
      1 ≤ r ∧
        ((∃ t, (r : ℂ) * exp (g s₀) = exp (a t)) ∨
          (∃ t, (r : ℂ) * exp (g s₀) = exp (b t)) ∨
            ∃ θ : ℝ, x ≤ θ ∧ θ ≤ y ∧ (r : ℂ) * exp (g s₀) = exp (θ * I)) :=
  by
  set L : ℝ → ℂ := fun u => (((g s₀).re * Real.exp (-u) : ℝ) : ℂ) + (g s₀).im * I with hL
  have hLre : ∀ u, (L u).re = (g s₀).re * Real.exp (-u) := fun u => by
    simp only [hL, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring
  have eg := re_add_im (g s₀)
  obtain ⟨g', hg', e1, e2⟩ := exists_extend hg s₀ (L := L) (by fun_prop) (by simp [hL])
  have hrad : ∀ u, 0 ≤ u → ∃ r : ℝ, 1 ≤ r ∧ (r : ℂ) * exp (g s₀) = exp (L u) := fun u hu =>
    by
    refine ⟨Real.exp ((g s₀).re * Real.exp (-u) - (g s₀).re), Real.one_le_exp ?_, ?_⟩
    · have := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
      nlinarith [hg1 s₀]
    · rw [ofReal_exp, ← exp_add]; congr 1
      simp only [hL]; push_cast; linear_combination -eg
  have hneg : ∀ s, (g' s).re < 0 := fun s =>
    by
    rcases le_total s s₀ with h | h
    · rw [e1 s h]; exact hg1 s
    · rw [e2 s h, hLre]; exact mul_neg_of_neg_of_pos (hg1 s₀) (Real.exp_pos _)
  by_cases h1 : Dis a g'
  swap
  · simp only [Dis, not_forall, not_not] at h1
    obtain ⟨t, s, h⟩ := h1
    rcases le_total s s₀ with h2 | h2
    · rw [e1 s h2] at h; exact absurd h (d1 _ _)
    · obtain ⟨r, hr, hr'⟩ := hrad (s - s₀) (by linarith)
      exact ⟨r, hr, Or.inl ⟨t, by rw [hr', h, e2 s h2]⟩⟩
  by_cases h2 : Dis g' b
  swap
  · simp only [Dis, not_forall, not_not] at h2
    obtain ⟨s, t, h⟩ := h2
    rcases le_total s s₀ with h2 | h2
    · rw [e1 s h2] at h; exact absurd h (d2 _ _)
    · obtain ⟨r, hr, hr'⟩ := hrad (s - s₀) (by linarith)
      exact ⟨r, hr, Or.inr (Or.inl ⟨t, by rw [hr', ← h, e2 s h2]⟩)⟩
  have hev : ∀ᶠ s in atBot, g' s = g s := by
    filter_upwards [eventually_le_atBot s₀] with s hs using e1 s hs
  have b1' := below_congr ha hg ha hg' d1 (Eventually.of_forall fun _ => rfl) hev b1
  have b2' := below_congr hg hb hg' hb d2 hev (Eventually.of_forall fun _ => rfl) b2
  have lg : Tendsto g' atTop (𝓝 (((g s₀).im : ℝ) * I)) :=
    by
    have h3 :
      Tendsto (fun s : ℝ => L (s - s₀)) atTop
        (𝓝 ((((g s₀).re * 0 : ℝ) : ℂ) + (g s₀).im * I)) :=
      by
      refine
        Tendsto.add_const _ ((continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_))
      exact
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_atTop_add_const_right _ (-s₀) tendsto_id)
    rw [mul_zero, ofReal_zero, zero_add] at h3
    exact
      h3.congr' (by filter_upwards [eventually_ge_atTop s₀] with s hs using (e2 s hs).symm)
  have hle :
    ∀ {c d : ℝ → ℂ} {z w : ℝ},
      Arc c →
        Arc d →
          (∀ s, (c s).re < 0) →
            (∀ s, (d s).re < 0) →
              Dis c d →
                Tendsto c atTop (𝓝 (z * I)) →
                  Tendsto d atTop (𝓝 (w * I)) → Below c d → z ≤ w :=
    fun {c d z w} hc hd hc1 hd1 hcd lc ld h =>
    by
    by_contra hlt
    exact h.not hc hd hcd (below_of_end hd hc hd1 hc1 hcd.symm ld lc (not_le.1 hlt))
  refine
    ⟨Real.exp (-(g s₀).re), Real.one_le_exp (by linarith [hg1 s₀]),
      Or.inr
        (Or.inr
          ⟨(g s₀).im, hle ha hg' ha1 hneg h1 la lg b1', hle hg' hb hneg hb1 h2 lg lb b2',
            ?_⟩)⟩
  rw [ofReal_exp, ← exp_add]; congr 1
  push_cast; linear_combination -eg

lemma good_unique {g : ℝ → ℂ} {s t : ℝ} (hs : Good g s) (ht : Good g t)
    (h : (g s).re = (g t).re) : s = t :=
  by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (ht s h1).ne
  · exact h1
  · exact absurd h (hs t h1).ne'

/-- translates of an arc -/
lemma below_self {g : ℝ → ℂ} {a b : ℤ}
    (h : Below (fun s => g s + (2 * π * a : ℝ) * I) fun s => g s + (2 * π * b : ℝ) * I) :
    a < b := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  rw [good_add] at h1 h2
  obtain rfl := good_unique h1 h2 (by simpa using h3)
  have h5 : 2 * π * (a : ℝ) < 2 * π * b := by simpa using h4
  exact_mod_cast lt_of_mul_lt_mul_left h5 Real.two_pi_pos.le

lemma below_irrefl {g : ℝ → ℂ} : ¬ Below g g := fun h => by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  obtain rfl := good_unique h1 h2 h3
  exact lt_irrefl _ h4

/-- an arc lies between two consecutive translates of another one -/
lemma exists_strip {κ α : ℝ → ℂ} (hκ : Arc κ) (hα : Arc α)
    (hd : ∀ m : ℤ, Dis (fun s => κ s + (2 * π * m : ℝ) * I) α) :
    ∃ N : ℤ,
      Below (fun s => κ s + (2 * π * N : ℝ) * I) α ∧
        Below α fun s => κ s + (2 * π * (N + 1 : ℤ) : ℝ) * I :=
  by
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 hκ hα 0
  have hpi := Real.two_pi_pos
  refine
    ⟨⌊((α t).im - (κ s).im) / (2 * π)⌋, ⟨s, t, good_add.2 h1, h2, by simpa using h3, ?_⟩,
      ⟨t, s, h2, good_add.2 h1, by simpa using h3.symm, ?_⟩⟩
  · have h4 := Int.floor_le (((α t).im - (κ s).im) / (2 * π))
    rw [le_div_iff₀ hpi] at h4
    refine lt_of_le_of_ne ?_ fun h => hd _ s t (Complex.ext (by simpa using h3) h)
    simp; linarith
  · have h4 := Int.lt_floor_add_one (((α t).im - (κ s).im) / (2 * π))
    rw [div_lt_iff₀ hpi] at h4
    simp; linarith


/-! ## The lifted arms at a vertex -/

lemma ycay_cont : Continuous (ycay o) :=
  by
  unfold ycay
  exact
    (UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.sub continuous_const) fun z => conj_sub_ne z o

lemma ycay_ne {z : ℍ} (h : z ≠ o) : ycay o z ≠ 0 := fun h1 =>
  h (ycay_inj o (h1.trans (ycay_self o).symm))

/-- the height that corresponds to the parameter of `ArcOrder.E` -/
noncomputable def hs (σ : ℝ) : ℝ := Real.exp σ / (2 * π)

lemma hs_pos (σ : ℝ) : 0 < hs σ := div_pos (Real.exp_pos _) Real.two_pi_pos

lemma hs_surj {s : ℝ} (h : 0 < s) : ∃ σ, hs σ = s := ⟨Real.log (2 * π * s), by
  have := Real.pi_pos
  rw [hs, Real.exp_log (by positivity)]; field_simp⟩

lemma hs_bot : Tendsto hs atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hs_pos⟩
  have h1 := Real.tendsto_exp_atBot.div_const (2 * π)
  rwa [zero_div] at h1

lemma hs_top : Tendsto hs atTop atTop := Real.tendsto_exp_atTop.atTop_div_const Real.two_pi_pos

lemma continuous_hs : Continuous hs := by unfold hs; fun_prop

lemma ee_pt {x s : ℝ} (h : 0 < s) :
    ee (pt x s) = (Real.exp (-(2 * π * s)) : ℝ) * exp (2 * π * x * I) :=
  by
  rw [ee, pt_coe h, ofReal_exp, ← exp_add]; congr 1
  apply Complex.ext <;> simp

lemma ee_hs (σ : ℝ) : ee (pt 0 (hs σ)) = E σ := by
  have := Real.pi_pos
  rw [ee_pt (hs_pos σ), E, hs]
  rw [show 2 * π * (Real.exp σ / (2 * π)) = Real.exp σ by field_simp]; simp

lemma arm_tendsto {C : ℝ} (D : Data C) (i : ℤ) : Tendsto (D.arm i) atTop (𝓝 (D.η i)) :=
  by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s : ℝ => 2 * D.y i * s⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 * D.y i)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h2 := D.zz_im i (ζ := I * s) (by rw [Data.I_im']; exact hs)
  rw [Data.I_im'] at h2
  have hy := D.y_pos i
  obtain ⟨a1, a2, -, -⟩ := Data.cay_add (D.norm_η i) hy (hs.trans_le h2)
  have h3 : s ≤ ‖D.zz i (I * s) + I * D.y i‖ :=
    by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith
  rw [norm_sub_rev, Data.arm, ← div_eq_mul_inv, le_div_iff₀ hs, ← a2]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-- the lifted arm of `D_i` in the based disk at its vertex -/
noncomputable def La (i : ℤ) (σ : ℝ) : ℍ := Y.Φ i (pt 0 (hs σ))

lemma La_p (i : ℤ) (σ : ℝ) : Y.p i (La Y i σ) = Y.B i (E σ) := by rw [La, Y.Φ_p, ee_hs]

lemma La_arm (i : ℤ) (σ : ℝ) : ycay o (La Y i σ) = D.arm i (hs σ) := Y.Φ_arm i _ (hs_pos σ)

lemma La_cont (i : ℤ) : Continuous (La Y i) :=
  (Y.Φ_cont i).comp ((continuousOn_pt 0).comp_continuous continuous_hs fun σ => hs_pos σ)

lemma La_bot (i : ℤ) : Tendsto (La Y i) atBot (𝓝 o) := (Y.Φ_zero i).comp hs_bot

lemma arm_land (i : ℤ) : Tendsto (fun σ => Y.B i (E σ)) atBot (𝓝 (Y.p i o)) :=
  (((Y.p_cov i).hol.continuous.tendsto o).comp (La_bot Y i)).congr fun σ => La_p Y i σ

lemma E_ball (σ : ℝ) : (E σ : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using norm_E σ

/-- a vertex lies in no basin -/
lemma vertex_notMem (i j : ℤ) {b : ℂ} (hb : ‖b‖ < 1) : Y.B j b ≠ Y.p i o :=
  by
  intro h
  have hb' : b ∈ ball (0 : ℂ) 1 := by simpa using hb
  have hm : Y.B j '' ball 0 1 ∈ 𝓝 (Y.p i o) :=
    (MLC.Chart.isOpen_image_disk (Y.B_diff j) (Y.B_inj j)).mem_nhds ⟨b, hb', h⟩
  have key : ∀ l, Y.p l = Y.p i → ((D.k * D.nm : ℕ) : ℤ) ∣ l - j := fun l hl =>
    by
    by_contra hnd
    have h1 := arm_land Y l
    rw [hl] at h1
    obtain ⟨σ, a, ha, h2⟩ := (h1.eventually hm).exists
    exact Y.B_disj j l hnd a (E σ) (by simpa using ha) (norm_E σ) h2
  have h1 := dvd_sub (key (i + D.nm) (Y.p_per i)) (key i rfl)
  rw [show i + (D.nm : ℤ) - j - (i - j) = D.nm by ring] at h1
  have h2 := Int.le_of_dvd (by exact_mod_cast D.nm_pos) h1
  have h3 : D.k * D.nm ≤ D.nm := by exact_mod_cast h2
  have := D.two_le; have := D.nm_pos
  nlinarith

lemma La_ne (i : ℤ) (σ : ℝ) : La Y i σ ≠ o := fun h =>
  vertex_notMem Y i i (norm_E σ) (by rw [← La_p, h])

lemma p_h (i r : ℤ) : Y.p (i + r * D.h) = Y.p i := Y.p_congr ⟨r * D.ν', by simp only [Data.h]; ring⟩

/-- different arms at the vertex are arms of different basins -/
lemma h_dvd {i r r' : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ (i + r' * D.h) - (i + r * D.h)) :
    (D.k : ℤ) ∣ r' - r :=
  by
  rw [show (i + r' * D.h) - (i + r * D.h) = (r' - r) * D.ν' * (D.nm : ℤ) by
      simp only [Data.h]; ring,
    Nat.cast_mul] at h
  have h1 := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast D.nm_pos.ne') h
  have h2 := (h1.mul_left D.ν).sub (D.inv.mul_left (r' - r))
  convert h2 using 1; ring

lemma La_disj {i r r' : ℤ} (h : ¬(D.k : ℤ) ∣ r' - r) (s t : ℝ) :
    La Y (i + r * D.h) s ≠ La Y (i + r' * D.h) t := fun h1 =>
  by
  have h2 := congrArg (Y.p i) h1
  rw [← p_h Y i r, La_p, p_h, ← p_h Y i r', La_p] at h2
  exact Y.B_disj _ _ (fun h3 => h (h_dvd h3)) _ _ (norm_E s) (norm_E t) h2

/-- the logarithm of a path to the origin of the disk has negative real part -/
lemma log_neg {P : ℝ → ℍ} {κ : ℝ → ℂ} (h : IsLog 0 (fun σ => ycay o (P σ)) κ) (σ : ℝ) :
    (κ σ).re < 0 := by
  have h1 := h.eq σ
  have h2 := norm_ycay_lt o (P σ)
  rwa [← sub_zero (ycay o (P σ)), ← h1, norm_exp, Real.exp_lt_one_iff] at h2

/--
the logarithm of the lifted arm number `r` at the vertex, normalized by its end `e^{i t_r}`
-/
lemma exists_kappa (i r : ℤ) :
    ∃ κ,
      IsLog 0 (fun σ => ycay o (La Y (i + r * D.h) σ)) κ ∧
        Tendsto κ atTop (𝓝 ((D.t i r : ℝ) * I)) :=
  by
  have hc : Continuous fun σ => ycay o (La Y (i + r * D.h) σ) :=
    ycay_cont.comp (La_cont Y _)
  have hl : Tendsto (fun σ => ycay o (La Y (i + r * D.h) σ)) atBot (𝓝 0) := by
    have := (ycay_cont.tendsto o).comp (La_bot Y (i + r * D.h)); rwa [ycay_self] at this
  obtain ⟨κ, hκ⟩ := exists_isLog hc (fun σ => ycay_ne (La_ne Y _ σ)) hl
  have h1 : Tendsto (fun σ => exp (κ σ)) atTop (𝓝 (exp ((D.t i r : ℝ) * I))) :=
    by
    rw [← D.t_eq]
    refine ((arm_tendsto D _).comp hs_top).congr fun σ => ?_
    rw [hκ.eq, sub_zero, La_arm]; rfl
  obtain ⟨l, h2, h3⟩ := log_tendsto hκ.arc.cont (exp_ne_zero _) h1
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
  refine ⟨_, hκ.add (-n), ?_⟩
  have := h3.add_const ((2 * π * (-n : ℤ) : ℝ) * I)
  convert this using 2
  rw [hn]; push_cast; ring

lemma kappa_exp {P : ℝ → ℍ} {κ : ℝ → ℂ} (h : IsLog 0 (fun σ => ycay o (P σ)) κ) (σ : ℝ) :
    exp (κ σ) = ycay o (P σ) := by rw [h.eq, sub_zero]

/-- logarithms of paths without common point -/
lemma dis_of {P Q : ℝ → ℍ} {κ q : ℝ → ℂ} (h : IsLog 0 (fun σ => ycay o (P σ)) κ)
    (h' : IsLog 0 (fun σ => ycay o (Q σ)) q) (hd : ∀ s t, P s ≠ Q t) : Dis κ q :=
  fun s t e => hd s t (ycay_inj o (by rw [← kappa_exp h, ← kappa_exp h', e]))

lemma two_le' (D : Data C) {r : ℤ} (h : r = 1 ∨ r = -1) : ¬ (D.k : ℤ) ∣ r := fun h1 => by
  have h2 := D.two_le
  have h3 : (D.k : ℤ) ∣ 1 := by rcases h with rfl | rfl; exacts [h1, (dvd_neg.1 h1)]
  have := Int.le_of_dvd one_pos h3
  omega

/--
**The sectors.** A path `P` in the based disk from the origin that meets none of the two arms next
to the arm of `D_i`, and that starts between them,
stays in the two sectors adjacent to the arm of `D_i`. -/
theorem inSector_of_below {i : ℤ} {κ₁ κ₂ g : ℝ → ℂ} {P : ℝ → ℍ}
    (h₁ : IsLog 0 (fun σ => ycay o (La Y (i + (-1) * D.h) σ)) κ₁)
    (l₁ : Tendsto κ₁ atTop (𝓝 ((D.t i (-1) : ℝ) * I)))
    (h₂ : IsLog 0 (fun σ => ycay o (La Y (i + 1 * D.h) σ)) κ₂)
    (l₂ : Tendsto κ₂ atTop (𝓝 ((D.t i 1 : ℝ) * I))) (hg : IsLog 0 (fun σ => ycay o (P σ)) g)
    (hd₁ : Dis κ₁ g) (hd₂ : Dis g κ₂) (b₁ : Below κ₁ g) (b₂ : Below g κ₂) (σ : ℝ) :
    InSector D i (ycay o (P σ)) :=
  by
  obtain ⟨r, hr, h⟩ :=
    sector_end h₁.arc hg.arc h₂.arc (log_neg h₁) (log_neg hg) (log_neg h₂) l₁ l₂ hd₁ hd₂ b₁
      b₂ σ
  rw [kappa_exp hg] at h
  refine ⟨r, hr, ?_⟩
  rcases h with ⟨t, h⟩ | ⟨t, h⟩ | h
  · exact Or.inl ⟨_, Or.inr (Or.inr rfl), hs t, hs_pos t, by rw [h, kappa_exp h₁, La_arm]⟩
  · exact Or.inl ⟨_, Or.inr (Or.inl rfl), hs t, hs_pos t, by rw [h, kappa_exp h₂, La_arm]⟩
  · exact Or.inr h

end


section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## The landing point of an internal ray of a nonzero periodic angle is not the vertex -/

/-- the internal ray of angle `ψ` in the parameter of the arms -/
noncomputable def ir (i : ℤ) (ψ σ : ℝ) : ℂ := Y.B i (ee (pt ψ (hs σ)))

lemma ee_ball (z : ℍ) : ‖ee z‖ < 1 := by simpa using ee_mem z

lemma ir_cont (i : ℤ) (ψ : ℝ) : Continuous (ir Y i ψ) :=
  by
  have h1 : Continuous fun σ => Y.p i (Y.Φ i (pt ψ (hs σ))) :=
    (Y.p_cov i).hol.continuous.comp
      ((Y.Φ_cont i).comp
        ((continuousOn_pt ψ).comp_continuous continuous_hs fun σ => hs_pos σ))
  exact h1.congr fun σ => Y.Φ_p i _

lemma ir_eq {i : ℤ} {ψ ψ' σ σ' : ℝ} (h : ir Y i ψ σ = ir Y i ψ' σ') :
    σ = σ' ∧ ∃ m : ℤ, ψ = ψ' + m :=
  by
  have h1 := Y.B_inj i (ee_mem _) (ee_mem _) h
  obtain ⟨m, hm⟩ := ee_eq_iff.1 h1
  rw [pt_coe (hs_pos _), pt_coe (hs_pos _)] at hm
  have h2 := congrArg Complex.re hm
  have h3 := congrArg Complex.im hm
  simp only [Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, add_zero]
    at h2 h3
  refine ⟨Real.exp_injective ?_, m, h2⟩
  have := Real.pi_pos
  rw [hs, hs, div_left_inj₀ (by positivity)] at h3; exact h3

lemma ir_add (i : ℤ) (ψ : ℝ) (m : ℤ) : ir Y i (ψ + m) = ir Y i ψ := funext fun σ => by
  rw [ir, ir, ← tr_pt m (hs_pos σ), coe_tr, ee_add_int]

lemma ir_dyn (i : ℤ) (ψ σ : ℝ) :
    (f Y.c)^[D.k * D.nm] (ir Y i ψ σ) = ir Y i (2 * ψ) (σ + Real.log 2) :=
  by
  have h1 : hs (σ + Real.log 2) = 2 * hs σ := by
    rw [hs, hs, Real.exp_add, Real.exp_log two_pos]; ring
  have h2 : ee (pt (2 * ψ) (hs (σ + Real.log 2))) = ee (pt ψ (hs σ)) ^ 2 :=
    by
    rw [ee, ee, ← exp_natCast_mul, h1, pt_coe (by have := hs_pos σ; positivity),
      pt_coe (hs_pos σ)]
    congr 1; apply Complex.ext <;> simp <;> ring
  rw [ir, Y.B_iter _ _ (ee_ball _), Dyn.cr_n, pow_one, ir, h2, Y.B_congr ⟨1, by ring⟩]

lemma ir_zero (i : ℤ) (σ : ℝ) : ir Y i 0 σ = Y.B i (E σ) := by rw [ir, ee_hs]

lemma F_vertex (i : ℤ) : (f Y.c)^[D.k * D.nm] (Y.p i o) = Y.p i o := by
  have h1 := Y.p_J i (D.k * D.nm) o
  rwa [D.J_o, Y.p_congr (i := i) (j := i - (D.k * D.nm : ℕ)) ⟨-D.k, by push_cast; ring⟩] at h1

lemma F_deriv (i : ℤ) : deriv (f Y.c)^[D.k * D.nm] (Y.p i o) ≠ 0 := fun h => by
  have h1 := Y.dh_iter_ne i (D.k * D.nm) o
  rw [D.J_o, Y.p_congr (i := i) (j := i - (D.k * D.nm : ℕ)) ⟨-D.k, by push_cast; ring⟩] at h1
  refine h1 ?_
  rw [dh_post (Y.p_cov i).hol (((differentiable_f Y.c).iterate _) _), h, zero_mul]

lemma F_logForm (i : ℤ) : ∃ ρ G, LogForm (f Y.c)^[D.k * D.nm] (Y.p i o) (Y.p i o) ρ G :=
  exists_logForm (((differentiable_f Y.c).iterate _).analyticAt _) (F_vertex Y i)
    (((differentiable_f Y.c).iterate _) _).hasDerivAt (F_deriv Y i)

/-- logarithms at the vertex of two internal rays are disjoint or equal -/
lemma ir_dis {i : ℤ} {ψ ψ' : ℝ} {a b : ℝ → ℂ} (ha : IsLog (Y.p i o) (ir Y i ψ) a)
    (hb : IsLog (Y.p i o) (ir Y i ψ') b) (h : ¬Dis a b) : a = b ∧ ∃ m : ℤ, ψ = ψ' + m :=
  by
  simp only [Dis, not_forall, not_not] at h
  obtain ⟨s, t, h⟩ := h
  have h1 : ir Y i ψ s = ir Y i ψ' t := by
    have := congrArg exp h; rwa [ha.eq, hb.eq, sub_left_inj] at this
  obtain ⟨rfl, m, hm⟩ := ir_eq Y h1
  refine ⟨?_, m, hm⟩
  rw [hm, ir_add] at ha
  obtain ⟨k, rfl⟩ := ha.unique hb
  have h2 := congrArg Complex.im h
  simp [Real.pi_ne_zero] at h2
  simp [h2]

lemma not_int {φ : ℝ} (lo : -(1 / 2) < φ) (hi : φ < 1 / 2) (ne : φ ≠ 0) {M : ℕ} (hM : 0 < M)
    {l : ℤ} (hl : 2 ^ M * φ - φ = l) (j : ℕ) (m : ℤ) : 2 ^ j * φ ≠ m :=
  by
  intro h
  have h1 : ∀ t : ℕ, ∃ q : ℤ, 2 ^ (t * M) * φ = φ + q := fun t => by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨l + 2 ^ M * q, ?_⟩
      rw [add_mul, one_mul, pow_add, mul_right_comm, hq]; push_cast; linear_combination hl
  obtain ⟨q, hq⟩ := h1 j
  have h2 : φ = ((2 ^ (j * M - j) * m - q : ℤ) : ℝ) :=
    by
    have h3 : j * M - j + j = j * M := Nat.sub_add_cancel (Nat.le_mul_of_pos_right j hM)
    rw [← h3, pow_add, mul_assoc, h] at hq
    push_cast; linarith
  set z : ℤ := 2 ^ (j * M - j) * m - q
  rw [h2] at lo hi ne
  have h3 : -1 < z := by
    have : (-1 : ℝ) < z := by linarith
    exact_mod_cast this
  have h4 : z < 1 := by
    have : (z : ℝ) < 1 := by linarith
    exact_mod_cast this
  exact ne (by rw [show z = 0 by omega]; simp)

/-- The internal ray of a nonzero periodic angle does not land at the vertex: otherwise the return
map, which fixes the arm and preserves the
order of arcs at the vertex, would permute finitely many rays in order. -/
theorem land_ne_vertex {i : ℤ} {φ : ℝ} (lo : -(1 / 2) < φ) (hi : φ < 1 / 2) (ne : φ ≠ 0)
    (per : ∃ M : ℕ, 0 < M ∧ ∃ l : ℤ, 2 ^ M * φ - φ = l) :
    ¬ Tendsto (ir Y i φ) atBot (𝓝 (Y.p i o)) := by
  intro hland
  obtain ⟨M, hM, l, hl⟩ := per
  have hint := not_int lo hi ne hM hl
  have hint' : ∀ (j : ℕ) (m : ℤ), 2 * (2 ^ j * φ) ≠ 2 ^ j * φ + m := fun j m h => hint j m (by
      linarith)
  obtain ⟨ρ, G, hG⟩ := F_logForm Y i
  have hlog : ∀ ψ, Tendsto (ir Y i ψ) atBot (𝓝 (Y.p i o)) → ∃ a, IsLog (Y.p i o) (ir Y i ψ) a :=
      fun ψ h =>
    exists_isLog (ir_cont Y i ψ) (fun σ => vertex_notMem Y i i (ee_ball _)) h
  have hadj : ∀ ψ a b, IsLog (Y.p i o) (ir Y i ψ) a → IsLog (Y.p i o) (ir Y i (2 * ψ)) b →
      ∃ n : ℤ, ∀ᶠ s in atBot, G (a s) = b (s + Real.log 2) + (2 * π * n : ℝ) * I :=
          fun ψ a b ha hb =>
    hG.adjust ha.arc (g' := fun s => b (s + Real.log 2)) (hb.arc.shift _).cont fun s => by rw
        [hb.eq, ha.eq, add_sub_cancel, ir_dyn]
  obtain ⟨κ, hκ⟩ := hlog 0 ((arm_land Y i).congr fun σ => (ir_zero Y i σ).symm)
  obtain ⟨n, hn⟩ := hadj 0 κ κ hκ (by rwa [mul_zero])
  set H : ℂ → ℂ := fun z => G z + (2 * π * (-n : ℤ) : ℝ) * I with hH
  have hHκ : ∀ᶠ s in atBot, H (κ s) = κ (s + Real.log 2) := hn.mono fun s hs => by
      simp only [hH]; rw [hs]; push_cast; ring
  have hHa : ∀ (z : ℂ) (m : ℤ), H (z + (2 * π * m : ℝ) * I) = H z + (2 * π * m : ℝ) * I :=
      fun z m => by
    simp only [hH]; rw [hG.add]; ring
  have hHn : ∀ z w : ℂ, z.re < ρ → w.re < ρ → ‖(H z - H w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖ :=
      fun z w hz hw => by
    simp only [hH]; rw [add_sub_add_right_eq_sub]; exact hG.near z w hz hw
  have hmap : ∀ {a b a' b' : ℝ → ℂ}, Arc a → Arc b → Arc a' → Arc b' → Dis a b → (∀ᶠ s in atBot,
      H (a s) = a' (s + Real.log 2)) →
      (∀ᶠ s in atBot, H (b s) = b' (s + Real.log 2)) → Below a b → Below a' b' := fun {a b a' b'}
          ha hb ha' hb' hd h1 h2 h =>
    below_shift (a := Real.log 2) (b := Real.log 2) (h.map ha hb (ha'.shift _) (hb'.shift _)
        hd hHn (h1.mono fun s hs => hs.symm) (h2.mono fun s hs => hs.symm))
  -- the rays of the angles `2^j φ`
  have hstep : ∀ (j : ℕ) (a : {a // IsLog (Y.p i o) (ir Y i (2 ^ j * φ)) a}), ∃ b : {b // IsLog
      (Y.p i o) (ir Y i (2 ^ (j + 1) * φ)) b},
      ∀ᶠ s in atBot, H (a.val s) = b.val (s + Real.log 2) := by
    rintro j ⟨a, ha⟩
    have e : (2 : ℝ) ^ (j + 1) * φ = 2 * (2 ^ j * φ) := by ring
    have h1 : Tendsto (ir Y i (2 * (2 ^ j * φ))) atBot (𝓝 (Y.p i o)) := by
      have h2 : Tendsto (ir Y i (2 ^ j * φ)) atBot (𝓝 (Y.p i o)) := by
        have h3 := ((continuous_exp.norm).tendsto)
        have h4 : Tendsto (fun s => ‖ir Y i (2 ^ j * φ) s - Y.p i o‖) atBot (𝓝 0) := by
          refine (Real.tendsto_exp_atBot.comp ha.arc.bot).congr fun s => ?_
          rw [Function.comp_apply, ← norm_exp, ha.eq]
        exact tendsto_iff_norm_sub_tendsto_zero.2 h4
      have h3 := ((((differentiable_f Y.c).iterate (D.k * D.nm)).continuous.tendsto _).comp
          h2).comp (tendsto_atBot_add_const_right _ (-Real.log 2) tendsto_id)
      rw [F_vertex] at h3
      refine h3.congr fun s => ?_
      simp only [Function.comp_apply, id]; rw [ir_dyn, neg_add_cancel_right]
    obtain ⟨b, hb⟩ := hlog _ h1
    obtain ⟨m, hm⟩ := hadj _ a b ha hb
    refine ⟨⟨_, e ▸ hb.add (m - n)⟩, hm.mono fun s hs => ?_⟩
    simp only [hH]; rw [hs]; push_cast; ring
  choose nxt hnxt using hstep
  obtain ⟨a₀, ha₀⟩ := hlog φ hland
  let A : (j : ℕ) → {a // IsLog (Y.p i o) (ir Y i (2 ^ j * φ)) a} := fun j => Nat.rec ⟨a₀,
      by simpa using ha₀⟩ (fun j a => nxt j a) j
  have hA : ∀ j, ∀ᶠ s in atBot, H ((A j).val s) = (A (j + 1)).val (s + Real.log 2) :=
      fun j => hnxt j (A j)
  have hd0 : ∀ j (m : ℤ), Dis (fun s => κ s + (2 * π * m : ℝ) * I) (A j).val := fun j m => by
    by_contra h
    obtain ⟨-, q, hq⟩ := ir_dis Y (hκ.add m) (A j).property h
    exact hint j (-q) (by push_cast; linarith)
  have hdj : ∀ j, Dis (A j).val (A (j + 1)).val := fun j => by
    by_contra h
    obtain ⟨-, q, hq⟩ := ir_dis Y (A j).property (A (j + 1)).property h
    exact hint' j (-q) (by push_cast; rw [pow_succ] at hq; linarith)
  -- the strip
  obtain ⟨N, hN1, hN2⟩ := exists_strip hκ.arc (A 0).property.arc (hd0 0)
  have hκm : ∀ m : ℤ, ∀ᶠ s in atBot, H (κ s + (2 * π * m : ℝ) * I) = κ (s + Real.log 2)
      + (2 * π * m : ℝ) * I := fun m =>
    hHκ.mono fun s hs => by rw [hHa, hs]
  have hS1 : ∀ j, Below (fun s => κ s + (2 * π * N : ℝ) * I) (A j).val := fun j => by
    induction j with
    | zero => exact hN1
    | succ j ih => exact hmap (hκ.add N).arc (A j).property.arc (hκ.add N).arc (A (j
        + 1)).property.arc (hd0 j N) (hκm N) (hA j) ih
  have hS2 : ∀ j, Below (A j).val (fun s => κ s + (2 * π * (N + 1 : ℤ) : ℝ) * I) := fun j => by
    induction j with
    | zero => exact hN2
    | succ j ih => exact hmap (A j).property.arc (hκ.add _).arc (A (j
        + 1)).property.arc (hκ.add _).arc (hd0 j _).symm (hA j) (hκm _) ih
  -- the ray returns to itself
  have hret : (A M).val = (A 0).val := by
    have h0 : ∀ b, IsLog (Y.p i o) (ir Y i (2 ^ M * φ)) b → IsLog (Y.p i o) (ir Y i φ) b :=
        fun b hb => by
      rwa [show 2 ^ M * φ = φ + l by linarith, ir_add] at hb
    have h1 := h0 _ (A M).property
    obtain ⟨m, hm⟩ := (show IsLog (Y.p i o) (ir Y i φ) (A 0).val by simpa using
                                                                      (A 0).property).unique h1
    have e : ∀ m' : ℤ, (fun s => (fun s => κ s + (2 * π * m' : ℝ) * I) s + (2 * π * m : ℝ) * I) =
        fun s => κ s + (2 * π * (m' + m : ℤ) : ℝ) * I :=
      fun m' => funext fun s => by push_cast; ring
    have h2 := (hN1.add (2 * π * m))
    have h3 := (hN2.add (2 * π * m))
    rw [e, ← hm] at h2
    rw [e, ← hm] at h3
    have h4 := below_self (h2.trans (hκ.add _).arc (A M).property.arc (hκ.add _).arc (hd0 M _)
        (hd0 M _).symm (hS2 M))
    have h5 := below_self ((hS1 M).trans (hκ.add _).arc (A M).property.arc (hκ.add _).arc (hd0 M _)
        (hd0 M _).symm h3)
    rw [hm, show m = 0 by omega]; simp
  have hdis : ∀ j, Below (A 0).val (A j).val ∨ Below (A j).val (A 0).val →
      Dis (A 0).val (A j).val :=
      fun j h => by
    by_contra h1
    rw [← (ir_dis Y (A 0).property (A j).property h1).1] at h
    exact below_irrefl (h.elim id id)
  rcases below_or (A 0).property.arc (A 1).property.arc (hdj 0) with h | h
  · have h1 : ∀ j, Below (A j).val (A (j + 1)).val := fun j => by
      induction j with
      | zero => exact h
      | succ j ih => exact hmap (A j).property.arc (A (j + 1)).property.arc (A (j + 1)).property.arc
          (A (j +
          1 + 1)).property.arc (hdj j) (hA j) (hA (j + 1)) ih
    have h2 : ∀ j, Below (A 0).val (A (j + 1)).val := fun j => by
      induction j with
      | zero => exact h
      | succ j ih => exact ih.trans (A 0).property.arc (A (j + 1)).property.arc (A (j + 1 +
          1)).property.arc (hdis (j +
          1) (Or.inl ih)) (hdj (j + 1)) (h1 (j + 1))
    have h3 := h2 (M - 1)
    rw [Nat.sub_add_cancel hM, hret] at h3
    exact below_irrefl h3
  · have h1 : ∀ j, Below (A (j + 1)).val (A j).val := fun j => by
      induction j with
      | zero => exact h
      | succ j ih => exact hmap (A (j + 1)).property.arc (A j).property.arc (A (j + 1 +
          1)).property.arc (A
          (j + 1)).property.arc (hdj j).symm (hA (j + 1)) (hA j) ih
    have h2 : ∀ j, Below (A (j + 1)).val (A 0).val := fun j => by
      induction j with
      | zero => exact h
      | succ j ih => exact (h1 (j + 1)).trans (A (j + 1 + 1)).property.arc (A
        (j + 1)).property.arc (A 0).property.arc (hdj (j + 1)).symm (hdis (j +
            1) (Or.inr ih)).symm ih
    have h3 := h2 (M - 1)
    rw [Nat.sub_add_cancel hM, hret] at h3
    exact below_irrefl h3

end


section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## The lifted path of a pair -/

/-- the based disk without the origin and without the two lifted arms next to that of `D_i`
-/
def Free (i : ℤ) : Set ℍ :=
  {z | z ≠ o ∧ (∀ σ, z ≠ La Y (i + (-1) * D.h) σ) ∧ ∀ σ, z ≠ La Y (i + 1 * D.h) σ}

/-- it suffices to look at the projection -/
lemma free_of {i : ℤ} {z : ℍ} (h0 : Y.p i z ≠ Y.p i o)
    (h : ∀ j, ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ j - i → ∀ σ, Y.p i z ≠ Y.B j (E σ)) : z ∈ Free Y i := by
  have key : ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ σ, z ≠ La Y (i + r * D.h) σ := fun r hr σ e => by
    refine h (i + r * D.h) (fun h1 => two_le' D hr ?_) σ (by rw [e, ← p_h Y i r, La_p])
    have := h_dvd (i := i) (r := 0) (r' := r) (by simpa using h1)
    simpa using this
  exact ⟨fun h1 => h0 (by rw [h1]), key _ (Or.inr rfl), key _ (Or.inl rfl)⟩

lemma free_basin {i : ℤ} (x : ℝ) {s : ℝ} : Y.Φ i (pt x s) ∈ Free Y i := by
  refine free_of Y ?_ fun j hj σ => ?_
  · rw [Y.Φ_p]; exact vertex_notMem Y i i (ee_ball _)
  · rw [Y.Φ_p]; exact Y.B_disj i j hj _ _ (ee_ball _) (norm_E σ)

/-- **The first sentence of the proof of [Jas26b, Lemma 9.3], in the general form.** A point that
can be joined to the lifted arm of `D_i` without meeting the origin
or the two neighbouring lifted arms lies in one of the two sectors adjacent to the lifted arm of
`D_i`. -/
theorem inSector_of_joined {i : ℤ} {σ₁ : ℝ} {z : ℍ} (h : JoinedIn (Free Y i) (La Y i σ₁) z)
    : InSector D i (ycay o z) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨κ₁, h₁, l₁⟩ := exists_kappa Y i (-1)
  obtain ⟨κ₂, h₂, l₂⟩ := exists_kappa Y i 1
  obtain ⟨κ, h0, l0⟩ := exists_kappa Y i 0
  rw [zero_mul, add_zero] at h0
  -- the path along the arm and then along `γ`
  set P : ℝ → ℍ := fun s => if s ≤ σ₁ then La Y i s else γ.extend (s - σ₁) with hP
  have hPγ : ∀ s, σ₁ ≤ s → P s = γ.extend (s - σ₁) := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · simp only [hP, le_refl, ite_true, sub_self, Path.extend_zero]
    · simp only [hP, not_le.2 hs, ite_false]
  have hPl : ∀ s ≤ σ₁, P s = La Y i s := fun s hs => by simp only [hP, hs, ite_true]
  have hPc : Continuous P := by
    refine Continuous.if_le (La_cont Y i) (γ.continuous_extend.comp (continuous_id.sub
        continuous_const)) continuous_id continuous_const fun s hs => ?_
    obtain rfl : s = σ₁ := hs
    simp
  have hfree : ∀ s, P s ∈ Free Y i := fun s => by
    rcases le_total s σ₁ with h1 | h1
    · rw [hPl s h1]; exact free_basin Y 0
    · rw [hPγ s h1]; exact hγ (projIcc 0 1 zero_le_one (s - σ₁))
  have hev : ∀ᶠ s in atBot, P s = La Y i s := by
    filter_upwards [eventually_le_atBot σ₁] with s hs using hPl s hs
  have hl : Tendsto (fun s => ycay o (P s)) atBot (𝓝 0) := by
    have h1 := (ycay_cont.tendsto o).comp ((La_bot Y i).congr' (hev.mono fun s hs => hs.symm))
    rwa [ycay_self] at h1
  obtain ⟨g₀, hg₀⟩ := exists_isLog (ycay_cont.comp hPc) (fun s => ycay_ne (hfree s).1) hl
  -- the logarithm that agrees with that of the arm
  obtain ⟨n, hn⟩ := log_unique (S := Iic σ₁) isPreconnected_Iic ⟨σ₁, self_mem_Iic⟩
      hg₀.arc.cont.continuousOn h0.arc.cont.continuousOn fun s hs => by
    rw [hg₀.eq, h0.eq]; simp only [Function.comp_apply]; rw [hPl s hs]
  have hg := hg₀.add (-n)
  have hge : ∀ᶠ s in atBot, g₀ s + (2 * π * (-n : ℤ) : ℝ) * I = κ s := by
    filter_upwards [eventually_le_atBot σ₁] with s hs
    rw [hn s hs]; push_cast; ring
  have hd : ∀ r r' : ℤ, (r' - r = 1 ∨ r' - r = -1) → ∀ s t, La Y (i + r * D.h) s ≠ La Y (i + r' *
      D.h) t := fun r r' hr => La_disj Y (two_le' D hr)
  have d1 : Dis κ₁ κ := dis_of h₁ h0 fun s t => by simpa using hd (-1) 0 (by norm_num) s t
  have d2 : Dis κ κ₂ := dis_of h0 h₂ fun s t => by simpa using hd 0 1 (by norm_num) s t
  have b1 : Below κ₁ κ := below_of_end h₁.arc h0.arc (log_neg h₁) (log_neg h0) d1 l₁ l0 (D.t_mono
      i (by norm_num))
  have b2 : Below κ κ₂ := below_of_end h0.arc h₂.arc (log_neg h0) (log_neg h₂) d2 l0 l₂ (D.t_mono
      i (by norm_num))
  have h3 := inSector_of_below Y h₁ l₁ h₂ l₂ hg (dis_of h₁ hg fun s t e => (hfree t).2.1 s e.symm)
      (dis_of hg h₂ fun s t e => (hfree s).2.2 t e)
    (below_congr h₁.arc h0.arc h₁.arc hg.arc d1 (Eventually.of_forall fun _ => rfl) hge b1)
    (below_congr h0.arc h₂.arc hg.arc h₂.arc d2 hge (Eventually.of_forall fun _ => rfl) b2) (σ₁ + 1)
  rwa [hPγ _ (by linarith), add_sub_cancel_left, Path.extend_one] at h3

/-- a path that converges can be continued to its limit -/
lemma joined_lim {S : Set ℍ} {h : ℝ → ℍ} {v : ℍ} (hc : ContinuousOn h (Ioi 0))
    (hl : Tendsto h (𝓝[>] 0) (𝓝 v)) (hv : v ∈ S) {s₀ : ℝ} (h0 : 0 < s₀)
    (hS : ∀ s, 0 < s → s ≤ s₀ → h s ∈ S) : JoinedIn S v (h s₀) :=
  by
  refine
    JoinedIn.ofLine (f := Function.update (fun x => h (s₀ * x)) 0 v) ?_ (by simp) (by simp)
      ?_
  · rw [continuousOn_update_iff]
    have e : unitInterval \ {0} ⊆ Ioi (0 : ℝ) := fun x hx =>
      lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    refine ⟨hc.comp (by fun_prop) fun x hx => mul_pos h0 (e hx), fun _ => hl.comp ?_⟩
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => s₀ * x) (𝓝 0) (𝓝 (s₀ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos h0 (e hx)
  · rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | h1
    · simpa using hv
    · rw [Function.update_of_ne h1.ne'];
      exact hS _ (mul_pos h0 h1) (mul_le_of_le_one_right h0.le hx.2)

/-- **NEW in `MLC/Shorten.lean`, proved here: the first sentence of the proof of [Jas26b, Lemma
9.3].** -/
theorem sectors : Y.Sectors := by
  intro i φ ϑ u hp hu z hz
  obtain ⟨v, hv1, hv2⟩ := hu.lim
  obtain ⟨σ₁, hσ₁⟩ := hs_surj sh_pos
  have hstart : La Y i σ₁ = Y.Φ i (pt 0 sh) := by rw [La, hσ₁]
  -- the landing point
  have hz₀ : Tendsto (ir Y i φ) atBot (𝓝 (Y.p i v)) :=
    ((((Y.p_cov i).hol.continuous.tendsto v).comp hv1).comp hs_bot).congr fun σ => Y.Φ_p i _
  have hne : Y.p i v ≠ Y.p i o := fun h => land_ne_vertex Y hp.lo hp.hi hp.ne hp.per (h ▸ hz₀)
  have hvF : v ∈ Free Y i := by
    refine free_of Y hne fun j hj σ h => ?_
    have hO := (MLC.Chart.isOpen_image_disk (Y.B_diff j) (Y.B_inj j)).mem_nhds ⟨E σ, E_ball σ,
        h.symm⟩
    obtain ⟨t, b, hb, h1⟩ := (hz₀.eventually hO).exists
    exact Y.B_disj i j hj _ _ (ee_ball _) (by simpa using hb) h1.symm
  -- the external ray
  have hray0 : ∀ j (b : ℂ), ‖b‖ < 1 → ∀ d, Y.ray ϑ d ≠ Y.B j b := fun j b hb d h => by
    have h1 := Y.ray_Gr ϑ d
    rw [h, Y.B_Gr j b hb] at h1
    exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1
  have hrayv : ∀ d, Y.ray ϑ d ≠ Y.p i o := fun d h => by
    have h1 := Y.ray_Gr ϑ d
    have h2 : Gr Y.c (Y.p i o) = 0 := by
      refine tendsto_nhds_unique (((MLC.Delay.Gr_continuous Y.c).tendsto _).comp (arm_land Y i))
          (tendsto_const_nhds.congr fun σ => ?_)
      exact (Y.B_Gr i _ (norm_E σ)).symm
    rw [h, h2] at h1
    exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1
  have huF : ∀ d, u d ∈ Free Y i := fun d => free_of Y (by rw [hu.lift]; exact hrayv d)
      fun j _ σ => by rw [hu.lift]; exact hray0 j _ (norm_E σ) d
  -- the parts of the path
  have j1 : ∀ x ∈ uIcc 0 φ, JoinedIn (Free Y i) (La Y i σ₁) (Y.Φ i (pt x sh)) := fun x _ => by
    rw [hstart]
    have hc : Continuous fun t : ℝ => Y.Φ i (pt (t * x) sh) := (Y.Φ_cont i).comp (by
      refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
      have : Continuous fun t : ℝ => ((t * x : ℝ) : ℂ) + sh * I := by fun_prop
      refine this.congr fun t => ?_
      rw [Function.comp_apply, pt_coe sh_pos]; apply Complex.ext <;> simp)
    exact JoinedIn.ofLine (f := fun t : ℝ => Y.Φ i (pt (t * x) sh)) hc.continuousOn (by simp)
        (by simp) (by rintro _ ⟨t, -, rfl⟩; exact free_basin Y _)
  have hcφ : ContinuousOn (fun s : ℝ => Y.Φ i (pt φ s)) (Ioi 0) := (Y.Φ_cont i).comp_continuousOn
      (continuousOn_pt φ)
  have j2 : ∀ s, 0 < s → JoinedIn (Free Y i) v (Y.Φ i (pt φ s)) := fun s hs => joined_lim hcφ hv1
      hvF hs fun _ _ _ => free_basin Y _
  have j3 : JoinedIn (Free Y i) (La Y i σ₁) v := (j1 φ right_mem_uIcc).trans (j2 sh sh_pos).symm
  have j4 : ∀ d, JoinedIn (Free Y i) v (u d) := fun d => by
    have h1 : Tendsto (fun x : ℝ => u (d + x⁻¹ - 1)) (𝓝[>] 0) (𝓝 v) := by
      refine hv2.comp ?_
      have := tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_left _ d
          tendsto_inv_nhdsGT_zero)
      exact this.congr fun x => by ring
    have h2 : ContinuousOn (fun x : ℝ => u (d + x⁻¹ - 1)) (Ioi 0) := by
      refine hu.cont.comp_continuousOn ?_
      have h3 : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
      fun_prop (disch := assumption)
    simpa using joined_lim h2 h1 hvF one_pos fun _ _ _ => huF _
  rcases hz with ⟨s, h1, -, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨s, h1, -, rfl⟩ | h | ⟨d, -, rfl⟩
  · exact ⟨1, le_rfl, Or.inl ⟨i, Or.inl rfl, s, h1, by rw [ofReal_one, one_mul, Y.Φ_arm i s h1]⟩⟩
  · exact inSector_of_joined Y (j1 x hx)
  · exact inSector_of_joined Y (j3.trans (j2 s h1))
  · rw [tendsto_nhds_unique h hv1]; exact inSector_of_joined Y j3
  · exact inSector_of_joined Y (j3.trans (j4 d))

end


section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## External rays that land at a vertex -/

/--
the covering of the based disk in the logarithmic coordinates at the origin and at the vertex
-/
lemma p_logForm (i : ℤ) :
    ∃ (Q : ℂ → ℂ) (ρ : ℝ) (G : ℂ → ℂ),
      (∀ z : ℍ, Q (ycay o z) = Y.p i z) ∧ LogForm Q 0 (Y.p i o) ρ G :=
  by
  set Q : ℂ → ℂ := (Y.p i ∘ UpperHalfPlane.ofComplex) ∘ cay o with hQ
  have hz : ∀ z : ℍ, Q (ycay o z) = Y.p i z := fun z => by
    simp only [hQ, Function.comp_apply, cay_ycay, UpperHalfPlane.ofComplex_apply]
  have hd : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Q u := fun u hu =>
    by
    have hu' : ‖u‖ < 1 := by simpa using hu
    exact DifferentiableAt.comp u ((Y.p_cov i).hol ⟨cay o u, cay_im o hu'⟩) (diff_cay o hu')
  have hQa : AnalyticAt ℂ Q 0 :=
    DifferentiableOn.analyticAt (fun u hu => (hd u hu).differentiableWithinAt)
      (ball_mem_nhds _ one_pos)
  obtain ⟨V, hV, hVi⟩ := Y.locInj_p i o
  have hQ' : deriv Q 0 ≠ 0 :=
    by
    have h1 : ContinuousAt (fun u => UpperHalfPlane.ofComplex (cay o u)) 0 :=
      by
      have h2 : ContinuousAt (UpperHalfPlane.ofComplex : ℂ → ℍ) (cay o 0) := by
        rw [cay_zero];
        exact
          (UpperHalfPlane.isOpenEmbedding_coe.continuousAt_iff.1
            (by
              have : ((UpperHalfPlane.ofComplex : ℂ → ℍ) ∘ ((↑) : ℍ → ℂ)) = id :=
                funext fun z => UpperHalfPlane.ofComplex_apply z
              rw [this]; exact continuousAt_id))
      exact
        ContinuousAt.comp (g := (UpperHalfPlane.ofComplex : ℂ → ℍ)) h2
          (diff_cay o (by simp)).continuousAt
    have h3 : (fun u => UpperHalfPlane.ofComplex (cay o u)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      h1.preimage_mem_nhds (by rw [cay_zero, UpperHalfPlane.ofComplex_apply]; exact hV)
    obtain ⟨O, hO, hOo, hO0⟩ :=
      _root_.mem_nhds_iff.1 (inter_mem h3 (ball_mem_nhds (0 : ℂ) one_pos))
    refine
      MLC.Koebe.deriv_ne_zero_of_injOn hOo
        (fun u hu => (hd u (hO hu).2).differentiableWithinAt) (fun u hu w hw h => ?_) hO0
    have hu' : ‖u‖ < 1 := by simpa using (hO hu).2
    have hw' : ‖w‖ < 1 := by simpa using (hO hw).2
    have h4 : UpperHalfPlane.ofComplex (cay o u) = UpperHalfPlane.ofComplex (cay o w) :=
      hVi (hO hu).1 (hO hw).1 h
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im o hu'),
      UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im o hw')] at h4
    rw [← ycay_cay o hu', ← ycay_cay o hw', h4]
  obtain ⟨ρ, G, hG⟩ :=
    exists_logForm hQa (by rw [← ycay_self o, hz]) hQa.differentiableAt.hasDerivAt hQ'
  exact ⟨Q, ρ, G, hz, hG⟩

/-- the arm of `D_j`, as a path from its vertex to `w_j` -/
noncomputable def armP (j : ℤ) (σ : ℝ) : ℂ := Y.B j (E σ)

/-- the external ray of angle `ϑ`, as a path from its landing point to `∞` -/
noncomputable def rayP (ϑ σ : ℝ) : ℂ := Y.ray ϑ (-σ)

/--
**The external ray of angle `ϑ` lands at the vertex of `D_i` and is adjacent to the arm of `D_i`
in the cyclic order around the vertex.** The order
is that of `MLC/ArcOrder.lean`: for some branches `α`, `ρ` of `log (z - vertex)` along the arm and
the ray, no branch along an arm of a basin with
the same vertex lies between them. (That no other ray lies between them is not required, so the
condition is weaker than that of the paper.)
-/
def Adj (i : ℤ) (ϑ : ℝ) : Prop :=
  ∃ α ρ,
    IsLog (Y.p i o) (armP Y i) α ∧
      IsLog (Y.p i o) (rayP Y ϑ) ρ ∧
        ((Below α ρ ∧
            ∀ j β,
              (D.nm : ℤ) ∣ j - i →
                IsLog (Y.p i o) (armP Y j) β → ¬(Below α β ∧ Below β ρ)) ∨
          (Below ρ α ∧
            ∀ j β,
              (D.nm : ℤ) ∣ j - i → IsLog (Y.p i o) (armP Y j) β → ¬(Below ρ β ∧ Below β α)))

lemma ray_ne_B (ϑ d : ℝ) (j : ℤ) {b : ℂ} (hb : ‖b‖ < 1) : Y.ray ϑ d ≠ Y.B j b := fun h => by
  have h1 := Y.ray_Gr ϑ d
  rw [h, Y.B_Gr j b hb] at h1
  exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1

lemma ray_ne_vertex (ϑ d : ℝ) (i : ℤ) : Y.ray ϑ d ≠ Y.p i o := fun h =>
  by
  have h1 := Y.ray_Gr ϑ d
  have h2 : Gr Y.c (Y.p i o) = 0 :=
    by
    refine
      tendsto_nhds_unique (((MLC.Delay.Gr_continuous Y.c).tendsto _).comp (arm_land Y i))
        (tendsto_const_nhds.congr fun σ => ?_)
    exact (Y.B_Gr i _ (norm_E σ)).symm
  rw [h, h2] at h1
  exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1

lemma dvd_h (i r : ℤ) : (D.nm : ℤ) ∣ (i + r * D.h) - i := ⟨r * D.ν', by simp only [Data.h]; ring⟩

/-- **The part of the first sentence of the proof of [Jas26b, Lemma 9.3] about (b).** If an
external ray lands at the vertex of `D_i` and is adjacent to the arm of
`D_i` in the cyclic order around the vertex, then its lift that starts at the origin lies in the
two sectors adjacent to the lifted arm of `D_i`. -/
theorem inSector_of_adj {i : ℤ} {ϑ : ℝ} (h : Adj Y i ϑ) {v : ℝ → ℍ} (hv : Continuous v) (hp : ∀ d,
    Y.p i (v d) = Y.ray ϑ d)
    (hl : Tendsto v atTop (𝓝 o)) (d : ℝ) : InSector D i (ycay o (v d)) := by
  obtain ⟨α, ρ, hα, hρ, hadj⟩ := h
  obtain ⟨κ₁, h₁, l₁⟩ := exists_kappa Y i (-1)
  obtain ⟨κ₂, h₂, l₂⟩ := exists_kappa Y i 1
  obtain ⟨κ, h0, l0⟩ := exists_kappa Y i 0
  rw [zero_mul, add_zero] at h0
  obtain ⟨Q, R, G, hQ, hG⟩ := p_logForm Y i
  -- the lifted ray
  have hve : ∀ d, v d ≠ o := fun d h => ray_ne_vertex Y ϑ d i (by rw [← hp, h])
  have hvb : Tendsto (fun σ => ycay o (v (-σ))) atBot (𝓝 0) := by
    have h1 := (ycay_cont.tendsto o).comp (hl.comp tendsto_neg_atBot_atTop); rwa [ycay_self] at h1
  obtain ⟨g₀, hg₀⟩ := exists_isLog (p := fun σ => ycay o (v (-σ))) (ycay_cont.comp (hv.comp
      continuous_neg)) (fun σ => ycay_ne (hve _)) hvb
  -- logarithms in the disk and in the plane
  have hadjust : ∀ {P : ℝ → ℍ} {q a : ℝ → ℂ}, IsLog 0 (fun σ => ycay o (P σ)) q → IsLog (Y.p i o)
      (fun σ => Y.p i (P σ)) a →
      ∃ n : ℤ, ∀ᶠ s in atBot, G (q s) = a s + (2 * π * n : ℝ) * I := fun {P q a} hq ha =>
    hG.adjust hq.arc ha.arc.cont fun s => by rw [ha.eq, hq.eq, zero_add, sub_zero, hQ]
  have hα' : IsLog (Y.p i o) (fun σ => Y.p i (La Y i σ)) α := by
    rw [show (fun σ => Y.p i (La Y i σ)) = armP Y i from funext fun σ => La_p Y i σ]; exact hα
  have hρ' : IsLog (Y.p i o) (fun σ => Y.p i (v (-σ))) ρ := by
    rw [show (fun σ => Y.p i (v (-σ))) = rayP Y ϑ from funext fun σ => hp _]; exact hρ
  obtain ⟨n, hn⟩ := hadjust h0 hα'
  obtain ⟨m, hm⟩ := hadjust hg₀ hρ'
  have hg := hg₀.add (n - m)
  set g : ℝ → ℂ := fun s => g₀ s + (2 * π * (n - m : ℤ) : ℝ) * I with hgdef
  have hgG : ∀ᶠ s in atBot, ρ s + (2 * π * n : ℝ) * I = G (g s) := hm.mono fun s hs => by
    simp only [hgdef]; rw [hG.add, hs]; push_cast; ring
  have hκG : ∀ᶠ s in atBot, α s + (2 * π * n : ℝ) * I = G (κ s) := hn.mono fun s hs => hs.symm
  have harm : ∀ r : ℤ, ∀ {q : ℝ → ℂ}, IsLog 0 (fun σ => ycay o (La Y (i + r * D.h) σ)) q → ∃ β,
      IsLog (Y.p i o) (armP Y (i + r * D.h)) β ∧
      ∀ᶠ s in atBot, β s + (2 * π * n : ℝ) * I = G (q s) := fun r {q} hq => by
    have e : (fun σ => Y.p i (La Y (i + r * D.h) σ)) = armP Y (i + r * D.h) := funext fun σ => by
        rw [← p_h Y i r, La_p]; rfl
    have hc : Continuous (armP Y (i + r * D.h)) := e ▸ (Y.p_cov i).hol.continuous.comp (La_cont Y _)
    obtain ⟨β, hβ⟩ := exists_isLog (v := Y.p i o) hc (fun s => vertex_notMem Y i _ (norm_E s))
        (by rw [← p_h Y i r]; exact arm_land Y _)
    obtain ⟨l, hl⟩ := hadjust hq (e ▸ hβ)
    refine ⟨_, hβ.add (l - n), hl.mono fun s hs => ?_⟩
    rw [hs]; push_cast; ring
  obtain ⟨β₁, hβ₁, hβ₁G⟩ := harm (-1) h₁
  obtain ⟨β₂, hβ₂, hβ₂G⟩ := harm 1 h₂
  -- the order is preserved in both directions
  have hmap : ∀ {a b a' b' : ℝ → ℂ}, Arc a → Arc b → Arc a' → Arc b' → Dis a b → (∀ᶠ s in atBot,
      a' s + (2 * π * n : ℝ) * I = G (a s)) →
      (∀ᶠ s in atBot, b' s + (2 * π * n : ℝ) * I = G (b s)) → Below a b → Below a' b' :=
          fun {a b a' b'} ha hb ha' hb' hd h1 h2 h => by
    have h3 := (h.map ha hb (ha'.add _) (hb'.add _) hd hG.near h1 h2).add (2 * π * (-n : ℤ))
    have e : ∀ q : ℝ → ℂ, (fun s => (fun s => q s + (2 * π * n : ℝ) * I) s + (2 * π * (-n : ℤ)
        : ℝ) * I) = q := fun q => funext fun s => by
      push_cast; ring
    rwa [e, e] at h3
  have hdr : ∀ j {q : ℝ → ℂ}, IsLog 0 (fun σ => ycay o (La Y j σ)) q → Y.p j = Y.p i → Dis q g :=
      fun j q hq hj =>
    dis_of hq hg fun s t e => ray_ne_B Y ϑ (-t) j (norm_E s) (by rw [← hp, ← e, ← hj, La_p])
  have dr₁ := hdr _ h₁ (p_h Y i _)
  have dr₂ := hdr _ h₂ (p_h Y i _)
  have dr₀ := hdr _ h0 rfl
  have hd : ∀ r r' : ℤ, (r' - r = 1 ∨ r' - r = -1) → ∀ s t, La Y (i + r * D.h) s ≠ La Y (i + r' *
      D.h) t := fun r r' hr => La_disj Y (two_le' D hr)
  have d1 : Dis κ₁ κ := dis_of h₁ h0 fun s t => by simpa using hd (-1) 0 (by norm_num) s t
  have d2 : Dis κ κ₂ := dis_of h0 h₂ fun s t => by simpa using hd 0 1 (by norm_num) s t
  have b1 : Below κ₁ κ := below_of_end h₁.arc h0.arc (log_neg h₁) (log_neg h0) d1 l₁ l0 (D.t_mono
      i (by norm_num))
  have b2 : Below κ κ₂ := below_of_end h0.arc h₂.arc (log_neg h0) (log_neg h₂) d2 l0 l₂ (D.t_mono
      i (by norm_num))
  have dαρ : Dis α ρ := fun s t e => ray_ne_B Y ϑ (-t) i (norm_E s) (by
    have := congrArg exp e; rw [hα.eq, hρ.eq, sub_left_inj] at this; exact this.symm)
  have hfin : Below κ₁ g ∧ Below g κ₂ := by
    rcases hadj with ⟨hb, hno⟩ | ⟨hb, hno⟩
    · have c1 : Below κ g := by
        rcases below_or h0.arc hg.arc dr₀ with h | h
        · exact h
        · exact absurd (hmap hg.arc h0.arc hρ.arc hα.arc dr₀.symm hgG hκG h) (hb.not hα.arc hρ.arc
            dαρ)
      refine ⟨b1.trans h₁.arc h0.arc hg.arc d1 dr₀ c1, ?_⟩
      rcases below_or h₂.arc hg.arc dr₂ with h | h
      · exact absurd ⟨hmap h0.arc h₂.arc hα.arc hβ₂.arc d2 hκG hβ₂G b2, hmap h₂.arc hg.arc hβ₂.arc
          hρ.arc dr₂ hβ₂G hgG h⟩
          (hno _ _ (dvd_h i 1) hβ₂)
      · exact h
    · have c1 : Below g κ := by
        rcases below_or h0.arc hg.arc dr₀ with h | h
        · exact absurd (hmap h0.arc hg.arc hα.arc hρ.arc dr₀ hκG hgG h) (hb.not hρ.arc hα.arc
            dαρ.symm)
        · exact h
      refine ⟨?_, c1.trans hg.arc h0.arc h₂.arc dr₀.symm d2 b2⟩
      rcases below_or h₁.arc hg.arc dr₁ with h | h
      · exact h
      · exact absurd ⟨hmap hg.arc h₁.arc hρ.arc hβ₁.arc dr₁.symm hgG hβ₁G h, hmap h₁.arc h0.arc
          hβ₁.arc hα.arc d1 hβ₁G hκG b1⟩
          (hno _ _ (dvd_h i (-1)) hβ₁)
  have := inSector_of_below Y h₁ l₁ h₂ l₂ hg dr₁ dr₂.symm hfin.1 hfin.2 (-d)
  rwa [neg_neg] at this

end


/-! ## The `k` external rays at a vertex -/

lemma good_scale {d : ℝ → ℂ} {b : ℝ} (hb : 0 < b) {t : ℝ} :
    Good (fun s => d (s * b)) t ↔ Good d (t * b) :=
  by
  constructor
  · intro h u hu
    have := h (u / b) (by rwa [div_lt_iff₀ hb])
    simpa [div_mul_cancel₀ _ hb.ne'] using this
  · intro h u hu
    exact h _ (by nlinarith)

/-- a change of the scale of the parameter -/
lemma below_scale {g d : ℝ → ℂ} {b : ℝ} (hb : 0 < b) :
    (Below g (fun s => d (s * b)) ↔ Below g d) ∧
      (Below (fun s => d (s * b)) g ↔ Below d g) :=
  by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, t, h1, h2, h3⟩; exact ⟨s, t * b, h1, (good_scale hb).1 h2, h3⟩
  · rintro ⟨s, t, h1, h2, h3⟩
    refine ⟨s, t / b, h1, (good_scale hb).2 ?_, ?_⟩ <;>
        simp only [div_mul_cancel₀ _ hb.ne'] <;>
      assumption
  · rintro ⟨s, t, h1, h2, h3⟩; exact ⟨s * b, t, (good_scale hb).1 h1, h2, h3⟩
  · rintro ⟨s, t, h1, h2, h3⟩
    refine ⟨s / b, t, (good_scale hb).2 ?_, h2, ?_⟩ <;>
        simp only [div_mul_cancel₀ _ hb.ne'] <;>
      assumption

section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-- logarithms of two arms at a vertex are disjoint or equal -/
lemma armP_dis {i j j' : ℤ} {a b : ℝ → ℂ} (ha : IsLog (Y.p i o) (armP Y j) a)
    (hb : IsLog (Y.p i o) (armP Y j') b) (h : ¬Dis a b) : a = b :=
  by
  simp only [Dis, not_forall, not_not] at h
  obtain ⟨s, t, h⟩ := h
  have h1 : Y.B j (E s) = Y.B j' (E t) := by
    have := congrArg exp h; rwa [ha.eq, hb.eq, sub_left_inj] at this
  have h2 : ((D.k * D.nm : ℕ) : ℤ) ∣ j' - j := by
    by_contra hnd
    exact Y.B_disj _ _ hnd _ _ (norm_E s) (norm_E t) h1
  have e := Y.B_congr h2
  rw [e] at h1
  have h3 : E s = E t := by exact_mod_cast Y.B_inj j (E_ball s) (E_ball t) h1
  have h4 : s = t := Real.exp_injective (neg_injective (Real.exp_injective h3))
  subst h4
  have hb' : IsLog (Y.p i o) (armP Y j) b :=
    by
    have : armP Y j' = armP Y j := funext fun σ => by rw [armP, armP, e]
    rwa [this] at hb
  obtain ⟨m, rfl⟩ := ha.unique hb'
  have h5 := congrArg Complex.im h
  simp [Real.pi_ne_zero] at h5
  simp [h5]

end

section
variable {C C' : ℝ} {D : Data C'}

/-- **The `k` external rays at the vertex and the arms are adjacent in turn** ([Jas26b, Lemma
5.2(a), (b)], from `Fan.alternate`). With a suitable numbering
the ray `th (r₀ + r + 1)` is adjacent to the arm of index `i + r h`, which precedes it in the
cyclic order around the vertex, and the ray
`th (r₀ + r)` is adjacent to the same arm, which follows it. -/
theorem adj_rays (K : Config C) {Φ : ℂ → ℂ} (hΦ : Boettcher K.c Φ) (Z : Dyn D) (hnm : D.nm = K.nm)
    (hν' : D.ν' = K.ν')
    (hB : Z.B = K.B) (hray : Z.ray = eray Φ) (hp : ∀ i, Z.p i o = K.v i) (i : ℤ) {th : ℤ → ℝ}
        (hR : VertexRays K.k K.nm K.ν (K.v i) Φ th) :
    ∃ r₀ : ℤ, ∀ r : ℤ, Adj Z (i + r * D.h) (th (r₀ + r + 1)) ∧ Adj Z (i + r * D.h) (th (r₀ + r))
        := by
  obtain ⟨R, P, hRl⟩ := exists_fan K.two_le K.nm_pos K.v_per K.B_per K.v_step K.B_diff K.B_inj
      K.B_disj K.B_step K.B_lim K.mult K.μ_ne hΦ i hR
  obtain ⟨U, r₀, hUl, hUp, hUR⟩ := P.alternate K.inv
  have hl2 := Real.log_pos one_lt_two
  have hv : ∀ r : ℤ, Z.p (i + r * D.h) o = K.v i := fun r => by rw [p_h, hp]
  have hk0 : (0 : ℤ) < K.k := by exact_mod_cast P.k_pos
  -- the rays in the parameter of `Dyn`
  have hρ : ∀ r, IsLog (K.v i) (rayP Z (th r)) fun s => R r (s * Real.log 2) := fun r => by
    refine ⟨⟨(hRl r).arc.cont.comp (continuous_id.mul continuous_const), (hRl r).arc.bot.comp
        (tendsto_id.atBot_mul_const hl2)⟩, fun s => ?_⟩
    rw [(hRl r).eq, rayP, hray, eray]
    congr 4
    · rw [neg_neg, Real.rpow_def_of_pos two_pos, mul_comm]
    · ring
  have harm : ∀ r : ℤ, armP Z (i + r * D.h) = armPath K.B K.nm i (r * K.ν') := fun r => funext fun
      s => by
    rw [armP, armPath, hB]; simp only [Data.h]; rw [hν', hnm, mul_assoc]
  have hα : ∀ r, IsLog (K.v i) (armP Z (i + r * D.h)) (U r) := fun r => by rw [harm]; exact hUl r
  -- the only arm between two neighbouring rays
  have huniq : ∀ (r m : ℤ) (β : ℝ → ℂ), IsLog (K.v i) (armPath K.B K.nm i m) β → Fan.Pos R β (r₀ +
      r) → β = U r := fun r m β hβ hpos => by
    have e1 : armPath K.B K.nm i (m * K.ν * K.ν') = armPath K.B K.nm i m := P.a_per' (by
      obtain ⟨x, hx⟩ := K.inv; exact ⟨m * x, by linear_combination m * hx⟩)
    have h1 := hUl (m * K.ν)
    rw [e1] at h1
    obtain ⟨n, hn⟩ := h1.unique hβ
    have h2 := P.pos_add (hUR (m * K.ν)) n
    rw [← hn] at h2
    have h3 := P.pos_unique hβ hpos h2
    have h4 : r = m * K.ν + K.k * n := by linarith
    have e2 : armPath K.B K.nm i (r * K.ν') = armPath K.B K.nm i m := by
      rw [← e1]; exact P.a_per' ⟨n * K.ν', by rw [h4]; ring⟩
    have h5 := hUl r
    rw [e2] at h5
    obtain ⟨n', hn'⟩ := h1.unique h5
    have h6 := P.pos_add (hUR (m * K.ν)) n'
    rw [← hn'] at h6
    have h7 := P.pos_unique h5 (hUR r) h6
    have h8 : (K.k : ℤ) * (n' - n) = 0 := by linear_combination h4 - h7
    have h9 : n' = n := by rcases mul_eq_zero.1 h8 with h | h <;> omega
    rw [hn, hn', h9]
  have hno : ∀ (r j : ℤ) (β : ℝ → ℂ), (D.nm : ℤ) ∣ j - (i + r * D.h) → IsLog (K.v i) (armP Z j) β →
      ¬ (Below (R (r₀ + r)) β ∧ Below β (U r)) ∧ ¬ (Below (U r) β ∧ Below β (R (r₀ + r + 1))) :=
          fun r j β hj hβ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, j = i + m * K.nm := by
      obtain ⟨x, hx⟩ := hj.add (dvd_h (D := D) i r)
      exact ⟨x, by rw [← hnm]; linarith⟩
    have hβ' : IsLog (K.v i) (armPath K.B K.nm i m) β := by
      have : armP Z j = armPath K.B K.nm i m := funext fun s => by rw [armP, armPath, hB, hm]
      rwa [this] at hβ
    have hdis : Below β (U r) ∨ Below (U r) β → Dis β (U r) := fun h => by
      by_contra h1
      have h2 := armP_dis Z (i := i) (by rw [hp]; exact hβ) (by rw [hp]; exact hα r) h1
      rw [h2] at h; exact below_irrefl (h.elim id id)
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := h2.trans hβ.arc (hα r).arc (P.R_arc _) (hdis (Or.inl h2)) (P.dis_log (hUl r)
          _).symm (hUR r).2
      rw [huniq r m β hβ' ⟨h1, h3⟩] at h2
      exact below_irrefl h2
    · rintro ⟨h1, h2⟩
      have h3 := (hUR r).1.trans (P.R_arc _) (hα r).arc hβ.arc (P.dis_log (hUl r) _)
          (hdis (Or.inr h1)).symm h1
      rw [huniq r m β hβ' ⟨h3, h2⟩] at h1
      exact below_irrefl h1
  refine ⟨r₀, fun r => ⟨⟨U r, _, by rw [hv]; exact hα r, by rw [hv]; exact hρ _, Or.inl
      ⟨(below_scale hl2).1.2 (hUR r).2, fun j β hj hβ h => ?_⟩⟩,
    ⟨U r, _, by rw [hv]; exact hα r, by rw [hv]; exact hρ _, Or.inr ⟨(below_scale hl2).2.2 (hUR
        r).1, fun j β hj hβ h => ?_⟩⟩⟩⟩
  · rw [hv] at hβ; exact (hno r j β hj hβ).2 ⟨h.1, (below_scale hl2).1.1 h.2⟩
  · rw [hv] at hβ; exact (hno r j β hj hβ).1 ⟨(below_scale hl2).2.1 h.1, h.2⟩

end


/-! ## Lemma 9.3 -/

/--
**The first half of the first sentence of the proof of [Jas26b, Lemma 9.3], literally**: after it
leaves the arm, the lifted path of a pair meets no lifted
arm at the vertex, the one of `D_i` included. (`sectors` needs only that it does not meet the two
neighbouring arms.)
-/
theorem path_off_arms {C : ℝ} {D : Data C} (Y : Dyn D) {i : ℤ} {φ ϑ : ℝ} {u : ℝ → ℍ}
    (hp : Y.IsPair i φ ϑ) (hu : Y.IsEnd i φ ϑ u) {z : ℍ}
    (hz :
      (∃ x ∈ uIcc 0 φ, x ≠ 0 ∧ z = Y.Φ i (pt x sh)) ∨
        (∃ s : ℝ, 0 < s ∧ z = Y.Φ i (pt φ s)) ∨
          Tendsto (fun s : ℝ => Y.Φ i (pt φ s)) (𝓝[>] 0) (𝓝 z) ∨ ∃ d : ℝ, z = u d)
    (r : ℤ) (σ : ℝ) : z ≠ La Y (i + r * D.h) σ :=
  by
  intro h
  have h1 : Y.p i z = Y.B (i + r * D.h) (E σ) := by rw [h, ← p_h Y i r, La_p]
  have hint : ∀ {x s : ℝ}, 0 < s → |x| < 1 → x ≠ 0 → Y.p i z ≠ Y.B i (ee (pt x s)) :=
    fun {x s} hs hx hx0 h2 => by
    rw [h1] at h2
    have hd : ((D.k * D.nm : ℕ) : ℤ) ∣ (i + r * D.h) - i := by
      by_contra hnd; exact Y.B_disj i _ hnd _ _ (ee_ball _) (norm_E σ) h2.symm
    rw [Y.B_congr hd, ← ee_hs] at h2
    obtain ⟨s', rfl⟩ := hs_surj hs
    obtain ⟨-, m, hm⟩ := ir_eq (σ := σ) (σ' := s') Y h2.symm.symm
    have h3 : x = ((-m : ℤ) : ℝ) := by push_cast; linarith
    rw [h3] at hx hx0
    have h4 : |(-m : ℤ)| < 1 := by exact_mod_cast hx
    exact hx0 (by rw [Int.abs_lt_one_iff.1 h4]; simp)
  have hφ : |φ| < 1 / 2 := abs_lt.2 ⟨hp.lo, hp.hi⟩
  rcases hz with ⟨x, hx, hx0, h2⟩ | ⟨s, hs, h2⟩ | h2 | ⟨d, h2⟩
  · refine hint sh_pos ?_ hx0 (by rw [h2, Y.Φ_p])
    have := abs_sub_left_of_mem_uIcc hx
    rw [sub_zero, sub_zero] at this; linarith
  · exact hint hs (by linarith) hp.ne (by rw [h2, Y.Φ_p])
  · -- the landing point lies in no basin
    have h3 :
      Tendsto (fun s : ℝ => Y.B i (ee (pt φ s))) (𝓝[>] 0) (𝓝 (Y.B (i + r * D.h) (E σ))) :=
      by
      rw [← h1]
      exact (((Y.p_cov i).hol.continuous.tendsto z).comp h2).congr fun s => Y.Φ_p i _
    obtain ⟨ρ, hρ, hρ1⟩ := exists_between (norm_E σ)
    have hO : IsOpen (Y.B (i + r * D.h) '' ball 0 ρ) :=
      isOpen_image isOpen_ball ((Y.B_diff _).mono (ball_subset_ball hρ1.le))
        ((Y.B_inj _).mono (ball_subset_ball hρ1.le))
    have h4 : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) (𝓝[>] 0) (𝓝 1) :=
      by
      have : Continuous fun s : ℝ => Real.exp (-(2 * π * s)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨b, hb, h5⟩, h6, hs⟩ :=
      ((h3.eventually (hO.mem_nhds ⟨E σ, by simpa using hρ, rfl⟩)).and
          ((h4.eventually_const_lt hρ1).and self_mem_nhdsWithin)).exists
    have hb1 : ‖b‖ < ρ := by simpa using hb
    have hd : ((D.k * D.nm : ℕ) : ℤ) ∣ (i + r * D.h) - i := by
      by_contra hnd
      exact Y.B_disj i _ hnd _ _ (ee_ball _) (hb1.trans hρ1) h5.symm
    rw [Y.B_congr hd] at h5
    have h7 := Y.B_inj i (by simpa using hb1.trans hρ1) (ee_mem _) h5
    rw [h7, ee_pt hs, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (2 * π * φ * I : ℂ) = ((2 * π * φ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one] at hb1
    linarith
  · rw [h2, hu.lift] at h1; exact ray_ne_B Y ϑ d _ (norm_E σ) h1

section
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-- an external ray that lands at the vertex has a lift that starts at the origin -/
lemma exists_ray_lift {i : ℤ} {ϑ : ℝ} (hl : Tendsto (Y.ray ϑ) atTop (𝓝 (Y.p i o))) :
    ∃ v : ℝ → ℍ, Continuous v ∧ (∀ d, Y.p i (v d) = Y.ray ϑ d) ∧ Tendsto v atTop (𝓝 o) :=
  by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 :
    Tendsto (fun x : ℝ => Y.ray ϑ (-Real.log x / Real.log 2)) (𝓝[>] 0) (𝓝 (Y.p i o)) :=
    hl.comp
      ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hl2)
  have h6 : ContinuousOn (fun x : ℝ => Y.ray ϑ (-Real.log x / Real.log 2)) (Ioi 0) :=
    (Y.ray_cont ϑ).comp_continuousOn
      ((Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)).neg.div_const _)
  obtain ⟨G', k1, k2, k3, k4⟩ :=
    lift_lim (Y.p_cov i).cov h6 (fun x _ => Y.ray_mem _ _) ((Y.p_cov i).maps o) h5 (t := 0)
      (a := o) (by rw [ite_eq_right (lt_irrefl _)])
  refine
    ⟨fun d => G' ((2 : ℝ) ^ (-d)), k1.comp (by fun_prop (disch := norm_num)), fun d => ?_,
      ?_⟩
  · rw [k3 _ (by positivity)]; congr 1
    rw [Real.log_rpow two_pos]; field_simp
  · rw [← k2]
    refine (k1.tendsto 0).comp ?_
    simp only [Real.rpow_def_of_pos two_pos]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot hl2)

/-- the condition `Adj` contains that the ray lands at the vertex -/
lemma Adj.land {i : ℤ} {ϑ : ℝ} (h : Adj Y i ϑ) : Tendsto (Y.ray ϑ) atTop (𝓝 (Y.p i o)) :=
  by
  obtain ⟨-, ρ, -, hρ, -⟩ := h
  have h1 : Tendsto (rayP Y ϑ) atBot (𝓝 (Y.p i o)) :=
    by
    refine
      tendsto_iff_norm_sub_tendsto_zero.2
        ((Real.tendsto_exp_atBot.comp hρ.arc.bot).congr fun s => ?_)
    rw [Function.comp_apply, ← norm_exp, hρ.eq]
  exact
    (h1.comp tendsto_neg_atTop_atBot).congr fun d => by
      rw [Function.comp_apply, rayP, neg_neg]

end

/-- a point of the disk near the circle is not the origin -/
lemma ne_zero_of {C : ℝ} (D : Data C) {u : ℂ} (h : 1 - ‖u‖ ≤ 1 / D.k) : u ≠ 0 := by
  rintro rfl
  have h1 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have h2 : 1 / (D.k : ℝ) ≤ 1 / 2 := by gcongr
  rw [norm_zero] at h; linarith

/-- **[Jas26b, Lemma 9.3(a)]**, without a hypothesis on the sectors -/
theorem lemma_9_3a' {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D),
          ∀ i φ ϑ u,
            Y.IsPair i φ ϑ →
              Y.IsEnd i φ ϑ u →
                ∀ z,
                  Y.OnPath i φ u z →
                    ‖ycay o z - D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o z‖)) :=
  by
  obtain ⟨A, hA, h⟩ := lemma_9_3a hC
  exact ⟨A, hA, fun D Y => h D Y (sectors Y)⟩

/-- **[Jas26b, Lemma 9.3(b)]**: the ray is adjacent to the arm in the plane -/
theorem lemma_9_3b' {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (ϑ : ℝ) (v : ℝ → ℍ),
          Adj Y i ϑ →
            Continuous v →
              (∀ d, Y.p i (v d) = Y.ray ϑ d) →
                Tendsto v atTop (𝓝 o) →
                  ∀ d, ‖ycay o (v d) - D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o (v d)‖)) :=
  by
  obtain ⟨A, hA, h⟩ := lemma_9_3b hC
  exact
    ⟨A, hA, fun D Y i ϑ v ha hv hp hl => h D Y i ϑ v hp hl (inSector_of_adj Y ha hv hp hl)⟩

/--
**[Jas26b, Lemma 9.3(c)], the first statement**: a pair in each basin `D_i`, `i ∈ S`, with a given
vertex, and a point `z i` on its lifted path
-/
theorem lemma_9_3c_pairs {C : ℝ} (hC : 1 ≤ C) :
    ∃ M : ℕ,
      ∀ (D : Data C) (Y : Dyn D) (S : Finset ℤ) (φ ϑ : ℤ → ℝ) (u : ℤ → ℝ → ℍ) (z : ℤ → ℍ)
        (e : ℂ),
        (∀ i ∈ S, ∀ j ∈ S, (D.nm : ℤ) ∣ j - i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i) →
            (∀ i ∈ S,
                Y.IsPair i (φ i) (ϑ i) ∧
                  Y.IsEnd i (φ i) (ϑ i) (u i) ∧ Y.OnPath i (φ i) (u i) (z i)) →
              (∀ i ∈ S, 1 - ‖ycay o (z i)‖ ≤ 1 / D.k) →
                (∀ i ∈ S, ‖ycay o (z i) / ‖ycay o (z i)‖ - e‖ ≤ 1 / D.k) → S.card ≤ M :=
  by
  obtain ⟨A, -, h⟩ := lemma_9_3a' hC
  obtain ⟨M, hM⟩ := lemma_9_3c hC A
  exact
    ⟨M, fun D Y S φ ϑ u z e h1 h2 h3 h4 h5 =>
      hM D S (fun i => ycay o (z i)) e h1 h2
        (fun i hi =>
          ⟨ne_zero_of D (h4 i hi), norm_ycay_lt _ _,
            h D Y i _ _ _ (h3 i hi).1 (h3 i hi).2.1 _ (h3 i hi).2.2⟩)
        h4 h5⟩

/--
**[Jas26b, Lemma 9.3(c)], the second statement**: rays at the vertex of `D_i`, where the ray
number `r` is adjacent to the arm of index `i + r h`, and
a point of depth `d r` on the lift of each; the numbers `r ∈ T` are different modulo `k`. -/
theorem lemma_9_3c_rays {C : ℝ} (hC : 1 ≤ C) :
    ∃ M : ℕ,
      ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (T : Finset ℤ) (ϑ : ℤ → ℝ) (v : ℤ → ℝ → ℍ)
        (d : ℤ → ℝ) (e : ℂ),
        (∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → ¬(D.k : ℤ) ∣ r' - r) →
          (∀ r ∈ T,
              Adj Y (i + r * D.h) (ϑ r) ∧
                Continuous (v r) ∧
                  (∀ d, Y.p i (v r d) = Y.ray (ϑ r) d) ∧ Tendsto (v r) atTop (𝓝 o)) →
            (∀ r ∈ T, 1 - ‖ycay o (v r (d r))‖ ≤ 1 / D.k) →
              (∀ r ∈ T, ‖ycay o (v r (d r)) / ‖ycay o (v r (d r))‖ - e‖ ≤ 1 / D.k) →
                T.card ≤ M :=
  by
  classical
  obtain ⟨A, -, h⟩ := lemma_9_3b' hC
  obtain ⟨M, hM⟩ := lemma_9_3c hC A
  refine ⟨M, fun D Y i T ϑ v d e h1 h2 h3 h4 => ?_⟩
  set F : ℤ → ℤ := fun r => i + r * D.h with hF
  have hinj : InjOn F T := fun r hr r' hr' he =>
    by
    by_contra hne
    exact
      h1 r hr r' hr' hne
        (h_dvd (i := i) (by change _ ∣ F r' - F r; rw [he, sub_self]; exact dvd_zero _))
  have hg : ∀ r ∈ T, Function.invFunOn F T (F r) = r := fun r hr =>
    hinj.leftInvOn_invFunOn hr
  rw [← Finset.card_image_of_injOn hinj]
  refine
    hM D (T.image F)
      (fun j => ycay o (v (Function.invFunOn F T j) (d (Function.invFunOn F T j)))) e ?_ ?_
      ?_ ?_ ?_
  · intro a ha b hb
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 hb
    have := (dvd_h (D := D) i r').sub (dvd_h (D := D) i r)
    convert this using 1; simp only [hF]; ring
  · intro a ha b hb hab hd
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hb
    exact h1 r hr r' hr' (fun he => hab (by rw [he])) (h_dvd hd)
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨a1, a2, a3, a4⟩ := h2 r hr
    simp only [hg r hr]
    exact
      ⟨ne_zero_of D (h3 r hr), norm_ycay_lt _ _,
        h D Y _ _ _ a1 a2 (fun d => by rw [p_h, a3]) a4 _⟩
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    simp only [hg r hr]; exact h3 r hr
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
    simp only [hg r hr]; exact h4 r hr

/-! ## (8.1) -/

section
open MLC.Delay
variable {C : ℝ} {D : Data C} (Y : Dyn D)

lemma iter_zero (m : ℕ) : (f Y.c)^[m] 0 = Y.w m := by
  have := Y.w_zero_iter 0 m; rwa [Y.w_zero, zero_add] at this

/-- `0` has exact period `n = k n₋` -/
lemma isCycle : IsCycle Y.c (D.k * D.nm) 0 0 :=
  by
  have hn := D.n_pos
  have hper : Function.IsPeriodicPt (f Y.c) (D.k * D.nm) 0 :=
    by
    change (f Y.c)^[D.k * D.nm] 0 = 0
    rw [iter_zero, ← zero_add ((D.k * D.nm : ℕ) : ℤ), Y.w_per, Y.w_zero]
  refine ⟨hn, Nat.dvd_antisymm hper.minimalPeriod_dvd ?_, ?_⟩
  · have h1 := Function.iterate_minimalPeriod (f := f Y.c) (x := 0)
    rw [iter_zero] at h1
    by_contra h2
    exact
      Y.w_ne 0 _ (fun h => h2 (by rw [sub_zero] at h; exact_mod_cast h))
        (h1.trans Y.w_zero.symm)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show D.k * D.nm ≠ 0 from hn.ne')
    have h1 : HasDerivAt (f Y.c) 0 0 :=
      by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + Y.c) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).add_const Y.c
      exact this
    have h2 := (((differentiable_f Y.c).iterate m) (f Y.c 0)).hasDerivAt.comp 0 h1
    rw [hm, Function.iterate_succ, h2.deriv, mul_zero]

/-- the coefficient of a Böttcher coordinate at the superattracting point `0`: `A b = 1` -/
lemma lead_mul {c : ℂ} {n : ℕ} (hc : IsCycle c n 0 0) {B : ℂ → ℂ}
    (hd : DifferentiableOn ℂ B (ball 0 1)) (hi : InjOn B (ball 0 1)) (h0 : B 0 = 0)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, (f c)^[n] (B z) = B (z ^ 2)) : lead c n * deriv B 0 = 1 :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set b := deriv B 0
  have hne : b ≠ 0 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h00
  have hd' : HasDerivAt B b 0 := (hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hs : Tendsto (fun z => B z / z) (𝓝[≠] 0) (𝓝 b) :=
    by
    refine (hasDerivAt_iff_tendsto_slope.1 hd').congr fun z => ?_
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ∈ ball (0 : ℂ) 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00))
  have ht : Tendsto B (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hd'.continuousAt.tendsto; rw [h0] at this;
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with z hz h1
      exact hz.1 (hi hz.2 h00 (h1.trans h0.symm))
  have hsq : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz
  have e1 : Tendsto (fun z => (f c)^[n] (B z) / z ^ 2) (𝓝[≠] 0) (𝓝 (lead c n * b ^ 2)) :=
    by
    refine (((lead_lim hc).comp ht).mul (hs.pow 2)).congr' ?_
    filter_upwards [hev, ht.eventually self_mem_nhdsWithin] with z hz h1
    have h2 : B z ≠ 0 := h1
    have := hz.1
    simp only [Function.comp_apply]; field_simp
  have e2 : Tendsto (fun z => (f c)^[n] (B z) / z ^ 2) (𝓝[≠] 0) (𝓝 b) :=
    by
    refine (hs.comp hsq).congr' ?_
    filter_upwards [hev] with z hz
    rw [Function.comp_apply, hF z hz.2]
  have e3 := tendsto_nhds_unique e1 e2
  refine mul_right_cancel₀ hne ?_; rw [one_mul]; linear_combination e3

/--
**The radius of the basin of `MLC/Delay.lean` is `|B_i'(0)|`.** Both coordinates conjugate the
return to `b ↦ b²`, so their derivatives at the
center have the same absolute value; that `B i` is onto the basin is not used. -/
lemma rad_basin (hB : CenterBasins) {j : ℕ} (hj : j < D.k * D.nm) :
    rad (basin Y.c j) (Y.w j) = ‖deriv (Y.B j) 0‖ :=
  by
  have hc := isCycle Y
  obtain ⟨r1, r2, -, r3⟩ := radii hB hc
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF : ∀ z ∈ ball (0 : ℂ) 1, (f Y.c)^[D.k * D.nm] (Y.B 0 z) = Y.B 0 (z ^ 2) :=
    fun z hz => by rw [Y.B_iter _ _ (mem_ball_zero_iff.1 hz), Dyn.cr_n, pow_one, Y.B_per]
  have h1 :=
    congrArg norm (lead_mul hc (Y.B_diff 0) (Y.B_inj 0) (by rw [Y.B_zero, Y.w_zero]) hF)
  rw [norm_mul, norm_one] at h1
  have h2 : rad (basin Y.c 0) 0 = ‖deriv (Y.B 0) 0‖ :=
    by
    have hl : ‖lead Y.c (D.k * D.nm)‖ ≠ 0 := fun h => by
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ hl (r1.trans h1.symm)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.cast_zero, Y.w_zero]; exact h2
  · obtain ⟨r4, -⟩ := r3 j hj0 hj
    rw [iter_zero] at r4
    have hit : ∀ z ∈ ball (0 : ℂ) 1, (f Y.c)^[D.k * D.nm - j] (Y.B j z) = Y.B 0 z :=
      fun z hz =>
      by
      have e : Dyn.cr D j (D.k * D.nm - j) = 0 :=
        by
        rw [Dyn.cr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl h
        rw [Finset.mem_range] at hl
        have h3 : (D.k * D.nm) ∣ j + l := by exact_mod_cast h
        have := Nat.le_of_dvd (by omega) h3
        omega
      rw [Y.B_iter _ _ (mem_ball_zero_iff.1 hz), e, pow_zero, pow_one,
        show (j : ℤ) + (D.k * D.nm - j : ℕ) = 0 + (D.k * D.nm : ℕ) by omega, Y.B_per]
    have hd := ((Y.B_diff j).differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h3 : HasDerivAt (f Y.c)^[D.k * D.nm - j] (dd Y.c (D.k * D.nm) j) (Y.B j 0) := by
      rw [Y.B_zero, dd, iter_zero]; exact (((differentiable_f Y.c).iterate _) _).hasDerivAt
    have h4 : HasDerivAt (Y.B 0) (dd Y.c (D.k * D.nm) j * deriv (Y.B j) 0) 0 :=
      by
      refine (h3.comp 0 hd).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz
      exact (hit z hz).symm
    rw [h2, h4.deriv, norm_mul] at r4
    have hdd : ‖dd Y.c (D.k * D.nm) j‖ ≠ 0 := fun h =>
      by
      have := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Y.B_diff 0) (Y.B_inj 0) h00
      rw [h4.deriv, norm_eq_zero.1 h, zero_mul] at this; exact this rfl
    exact mul_left_cancel₀ hdd r4

/--
**NEW in `MLC/Shorten.lean`, proved here from `Delay.lemma_8_2`: (8.1) of [Jas26b].** The constant
`C₈` depends only on the absolute constants `κ`, `C₁` of
Theorem 2.1 and (2.2); it is chosen before `C`, `p`, the chain and the component. -/
theorem eq81 (hS : Near.Schottky) (hU : CuspUniformization) (hGB : GaussBonnet)
    (hBl : BlaschkeModel) (hB : CenterBasins) (hΩ : OmegaRiemann) (hBm : BoettcherMotion)
    {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 0 < C₁) :
    ∃ C₈ : ℝ,
      0 < C₈ ∧
        ∀ {C : ℝ} {D : Data C} (Y : Dyn D) (p : ℕ),
          2 ≤ p → ∀ (ψ : ℂ → ℂ) (n : ℕ), Chain κ C₁ p ψ n → Y.c = ψ 0 → Eq81 Y C₈ (LL p) :=
  by
  obtain ⟨C₈, hC₈, h⟩ := lemma_8_2 hS hU hGB hBl hB hΩ hBm hκ hC₁
  refine ⟨C₈, hC₈, fun {C D} Y p hp ψ n hch hcY s hs i => ?_⟩
  have hc := isCycle Y
  have hn : n = D.k * D.nm := by rw [← (center_cycle hch.comp).per, ← hcY, hc.per]
  subst hn
  obtain ⟨j, hj, hij⟩ := Dyn.exists_rep D i
  rw [Y.w_congr hij, Y.B_congr hij]
  have hn0 : (0 : ℝ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  have hs0 : 0 < s := by
    have h1 := (LL_facts hp).1
    have h2 : 0 < s / (D.k * D.nm : ℕ) := lt_of_lt_of_le (by nlinarith) hs
    by_contra h3
    exact absurd h2 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) hn0.le))
  obtain ⟨a1, a2⟩ := h p hp ψ _ hch j hj s hs0 hs
  rw [← hcY, iter_zero, rad_basin Y hB hj] at a1 a2
  obtain ⟨φ, H⟩ :=
    hΩ Y.c (orbit_bdd hc) s (Y.w j) (by have := zero_mem_Om hc j s; rwa [iter_zero] at this)
  rw [H.rad_eq] at a1 a2
  exact ⟨φ, H.diff, H.inj, H.image, H.zero, a1, a2⟩

end

/-! ## The results for a configuration at a center -/

/-- the conclusion of [Jas26b, Lemma 9.4], see `Short.Dyn.lemma_9_4` -/
def Lemma94 {C : ℝ} {D : Data C} (Y : Dyn D) (B₀ C₁₁ L : ℝ) : Prop :=
  ∀ (K : ℝ) (τ : ℕ),
    2 ≤ K →
      B₀ * (Real.log (2 * K) + Real.log L) ≤ τ →
        ∀ (φ ϑ d : ℕ → ℝ) (u : ℕ → ℝ → ℍ),
          (∀ i < D.k * D.nm,
              Y.IsPair i (φ i) (ϑ i) ∧
                Y.IsEnd i (φ i) (ϑ i) (u i) ∧
                  ((τ * (D.k * D.nm) : ℕ) : ℝ) ≤ d i ∧
                    ∃ (φ' : ℝ) (r : ℤ) (u' : ℝ → ℍ),
                      2 ^ τ * φ i = φ' + r ∧
                        Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ i) u' ∧
                          Y.len i φ' u' (d i - (τ * (D.k * D.nm) : ℕ)) ≤ ENNReal.ofReal K) →
            ∃ i < D.k * D.nm, dist o (u i (d i)) ≤ Real.log D.k + C₁₁ * (1 + τ + √K)

/-- the conclusion of [Jas26b, Proposition 9.5], see `Short.Dyn.proposition_9_5` -/
def Prop95 {C : ℝ} {D : Data C} (Y : Dyn D) (B₀ C₁₁ C₁₄ L : ℝ) : Prop :=
  ∀ (K : ℝ) (τ : ℕ),
    2 ≤ K →
      τ = ⌈B₀ * (Real.log (2 * K) + Real.log L)⌉₊ →
        ∀ x₁ x₂ : ℝ,
          0 ≤ x₁ →
            (∀ i φ ϑ u d,
                Y.IsPair i φ ϑ →
                  Y.IsEnd i φ ϑ u →
                    (D.k * D.nm : ℕ) * x₁ ≤ d →
                      d ≤ (D.k * D.nm : ℕ) * x₂ → Y.len i φ u d ≤ ENNReal.ofReal K) →
              ∀ i φ ϑ u d,
                Y.IsPair i φ ϑ →
                  Y.IsEnd i φ ϑ u →
                    d ≤ (D.k * D.nm : ℕ) * x₂ →
                      ((D.k * D.nm : ℕ) * (x₁ + τ + 1) ≤ d →
                          dist o (u d) ≤
                              Real.log D.k + C₁₁ * (1 + τ + √K) + C₁₄ * Real.log (2 * D.k) ∧
                            (((D.k * D.nm : ℕ) : ℤ) ∣ i - 1 →
                              dist o (u d) ≤ Real.log D.k + C₁₁ * (1 + τ + √K))) ∧
                        ((D.k * D.nm : ℕ) * (x₁ + 2 * τ + 1) ≤ d →
                          Y.len i φ u d ≤ ENNReal.ofReal (C₁₄ * (L + √K)))

section
variable {C : ℝ}

/-- **[Jas26b, Lemma 9.3] at the center of a satellite component.** For the `Dyn` of
`Config.exists_shortDyn`: `Sectors` holds, and for the external rays
`th r` that land at the vertex `v i` there is a numbering in which the ray `th (r₀ + r + 1)`
follows the arm of index `i + r h` and `th (r₀ + r)` precedes it, both
adjacent to it. The lifts of all these rays from `0` exist and satisfy (9.1), with either adjacent
arm, and of `k` points, one on each lift, at most `M` with
`1 - |u| ≤ 1/k` have their direction within `1/k` of a given point. `A` and `M` depend only on
`C`. -/
theorem lemma_9_3_center (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hC : 1 ≤ C) :
    ∃ (C' A : ℝ) (M : ℕ), C ≤ C' ∧ 1 ≤ A ∧ ∀ (K : Config C) (Φ : ℂ → ℂ), Boettcher K.c Φ →
        ∃ (D : Data C') (Z : Dyn D), D.k = K.k ∧ D.nm = K.nm ∧ D.ν = K.ν ∧
      D.ν' = K.ν' ∧ Z.c = K.c ∧ Z.w = K.w ∧ Z.B = K.B ∧ Z.ray = eray Φ ∧ (∀ i, Z.p i o =
          K.v i) ∧ Z.Sectors ∧
      (∀ i φ ϑ u, Z.IsPair i φ ϑ → Z.IsEnd i φ ϑ u → ∀ z, Z.OnPath i φ u z → ‖ycay o z -
          D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o z‖))) ∧
      ∀ (i : ℤ) (th : ℤ → ℝ), VertexRays K.k K.nm K.ν (K.v i) Φ th → ∃ r₀ : ℤ,
        (∀ r : ℤ, Adj Z (i + r * D.h) (th (r₀ + r + 1)) ∧ Adj Z (i + r * D.h) (th (r₀ + r))) ∧
        ∃ v : ℤ → ℝ → ℍ, (∀ r, Continuous (v r) ∧ (∀ d, Z.p i (v r d) = Z.ray (th (r₀ + r
            + 1)) d) ∧ Tendsto (v r) atTop (𝓝 o)) ∧
          (∀ r d, ‖ycay o (v r d) - D.η (i + r * D.h)‖ ≤ A * (1 / D.k + (1 - ‖ycay o (v r d)‖)) ∧
            ‖ycay o (v r d) - D.η (i + (r + 1) * D.h)‖ ≤ A * (1 / D.k + (1 - ‖ycay o (v r d)‖))) ∧
          ∀ (T : Finset ℤ) (d : ℤ → ℝ) (e : ℂ), (∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → ¬ (D.k : ℤ)
              ∣ r' - r) → (∀ r ∈ T, 1 - ‖ycay o (v r (d r))‖ ≤ 1 / D.k) →
            (∀ r ∈ T, ‖ycay o (v r (d r)) / ‖ycay o (v r (d r))‖ - e‖ ≤ 1 / D.k) → T.card ≤ M := by
  obtain ⟨C', hCC, h⟩ := Config.exists_shortDyn hU hU' hGB hC
  have hC' := hC.trans hCC
  obtain ⟨A₁, hA₁, ha⟩ := lemma_9_3a' hC'
  obtain ⟨A₂, -, hb⟩ := lemma_9_3b' hC'
  obtain ⟨M, hc⟩ := lemma_9_3c_rays hC'
  refine ⟨C', max A₁ A₂, M, hCC, hA₁.trans (le_max_left _ _), fun K Φ hΦ => ?_⟩
  obtain ⟨D, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h K Φ hΦ
  have hpos : ∀ z : ℍ, 0 ≤ 1 / (D.k : ℝ) + (1 - ‖ycay o z‖) := fun z => add_nonneg (by
      have := D.k_pos; positivity) (by linarith [norm_ycay_lt o z])
  refine ⟨D, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, sectors Z, fun i φ ϑ u g1 g2 z g3 =>
    (ha D Z i φ ϑ u g1 g2 z g3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (hpos z)), fun i th hR => ?_⟩
  obtain ⟨r₀, hr⟩ := adj_rays K hΦ Z h2 h4 h7 h8 h9 i hR
  have hl : ∀ r : ℤ, ∃ v : ℝ → ℍ, Continuous v ∧ (∀ d, Z.p i (v d) = Z.ray (th (r₀ + r +
      1)) d) ∧ Tendsto v atTop (𝓝 o) := fun r =>
    exists_ray_lift Z (by have := (hr r).1.land; rwa [p_h] at this)
  choose v v1 v2 v3 using hl
  refine ⟨r₀, hr, v, fun r => ⟨v1 r, v2 r, v3 r⟩, fun r d => ⟨?_, ?_⟩, fun T d e g1 g2 g3 =>
    hc D Z i T (fun r => th (r₀ + r + 1)) v d e g1 (fun r _ => ⟨(hr r).1, v1 r, v2 r, v3 r⟩) g2 g3⟩
  · exact (hb D Z _ _ _ (hr r).1 (v1 r) (fun d => by rw [p_h, v2]) (v3 r)
      d).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos _))
  · refine (hb D Z _ _ _ (hr (r + 1)).2 (v1 r) (fun d => by rw [p_h, v2, add_assoc]) (v3 r) d).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos _))

/--
**[Jas26b, Section 9] at the center of a satellite component in a chain**: `Sectors`, (8.1), Lemma
9.4 and Proposition 9.5 hold for the `Dyn` of
`Config.exists_shortDyn`, with `L = LL p = log (10 p)`. The constants are chosen before `p`, the
chain, the component, `k` and `n₋`.
-/
theorem section_9_center (hS : Near.Schottky) (hU : CuspUniformization)
    (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) (hBl : Delay.BlaschkeModel)
    (hB : Delay.CenterBasins) (hΩ : Delay.OmegaRiemann) (hBm : Delay.BoettcherMotion)
    {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 0 < C₁) (hC : 1 ≤ C) :
    ∃ C' C₈ B₀ C₁₁ B₀' C₁₁' C₁₄ : ℝ,
      C ≤ C' ∧
        0 < C₈ ∧
          (2 ≤ B₀ ∧ 0 < C₁₁) ∧
            (2 ≤ B₀' ∧ 0 < C₁₁' ∧ 0 < C₁₄) ∧
              ∀ (K : Config C) (Φ : ℂ → ℂ),
                Boettcher K.c Φ →
                  ∃ (D : Data C') (Z : Dyn D),
                    D.k = K.k ∧
                      D.nm = K.nm ∧
                        D.ν = K.ν ∧
                          D.ν' = K.ν' ∧
                            Z.c = K.c ∧
                              Z.w = K.w ∧
                                Z.B = K.B ∧
                                  Z.ray = eray Φ ∧
                                    (∀ i, Z.p i o = K.v i) ∧
                                      Z.Sectors ∧
                                        ∀ (p : ℕ) (ψ : ℂ → ℂ) (n : ℕ),
                                          2 ≤ p →
                                            Delay.Chain κ C₁ p ψ n →
                                              K.c = ψ 0 →
                                                K.k ≤ p →
                                                  Eq81 Z C₈ (Delay.LL p) ∧
                                                    Lemma94 Z B₀ C₁₁ (Delay.LL p) ∧
                                                      Prop95 Z B₀' C₁₁' C₁₄ (Delay.LL p) :=
  by
  obtain ⟨C', hCC, h⟩ := Config.exists_shortDyn hU hU' hGB hC
  have hC' := hC.trans hCC
  obtain ⟨C₈, hC₈, h81⟩ := eq81 hS hU hGB hBl hB hΩ hBm hκ hC₁
  obtain ⟨B₀, C₁₁, hB₀, hC₁₁, h94⟩ := Dyn.lemma_9_4 hS hGB hC' hC₈
  obtain ⟨B₀', C₁₁', C₁₄, hB₀', hC₁₁', hC₁₄, h95⟩ := Dyn.proposition_9_5 hS hGB hC' hC₈
  refine
    ⟨C', C₈, B₀, C₁₁, B₀', C₁₁', C₁₄, hCC, hC₈, ⟨hB₀, hC₁₁⟩, ⟨hB₀', hC₁₁', hC₁₄⟩,
      fun K Φ hΦ => ?_⟩
  obtain ⟨D, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h K Φ hΦ
  refine
    ⟨D, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, sectors Z, fun p ψ n hp hch hc hkp => ?_⟩
  have e := h81 Z p hp ψ n hch (h5.trans hc)
  have hL : Real.log (10 * D.k) ≤ Delay.LL p :=
    by
    have hk := D.k_pos
    rw [h1] at hk ⊢
    exact
      Real.log_le_log (by positivity)
        (by
          have : (K.k : ℝ) ≤ p := by exact_mod_cast hkp
          linarith)
  exact ⟨e, h94 D Z _ (sectors Z) e hL, h95 D Z _ (sectors Z) e hL⟩

end
end MLC.Sect

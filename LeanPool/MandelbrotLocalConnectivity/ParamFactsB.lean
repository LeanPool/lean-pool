/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulusReturns
public import LeanPool.MandelbrotLocalConnectivity.ParamFacts
public import LeanPool.MandelbrotLocalConnectivity.Centers

/-! # Further steps of the preprints proved from the cited sources

Hypotheses of the top theorem that are replaced here by theorems.
* `ext_of_boe`, `motion_of_boe`: `Centers.Ext Y` and `Delay.BoettcherMotion` from `RecordWire.Boe
  Y`, with no other hypothesis: normalization at `∞` (`boe_norm`) and surjectivity (`boe_surj`)
  are proved.
* `qcDisk`: `Centers.QcDisk` from `Mori` (Mori's theorem for maps that fix `0`), by Möbius maps.
* `wakeCycle`: `Annul.WakeCycle` from `Mil00b`, `Mil00bOrbit` and `SatTuning` [Jas26b, proof of
  Proposition 3.1(b)].
* `centerConj`: `ArmTen.CenterConj` from `Centers.CenterCoord`, `Annul.DiskChoice` and
  `Prim.SmallJuliaSets`; `small_eq`: the small filled Julia set at a center is the closed
  immediate basin.
* `hasCharts`: `Centers.HasCharts`, that is, the joint continuity of the closed basins [Jas26b,
  proof of Lemma 5.1(b)], from `HasCharts₀`, `Centers.MotionExt` and `Centers.QcDisk`.
`Delay.CenterBasins` follows from `Centers.CenterCoord` by `Centers.CenterCoord.basins`.

New hypotheses, all ACCEPTED: `Mori`, `Mil00bOrbit`, `HasCharts₀`. -/

@[expose] public section

section
open Set Filter Topology Metric Complex

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Delay MLC.RecordWire MLC.Centers

/-! ### The Böttcher coordinate at infinity: `Centers.Ext Y` from `RecordWire.Boe Y` -/

/--
`Y w c / w → 1` at `∞`, for every `c`: `Y w / w` has a limit `l ≠ 0`, and `l = l²` by the
functional equation. (`ArmWire.boe_boettcher` is the case `c ∈ M`.)
-/
theorem boe_norm {Y : ℂ → ℂ → ℂ} (hY : Boe Y) (c : ℂ) :
    Tendsto (fun w => Y w c / w) (Bornology.cobounded ℂ) (𝓝 1) :=
  by
  obtain ⟨r, hr, hg⟩ : ∃ r : ℝ, 1 ≤ r ∧ ∀ {w : ℂ}, r < ‖w‖ → Gr c 0 < Real.log ‖w‖ :=
    ⟨Real.exp (Gr c 0), Real.one_le_exp (Gr_nonneg c 0), fun hw => by
      rwa [Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hw)]⟩
  have hd : ∀ w : ℂ, r < ‖w‖ → DifferentiableAt ℂ (fun w => Y w c) w := fun w hw =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, c))
        (hY.an w c (hr.trans_lt hw) (hg hw))
        (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hc := norm_nonneg c
  have hdist : ∀ z, |Lp z - Gr c z| ≤ Real.log (1 + ‖c‖) := fun z =>
    by
    have := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
    simpa [Real.dist_eq] using this
  have hup :
    ∀ w : ℂ, r < ‖w‖ → max 1 ‖Y w c‖ ≤ (1 + ‖c‖) * ‖w‖ ∧ ‖w‖ ≤ (1 + ‖c‖) * max 1 ‖Y w c‖ :=
    fun w hw => by
    have hw1 : 1 < ‖w‖ := hr.trans_lt hw
    have h1 := abs_le.1 (hdist (Y w c))
    rw [hY.gr w c hw1 (hg hw), Lp] at h1
    have hm : 0 < max 1 ‖Y w c‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    constructor
    · rw [← Real.log_le_log_iff hm (by positivity),
        Real.log_mul (by positivity) (by positivity)];
      linarith
    · rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)];
      linarith
        -- the limit at `∞`
  have hlim : ∃ l : ℂ, Tendsto (fun w => Y w c / w) (Bornology.cobounded ℂ) (𝓝 l) :=
    by
    have h1 :
      Tendsto (fun u : ℂ => Y u⁻¹ c * u) (𝓝[≠] 0)
        (𝓝 (limUnder (𝓝[≠] 0) fun u : ℂ => Y u⁻¹ c * u)) :=
      by
      have hev : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 ∧ r < ‖u⁻¹‖ :=
        by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.2 (one_pos.trans_le hr)))] with
          u hu hu'
        have hu0 : u ≠ 0 := hu
        refine ⟨hu0, ?_⟩
        rw [norm_inv];
        exact
          (lt_inv_comm₀ (norm_pos_iff.2 hu0) (one_pos.trans_le hr)).1
            (mem_ball_zero_iff.1 hu')
      refine
        Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
          (hev.mono fun u hu => ?_) ⟨1 + ‖c‖, ?_⟩
      · exact
          (DifferentiableAt.comp u (hd _ hu.2) (differentiableAt_inv hu.1)).mul
            differentiableAt_id
      · refine eventually_map.2 (hev.mono fun u hu => ?_)
        rw [mul_zero, sub_zero, norm_mul]
        have h2 := (le_max_right _ _).trans (hup _ hu.2).1
        have h3 := norm_pos_iff.2 hu.1
        calc
          _ ≤ (1 + ‖c‖) * ‖u⁻¹‖ * ‖u‖ := by gcongr
          _ = _ := by rw [norm_inv]; field_simp
    refine
      ⟨_,
        (h1.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded, ?_⟩)).congr fun w => by
          simp [div_eq_mul_inv]⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw using
      inv_ne_zero (norm_pos_iff.1 hw)
  obtain ⟨l, hl⟩ := hlim
  have hbig := fun x : ℝ => (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop x
  have hl0 : l ≠ 0 :=
    by
    have h1 : 1 / (1 + ‖c‖) ≤ ‖l‖ :=
      by
      refine ge_of_tendsto hl.norm ?_
      filter_upwards [hbig r, hbig (1 + ‖c‖)] with w h1 h2
      obtain ⟨-, h3⟩ := hup w h1
      have h4 : 1 ≤ ‖Y w c‖ := by
        by_contra! h5
        rw [max_eq_left h5.le, mul_one] at h3; linarith
      rw [max_eq_right h4] at h3
      rw [norm_div, div_le_div_iff₀ (by positivity) (by linarith)]; linarith
    have h2 : 0 < 1 / (1 + ‖c‖) := by positivity
    exact norm_pos_iff.1 (h2.trans_le h1)
  have hsq : Tendsto (fun w : ℂ => w ^ 2) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_pow];
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have h1 :
    Tendsto (fun w : ℂ => (Y w c / w) ^ 2 + c * (w⁻¹) ^ 2) (Bornology.cobounded ℂ)
      (𝓝 (l ^ 2 + c * 0 ^ 2)) :=
    (hl.pow 2).add ((tendsto_inv₀_cobounded.pow 2).const_mul c)
  have h2 :=
    tendsto_nhds_unique (hl.comp hsq)
      (h1.congr'
        (by
          filter_upwards [hbig r] with w hw
          have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
          rw [Function.comp_apply, ← hY.dyn w c (hr.trans_lt hw) (hg hw), MLC.f];
          field_simp))
  have h3 : l * (l - 1) = 0 := by linear_combination -h2
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hl0)] at hl
  exact hl

lemma Lp_near (c z : ℂ) : |Lp z - Gr c z| ≤ Real.log (1 + ‖c‖) := by
  have := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simpa [Real.dist_eq] using this

/-- the maximum principle for `G_c` -/
lemma Gr_max {c : ℂ} {D : Set ℂ} (hD : Bornology.IsBounded D) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ z ∈ frontier D, Gr c z ≤ m) {z : ℂ} (hz : z ∈ closure D) : Gr c z ≤ m :=
  by
  set L := Real.log (1 + ‖c‖)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [norm_nonneg c])
  have key : ∀ j : ℕ, 2 ^ j * Gr c z ≤ 2 ^ j * m + 2 * L := fun j =>
    by
    have h0 : 0 ≤ 2 ^ j * m + L := by positivity
    have h1 : ‖(f c)^[j] z‖ ≤ Real.exp (2 ^ j * m + L) :=
      by
      refine
        Complex.norm_le_of_forall_mem_frontier_norm_le hD
          ((FinOrb.differentiable_f c).iterate j).diffContOnCl (fun w hw => ?_) hz
      have h2 := (abs_le.1 (Lp_near c ((f c)^[j] w))).2
      rw [Gr_iter] at h2
      have h3 : (2 : ℝ) ^ j * Gr c w ≤ 2 ^ j * m := by have := h w hw; gcongr
      have h4 : ‖(f c)^[j] w‖ ≤ Real.exp (Lp ((f c)^[j] w)) := by
        rw [Lp, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))];
        exact le_max_right _ _
      exact h4.trans (Real.exp_le_exp.2 (by linarith))
    have h5 : Lp ((f c)^[j] z) ≤ 2 ^ j * m + L :=
      by
      rw [Lp, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
      exact max_le (Real.one_le_exp h0) h1
    have h6 := (abs_le.1 (Lp_near c ((f c)^[j] z))).1
    rw [Gr_iter] at h6
    linarith
  by_contra! hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * L / (Gr c z - m)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hj
  have := key j; nlinarith

/--
**Every point above the critical point has a Böttcher coordinate.** The image of `Y(·, c)` is open
and relatively closed in `{G_c > G_c(0)}` and contains a neighborhood of `∞`; a bounded open rest
would contradict the
maximum principle for `G_c`. -/
theorem boe_surj {Y : ℂ → ℂ → ℂ} (hY : Boe Y) (c z : ℂ) (hz : Gr c 0 < Gr c z) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ Gr c 0 < Real.log ‖w‖ ∧ Y w c = z :=
  by
  set D : Set ℂ := {w | 1 < ‖w‖ ∧ Gr c 0 < Real.log ‖w‖}
  have hDe : D = {w | Real.exp (Gr c 0) < ‖w‖} :=
    by
    ext w; constructor
    · rintro ⟨h1, h2⟩; exact (Real.lt_log_iff_exp_lt (one_pos.trans h1)).1 h2
    · intro h
      have h1 : Real.exp (Gr c 0) < ‖w‖ := h
      exact
        ⟨(Real.one_le_exp (Gr_nonneg c 0)).trans_lt h1,
          (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h1)).2 h1⟩
  have hDo : IsOpen D := by rw [hDe]; exact isOpen_lt continuous_const continuous_norm
  have hd : DifferentiableOn ℂ (fun w => Y w c) D := fun w hw =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, c))
        (hY.an w c hw.1 hw.2)
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  have hi : InjOn (fun w => Y w c) D := fun w hw w' hw' h =>
    hY.inj w w' c hw.1 hw.2 hw'.1 hw'.2 h
  set A := (fun w => Y w c) '' D
  set Ω : Set ℂ := {z | Gr c 0 < Gr c z}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (Gr_continuous c)
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    have h1 : AnalyticAt ℂ (fun w => Y w c) w := hd.analyticAt (hDo.mem_nhds hw)
    have h2 := h1.hasStrictDerivAt.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn hDo hd hi hw)
    rw [← h2]; exact image_mem_map (hDo.mem_nhds hw)
  have hAc : ∀ z ∈ Ω, z ∈ closure A → z ∈ A := fun z hz hcl =>
    by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    choose w hw hwu using hu
    have h1 : Tendsto (fun k => ‖w k‖) atTop (𝓝 (Real.exp (Gr c z))) :=
      by
      refine
        ((Real.continuous_exp.comp (Gr_continuous c)).continuousAt.tendsto.comp hlim).congr
          fun k => ?_
      simp only [Function.comp_apply]
      rw [← hwu k, hY.gr _ _ (hw k).1 (hw k).2, Real.exp_log (by linarith [(hw k).1])]
    obtain ⟨b, hb⟩ := (isBounded_range_of_tendsto _ h1).exists_norm_le
    obtain ⟨w₀, -, φ, hφ, h2⟩ :=
      tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := b)) (x := w)
        (fun k => by rw [mem_closedBall_zero_iff]; simpa using hb _ ⟨k, rfl⟩)
    have h3 : ‖w₀‖ = Real.exp (Gr c z) :=
      tendsto_nhds_unique h2.norm (h1.comp hφ.tendsto_atTop)
    have h4 : w₀ ∈ D := by rw [hDe, mem_ofPred_eq, h3]; exact Real.exp_lt_exp.2 hz
    refine
      ⟨w₀, h4,
        tendsto_nhds_unique
          (((hd.differentiableAt (hDo.mem_nhds h4)).continuousAt.tendsto.comp h2).congr
            fun k => hwu _)
          (hlim.comp hφ.tendsto_atTop)⟩
  have hAΩ : A ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    change Gr c 0 < Gr c (Y w c)
    rw [hY.gr _ _ hw.1 hw.2]
    exact hw.2
  -- a neighborhood of infinity
  set r := Real.exp (Gr c 0 + Real.log (1 + ‖c‖))
  have hfar : (closedBall (0 : ℂ) r)ᶜ ⊆ A :=
    by
    have h1 : (closedBall (0 : ℂ) r)ᶜ ⊆ Ω := fun z hz =>
      by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      have h2 := (abs_le.1 (Lp_near c z)).2
      have h3 : Real.log ‖z‖ ≤ Lp z :=
        Real.log_le_log ((Real.exp_pos _).trans hz) (le_max_right _ _)
      have h4 := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hz)).2 hz
      change Gr c 0 < Gr c z; linarith
    have h2 : IsPreconnected (closedBall (0 : ℂ) r)ᶜ :=
      (Pseudo.conn_ext (Real.exp_pos _)).isPreconnected
    have h3 :=
      isPreconnected_iff_subset_of_disjoint.1 h2 A (closure A)ᶜ hAo
        isClosed_closure.isOpen_compl
        (fun z hz => by
          by_cases h : z ∈ closure A
          · exact Or.inl (hAc z (h1 hz) h)
          · exact Or.inr h)
        (by
          ext z
          simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
          rintro ⟨-, h4, h5⟩
          exact h5 (subset_closure h4))
    refine h3.resolve_right fun h4 => ?_
    have h5 := boe_norm hY c
    have h6 : Tendsto (fun w => ‖Y w c‖) (Bornology.cobounded ℂ) atTop :=
      by
      have := h5.norm.pos_mul_atTop (by simp) (tendsto_norm_cobounded_atTop (E := ℂ))
      refine this.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw
      rw [norm_div, div_mul_cancel₀ _ hw.ne']
    obtain ⟨w, h7, h8⟩ :=
      ((h6.eventually_gt_atTop r).and
          (tendsto_norm_cobounded_atTop.eventually_gt_atTop (Real.exp (Gr c 0)))).exists
    have h9 : Y w c ∈ A := ⟨w, by rw [hDe]; exact h8, rfl⟩
    exact
      h4 (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact h7)
        (subset_closure h9)
  suffices h : z ∈ A by obtain ⟨w, hw, h⟩ := h; exact ⟨w, hw.1, hw.2, h⟩
  by_contra hcon
  set E := Ω ∩ (closure A)ᶜ
  have hzE : z ∈ E := ⟨hz, fun h => hcon (hAc z hz h)⟩
  have hEb : Bornology.IsBounded E :=
    isBounded_closedBall.subset fun x hx => by
      by_contra h
      exact hx.2 (subset_closure (hfar h))
  have hEo : IsOpen E := hΩ.inter isClosed_closure.isOpen_compl
  have h1 :=
    Gr_max (c := c) hEb (Gr_nonneg c 0)
      (fun x hx => by
        by_contra! hx1
        have hxE : x ∉ E := by rw [hEo.frontier_eq] at hx; exact hx.2
        have hxA : x ∈ A := hAc x hx1 (by by_contra h; exact hxE ⟨hx1, h⟩)
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hx) A hAo hxA
        exact hy2.2 (subset_closure hy1))
      (subset_closure hzE)
  exact absurd hz (not_lt.2 h1)

/-- **`Centers.Ext Y` is a consequence of `RecordWire.Boe Y`.** -/
theorem ext_of_boe {Y : ℂ → ℂ → ℂ} (h : Boe Y) : Centers.Ext Y where
  diff w c h1 h2 := (h.an w c h1 h2).differentiableAt.comp c (f := fun c => (w, c)) (by fun_prop)
  diffw w c h1 h2 := (h.an w c h1 h2).differentiableAt.comp w (f := fun w => (w, c)) (by fun_prop)
  gr := h.gr
  dyn := h.dyn
  inj := h.inj
  surj c z hz := let ⟨w, h1, _, h3⟩ := boe_surj h c z hz; ⟨w, h1, h3⟩
  norm := boe_norm h
  cont := fun p hp => (h.an p.1 p.2 hp.1 hp.2).continuousAt.continuousWithinAt

/-- **`Delay.BoettcherMotion` is a consequence of `RecordWire.Boe Y`.** -/
theorem motion_of_boe {Y : ℂ → ℂ → ℂ} (h : Boe Y) : Delay.BoettcherMotion :=
  ⟨Y, fun w hw c hc => ⟨(ext_of_boe h).diff w c hw hc, h.gr w c hw hc⟩, fun c z hz => by
    obtain ⟨w, h1, h2, rfl⟩ := boe_surj h c z hz
    exact ⟨w, h1, (h.gr w c h1 h2).symm, rfl⟩⟩

/-! ### Mori's theorem -/

/-- ACCEPTED, **Mori's theorem**: a `K`-quasiconformal map `g` of the unit disk onto itself with
`g(0) = 0` satisfies `|g(a) - g(b)| ≤ 16 |a - b|^(1/K)`, also for the extension to the closed disk
[Lehto-Virtanen,
Theorem II.3.2]; [Ahlfors, *Lectures*, Section III.C]. Here `K = 3` and `g = Ψ'⁻¹ ∘ h ∘ Ψ` for a
`3`-quasiconformal map `h` of the plane and conformal maps `Ψ`, `Ψ'` of the disk onto Jordan
domains (conformal invariance of
the dilatation). -/
def Mori : Prop := ∀ h : ℂ ≃ₜ ℂ, Qc 3 h → ∀ Ψ Ψ' : ℂ → ℂ, JordanChart Ψ → JordanChart Ψ' → h '' (Ψ
    '' closedBall 0 1) = Ψ' '' closedBall 0 1 → h (Ψ 0) = Ψ' 0 →
  ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ∀ a' ∈ closedBall (0 : ℂ) 1,
      ∀ b' ∈ closedBall (0 : ℂ) 1,
    h (Ψ a) = Ψ' a' → h (Ψ b) = Ψ' b' → ‖a' - b'‖ ≤ 16 * ‖a - b‖ ^ (1 / 3 : ℝ)

end MLC.ParamFacts
end

section
open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo MLC.Quad MLC.SatRoot MLC.SatFam MLC.RecordWire
open MLC.Crossing (rayG cut ExtMap)
open MLC.ArcOrder (VertexRays)

/-! ### The continued cycle: `Annul.WakeCycle` -/

/--
**The repelling orbit over the wake** [Mil00b]. PROVED where used (`MilS.Itf.mil_orbit`), in the
style of `Mil00b`: for a satellite portrait `P` with orbit period `p`, whose parabolic parameter
is `c` with the parabolic orbit of `z`:
* every `c'` in the wake `W_P` has a repelling orbit of period `p` with portrait `P` [Theorem
  1.2]; the portrait is the list of the sets of angles of the dynamic rays that land at the points
  of the orbit, and it is
  compared here only for `c' ∈ M`, where all rays are defined;
* "For any parameter value `c` in the wake `W_P`, let `O(c)` be the repelling orbit for `f_c`
  which has period `p` and portrait `P`. Clearly this orbit `O(c)` varies holomorphically with the
  parameter value `c`" [Section 9,
  after Theorem 9.1]; `x` is the point of the orbit at which the rays land that land at `z` for
  the parameter `c`;
* "As `c` tends to the root point `r_P`, the two orbits `O(c)` and `O⋆(c)` converge towards a
  common parabolic orbit of portrait `P`" [Corollary 9.2]. Only convergence to some point of the
  orbit of `z` is assumed.
-/
def Mil00bOrbit (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop :=
  ∀ {c z : ℂ} {p q a : ℕ} {t t' : ℝ},
    SatPar c p q z a →
      CharArc R c z t t' →
        ∃ x : ℂ → ℂ,
          DifferentiableOn ℂ x (WP Φ t t' c) ∧
            (∃ i, Tendsto x (𝓝[WP Φ t t' c] c) (𝓝 ((f c)^[i] z))) ∧
              ∀ c' ∈ WP Φ t t' c,
                (∃ m, IsCycle c' p (x c') m ∧ 1 < ‖m‖) ∧
                  (c' ∈ M →
                    ∀ j θ, Lands R c' θ ((f c')^[j] (x c')) ↔ Lands R c θ ((f c)^[j] z))

/-- `exists_par`, with the agreement of the two charts -/
lemma exists_par' (hU : Cusp.Uniformization) (hS : Near.Schottky) (hDH : Quad.Charts)
    {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (h : MultChart p ψ) {ξ r : ℂ} (h1 : ‖ξ‖ = 1) (h2 : ξ ≠ 1)
    (hr : Tendsto ψ (𝓝[ball 0 1] ξ) (𝓝 r)) :
    ∃ Ψ, Par p ξ r ψ Ψ ∧ ∀ᶠ l in 𝓝[ball 0 1] ξ, Ψ l = ψ l :=
  by
  have hδ : 0 < ‖ξ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  obtain ⟨ρ, hρ⟩ :=
    exists_rad_nine (Crit.prop26 hU) (Crit.cor42 hU hS) (Crit.prop44 hU hS) (Crit.prop51 hU)
      (Crit.prop52 hU) _ hδ
  obtain ⟨Ψ, h3, h4⟩ := (prop_9_2 hDH hρ p h1 le_rfl).2.2.2.2 ψ h
  have hξ : ξ ∈ ball ξ ρ := mem_ball_self hρ.pos
  have han : AnalyticAt ℂ Ψ ξ := h3.diff.analyticAt (isOpen_ball.mem_nhds hξ)
  have hag : ∀ᶠ l in 𝓝[ball 0 1] ξ, Ψ l = ψ l := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hξ)] with
      l a b using h4 ⟨a, b⟩
  refine
    ⟨Ψ,
      ⟨?_, han, Koebe.deriv_ne_zero_of_injOn isOpen_ball h3.diff h3.inj hξ,
        good_of_frequently han h2 ?_⟩,
      hag⟩
  · have : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff, h1]
    exact
      tendsto_nhds_unique
        ((han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hag) hr
  · refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hξ)] with y hy
    obtain ⟨B, hB⟩ := h3.mult y hy
    have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩

lemma cardioid_inj {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : Chart.cardioid x = Chart.cardioid y) : x = y :=
  by
  have h1 : (x - y) * (2 - x - y) = 0 := by simp only [Chart.cardioid] at h; linear_combination 4
      * h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have a := (Complex.abs_re_le_norm x).trans hx;
    have b := (Complex.abs_re_le_norm y).trans hy
    have e1 := congrArg Complex.re h2
    simp only [sub_re, zero_re, re_ofNat] at e1
    have hx1 : x.re = 1 := by linarith [(abs_le.1 a).2, (abs_le.1 b).2]
    have hy1 : y.re = 1 := by linarith [(abs_le.1 a).2, (abs_le.1 b).2]
    have im0 : ∀ {u : ℂ}, ‖u‖ ≤ 1 → u.re = 1 → u.im = 0 := fun {u} hu h =>
      by
      have h3 := Complex.sq_norm u
      rw [normSq_apply, h] at h3
      have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      nlinarith [mul_self_nonneg u.im]
    exact Complex.ext (by rw [hx1, hy1]) (by rw [im0 hx hx1, im0 hy hy1])

section
variable (H : HybHol) {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R)
  (S : SatTuning T rot R) (F : SizeFacts T)
include H hR S F

/--
parameters of `T.main w` near a boundary point have their multiplier near the internal angle of
this point
-/
lemma chart_inv [T.Quarter] {w : List T.P} (hw : ∀ j ∈ w, T.satellite j) {χ : ℂ → ℂ}
    (h1 : ∀ l ∈ ball (0 : ℂ) 1, χ l ∈ T.main w ∧ ∃ ζ, IsCycle (χ l) (T.wordPeriod w) ζ l)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) {y : M} (hy : (y : ℂ) = Chart.cardioid ξ) {s : Set ℂ}
    (hs : s ∈ 𝓝 ξ) :
    ∀ᶠ c in 𝓝 ((T.comp w y : M) : ℂ), ∀ l ∈ ball (0 : ℂ) 1, χ l = c → l ∈ s := by
  classical
  obtain ⟨ψ₀, -, h0⟩ := F.mult w
  let g : closedBall (0 : ℂ) 1 → M := fun l =>
    ⟨_, cardioid_mem (mem_closedBall_zero_iff.1 l.property)⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (Chart.cardioid_diff.continuous.comp continuous_subtypeVal) _
  have hG : Continuous fun l => ((T.comp w (g l) : M) : ℂ) :=
    continuous_subtypeVal.comp ((continuous_comp T w).comp hg)
  obtain ⟨u, hus, huo, hu⟩ := _root_.mem_nhds_iff.1 hs
  have hK : IsCompact ((fun l => ((T.comp w (g l) : M) : ℂ)) '' {l | (l : ℂ) ∉ u}) :=
    (IsClosed.isCompact (huo.isClosed_compl.preimage continuous_subtypeVal)).image hG
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
      (by
        rintro ⟨l, hl, e⟩
        have h2 : g l = y := T.comp_injective w (Subtype.ext e)
        have h3 := congrArg Subtype.val h2
        rw [hy] at h3
        exact hl (cardioid_inj (mem_closedBall_zero_iff.1 l.property) hξ h3 ▸ hu))] with
    c hc l hl hlc
  by_contra hcon
  refine hc ⟨⟨l, ball_subset_closedBall hl⟩, fun h => hcon (hus h), ?_⟩
  let χ' : ℂ → ℂ := fun l =>
    if h : l ∈ closedBall (0 : ℂ) 1 then ((T.comp w (g ⟨l, h⟩) : M) : ℂ) else 0
  have h5 :
    ∀ (l : ℂ) (hl : l ∈ ball (0 : ℂ) 1),
      χ' l = T.comp w (g ⟨l, ball_subset_closedBall hl⟩) :=
    fun l hl => dite_eq_left (ball_subset_closedBall hl)
  have h4 :=
    chart_eq (χ := χ') h0
      (fun l hl => by rw [h5 l hl]; exact comp_cycle H hR S hw (mem_ball_zero_iff.1 hl) rfl)
      hl
  rw [h5 l hl] at h4
  rw [← hlc, chart_eq h0 h1 hl]; exact h4

end

/-- the angles of the rays, lifted to the line -/
lemma exists_th {q p a₀ : ℕ} (hq : 0 < q) {a : ℤ} (ha : (q : ℤ) ∣ a - a₀) {s : ℕ → ℝ}
    (h1 : ∀ j < q, 0 ≤ s j ∧ s j < 1) (h2 : ∀ i j, i < j → j < q → s i < s j)
    (h3 : ∀ j < q, ∃ m : ℤ, 2 ^ p * s j = s ((j + a₀) % q) + m) {v : ℂ} {Φ : ℂ → ℂ}
    (h4 : ∀ j < q, Tendsto (rayG Φ (s j)) (𝓝[>] 0) (𝓝 v)) : ∃ th, VertexRays q p a v Φ th :=
  by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hr : ∀ r : ℤ, ((r % q).toNat : ℤ) = r % q := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hlt : ∀ r : ℤ, (r % q).toNat < q := fun r => by
    have := hr r
    have := Int.emod_lt_of_pos r hq'
    omega
  refine
    ⟨fun r => s (r % q).toNat + ((r / q : ℤ) : ℝ), fun x y hxy => ?_, fun r => ?_, fun r =>
      ?_, fun r => ?_⟩
  · have a1 := h1 _ (hlt x); have a2 := h1 _ (hlt y)
    have e1 := Int.emod_add_mul_ediv x q; have e2 := Int.emod_add_mul_ediv y q
    rcases lt_trichotomy (x / q) (y / q) with h | h | h
    · have : ((x / q : ℤ) : ℝ) + 1 ≤ ((y / q : ℤ) : ℝ) := by exact_mod_cast h
      linarith
    · have :=
        h2 (x % q).toNat (y % q).toNat (by have := hr x; have := hr y; rw [h] at e1; omega)
          (hlt y)
      change s _ + ((x / q : ℤ) : ℝ) < s _ + ((y / q : ℤ) : ℝ)
      rw [h]; linarith
    · exact absurd (Int.ediv_le_ediv hq' hxy.le) (not_le.2 h)
  · have e : (r + q) / q = r / q + 1 := by
      rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hq'.ne']
    simp only [Int.add_emod_right, e]; push_cast; ring
  · obtain ⟨m, hm⟩ := h3 _ (hlt r)
    have e : ((r % q).toNat + a₀) % q = ((r + a) % q).toNat :=
      by
      have h5 : (((((r % q).toNat + a₀) % q : ℕ)) : ℤ) = (((r + a) % q).toNat : ℤ) :=
        by
        push_cast; rw [hr, hr, Int.emod_add_emod]
        exact
          Int.emod_eq_emod_iff_emod_sub_eq_zero.2
            (Int.emod_eq_zero_of_dvd
              (by rw [add_sub_add_left_eq_sub]; exact (dvd_sub_comm).1 ha))
      exact_mod_cast h5
    rw [e] at hm
    refine ⟨m + 2 ^ p * (r / q) - (r + a) / q, ?_⟩
    push_cast; linear_combination hm
  · have : rayG Φ (s (r % q).toNat + ((r / q : ℤ) : ℝ)) = rayG Φ (s (r % q).toNat) :=
      funext fun G => ParamRays.rayG_int _ _ _ _
    change Tendsto (rayG Φ (s (r % q).toNat + ((r / q : ℤ) : ℝ))) _ _
    rw [this]; exact h4 _ (hlt r)

/-- **`WakeCycle` from [Mil00b]** (the argument of [Jas26b, proof of Proposition 3.1(b)]): the
attracting cycle of `T.main w` continues analytically through the root, where its multiplier is a
root of unity `≠ 1`; in the wake
it is the repelling orbit with the portrait of the root. -/
theorem wakeCycle {T : TuningData} [T.Quarter] {rot : T.P → ℝ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}
  {Y : ℂ → ℂ → ℂ} (A : Mil00b Φ R) (A' : Mil00bOrbit Φ R) (hΦ : ExtMap Φ) (B' : SatTextbook)
  (H : HybHol) (hR : Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t) (S : SatTuning T rot R)
      (F : SizeFacts T) : Annul.WakeCycle T rot fun c w => Y w c := fun w i hw hi => by
  have hwi : ∀ j ∈ w ++ [i], T.satellite j := sat_snoc hw hi
  have hq := T.two_le_period i
  have hp0 := neZero_word T w
  obtain ⟨y, h3, h4⟩ := root_snoc S w hi
  obtain ⟨ψp, a1, a2, -⟩ := exists_chart F H hR S hw
  have hξ := ne_one_of_prim hq (S.prim i hi)
  have hξ1 : ‖Chart.e (rot i)‖ = 1 := Chart.norm_e _
  have hlim := chart_lim H hR S F hw (chart_mem a1 a2) h3
  obtain ⟨Ψ, P, hag⟩ := exists_par' B'.unif B'.schottky B'.charts a1 hξ1 hξ hlim
  obtain ⟨z', hz'a, hz'⟩ := P.good
  set r := T.root (w ++ [i]) with hr
  set n := T.wordPeriod w with hn
  have hval : Ψ (Chart.e (rot i)) = r := P.val.trans h4.symm
  have h5 := hz'.self_of_nhds
  rw [hval] at h5
  obtain ⟨a₀, ha₀, hc, he⟩ := (Complex.isPrimitiveRoot_iff _ _ (by omega)).1 (S.prim i hi)
  have he' : Chart.e ((a₀ : ℝ) / T.period i) = Chart.e (rot i) :=
    by rw [← he, Chart.e]; push_cast; rfl
  have Q : SatPar r n (T.period i) (z' (Chart.e (rot i))) a₀ := ⟨by rw [he']; exact h5, hc, ha₀, hq⟩
  obtain ⟨t, t', C⟩ := A.arc Q
  obtain ⟨x₀, x1, ⟨k, x2⟩, x3⟩ := A' Q C
  obtain ⟨l1, l2⟩ := A.land Q C
  have hWo : IsOpen (WP Φ t t' r) := (Crossing.isClosed_cut hΦ l1
    l2).isOpen_compl.connectedComponentIn
  -- the copy lies in the wake
  have hcopy : Subtype.val '' T.copy (w ++ [i]) ⊆ insert r (WP Φ t t' r) := by
    have hv := neZero_word T w
    have : NeZero (T.wordPeriod w * T.period i) := ⟨mul_ne_zero hv.out (by omega)⟩
    obtain ⟨ψ, g1, -, g3⟩ := exists_child F H hR S hwi
    have g4 := A.inside Q C ψ g1 ⟨0, mem_ball_self one_pos, rfl⟩
    rw [g3] at g4
    have g5 := copy_sub_wake hΦ A.limb (w ++ [i]) l1 l2
    rwa [Crossing.wake, ← connectedComponentIn_eq g4] at g5
  -- the continuation at the root
  have Ck := isCycle_shift h5 k
  set zk := (f r)^[k] (z' (Chart.e (rot i))) with hzk
  have hd : HasDerivAt (f r)^[n] (Chart.e (rot i)) zk := by
    have := (((FinOrb.differentiable_f r).iterate n) zk).hasDerivAt; rwa [Ck.mult] at this
  obtain ⟨γ, γ1, γ2, γ3, γ4⟩ := exists_cont Ck.fix hd hξ
  have hglue : ∀ᶠ c in 𝓝[WP Φ t t' r] r, x₀ c = γ c := by
    have : Tendsto (fun c => (c, x₀ c)) (𝓝[WP Φ t t' r] r) (𝓝 (r, zk)) := (tendsto_id.mono_left
      nhdsWithin_le_nhds).prodMk_nhds x2
    filter_upwards [this.eventually γ4, self_mem_nhdsWithin] with c h6 h7
    obtain ⟨m, h8, -⟩ := (x3 c h7).1
    exact h6 h8.fix
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (γ1.eventually_analyticAt.and (γ3.and
    (eventually_nhdsWithin_iff.1 hglue)))
  classical
  set x : ℂ → ℂ := fun c => if c ∈ ball r ρ then γ c else x₀ c with hx
  have ex1 : ∀ c ∈ ball r ρ, x c = γ c := fun c hc => ite_eq_left hc
  have ex2 : ∀ c ∈ WP Φ t t' r, x c = x₀ c := fun c hc => by
    by_cases h : c ∈ ball r ρ
    · rw [ex1 c h, (hb c h).2.2 hc]
    · exact ite_eq_right h
  have hrc : r ∈ closure (T.main w) := by
    have : (𝓝[ball (0 : ℂ) 1] (Chart.e (rot i))).NeBot := by rw [← mem_closure_iff_nhdsWithin_neBot,
      closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ1]
    rw [h4]
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with l hl using (chart_mem a1 a2 l hl).1
  refine ⟨x, WP Φ t t' r ∪ ball r ρ, hWo.union isOpen_ball, fun c hc => ?_, fun c hc => ?_,
    fun c hc => ?_, hrc, ?_, fun c hc hcr => ?_⟩
  · rcases hcopy hc with rfl | h
    · exact Or.inr (mem_ball_self hρ)
    · exact Or.inl h
  · refine DifferentiableAt.differentiableWithinAt ?_
    rcases hc with h | h
    · exact (x1.differentiableAt (hWo.mem_nhds h)).congr_of_eventuallyEq (by
      filter_upwards [hWo.mem_nhds h] with c hc using ex2 c hc)
    · exact (hb c h).1.differentiableAt.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds h] with c hc using ex1 c hc)
  · rcases hc with h | h
    · obtain ⟨m, h8, -⟩ := (x3 c h).1
      rw [ex2 c h]; exact h8.fix
    · rw [ex1 c h]; exact (hb c h).2.1
  · -- the cycle attracts in `T.main w`
    have hzc : ContinuousAt (fun l => (Ψ l, (f (Ψ l))^[k] (z' l))) (Chart.e (rot i)) :=
      P.an.continuousAt.prodMk (ContinuousAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[k] v.2) (f :=
        fun l => (Ψ l, z' l)) (Annul.cont_iter2 k).continuousAt (P.an.continuousAt.prodMk
        hz'a.continuousAt))
    have h6 : ∀ᶠ l in 𝓝 (Chart.e (rot i)), (f (Ψ l))^[n] ((f (Ψ l))^[k] (z' l)) = (f (Ψ l))^[k]
      (z' l) → (f (Ψ l))^[k] (z' l) = γ (Ψ l) := by
      refine hzc.tendsto.eventually (p := fun v : ℂ × ℂ => (f v.1)^[n] v.2 = v.2 → v.2 = γ v.1) ?_
      simp only [hval]; exact γ4
    have h7 := chart_inv H hR S F hw (chart_mem a1 a2) hξ1.le h3 (inter_mem (inter_mem h6 hz')
      (eventually_nhdsWithin_iff.1 hag))
    rw [← h4] at h7
    filter_upwards [h7, isOpen_ball.mem_nhds (mem_ball_self hρ)] with c h8 h9 hcm
    rw [← a2] at hcm
    obtain ⟨l, hl, rfl⟩ := hcm
    obtain ⟨⟨m1, m2⟩, m3⟩ := h8 l hl rfl
    have m3 : Ψ l = ψp l := m3 hl
    have m2 : IsCycle (Ψ l) n (z' l) l := m2
    have m4 := isCycle_shift m2 k
    have m1 := m1 m4.fix
    rw [m1, m3] at m4
    rw [ex1 _ h9, m4.mult]
    exact ⟨m4, mem_ball_zero_iff.1 hl⟩
  · have hcW : c ∈ WP Φ t t' r := (hcopy hc).resolve_left hcr
    have hcM : c ∈ M := by obtain ⟨u, -, rfl⟩ := hc; exact u.property
    obtain ⟨⟨m, h8, h9⟩, h10⟩ := x3 c hcW
    rw [ex2 c hcW]
    refine ⟨by rw [h8.mult]; exact h9, fun a ha j => ?_⟩
    have Qj : SatPar r n (T.period i) ((f r)^[j] (z' (Chart.e (rot i)))) a₀ := ⟨isCycle_shift Q.cyc
      j, Q.cop, ha₀, hq⟩
    obtain ⟨s, s1, s2, s3, s4⟩ := A.rotation Qj
    have hdvd : (T.period i : ℤ) ∣ a - a₀ := by
      have hq0 : (T.period i : ℂ) ≠ 0 := by exact_mod_cast (by omega : T.period i ≠ 0)
      rw [ha, Chart.e, Chart.e, Complex.exp_eq_exp_iff_exists_int] at he'
      obtain ⟨N, hN⟩ := he'
      push_cast at hN
      have h11 : ((a₀ : ℂ)) = a + N * T.period i := by
        have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        field_simp at hN
        linear_combination hN
      have h12 : (a₀ : ℤ) = a + N * T.period i := by exact_mod_cast h11
      exact ⟨-N, by rw [h12]; ring⟩
    refine exists_th (by omega) hdvd s1 s2 s4 fun e he => ?_
    have h11 : Lands R c (s e) ((f c)^[j] (x₀ c)) := (h10 hcM j _).2 ((s3 _ (s1 e he).1 (s1 e
      he).2).2 ⟨e, he, rfl⟩)
    exact h11.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using hRY c hcM _ t ht)

end MLC.ParamFacts
end

section
open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Delay MLC.Centers MLC.Pseudo

/-! ### The small filled Julia set at a center is the closed basin -/

/-- the complement of a closed topological disk is connected -/
lemma disk_compl {B : ℂ → ℂ} (hB : ContinuousOn B (closedBall 0 1))
    (hi : InjOn B (closedBall 0 1)) : IsPreconnected (B '' closedBall 0 1)ᶜ :=
  by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set φ : closedBall (0 : ℂ) 1 → ℂ := fun x => B x with hφ
  have hc : Continuous φ := hB.domRestrict
  have hr : range φ = B '' closedBall 0 1 := by rw [hφ, ← image_eq_range]
  rw [← hr]
  refine
    isPreconnected_of_forall_pair fun u hu v hv =>
      ⟨connectedComponentIn (range φ)ᶜ u, connectedComponentIn_subset _ _,
        mem_connectedComponentIn hu, ?_, isPreconnected_connectedComponentIn⟩
  refine same_of_log hc ?_
  let σ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨((x.1 : ℝ) : ℂ) * x.2,
      by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg x.1.property.1]
      have h1 := x.1.property.2; have h2 := mem_closedBall_zero_iff.1 x.2.property
      have h3 := x.1.property.1; have h4 := norm_nonneg (x.2 : ℂ)
      calc
        ((x.1 : unitInterval) : ℝ) * ‖(x.2 : ℂ)‖ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1⟩
  have hσ : Continuous σ := Continuous.subtype_mk (by fun_prop) _
  have hu' : ∀ x, φ x - u ≠ 0 := fun x h => hu ⟨x, sub_eq_zero.1 h⟩
  have hv' : ∀ x, φ x - v ≠ 0 := fun x h => hv ⟨x, sub_eq_zero.1 h⟩
  have key :=
    hasLog_const (P := unitInterval) (r := fun x y => φ x = φ y) (q := fun x =>
      (φ (σ x) - u) / (φ (σ x) - v)) (s₀ := 0) (s := 1)
      (((hc.comp hσ).sub continuous_const).div ((hc.comp hσ).sub continuous_const) fun x =>
        hv' _)
      (fun x => div_ne_zero (hu' _) (hv' _))
      (fun s x y hxy => by rw [Subtype.ext (hi x.property y.property hxy)])
      ⟨fun _ => log ((B 0 - u) / (B 0 - v)), continuous_const, fun _ _ _ => rfl, fun x =>
        by
        have e : φ (σ (0, x)) = B 0 := by simp [hφ, σ]
        change exp (log ((B 0 - u) / (B 0 - v))) = (φ (σ (0, x)) - u) / (φ (σ (0, x)) - v)
        rw [← e, exp_log (div_ne_zero (hu' _) (hv' _))]⟩
  have e1 : ∀ x, σ (1, x) = x := fun x => Subtype.ext (by simp [σ])
  simpa only [e1] using key

lemma koebe : Chart.Koebe := fun _ hf hi _ hz =>
  ⟨Koebe.growth hf hi hz, (Koebe.distortion hf hi hz).1, (Koebe.distortion hf hi hz).2⟩

section
variable {c : ℂ} {n : ℕ}

/-- the Julia set -/
def Jl (c : ℂ) : Set ℂ := {y | Gr c y = 0 ∧ y ∉ intK c}

section
variable {s : ℝ} (hs : 0 < s) (hgap : ∀ y ∈ Jl c, ∀ i, (f c)^[i] 0 ∉ ball y s)

/-- an inverse branch of `f^m` at `y` on the disk of radius `s` about `f^m(y)` -/
structure Br (c : ℂ) (s : ℝ) (m : ℕ) (y : ℂ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball ((f c)^[m] y) s)
  inv : ∀ z ∈ ball ((f c)^[m] y) s, (f c)^[m] (G z) = z
  pt : G ((f c)^[m] y) = y

lemma Br.inj {m : ℕ} {y : ℂ} {G : ℂ → ℂ} (h : Br c s m y G) :
    InjOn G (ball ((f c)^[m] y) s) := fun a ha b hb e => by rw [← h.inv a ha, e, h.inv b hb]

/-- the part of an inverse branch -/
lemma Br.part {j k : ℕ} {y : ℂ} {G : ℂ → ℂ} (h : Br c s (k + j) y G) :
    Br c s k ((f c)^[j] y) ((f c)^[j] ∘ G) :=
  by
  have e : (f c)^[k] ((f c)^[j] y) = (f c)^[k + j] y := (iterate_add_apply _ _ _ _).symm
  refine ⟨?_, fun z hz => ?_, ?_⟩ <;> rw [e] at *
  · exact ((FinOrb.differentiable_f c).iterate j).comp_differentiableOn h.diff
  · rw [comp_apply, ← iterate_add_apply]; exact h.inv z hz
  · rw [comp_apply, h.pt]

include hs hgap

end

end

end MLC.ParamFacts
end

section
open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Delay MLC.Centers

/-! ### The closed basins move continuously: `Centers.HasCharts` -/

/--
**`Centers.Charts` without the joint continuity.** ACCEPTED, with the citations of
`Centers.Charts`: Douady-Hubbard; [Mil90, Section 6, with Böttcher's theorem 6.7]; the closed
basins are Jordan disks
[Mil00b, Lemma 4.6], [Mil90, 17.4-17.5]; Carathéodory. The fields are those of `Centers.Charts`,
in the same order; the last one, `cont`, is left out.
-/
structure Charts₀ (ψ : ℂ → ℂ) (n : ℕ) (a : ℂ → ℂ) (B : ℂ → ℕ → ℂ → ℂ) : Prop where
  a_diff : DifferentiableOn ℂ a (ball 0 1)
  a_cycle : ∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (ψ μ) n (a μ) μ
  chart : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, JordanChart (B μ i)
  img : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, B μ i '' ball 0 1 = basin (ψ μ) i
  zero : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, B μ i 0 = (f (ψ μ))^[i] (a μ)
  a_zero : a 0 = 0
  dyn :
    ∀ μ : ℂ,
      0 < ‖μ‖ →
        ‖μ‖ < 1 →
          ∀ i < n,
            ∀ b ∈ closedBall (0 : ℂ) 1,
              f (ψ μ) (B μ i b) =
                B μ ((i + 1) % n) (if i = 0 then μ / ‖μ‖ * Qr ‖μ‖ b else b)
  crit : ∀ μ : ℂ, ∀ q : ℝ, 0 < q → q < 1 → ‖μ‖ = rs q → B μ 0 (b0 q) = 0
  disj :
    ∀ μ : ℂ,
      0 < ‖μ‖ →
        ‖μ‖ < 1 → ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B μ i '' ball 0 1) (B μ j '' ball 0 1)

/--
**PROVED** (`ChartsBase.hasCharts₀`): the charts exist for the main cardioid and for every
satellite component. See `Charts₀`.
-/
def HasCharts₀ : Prop :=
  ∀ (κ : ℝ) (ψ : ℂ → ℂ) (n : ℕ), 0 < κ → Comp κ ψ n → ∃ a B, Charts₀ ψ n a B

lemma jordan_closure {Ψ : ℂ → ℂ} (h : JordanChart Ψ) :
    Ψ '' closedBall 0 1 = closure (Ψ '' ball 0 1) :=
  by
  refine
    Subset.antisymm ?_
      (closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed)
  rintro _ ⟨b, hb, rfl⟩
  have h1 : b ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  exact ((h.cont b hb).mono ball_subset_closedBall).mem_closure_image h1

/--
a homeomorphism that commutes with the external coordinates maps the filled Julia set to the
filled Julia set
-/
lemma homeo_K {Y : ℂ → ℂ → ℂ} (hY : Ext Y) {h : ℂ ≃ₜ ℂ} {c c' : ℂ} (h0 : Gr c 0 = 0)
    (h0' : Gr c' 0 = 0) (hext : ∀ v : ℂ, 1 < ‖v‖ → h (Y v c) = Y v c') :
    h '' intK c = intK c' :=
  by
  have hlog : ∀ v : ℂ, 1 < ‖v‖ → Gr c 0 < Real.log ‖v‖ ∧ Gr c' 0 < Real.log ‖v‖ :=
    fun v hv => by rw [h0, h0']; exact ⟨Real.log_pos hv, Real.log_pos hv⟩
  have hK : h '' {z | Gr c z = 0} = {z | Gr c' z = 0} :=
    by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra hne
      have h1 : 0 < Gr c' (h z) := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c' (h z) (by rwa [h0'])
      rw [← hext v hv] at h2
      have h3 := h.injective h2
      have h4 := hY.gr v c hv (hlog v hv).1
      rw [h3, show Gr c z = 0 from hz] at h4
      linarith [Real.log_pos hv]
    · intro hz
      obtain ⟨z', rfl⟩ := h.surjective z
      refine mem_image_of_mem _ ?_
      by_contra hne
      have h1 : 0 < Gr c z' := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c z' (by rwa [h0])
      have h4 := hY.gr v c' hv (hlog v hv).2
      rw [← hext v hv, h2, show Gr c' (h z') = 0 from hz] at h4
      linarith [Real.log_pos hv]
  unfold intK; rw [h.image_interior, hK]

/--
the equality case of Schwarz's lemma: a holomorphic map of the disk into itself with two fixed
points is the identity
-/
lemma eq_id_of_two {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hm : MapsTo φ (ball 0 1) (ball 0 1)) (h0 : φ 0 = 0) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1)
    (hp0 : p ≠ 0) (hpp : φ p = p) : ∀ z ∈ ball (0 : ℂ) 1, φ z = z :=
  by
  have h1 : dslope φ 0 p = 1 := by
    rw [dslope_of_ne _ hp0, slope_def_field, h0, hpp, sub_zero, div_self hp0]
  have h2 :=
    affine_of_mapsTo_ball_of_norm_dslope_eq_div (R₂ := 1) hd
      (by rw [h0]; exact hm.mono_right ball_subset_closedBall) hp (by rw [h1]; simp)
  intro z hz
  have := h2 hz
  simp only [h0, h1, sub_zero, smul_eq_mul, mul_one, zero_add] at this
  exact this


private lemma qr_mem_Ioo {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < qr ρ ∧ qr ρ < 1 := by
  have h3 : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  refine ⟨Real.sqrt_pos.2 h3, ?_⟩
  rw [qr, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
  linarith

private lemma continuousAt_b0_qr_norm {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) :
    ContinuousAt (fun z : ℂ => ((b0 (qr ‖z‖) : ℝ) : ℂ)) μ := by
  have hq : ContinuousAt (fun z : ℂ => qr ‖z‖) μ := by
    unfold qr
    exact (((continuousAt_const.sub continuous_norm.continuousAt).div
      (continuousAt_const.add continuous_norm.continuousAt)
      (show (1 : ℝ) + ‖μ‖ ≠ 0 by positivity))).sqrt
  unfold b0
  exact continuous_ofReal.continuousAt.comp ((continuousAt_const.sub hq).div
    (continuousAt_const.add hq) (ne_of_gt (by linarith [(qr_mem_Ioo h0 h1).1])))

private lemma eventually_preimage_near {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {Ψ : ℂ → ℂ} (hΨ : JordanChart Ψ)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball 0 1))
    (hlim : ∀ t ∈ ball (0 : ℂ) 1,
      Tendsto (fun p : ι × ℂ => F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (Ψ t)))
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) {v : ι → ℂ}
    (hv : Tendsto v l (𝓝 (Ψ x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ t ∈ ball x ε, t ∈ ball (0 : ℂ) 1 ∧ F i t = v i := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hnonzero : ¬∀ᶠ t in 𝓝 x, Ψ t - Ψ x = 0 := by
    intro heq
    have hconst : Ψ =ᶠ[𝓝 x] fun _ => Ψ x := heq.mono fun t ht => sub_eq_zero.1 ht
    have hzero : deriv Ψ x = 0 := by rw [hconst.deriv_eq, deriv_const]
    exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hΨ.diff hΨ.inj' hx hzero
  have hroot := HC.hurwitz (F := fun i t => F i t - v i) (g := fun t => Ψ t - Ψ x)
    hr (hF.mono fun i hi => (hi.mono hrs).sub_const _)
    (fun t ht => (hlim t (hrs ht)).sub (hv.comp tendsto_fst))
    ((hΨ.diff.mono hrs).sub_const _) (sub_self _) hnonzero (ε := min ε r) (by positivity)
  filter_upwards [hroot] with i ⟨t, ht, heq⟩
  exact ⟨t, ball_subset_ball (min_le_left _ _) ht,
    hrs (ball_subset_ball (min_le_right _ _) ht), sub_eq_zero.1 heq⟩

section
variable {κ : ℝ} {ψ a : ℂ → ℂ} {n : ℕ} {B : ℂ → ℕ → ℂ → ℂ} (hc : Comp κ ψ n) (h : Charts₀ ψ n a B)
include hc h

lemma Charts₀.Gr_zero {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) 1) : Gr (ψ μ) 0 = 0 :=
  by
  have h1 := mem_ball_zero_iff.1 hμ
  rcases eq_or_ne μ 0 with rfl | hne
  · have := h.a_cycle 0 h1
    rw [h.a_zero] at this; exact orbit_bdd this
  · obtain ⟨q, hq0, hq1, hq⟩ := exists_q (norm_pos_iff.2 hne) h1
    have h2 := b0_mem hq0 hq1
    refine Gr_basin (i := 0) ?_
    rw [← h.img μ (norm_pos_iff.2 hne) h1 0 hc.n_pos]
    have hball : (b0 q : ℂ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h2.1.le]
      linarith
    exact ⟨b0 q, hball, h.crit μ q hq0 hq1 hq⟩

omit hc in
lemma Charts₀.Gr_a {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) 1) : Gr (ψ μ) (a μ) = 0 := by
  have h1 := h.a_cycle μ (mem_ball_zero_iff.1 hμ)
  have h2 := Gr_iter (ψ μ) (a μ) n
  rw [h1.fix] at h2
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) h1.pos.ne'
  have h4 : ((2 : ℝ) ^ n - 1) * Gr (ψ μ) (a μ) = 0 := by linear_combination -h2
  exact (mul_eq_zero.1 h4).resolve_left (by linarith)

lemma Charts₀.basin_a {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) :
    a μ ∈ intK (ψ μ) ∧ basin (ψ μ) 0 = connectedComponentIn (intK (ψ μ)) (a μ) :=
  by
  have h2 : a μ ∈ basin (ψ μ) 0 :=
    by
    rw [← h.img μ h0 h1 0 hc.n_pos]
    exact ⟨0, mem_ball_self one_pos, h.zero μ h0 h1 0 hc.n_pos⟩
  exact ⟨connectedComponentIn_subset _ _ h2, connectedComponentIn_eq h2⟩

/-- **The joint continuity** [Jas26b, proof of Lemma 5.1(b)]. The holomorphic motion of the
exterior of `K_c` and of the cycle, extended to the plane, carries the closed basins to the closed
basins; in the disk coordinates it
is a quasiconformal map `h_μ` that fixes `0`, and `h_μ → id` as `μ → μ₀`: inside the disk because
limits of the coordinates are the coordinate at `μ₀` (Schwarz's lemma with the two marked points
`a`, `0`), and up to the
boundary by equicontinuity (Mori's theorem). -/
theorem Charts₀.charts {Y : ℂ → ℂ → ℂ} (hY : Ext Y) (hM : MotionExt) (hQ : QcDisk) (hκ : 0 < κ)
    : Centers.Charts ψ n a B := by
  refine ⟨h.a_diff, h.a_cycle, h.chart, h.img, h.zero, h.a_zero, h.dyn, h.crit, h.disj, ?_⟩
  have hn := hc.n_pos
  rintro ⟨μ₀, b₀⟩ ⟨⟨hμ0, hμ1⟩, hb₀⟩
  simp only at hμ0 hμ1 hb₀
  set S : Set (ℂ × ℂ) := {μ : ℂ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} ×ˢ closedBall 0 1 with hS
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hU0 : (𝒰 : Filter (ℂ × ℂ)) ≤ 𝓝 (μ₀, b₀) := h𝒰.trans nhdsWithin_le_nhds
  have hUS : ∀ᶠ p in (𝒰 : Filter (ℂ × ℂ)), p ∈ S := h𝒰 self_mem_nhdsWithin
  have hU1 : Tendsto Prod.fst (𝒰 : Filter (ℂ × ℂ)) (𝓝 μ₀) := (continuous_fst.tendsto (μ₀,
      b₀)).mono_left hU0
  have hU2 : Tendsto Prod.snd (𝒰 : Filter (ℂ × ℂ)) (𝓝 b₀) := (continuous_snd.tendsto (μ₀,
      b₀)).mono_left hU0
  -- the motion
  set R := 1 - ‖μ₀‖ with hR
  have hR0 : 0 < R := by linarith
  have hsub : ball μ₀ R ⊆ ball (0 : ℂ) 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := fun μ hμ => (hc.analytic (by
      have := mem_ball_zero_iff.1 hμ; linarith)).differentiableAt.differentiableWithinAt
  have hlog : ∀ μ ∈ ball (0 : ℂ) 1, ∀ v : ℂ, 1 < ‖v‖ → Gr (ψ μ) 0 < Real.log ‖v‖ :=
      fun μ hμ v hv => by rw [h.Gr_zero hc hμ]; exact Real.log_pos hv
  let P : Unit ⊕ {v : ℂ // 1 < ‖v‖} → ℂ → ℂ := fun o μ => Sum.elim (fun _ => a μ)
      (fun v => Y v (ψ μ)) o
  have hPd : ∀ o, DifferentiableOn ℂ (P o) (ball μ₀ R) := by
    rintro (i | v)
    · exact h.a_diff.mono hsub
    · intro μ hμ
      have h2 : DifferentiableAt ℂ ψ μ := hψ.differentiableAt (isOpen_ball.mem_nhds (hsub hμ))
      exact ((hY.diff v (ψ μ) v.property (hlog μ (hsub hμ) v v.property)).comp μ
          h2).differentiableWithinAt
  have hPi : ∀ μ ∈ ball μ₀ R, Injective fun o => P o μ := by
    have key : ∀ μ ∈ ball μ₀ R, ∀ v : {v : ℂ // 1 < ‖v‖}, a μ ≠ Y v (ψ μ) := fun μ hμ v e => by
      have h3 := hY.gr v (ψ μ) v.property (hlog μ (hsub hμ) v v.property)
      rw [← e, h.Gr_a (hsub hμ)] at h3
      linarith [Real.log_pos v.property]
    rintro μ hμ (i | v) (j | v') e
    · rfl
    · exact absurd e (key μ hμ v')
    · exact absurd e.symm (key μ hμ v)
    · rw [Subtype.ext (hY.inj v v' (ψ μ) v.property (hlog μ (hsub hμ) v v.property) v'.property
          (hlog μ (hsub hμ)
        v' v'.property) e)]
  have hinv : ∀ o, invFun (fun o => P o μ₀) (P o μ₀) = o := leftInverse_invFun (hPi μ₀
      (mem_ball_self hR0))
  obtain ⟨H, hH, hHid, hHc, -, hHq⟩ := hM (range fun o => P o μ₀) μ₀ R (fun μ a => P (invFun (fun
      o => P o μ₀) a) μ) hR0
    (by rintro _ ⟨o, rfl⟩; simp only [hinv]; exact hPd o)
    (by rintro μ hμ _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ e; simp only [hinv] at e; rw [hPi μ hμ e])
    (by rintro _ ⟨o, rfl⟩; simp only [hinv])
  have hHP : ∀ o, ∀ μ ∈ ball μ₀ R, H μ (P o μ₀) = P o μ := fun o μ hμ => by
    rw [hH _ ⟨o, rfl⟩ μ hμ]; simp only [hinv]
  have hHa : ∀ μ ∈ ball μ₀ R, H μ (a μ₀) = a μ := hHP (Sum.inl ())
  have hHY : ∀ μ ∈ ball μ₀ R, ∀ v : ℂ, 1 < ‖v‖ → H μ (Y v (ψ μ₀)) = Y v (ψ μ) := fun μ hμ v hv =>
      hHP (Sum.inr ⟨v, hv⟩) μ hμ
  have hHlim : ∀ {x : ℂ × ℂ → ℂ} {x₀ : ℂ}, Tendsto x (𝒰 : Filter (ℂ × ℂ)) (𝓝 x₀) → Tendsto (fun p
      => H p.1 (x p)) (𝒰 : Filter (ℂ × ℂ)) (𝓝 x₀) := fun {x x₀} hx => by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => H p.1 p.2) (μ₀, x₀) := hHc.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hR0, mem_univ _⟩)
    have h2 : Tendsto (fun p => H p.1 (x p)) (𝒰 : Filter (ℂ × ℂ)) (𝓝 (H μ₀ x₀)) :=
        h1.tendsto.comp (hU1.prodMk_nhds hx)
    rw [hHid] at h2; exact h2
  set Ψ := B μ₀ 0 with hΨ
  have C := h.chart μ₀ hμ0 hμ1 0 hn
  have C' : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → JordanChart (B μ 0) := fun μ h1 h2 => h.chart μ h1 h2 0 hn
  have hz : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → B μ 0 0 = a μ := fun μ h1 h2 => h.zero μ h1 h2 0 hn
  have himg : ∀ μ ∈ ball μ₀ R, 0 < ‖μ‖ → H μ '' (Ψ '' closedBall 0 1) = B μ 0 '' closedBall 0 1 :=
      fun μ hμ h1 => by
    have h2 := mem_ball_zero_iff.1 (hsub hμ)
    rw [jordan_closure C, jordan_closure (C' μ h1 h2), (H μ).image_closure, h.img μ₀ hμ0 hμ1 0 hn,
        h.img μ h1 h2 0 hn, (h.basin_a hc hμ0 hμ1).2, (h.basin_a hc h1 h2).2,
      (H μ).image_connectedComponentIn (h.basin_a hc hμ0 hμ1).1, homeo_K hY (h.Gr_zero hc (hsub
          (mem_ball_self hR0))) (h.Gr_zero hc (hsub hμ)) (hHY μ hμ), hHa μ hμ]
  have hball : ∀ᶠ p in (𝒰 : Filter (ℂ × ℂ)), p.1 ∈ ball μ₀ R := hU1.eventually (ball_mem_nhds _ hR0)
  -- limits of the coordinates inside the disk
  have hψc : ContinuousAt ψ μ₀ := (hψ.differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self
      hR0)))).continuousAt
  have hψl : Tendsto (fun p : ℂ × ℂ => ψ p.1) (𝒰 : Filter (ℂ × ℂ)) (𝓝 (ψ μ₀)) := hψc.tendsto.comp
      hU1
  have hGB : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ w ∈ ball (0 : ℂ) 1,
    Gr (ψ μ) (B μ 0 w) = 0 := fun μ h1 h2 w hw => Gr_basin (i := 0)
    (by rw [← h.img μ h1 h2 0 hn]; exact mem_image_of_mem _ hw)
  obtain ⟨g, hg, hgl⟩ := Ident.montel (𝒰 := 𝒰) (U := ball (0 : ℂ) 1) isOpen_ball (F :=
      fun p => B p.1 0) (fun x hx => by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    refine ⟨r, hr, 1 + (‖ψ μ₀‖ + 1), ?_⟩
    filter_upwards [hUS, hψl.norm.eventually_lt_const (lt_add_one _)] with p h1 h2
    refine ⟨(C' p.1 h1.1.1 h1.1.2).diff.mono hrs, fun w hw => ?_⟩
    have := norm_le_of_Gr' (hGB p.1 h1.1.1 h1.1.2 w (hrs hw)); linarith)
  have hgp : ∀ t ∈ ball (0 : ℂ) 1, ∀ {x : ℂ × ℂ → ℂ}, Tendsto x (𝒰 : Filter (ℂ × ℂ)) (𝓝 t)
      → Tendsto (fun p => B p.1 0 (x p)) (𝒰 : Filter (ℂ × ℂ)) (𝓝 (g t)) := fun t ht x hx =>
    hgl.tendsto_comp (hg.continuousOn t ht) ht (tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually
        (isOpen_ball.mem_nhds ht)⟩)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have g0 : g 0 = Ψ 0 := by
    rw [hΨ, hz μ₀ hμ0 hμ1]
    refine tendsto_nhds_unique ((hgp 0 h0b tendsto_const_nhds).congr' ?_)
        (((h.a_diff.differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self
        hR0)))).continuousAt.tendsto).comp hU1)
    filter_upwards [hUS] with p h1 using hz p.1 h1.1.1 h1.1.2
  have hcr : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → B μ 0 (b0 (qr ‖μ‖)) = 0 := fun μ h1 h2 =>
    h.crit μ _ (qr_mem_Ioo h1 h2).1 (qr_mem_Ioo h1 h2).2 (rs_qr h1 h2.le).symm
  set p₀ : ℂ := ((b0 (qr ‖μ₀‖) : ℝ) : ℂ) with hp₀
  have hq := qr_mem_Ioo hμ0 hμ1
  have hb0 := b0_mem hq.1 hq.2
  have hp0 : p₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hb0.1.le]
    linarith [hq.1]
  have hpne : p₀ ≠ 0 := by rw [hp₀]; exact_mod_cast hb0.1.ne'
  have gp : g p₀ = Ψ p₀ := by
    rw [hΨ, hcr μ₀ hμ0 hμ1]
    refine tendsto_nhds_unique ((hgp p₀ hp0 (x := fun p => ((b0 (qr ‖p.1‖) : ℝ) : ℂ))
        ((continuousAt_b0_qr_norm hμ0 hμ1).tendsto.comp hU1)).congr' ?_) tendsto_const_nhds
    filter_upwards [hUS] with p h1 using hcr p.1 h1.1.1 h1.1.2
  have hgop : IsOpen (g '' ball 0 1) := by
    rcases (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected
        with ⟨w, hw⟩ | h1
    · exact absurd (C.inj' h0b hp0 (show Ψ 0 = Ψ p₀ by rw [← g0, ← gp, hw 0 h0b, hw p₀ hp0])).symm
        hpne
    · exact h1 _ subset_rfl isOpen_ball
  have hgb : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ Ψ '' ball 0 1 := by
    have h1 : g '' ball 0 1 ⊆ intK (ψ μ₀) := interior_maximal (by
      rintro _ ⟨w, hw, rfl⟩
      exact Gr_lim hψl (hgp w hw tendsto_const_nhds) (by
        filter_upwards [hUS] with p h1 using hGB p.1 h1.1.1 h1.1.2 w hw)) hgop
    have h2 : g '' ball 0 1 ⊆ connectedComponentIn (intK (ψ μ₀)) (a μ₀) :=
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _ hg.continuousOn).subset_connectedComponentIn
          ⟨0, h0b, by rw [g0, hΨ, hz μ₀ hμ0 hμ1]⟩ h1
    rw [hΨ, h.img μ₀ hμ0 hμ1 0 hn, (h.basin_a hc hμ0 hμ1).2]
    exact fun w hw => h2 (mem_image_of_mem _ hw)
  have hgΨ : ∀ w ∈ ball (0 : ℂ) 1, g w = Ψ w := by
    have hl : LeftInvOn (invFunOn Ψ (ball 0 1)) Ψ (ball 0 1) := C.inj'.leftInvOn_invFunOn
    have h1 := eq_id_of_two (φ := invFunOn Ψ (ball 0 1) ∘ g) (fun w hw => by
        obtain ⟨u, hu, e⟩ := hgb w hw
        have h2 := Chart.hasDerivAt_invFunOn isOpen_ball C.diff C.inj' hu
            (Koebe.deriv_ne_zero_of_injOn isOpen_ball C.diff C.inj' hu)
        rw [show B μ₀ 0 u = g w from e] at h2
        exact (h2.differentiableAt.comp w (hg.differentiableAt (isOpen_ball.mem_nhds
            hw))).differentiableWithinAt)
      (fun w hw => by obtain ⟨u, hu, e⟩ := hgb w hw; rw [comp_apply, ← e, hl hu]; exact hu)
          (by rw [comp_apply, g0, hl h0b]) hp0 hpne (by rw [comp_apply, gp, hl hp0])
    intro w hw
    obtain ⟨u, hu, e⟩ := hgb w hw
    have h2 := h1 w hw
    rw [comp_apply, ← e, hl hu] at h2
    rw [← e, h2]
  -- the maps `h_μ` tend to the identity inside the disk
  have hin : ∀ x ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∀ᶠ p in (𝒰 : Filter (ℂ × ℂ)), ∃ t ∈ ball x ε,
      t ∈ ball (0 : ℂ) 1 ∧ B p.1 0 t = H p.1 (Ψ x) := fun x hx ε hε => by
    refine eventually_preimage_near C ?_ ?_ hx (hHlim tendsto_const_nhds) hε
    · filter_upwards [hUS] with p hp using (C' p.1 hp.1.1 hp.1.2).diff
    · intro t ht
      have h2 := (isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hgl) t ht
      have h3 : Tendsto (fun y : (ℂ × ℂ) × ℂ => g y.2) ((𝒰 : Filter (ℂ × ℂ)) ×ˢ 𝓝 t)
          (𝓝 (Ψ t)) := by
        rw [← hgΨ t ht]
        exact (hg.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.comp tendsto_snd
      rw [tendsto_uniformity_iff_dist_tendsto_zero] at h2
      exact (tendsto_iff_of_dist h2).1 h3
  -- the preimages of the points
  have hα : ∀ p : ℂ × ℂ, ∃ α ∈ closedBall (0 : ℂ) 1, p ∈ S → p.1 ∈ ball μ₀ R → H p.1 (Ψ α) =
      B p.1 0 p.2 := fun p => by
    by_cases h1 : p ∈ S ∧ p.1 ∈ ball μ₀ R
    · have h2 : B p.1 0 p.2 ∈ H p.1 '' (Ψ '' closedBall 0 1) :=
        by rw [himg p.1 h1.2 h1.1.1.1]; exact mem_image_of_mem _ h1.1.2
      obtain ⟨_, ⟨α, hα, rfl⟩, e⟩ := h2
      exact ⟨α, hα, fun _ _ => e⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose α α1 α2 using hα
  obtain ⟨α₀, hα₀, hα1⟩ := Ident.exists_lim (𝒰 := 𝒰) (u := α) (B := 1) (Eventually.of_forall fun p
      => mem_closedBall_zero_iff.1 (α1 p))
  have hα1' : α₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hα1
  have key : α₀ = b₀ := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨δ, hδ, hQδ⟩ := hQ (ε / 4) (by positivity)
    obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 (show α₀ ∈ closure (ball (0 : ℂ) 1)
        by rwa [closure_ball _ one_ne_zero]) (min (δ / 2) (ε / 4)) (by positivity)
    have h1 : ∀ᶠ p in (𝒰 : Filter (ℂ × ℂ)), dist p.2 x ≤ ε / 2 := by
      filter_upwards [hUS, hball, hin x hx (ε / 4) (by positivity), hα₀.eventually (ball_mem_nhds
          α₀ (show 0 < δ / 2 by positivity)), hU1.eventually (ball_mem_nhds μ₀ (show 0 < R / 2 by
          positivity))]
        with p h1 h2 ⟨t, h3, h4, h5⟩ h6 h7
      have h8 := hQδ (H p.1) (hHq p.1 (by rw [← dist_eq_norm]; exact (mem_ball.1 h7).le))
          Ψ (B p.1 0) C (C' p.1 h1.1.1 h1.1.2) (himg p.1 h2 h1.1.1) 0 0 (by simp) (by simp)
        (by rw [hΨ, hz μ₀ hμ0 hμ1, hz p.1 h1.1.1 h1.1.2, hHa p.1 h2]) (α p) (α1 p)
            x (ball_subset_closedBall hx) p.2 h1.2 t (ball_subset_closedBall h4) (α2 p h1 h2)
            h5.symm
        (by
          rw [← dist_eq_norm]
          have := (hxd.trans_le (min_le_left _ _)).le
          exact (dist_triangle (α p) α₀ x).trans (by linarith [h6.le]))
      rw [← dist_eq_norm] at h8
      exact (dist_triangle p.2 t x).trans (by linarith [(mem_ball.1 h3).le])
    have h2 : dist b₀ x ≤ ε / 2 := le_of_tendsto (hU2.dist tendsto_const_nhds) h1
    have h3 := (hxd.trans_le (min_le_right _ _)).le
    calc dist α₀ b₀ ≤ dist α₀ x + dist b₀ x := dist_triangle_right _ _ _
      _ ≤ ε := by linarith
  have hfin : Tendsto (fun p => H p.1 (Ψ (α p))) (𝒰 : Filter (ℂ × ℂ)) (𝓝 (Ψ b₀)) := by
    refine hHlim ?_
    rw [key] at hα₀
    exact (C.cont b₀ hb₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hα₀, Eventually.of_forall α1⟩)
  refine hfin.congr' ?_
  filter_upwards [hUS, hball] with p h1 h2 using α2 p h1 h2

end

/-- **`Centers.HasCharts`**: the joint continuity of the closed charts is proved. -/
theorem hasCharts {Y : ℂ → ℂ → ℂ} (hY : Ext Y) (hM : MotionExt) (hQ : QcDisk)
    (h : HasCharts₀) : HasCharts := fun κ ψ n hκ hc =>
  by
  obtain ⟨a, B, hB⟩ := h κ ψ n hκ hc
  exact ⟨a, B, hB.charts hc hY hM hQ hκ⟩

end MLC.ParamFacts
end

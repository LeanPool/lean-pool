/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitC
public import LeanPool.MandelbrotLocalConnectivity.RootPD

/-!
# Parabolic parameters of multiplier one

A parameter of multiplier one lies on the boundary of a hyperbolic component of the same period.

`rootBoundary`: `ParamFacts.RootBoundary`, [Mil00b, Lemma 6.3] for `r = 1` (without the
uniqueness), from the multiplier charts (`Quad.Charts`) and the flower theorem.
Proof. By `RootP.family` with `q = 1` there are parameters `c' → c` with a cycle of period `p` and
multiplier `1 - ε`. Each is in the image of a multiplier chart; there are finitely many images
(`chart_eqOn`, and the centers are zeros of a polynomial).
-/

public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.ParamFacts MLC.Quad MLC.SatRoot

variable {c z : ℂ} {p : ℕ}

/-- the multiplier of the attracting cycle is a function of the parameter -/
lemma mult_unique {m m' z' : ℂ} (h : IsCycle c p z m) (h' : IsCycle c p z' m')
    (hm : ‖m‖ < 1) (hm' : ‖m'‖ < 1) : m = m' :=
  by
  have : NeZero p := ⟨h.pos.ne'⟩
  obtain ⟨B, -, h1, h2⟩ := cycle_of_isCycle h
  obtain ⟨W, -, h3, h4⟩ := cycle_of_isCycle h'
  have h5 := attracting_unique B W (by rwa [h1]) (by rwa [h3])
  rw [h2, h4] at h5
  have h6 : z' ∈ (cyc c p z : Set ℂ) := by rw [h5]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨0,
      Finset.mem_range.2 h.pos, rfl⟩)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h6)
  have h7 := (isCycle_shift h i).mult
  rw [show (f c)^[i] z = z' from hi, h'.mult] at h7
  exact h7.symm

/-- **Two multiplier charts of one period with the same center are equal.** -/
theorem chart_eqOn [NeZero p] {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : MultChart p ψ₁) (h₂ : MultChart p ψ₂)
  (h0 : ψ₁ 0 = ψ₂ 0) : EqOn ψ₁ ψ₂ (ball 0 1) := by
  have hc := (convex_ball (0 : ℂ) 1).isPreconnected
  let A : Set ℂ := {l | ∀ᶠ w in 𝓝 l, ψ₁ w = ψ₂ w}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun l hl => eventually_eventually_nhds.2 hl
  -- where the charts agree, they agree nearby
  have key : ∀ l ∈ ball (0 : ℂ) 1, ψ₁ l = ψ₂ l → l ∈ A := fun l hl he => by
    have a1 : AnalyticAt ℂ ψ₁ l := h₁.diff.analyticAt (isOpen_ball.mem_nhds hl)
    have a2 : ContinuousAt ψ₂ l := (h₂.diff.analyticAt (isOpen_ball.mem_nhds hl)).continuousAt
    have h5 : deriv ψ₁ l ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h₁.diff h₁.inj hl
    have h6 : map ψ₁ (𝓝 l) = 𝓝 (ψ₁ l) := (a1.hasStrictDerivAt).map_nhds_eq h5
    have h7 : ψ₁ '' ball 0 1 ∈ 𝓝 (ψ₂ l) := by
      rw [← he, ← h6]
      exact image_mem_map (isOpen_ball.mem_nhds hl)
    filter_upwards [a2.preimage_mem_nhds h7, isOpen_ball.mem_nhds hl] with w ⟨u, hu, hw⟩ hwb
    obtain ⟨x, hx⟩ := multChart_cycle h₁ hu; obtain ⟨x', hx'⟩ := multChart_cycle h₂ hwb
    rw [hw] at hx
    rw [← hw, mult_unique hx hx' (mem_ball_zero_iff.1 hu) (mem_ball_zero_iff.1 hwb)]
  have h1 : ball (0 : ℂ) 1 ⊆ A := by
    refine hc.subset_of_closure_inter_subset hA ⟨0, mem_ball_self one_pos, key 0 (mem_ball_self
      one_pos) h0⟩ ?_
    rintro l ⟨hl, hlb⟩
    refine key l hlb ?_
    have a1 : ContinuousAt ψ₁ l := (h₁.diff.analyticAt (isOpen_ball.mem_nhds hlb)).continuousAt
    have a2 : ContinuousAt ψ₂ l := (h₂.diff.analyticAt (isOpen_ball.mem_nhds hlb)).continuousAt
    have : (𝓝[A] l).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hl
    have b1 : Tendsto ψ₁ (𝓝[A] l) (𝓝 (ψ₁ l)) := a1.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique b1 ((a2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw using (hw.self_of_nhds).symm
  exact fun l hl => (h1 hl).self_of_nhds

/-- the centers of the charts of one period are finitely many -/
lemma centers_finite (hp : 1 ≤ p) : {c : ℂ | (f c)^[p] 0 = 0}.Finite :=
  by
  refine ((Zpoly p).roots.toFinset.finite_toSet).subset fun c hc => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Lit.Zpoly_ne hp),
    Polynomial.IsRoot.def, eval_Zpoly]
  exact hc

lemma chart_center [NeZero p] {ψ : ℂ → ℂ} (h : MultChart p ψ) : (f (ψ 0))^[p] 0 = 0 := by
  obtain ⟨ζ, hζ⟩ := multChart_cycle h (mem_ball_self one_pos)
  have h1 := hζ.mult
  rw [(iter_deriv _ _ p).deriv, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, -, hj⟩ := h1
  have h2 : (f (ψ 0))^[j] ζ = 0 := (mul_eq_zero.1 hj).resolve_left two_ne_zero
  have := (isCycle_shift hζ j).fix
  rwa [h2] at this

/--
**A limit of parameters with attracting cycles of period `p` is on the closure of one component of
period `p`.**
-/
theorem closure_chart (hDH : Quad.Charts) [NeZero p] (h : c ∈ closure (AttP p)) :
    ∃ ψ, MultChart p ψ ∧ c ∈ closure (ψ '' ball 0 1) :=
  by
  have hfin := centers_finite (p := p) (NeZero.one_le)
  have h1 :
    AttP p ⊆
      ⋃ e ∈ {e : ℂ | (f e)^[p] 0 = 0},
        {b | ∃ ψ, MultChart p ψ ∧ ψ 0 = e ∧ b ∈ ψ '' ball 0 1} :=
    by
    rintro b ⟨x, m, hx, hm⟩
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle hx
    obtain ⟨ψ, h1, h2⟩ := hDH p b B (by rwa [hB])
    exact
      mem_iUnion₂.2
        ⟨ψ 0, chart_center h1, ψ, h1, rfl, B.mult, by rw [hB]; exact mem_ball_zero_iff.2 hm,
          h2⟩
  have h2 := closure_mono h1 h
  rw [hfin.closure_biUnion] at h2
  obtain ⟨e, -, h3⟩ := mem_iUnion₂.1 h2
  obtain ⟨b, ψ, hψ, hψ0, -⟩ := closure_nonempty_iff.1 ⟨c, h3⟩
  refine ⟨ψ, hψ, closure_mono ?_ h3⟩
  rintro b ⟨ψ', h4, h5, ⟨l, hl, rfl⟩⟩
  exact ⟨l, hl, chart_eqOn hψ h4 (hψ0.trans h5.symm) hl⟩

/-- the period is locally constant from below -/
lemma per_near (h : Function.minimalPeriod (f c) z = p) (hp : 0 < p) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (c, z),
      (f x.1)^[p] x.2 = x.2 → Function.minimalPeriod (f x.1) x.2 = p :=
  by
  have h1 : ∀ d ∈ Finset.Ico 1 p, ∀ᶠ x : ℂ × ℂ in 𝓝 (c, z), (f x.1)^[d] x.2 ≠ x.2 :=
    fun d hd =>
    by
    have h2 : (f c)^[d] z ≠ z := fun h2 =>
      by
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hd
      have := Function.IsPeriodicPt.minimalPeriod_le (f := f c) (x := z) h3 h2
      omega
    exact (isOpen_ne_fun (contDiff_iter d).continuous continuous_snd).mem_nhds h2
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with x hx hfix
  have h2 : Function.IsPeriodicPt (f x.1) p x.2 := hfix
  by_contra hne
  have h3 := h2.minimalPeriod_pos hp
  have h4 := lt_of_le_of_ne (h2.minimalPeriod_le hp) hne
  exact hx _ (Finset.mem_Ico.2 ⟨h3, h4⟩) Function.iterate_minimalPeriod

/-- **[Mil00b, Lemma 6.3]** for the multiplier `1`: `ParamFacts.RootBoundary`. -/
theorem rootBoundary (hF : RootMap.Flower) (hDH : Quad.Charts) : RootBoundary :=
  by
  intro c z p _ C
  refine closure_chart hDH (mem_closure_iff_nhds.2 fun V hV => ?_)
  have hp := C.pos
  obtain ⟨a, ha, hO⟩ :=
    hF.leauFatou.nondeg hp one_pos C.per IsPrimitiveRoot.one
      (C.hasDerivAt one_ne_zero (C.mem 0))
  have hU :
    Prod.fst ⁻¹' V ∩
        {x : ℂ × ℂ | (f x.1)^[p] x.2 = x.2 → Function.minimalPeriod (f x.1) x.2 = p} ∈
      𝓝 (c, z) :=
    inter_mem (continuousAt_fst.preimage_mem_nhds hV) (per_near C.per hp)
  obtain ⟨r, hr, h1⟩ :=
    Metric.eventually_nhds_iff_ball.1
      (RootP.family hp one_pos C.fix (by rw [C.mult, one_pow]) (fun j h1 h2 => by omega) ha
        hO hU)
  set ε := min (r / 2) (1 / 2) with hε
  have h0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have h2 : ε ≤ r / 2 := min_le_left _ _
  have h3 : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨x, ⟨hxV, hxp⟩, hx1, hx2⟩ :=
    h1 ((-ε : ℝ) : ℂ)
      (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h0];
        linarith)
  refine ⟨x.1, hxV, x.2, _, ⟨hp, hxp hx1, rfl⟩, ?_⟩
  rw [mul_one, RootP.Ms, sub_eq_iff_eq_add] at hx2
  rw [hx2, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  constructor <;> linarith

end MLC.MilS

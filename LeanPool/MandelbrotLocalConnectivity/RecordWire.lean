/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CopyMult
public import LeanPool.MandelbrotLocalConnectivity.ParamRays
public import LeanPool.MandelbrotLocalConnectivity.JuliaWire
public import LeanPool.MandelbrotLocalConnectivity.SiblingAngles

/-! # The record inputs of Section 22.1 for the actual components

`recordInputs`: `Crossing.RecordInputs T rot θ Φ` for the components of satellite words. On the way:
* `basin_label`, `exists_visits`: `Visits.Sat` (Sections 15, 16) from a `SatAll.SatComp`; the
  field `lemma_5_1a` is proved by continuation from the center, `cor_4_2a` and `c_le` come from
  `FinOrb.section_4`;
* `entry_cls`, `exists_full`: `ParamRays.Full` and Proposition 17.7 (`Near.Cyc.Entry`) for the
  class of these components;
* `par_of`, `wk_of`, `lem2_of`: `ParamRays.Par`, `Wk`, `Lem2`; `nest`: wakes of a chain are
  nested; `land_gam`: Proposition 14.1(b);
* `inputs_of`: `Crossing.Inputs` for one record.

**NEW hypotheses** (results of [Jas26b]): `SatFam.RootExt` (Theorem A.1), `Prop113b` (Proposition
11.3(b)), `Prop215` (Proposition 21.5). Proposition 3.1(b) is not among them: it is proved in
`MLC/CopyMult.lean` from [Mil00b, Corollary 9.2], here a field of `Param`.
**ACCEPTED**: `Boe` (Böttcher coordinate), `PortraitAngles`, `Param` (parameter rays at the roots,
wakes, tuning of angles), and the textbook facts of the earlier files.

`PortraitAngles` names the external angles of the portrait rays. The structure `SatAll.Portrait`
alone does not suffice: its fields do not say that its curves are external rays. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp)

/-! ## 1. The Böttcher coordinate -/

/--
**PROVED where used** (`Btt.boe`; Böttcher; Douady-Hubbard; [Mil90, 6.7, 17.3 and Section 18]). `Y
w c` is the point of `f_c` with the Böttcher coordinate `w` at `∞`. For every
`c ∈ ℂ` it is defined for `log |w| > G_c(0)`, where it is injective, conjugates `w ↦ w²` to `f_c`
and has the potential `log |w|`; it is holomorphic in both variables
together. -/
structure Boe (Y : ℂ → ℂ → ℂ) : Prop where
  an :
    ∀ w c : ℂ,
      1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (w, c)
  gr : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → Gr c (Y w c) = Real.log ‖w‖
  dyn : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → f c (Y w c) = Y (w ^ 2) c
  inj :
    ∀ w w' c : ℂ,
      1 < ‖w‖ →
        Gr c 0 < Real.log ‖w‖ → 1 < ‖w'‖ → Gr c 0 < Real.log ‖w'‖ → Y w c = Y w' c → w = w'

lemma one_lt_exp {c ζ : ℂ} (h : Gr c 0 < ζ.re) : 1 < ‖exp ζ‖ ∧ Gr c 0 < Real.log ‖exp ζ‖ := by
  rw [norm_exp, Real.log_exp]
  exact ⟨Real.one_lt_exp_iff.2 ((Gr_nonneg c 0).trans_lt h), h⟩

lemma hasGreen (c z : ℂ) : Near.Cyc.HasGreen c z (Gr c z) := Gr_tendsto c z

lemma Boe.bot {Y : ℂ → ℂ → ℂ} (hY : Boe Y) (c : ℂ) : Bot c (fun ζ => Y (exp ζ) c) (Gr c)
    where
  diff ζ
    hζ := by
    obtain ⟨h1, h2⟩ := one_lt_exp (c := c) hζ
    have h3 : AnalyticAt ℂ (fun ζ : ℂ => (exp ζ, c)) ζ :=
      AnalyticAt.prod analyticAt_cexp analyticAt_const
    exact
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun ζ : ℂ => (exp ζ, c))
          (hY.an _ _ h1 h2) h3).differentiableAt.differentiableWithinAt
  sq ζ
    hζ := by
    obtain ⟨h1, h2⟩ := one_lt_exp (c := c) hζ
    rw [hY.dyn _ _ h1 h2, ← Complex.exp_natCast_mul]; norm_num
  per ζ _ := by rw [Complex.exp_periodic ζ]
  inj ζ ζ' h h'
    he := by
    obtain ⟨h1, h2⟩ := one_lt_exp (c := c) h
    obtain ⟨h3, h4⟩ := one_lt_exp (c := c) h'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hY.inj _ _ _ h1 h2 h3 h4 he).symm
    exact ⟨m, hm⟩
  green ζ
    hζ := by
    obtain ⟨h1, h2⟩ := one_lt_exp (c := c) hζ
    rw [hY.gr _ _ h1 h2, norm_exp, Real.log_exp]
  lim z := hasGreen c z

/-! ## 2. The portrait rays -/

/--
The external angles `θ j` of the portrait rays of a satellite component `H = ψ(𝔻)` of period `n`,
whose parent cycle over `H` is `V`: the ray `θ j` lands at the vertex
`f^j(V)`, and doubling takes `θ j` to `θ (j + 1)`. -/
structure Ang (Y : ℂ → ℂ → ℂ) (ψ : ℂ → ℂ) (nm k : ℕ) (V : ℂ → ℂ) (θ : ℤ → ℝ) : Prop where
  per : ∀ j, ∃ m : ℤ, θ (j + (k * nm : ℕ)) = θ j + m
  dyn : ∀ j, ∃ m : ℤ, 2 * θ j = θ (j + 1) + m
  land :
    ∀ j,
      ∀ μ : ℂ,
        ‖μ‖ < 1 →
          Tendsto (fun d => Y (exp (dp (θ j) d)) (ψ μ)) atTop (𝓝 (lab (ψ μ) nm (V μ) j))

/--
**PROVED where used** (`Lit.portraitAngles`; Douady-Hubbard; [Mil00b, Theorems 1.2 and 4.1, Lemma
2.7, Remark 6.4]): over a satellite component the `n = k n₋` rays that land at the parent cycle
form
one cycle under doubling, and the angles do not depend on the parameter. This is
`SatFam.PortraitFacts.portrait` with the external angles named.
-/
def PortraitAngles (Y : ℂ → ℂ → ℂ) : Prop :=
  ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ},
    SatCore κ εF ψp ψ nm k ξ V → κ ∈ Ioo (0 : ℝ) (1 / 2) → ∃ θ, Ang Y ψ nm k V θ

lemma dp_pos (ϑ d : ℝ) : 0 < (dp ϑ d).re := by rw [dp_re]; positivity

section
variable {Y : ℂ → ℂ → ℂ}

lemma Y_int (ϑ d : ℝ) (m : ℤ) : exp (dp (ϑ + m) d) = exp (dp ϑ d) := by
  rw [dp_add_int, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

variable (hY : Boe Y)
include hY

/-- the portrait, built from its angles -/
noncomputable def Ang.portrait {ψ : ℂ → ℂ} {nm k : ℕ} {V : ℂ → ℂ} {θ : ℤ → ℝ}
    (h : Ang Y ψ nm k V θ) (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hM : ∀ μ : ℂ, ‖μ‖ < 1 → ψ μ ∈ M) : Portrait ψ (k * nm) fun j μ => lab (ψ μ) nm (V μ) j
    where
  pt j d μ := Y (exp (dp (θ j) d)) (ψ μ)
  per
    j := by
    obtain ⟨m, hm⟩ := h.per j
    funext d μ; rw [hm, Y_int]
  dyn j d μ
    hμ := by
    have hG : Gr (ψ μ) 0 = 0 := Gr_eq_zero (hM μ hμ)
    obtain ⟨h1, h2⟩ :=
      one_lt_exp (c := ψ μ) (ζ := dp (θ j) d) (by rw [hG]; exact dp_pos _ _)
    obtain ⟨m, hm⟩ := h.dyn j
    rw [hY.dyn _ _ h1 h2, ← Complex.exp_natCast_mul]
    have := dp_mul (θ j) d 1
    simp only [pow_one, Nat.cast_one] at this
    rw [Nat.cast_ofNat, this, hm, Y_int]
  cont
    j := fun p hp =>
    by
    have hG : Gr (ψ p.2) 0 = 0 := Gr_eq_zero (hM p.2 hp)
    obtain ⟨h1, h2⟩ :=
      one_lt_exp (c := ψ p.2) (ζ := dp (θ j) p.1) (by rw [hG]; exact dp_pos _ _)
    have h3 : ContinuousAt ψ p.2 :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp))).continuousAt
    have h4 : ContinuousAt (fun q : ℝ × ℂ => (exp (dp (θ j) q.1), ψ q.2)) p :=
      ((continuous_exp.comp ((dp_cont (θ j)).comp continuous_fst)).continuousAt).prodMk
        (h3.comp continuousAt_snd)
    exact
      (ContinuousAt.comp (g := fun q : ℂ × ℂ => Y q.1 q.2) (f := fun q : ℝ × ℂ =>
          (exp (dp (θ j) q.1), ψ q.2)) (hY.an _ _ h1 h2).continuousAt h4).continuousWithinAt
  diff j d μ
    hμ := by
    have hG : Gr (ψ μ) 0 = 0 := Gr_eq_zero (hM μ hμ)
    obtain ⟨h1, h2⟩ :=
      one_lt_exp (c := ψ μ) (ζ := dp (θ j) d) (by rw [hG]; exact dp_pos _ _)
    have h3 : AnalyticAt ℂ ψ μ :=
      hψ.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hμ))
    exact
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun μ : ℂ =>
          (exp (dp (θ j) d), ψ μ)) (hY.an _ _ h1 h2)
          (AnalyticAt.prod analyticAt_const h3)).differentiableAt
  green j d μ
    hμ := by
    have hG : Gr (ψ μ) 0 = 0 := Gr_eq_zero (hM μ hμ)
    obtain ⟨h1, h2⟩ :=
      one_lt_exp (c := ψ μ) (ζ := dp (θ j) d) (by rw [hG]; exact dp_pos _ _)
    have h3 := hasGreen (ψ μ) (Y (exp (dp (θ j) d)) (ψ μ))
    rwa [hY.gr _ _ h1 h2, norm_exp, Real.log_exp, dp_re] at h3
  land j μ hμ := h.land j μ hμ
  c_le μ hμ := by simpa using M_subset (hM μ hμ)

end

/-! ## 3. The label `w_0` lies in the critical basin, [Jas26b, Lemma 5.1(a), Section 15.1] -/

/-- A cycle point `W μ` that is `0` at the center and is on the attracting cycle for real `μ` near
`1` is the center of the critical basin for these `μ`. -/
theorem basin_label (hB : BasinFact) {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hψ : DifferentiableOn ℂ ψ
    (ball 0 1))
    (hcyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = n ∧ m n (ψ μ) z = μ) {W : ℂ → ℂ}
        (hW : DifferentiableOn ℂ W (ball 0 1)) (hW0 : W 0 = 0) {r₀ : ℝ}
    (h0 : 0 < r₀) (h1 : r₀ < 1) (hper : ∀ r : ℝ, r₀ < r → r < 1 → (f (ψ r))^[n] (W r) =
        W r ∧ m n (ψ r) (W r) = r) :
    ∀ μ ∈ ball (0 : ℂ) 1, ∃ φ, NB (ψ μ) n μ φ ∧ φ 0 = W μ := by
  obtain ⟨φ, hφ⟩ := exists_NB hB hn hψ.continuousOn hcyc
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hprec : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have hψa : AnalyticOnNhd ℂ ψ (ball 0 1) := hψ.analyticOnNhd isOpen_ball
  have hWa : AnalyticOnNhd ℂ W (ball 0 1) := hW.analyticOnNhd isOpen_ball
  -- `W μ` is a fixed point of multiplier `μ` for all `μ`
  set r₁ : ℝ := (r₀ + 1) / 2 with hr₁
  have hr₁b : (r₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hfreq : ∀ g h : ℂ → ℂ, (∀ r : ℝ, r₀ < r → r < 1 → g r = h r) → ∃ᶠ μ in 𝓝[≠] (r₁ : ℂ), g μ =
      h μ := fun g h hgh => by
    have h2 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] r₁) (𝓝[≠] (r₁ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto r₁).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with r hr h; exact hr (mem_singleton_iff.2
            (ofReal_injective (mem_singleton_iff.1 h)))⟩
    refine h2.frequently (Eventually.frequently ?_)
    have : Ioo r₀ 1 ∈ 𝓝 r₁ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with r hr using hgh r hr.1 hr.2
  have hFa : AnalyticOnNhd ℂ (fun μ => (f (ψ μ))^[n] (W μ)) (ball 0 1) :=
    (differentiableOn_iter hψ hW n).analyticOnNhd isOpen_ball
  have hfix : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[n] (W μ) = W μ :=
    hFa.eqOn_of_preconnected_of_frequently_eq hWa hprec hr₁b (hfreq _ _ fun r h2 h3 => (hper r h2
        h3).1)
  have hma : AnalyticOnNhd ℂ (fun μ => m n (ψ μ) (W μ)) (ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    have e : (fun μ => m n (ψ μ) (W μ)) = fun μ => ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (W μ)
        := by
      funext μ; exact (iter_deriv (ψ μ) (W μ) n).deriv
    rw [e]
    exact DifferentiableOn.fun_finsetProd fun j _ => (differentiableOn_iter hψ hW j).const_mul 2
  have hmul : ∀ μ ∈ ball (0 : ℂ) 1, m n (ψ μ) (W μ) = μ :=
    hma.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id hprec hr₁b (hfreq _ _ fun r h2 h3
        => (hper r h2 h3).2)
  -- the center of the critical basin
  set z : ℂ → ℂ := fun μ => φ μ 0
  have hzc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt z μ := fun μ hμ =>
    ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun μ : ℂ => (μ, (0 : ℂ)))
        (NB.continuousAt hn hψ.continuousOn hφ hμ hb0)
      (continuousAt_id.prodMk continuousAt_const)
  have hzf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[n] (z μ) = z μ := fun μ hμ => (hφ μ hμ).fix
  have hz0 : z 0 = 0 := by
    have h2 := hφ 0 hb0
    obtain ⟨p, hp, hp0⟩ := h2.zero
    have h3 : m n (ψ 0) (φ 0 0) = 0 := h2.mult (by simp)
    -- some iterate of the center is `0`
    have h4 : ∃ i < n, (f (ψ 0))^[i] (φ 0 0) = 0 := by
      have e : m n (ψ 0) (φ 0 0) = ∏ j ∈ Finset.range n, 2 * (f (ψ 0))^[j] (φ 0 0) :=
          (iter_deriv _ _ n).deriv
      rw [e, Finset.prod_eq_zero_iff] at h3
      obtain ⟨i, hi, h5⟩ := h3
      exact ⟨i, Finset.mem_range.1 hi, by simpa using h5⟩
    obtain ⟨i, hi, h5⟩ := h4
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h5
    · exact absurd ⟨p, hp, hp0.trans h5.symm⟩ (h2.disj i hi0 hi 0 hb0)
  -- the set where the two points agree
  have hopen : IsOpen {μ | μ ∈ ball (0 : ℂ) 1 ∧ z μ = W μ} := by
    rw [isOpen_iff_mem_nhds]
    rintro μ₀ ⟨hμ₀, he⟩
    have hd : HasDerivAt (f (ψ μ₀))^[n] μ₀ (W μ₀) := by
      have := iter_deriv (ψ μ₀) (W μ₀) n
      rwa [← this.deriv, show deriv (f (ψ μ₀))^[n] (W μ₀) = μ₀ from hmul μ₀ hμ₀] at this
    have hne : μ₀ ≠ 1 := fun h => by
      rw [h, mem_ball_zero_iff, norm_one] at hμ₀
      exact lt_irrefl _ hμ₀
    obtain ⟨γ, -, -, -, hu⟩ := exists_cont (hfix μ₀ hμ₀) hd hne
    have hψc : ContinuousAt ψ μ₀ := (hψa μ₀ hμ₀).continuousAt
    have t1 : Tendsto (fun μ => (ψ μ, W μ)) (𝓝 μ₀) (𝓝 (ψ μ₀, W μ₀)) := hψc.prodMk (hWa μ₀
        hμ₀).continuousAt
    have t2 : Tendsto (fun μ => (ψ μ, z μ)) (𝓝 μ₀) (𝓝 (ψ μ₀, W μ₀)) :=
        by rw [← he]; exact hψc.prodMk (hzc μ₀ hμ₀)
    filter_upwards [isOpen_ball.mem_nhds hμ₀, t1.eventually hu, t2.eventually hu] with μ hμ a1 a2
    exact ⟨hμ, (a2 (hzf μ hμ)).trans (a1 (hfix μ hμ)).symm⟩
  have hopen' : IsOpen {μ | μ ∈ ball (0 : ℂ) 1 ∧ z μ ≠ W μ} := by
    rw [isOpen_iff_mem_nhds]
    rintro μ₀ ⟨hμ₀, he⟩
    filter_upwards [isOpen_ball.mem_nhds hμ₀, ((hzc μ₀ hμ₀).prodMk (hWa μ₀
        hμ₀).continuousAt).eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)] with μ hμ a1
    exact ⟨hμ, a1⟩
  have hsub : ball (0 : ℂ) 1 ⊆ {μ | μ ∈ ball (0 : ℂ) 1 ∧ z μ = W μ} := by
    refine hprec.subset_left_of_subset_union hopen hopen' ?_ (fun μ hμ => ?_) ⟨0, hb0, hb0,
        hz0.trans hW0.symm⟩
    · exact Set.disjoint_left.2 fun μ h2 h3 => h3.2 h2.2
    · by_cases h : z μ = W μ
      exacts [Or.inl ⟨hμ, h⟩, Or.inr ⟨hμ, h⟩]
  exact fun μ hμ => ⟨φ μ, hφ μ hμ, (hsub hμ).2⟩

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp)
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)

/--
**[Jas26b, Proposition 11.3(b)]**, NEW, PROVED where used (`ArmWire.prop113b`), for one of the two
rays `R_±` at the vertex of `D_1` that are adjacent to the arm of `D_1`: for every `a ≥ 1` there
are `K` and `N`
such that at the center of every satellite component with last denominator `k ≥ N` in a chain with
denominators at most `p` (`Delay.Chain`), the lift, from its landing point on,
of this ray to the based disk at the vertex lies in `D_a = {|u| < 1 - a/k}` from the depth `n K U`
on, `U = 1 + log²(2p)`. Here `S` is the component, `E` and `M` are the
configuration at its center and its based disks (`M.P i` is the one at the vertex `E.v i`), `θ`
are the external angles of the portrait rays, and `L d` is the lift of the point
of depth `d`. The paper has the bound `n (2L² + C₁₇ √L + C₁₇ a)`, `L = log (10 p)`, which is at
most `n K_a U`. The constants `κ`, `εF`, `C₁`, `C` are absolute.
-/
def Prop113b (Y : ℂ → ℂ → ℂ) (κ εF : ℝ) : Prop :=
  ∀ C₁ C : ℝ,
    1 ≤ C₁ →
      1 ≤ C →
        ∀ a : ℝ,
          1 ≤ a →
            ∃ (K : ℝ) (N : ℕ),
              ∀ (p : ℕ) (S : SatComp κ εF) (θ : ℤ → ℝ),
                Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
                  S.k ≤ p →
                    N ≤ S.k →
                      Ang Y S.ψ S.nm S.k S.V θ →
                        ∀ (E : Config C) (M : Config.Models E) (s : ℤ),
                          E.c = S.ψ 0 →
                            E.k = S.k →
                              E.nm = S.nm →
                                E.ClosedBasins →
                                  (∀ i, E.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)) →
                                    ∃ (j : ℤ) (L : ℝ → ℂ),
                                      ContinuousOn L (Ici ((S.k * S.nm : ℕ) * K * Up p)) ∧
                                        Tendsto L atTop (𝓝 0) ∧
                                          ∀ d ∈ Ici ((S.k * S.nm : ℕ) * K * Up p),
                                            L d ∈ ball (0 : ℂ) (1 - a / S.k) ∧
                                              M.P (j - s) (L d) =
                                                Y (exp (dp (θ j) d)) (S.ψ 0)

lemma one_le_Up (p : ℕ) : 1 ≤ Up p := by unfold Up; nlinarith [sq_nonneg (Real.log (2 * p))]

/-- real multipliers as `e^{-1/J}` -/
lemma sJ_real {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ J : ℝ, 0 < J ∧ Real.exp (-1 / J) = r ∧ sJ J = Real.log (1 - r) + π * I :=
  by
  have hl := Real.log_neg h0 h1
  have e : Real.exp (-1 / (-1 / Real.log r)) = r := by
    rw [show -1 / (-1 / Real.log r) = Real.log r by field_simp, Real.exp_log h0]
  exact ⟨-1 / Real.log r, div_pos_of_neg_of_neg (by norm_num) hl, e, by rw [sJ, e]⟩

/--
**The setting `Visits.Sat` of Sections 15 and 16** for an actual component: `X`, `D` are the
output of `SatAll.exists_collarSat`.
-/
theorem exists_visits (hB : BasinFact) {κ εF Cδ ε εF₄ cs : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hεκ : ε ≤ κ / 4) (hεF : ε ≤ εF₄ / 4) (hεc : ε ≤ cs) (S : SatComp κ εF)
    (h4 : ∀ (j : ℕ) (μ : ℂ), 2 ≤ j → ‖μ‖ < 1 + εF₄ / j ^ 2 → ‖S.ψ μ‖ ≤ 3)
    (h42 :
      ∀ (N : ℕ) (μ : ℂ),
        1 ≤ N →
          ‖μ - 1‖ ≤ cs / N →
            InjOn (fun i : ℕ => (f (S.ψ μ))^[i] 0) (Iic (N * (S.k * S.nm))) ∧
              Gr (S.ψ μ) 0 < ((2 : ℝ) ^ (N * (S.k * S.nm)))⁻¹)
    (X : Near.Cyc.Sat Cδ (Real.log ε)) (D : Disks X) (hn : X.Z.n = S.k * S.nm)
    (hc : X.Z.c = fun s => S.ψ (1 + exp s)) (hW0 : D.W 0 0 = 0) :
    ∃ Z : Visits.Sat Cδ (Real.log ε), Z.toCyc = X.Z ∧ Z.ψ = S.ψ :=
  by
  have hκ0 : 0 < κ := by linarith
  have hψd := S.core.chart.diff
  have hsub : ball (1 : ℂ) ε ⊆ ball 0 (1 + κ) :=
    ball_subset_ball' (by rw [dist_zero_right, norm_one]; linarith)
  have hΛ : Real.exp (Real.log ε) = ε := Real.exp_log hε
  have hn0 : 0 < S.k * S.nm := by rw [← hn]; exact X.Z.n_pos
  refine
    ⟨{ X.Z with
        ψ := S.ψ
        ψ_diff := by rw [hΛ]; exact hψd.mono hsub
        c_eq := fun s _ => by rw [hc]
        c_le := fun μ hμ => by
          rw [hΛ, mem_ball_iff_norm] at hμ
          refine h4 2 μ le_rfl ?_
          have := norm_add_le (μ - 1) 1
          rw [sub_add_cancel, norm_one] at this
          norm_num; linarith
        cor_4_2a := fun N hN μ hμ => by
          rw [hΛ] at hμ
          have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
          obtain ⟨h1, h2⟩ := h42 N μ hN (by rw [le_div_iff₀ hN0]; linarith)
          refine ⟨by rw [hn]; exact h1, fun g hg => ?_⟩
          rw [(isGreen_iff _ g).1 hg, Real.rpow_neg two_pos.le]
          refine h2.trans_le (le_of_eq ?_)
          congr 1
          rw [← Real.rpow_natCast, hn]; congr 1; push_cast; ring
        lemma_5_1a := fun t ht ht0 => ?_ },
      rfl, rfl⟩
  have hcyc := S.core.cyc
  have hψ1 : DifferentiableOn ℂ S.ψ (ball 0 1) := hψd.mono (ball_subset_ball (by linarith))
  have hper :
    ∀ r : ℝ,
      1 - ε < r →
        r < 1 →
          (f (S.ψ r))^[S.k * S.nm] (D.W 0 r) = D.W 0 r ∧
            m (S.k * S.nm) (S.ψ r) (D.W 0 r) = r ∧
              D.W 0 r = X.Z.w 0 (Real.log (1 - r) + π * I) :=
    fun r h1 h2 =>
    by
    obtain ⟨J, hJ, e1, e2⟩ := sJ_real (by linarith : 0 < r) h2
    have hre : (sJ J).re < Real.log ε := by
      rw [Near.Cyc.sJ_re, e1]; exact Real.log_lt_log (by linarith) (by linarith)
    have e3 := D.W_eq 0 J hJ hre
    rw [e1] at e3
    have e4 : (1 : ℂ) + exp (sJ J) = r := by rw [Near.Cyc.exp_sJ hJ, e1]; push_cast; ring
    have e5 : X.Z.c (sJ J) = S.ψ r := by rw [hc]; simp only [e4]
    have h3 := X.Z.mult 0 _ hre
    have h4 : (f (X.Z.c (sJ J)))^[X.Z.n] (X.Z.w 0 (sJ J)) = X.Z.w 0 (sJ J) :=
      by
      have := Near.Cyc.iter_w (Z := X.Z) hre 0 X.Z.n
      rw [this, X.Z.per]
    rw [e5, hn, e4, ← e3] at h3
    rw [e5, hn, ← e3] at h4
    exact ⟨h4, h3.deriv, by rw [e3, e2]⟩
  set r : ℝ := 1 - Real.exp t with hr
  have hrt := Real.exp_pos t
  have h1 : 1 - ε < r := by have := (Real.lt_log_iff_exp_lt hε).1 ht; linarith
  have h2 : r < 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact h2
  obtain ⟨φ, hφ, hφ0⟩ :=
    basin_label hB hn0 hψ1 hcyc (D.W_diff 0) hW0 (by linarith : 0 < 1 - ε) (by linarith)
      (fun r h1 h2 => ⟨(hper r h1 h2).1, (hper r h1 h2).2.1⟩) r hrb
  have e6 : exp (t + π * I) = -(Real.exp t : ℂ) := by
    rw [exp_add, exp_pi_mul_I, ofReal_exp]; ring
  have e7 : (1 : ℂ) + exp (t + π * I) = r := by rw [e6, hr]; push_cast; ring
  have hr2 : (1 : ℂ) + r ≠ 0 :=
    by
    have : (1 : ℝ) + r ≠ 0 := by linarith
    exact_mod_cast this
  have hr3 : (1 : ℂ) - r ≠ 0 :=
    by
    have : (1 : ℝ) - r ≠ 0 := by linarith
    exact_mod_cast this
  refine ⟨φ, 1, -r, hφ.diff, hφ.inj, ?_, ?_, norm_one, by rw [e7]; ring, ?_, fun b hb => ?_⟩
  · rw [hφ0, (hper r h1 h2).2.2, hr, sub_sub_cancel, Real.log_exp]
  · obtain ⟨p, hp, hp0⟩ := hφ.zero; exact ⟨p, hp, hp0⟩
  · rw [map_neg, conj_ofReal, sub_neg_eq_add, one_mul, div_self hr2]
  · rw [hc, hn]
    simp only [e7]
    rw [hφ.eqn b hb, Bl]
    congr 1
    rw [conj_ofReal, map_neg, conj_ofReal]
    have hb1 : 1 + (r : ℂ) * b ≠ 0 := fun h =>
      by
      have h3 : ‖(r : ℂ) * b‖ = 1 := by
        rw [show (r : ℂ) * b = -1 by linear_combination h]
        simp
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le] at h3
      nlinarith [mem_ball_zero_iff.1 hb, norm_nonneg b]
    have hb2 : 1 - (r : ℂ) + r * (1 - r) * b ≠ 0 := by
      rw [show 1 - (r : ℂ) + r * (1 - r) * b = (1 - r) * (1 + r * b) by ring];
      exact mul_ne_zero hr3 hb1
    rw [show 1 - -(r : ℂ) * b = 1 + r * b by ring, mul_div_assoc', div_eq_div_iff hb2 hb1]
    ring

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp)
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)

/-! ## 4. The class of the actual components -/

/--
`X`, `D` come from a satellite component `S` in a chain with denominators at most `p`, with `U = 1
+ log²(2p)`.
-/
def Cls (Y : ℂ → ℂ → ℂ) (κ εF C₁ C a₀ : ℝ) (k₁ : ℕ) {Cδ Λ : ℝ} (X : Near.Cyc.Sat Cδ Λ)
    (D : Disks X) : Prop :=
  Nonempty (Mid X D) ∧
    (k₁ ≤ X.Z.k → ∀ j, InjOn (D.cov j) (ball 0 (1 - a₀ / X.Z.k))) ∧
      ∃ (p : ℕ) (S : SatComp κ εF) (θ : ℤ → ℝ),
        Delay.Chain κ C₁ p S.ψ (S.k * S.nm) ∧
          S.k ≤ p ∧
            Ang Y S.ψ S.nm S.k S.V θ ∧
              X.U = Up p ∧
                X.Z.k = S.k ∧
                  X.Z.n = S.k * S.nm ∧
                    ∃ (E : Config C) (M : Config.Models E) (t s : ℤ),
                      E.c = S.ψ 0 ∧
                        E.k = S.k ∧
                          E.nm = S.nm ∧
                            E.ClosedBasins ∧
                              (∀ i, E.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)) ∧
                                (∀ j, D.cov j = M.P (j + t - s)) ∧
                                  ∀ j d, X.R.pt j d 0 = Y (exp (dp (θ (j + t)) d)) (S.ψ 0)

/--
**Proposition 17.7 (entry) for the class of the actual components**, from Proposition 11.3(b).
-/
theorem entry_cls (hS : Near.Schottky) (hSl : Moving.Slodkowski) {Y : ℂ → ℂ → ℂ}
    {κ εF C₁ C a₀ : ℝ} {k₁ : ℕ} {Cδ Λ : ℝ} (hCδ : 0 < Cδ) (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    (ha₀ : 1 ≤ a₀) (h113 : Prop113b Y κ εF) :
    Entry {X : Near.Cyc.Sat Cδ Λ | ∃ D : Disks X, Cls Y κ εF C₁ C a₀ k₁ X D} :=
  by
  set 𝓒 := {X : Near.Cyc.Sat Cδ Λ | ∃ D : Disks X, Cls Y κ εF C₁ C a₀ k₁ X D}
  have hD : ∀ X, ∀ hX : X ∈ 𝓒, Cls Y κ εF C₁ C a₀ k₁ X (Classical.choose hX) := fun X hX =>
    Classical.choose_spec hX
  refine
    Near.Cyc.prop_17_7 hCδ hS hSl (D := fun X hX => Classical.choose hX)
      ⟨a₀, ha₀, k₁, fun X hX => (hD X hX).2.1⟩
      (Near.Cyc.lemma_17_4 (fun X hX => (hD X hX).1.some) fun a ha => ?_)
  obtain ⟨K, N, H⟩ := h113 C₁ C hC₁ hC a ha
  refine ⟨K, N, fun X hX hk => ?_⟩
  obtain ⟨-, -, p, S, θ, h1, h2, h3, h4, h5, h6, E, M, t, s, e1, e2, e3, e4, e5, e6, e7⟩ :=
    hD X hX
  obtain ⟨j, L, b1, b2, b3⟩ := H p S θ h1 h2 (h5 ▸ hk) h3 E M s e1 e2 e3 e4 e5
  refine ⟨j - t, L, ?_, b2, fun d hd => ?_⟩
  · rw [h6, h4]; exact b1
  · rw [h6, h4] at hd
    obtain ⟨b4, b5⟩ := b3 d hd
    refine ⟨by rw [h5]; exact b4, ?_⟩
    rw [e6, e7, sub_add_cancel]; exact b5

/--
**`ParamRays.Full` for the actual components**, with `Entry` for their class. All constants are
chosen before the component.
-/
theorem exists_full (hS : Near.Schottky) (hSl : Moving.Slodkowski) (hB : BasinFact)
    (hP : ParabolicFact) (hJ : JordanFact) (hL : LeauFatou) (hU : CuspUniformization)
    (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) {Y : ℂ → ℂ → ℂ}
    (hY : Boe Y) (h113 : Prop113b Y κ εF) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ ε₁ : ℝ,
      0 < ε₁ ∧
        ∀ ε : ℝ,
          0 < ε →
            ε ≤ ε₁ →
              ∃ Cδ : ℝ,
                0 < Cδ ∧
                  ∃ 𝓒 : Set (Near.Cyc.Sat Cδ (Real.log ε)),
                    Entry 𝓒 ∧
                      ∀ (p : ℕ) (S : SatComp κ εF) (θ : ℤ → ℝ),
                        Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
                          S.k ≤ p →
                            Ang Y S.ψ S.nm S.k S.V θ →
                              ∃ X : Full Cδ (Real.log ε),
                                X.sat ∈ 𝓒 ∧
                                  X.Y.ψ = S.ψ ∧
                                    X.n = S.k * S.nm ∧
                                      X.k = S.k ∧
                                        X.U = Up p ∧
                                          X.B = fun v ζ => Y (exp ζ) (S.ψ (exp v)) :=
  by
  obtain ⟨C, hC, ε₀, hε₀, H⟩ := exists_collarSat hS hB hP hJ hL hU hU' hGB hκ hεF hFκ
  obtain ⟨εF₄, cs, h40, h41, h42, h43, H4⟩ := section_4 hU hGB hκ
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
  have hκ0 := hκ.1
  have hκ2 := hκ.2
  refine ⟨min ε₀ cs, lt_min hε₀ h42, fun ε hε hεle => ?_⟩
  have hεc : ε ≤ cs := hεle.trans (min_le_right _ _)
  obtain ⟨Cδ, a₀, hCδ, ha₀, k₁, H⟩ := H ε hε (hεle.trans (min_le_left _ _))
  refine
    ⟨Cδ, hCδ, {X | ∃ D : Disks X, Cls Y κ εF C₁ C a₀ k₁ X D},
      entry_cls hS hSl hCδ hC₁ hC ha₀ h113, fun p S θ hch hkp hθ => ?_⟩
  have hψ1 : DifferentiableOn ℂ S.ψ (ball 0 1) :=
    S.core.chart.diff.mono (ball_subset_ball (by linarith))
  have hM : ∀ μ : ℂ, ‖μ‖ < 1 → S.ψ μ ∈ M := fun μ hμ => by
    obtain ⟨z, hz⟩ := S.comp.att μ hμ; exact hz.mem_M hA hμ
  obtain ⟨X, D, hMid, x1, x2, x3, x4, x5, E, MM, t, s, e1, e2, e3, e4, e5, e6, e7, e8, -⟩ :=
    H { S with portrait := hθ.portrait hY hψ1 hM } (Up p) (one_le_Up p)
  simp only at x2 x3 x4 x5 e1 e2 e3 e5 e6 e8
  have hpt : ∀ j d μ, X.R.pt j d μ = Y (exp (dp (θ (j + t)) d)) (S.ψ μ) := fun j d μ => by
    rw [e8]; rfl
  have hn2 : 2 ≤ S.k * S.nm := by
    have h1 := S.core.two_le; have h2 := S.core.nm_pos; nlinarith
  obtain ⟨f1, -, -, f4, -⟩ := H4 S.ψ _ S.comp
  obtain ⟨Z, z1, z2⟩ :=
    exists_visits hB hε (by linarith) (by linarith) (by linarith) hεc S
      (fun j μ hj hμ => (f1 j μ hj hμ).2.2)
      (fun N μ hN hμ => ⟨(f4 hn2 N μ hN (Or.inr hμ)).1, (f4 hn2 N μ hN (Or.inr hμ)).2.1⟩) X
      D x3 x4 (by rw [← e5 0]; exact E.w_zero)
  have hcls : Cls Y κ εF C₁ C a₀ k₁ X D :=
    ⟨hMid, by rw [x2]; exact x5, p, S, θ, hch, hkp, hθ, x1, x2, x3, E, MM, t, s, e1, e2, e3,
      e4, e6, e7, fun j d => hpt j d 0⟩
  obtain ⟨Zc, A, R, U, hU1⟩ := X
  simp only at z1 hpt x1 x2 x3
  subst z1
  refine
    ⟨{  Y := Z, A := A, R := R, U := U, one_le := hU1, θ := fun j => θ (j + t),
        B := fun v ζ => Y (exp ζ) (S.ψ (exp v)), G := fun v => Gr (S.ψ (exp v)),
        bot := fun v _ => by rw [z2]; exact hY.bot _
        joint := fun v ζ hv hζ => ?_
        pt_eq := fun j d v _ _ => hpt j d (exp v) }, ⟨D, hcls⟩, z2, x3, x2, x1, rfl⟩
  obtain ⟨h1, h2⟩ := one_lt_exp hζ
  have h3 := Visits.exp_mem hv
  rw [Real.exp_log hε] at h3
  have h4 : AnalyticAt ℂ S.ψ (exp v) :=
    S.core.chart.diff.analyticAt
      (isOpen_ball.mem_nhds
        (ball_subset_ball' (by rw [dist_zero_right, norm_one]; linarith) h3))
  have h5 : AnalyticAt ℂ (fun q : ℂ × ℂ => S.ψ (exp q.1)) (v, ζ) :=
    AnalyticAt.comp (g := S.ψ) (f := fun q : ℂ × ℂ => exp q.1) h4
      (AnalyticAt.cexp analyticAt_fst)
  have h6 : AnalyticAt ℂ (fun q : ℂ × ℂ => (exp q.2, S.ψ (exp q.1))) (v, ζ) :=
    (AnalyticAt.cexp analyticAt_snd).prod h5
  exact
    AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun q : ℂ × ℂ =>
      (exp q.2, S.ψ (exp q.1))) (hY.an _ _ h1 h2) h6

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)

/-! ## 5. The parameter plane -/

/--
the angle `0.A A A ...`, for the binary word `A` of length `n` that belongs to the tuning word `w`
of period `n`
-/
noncomputable def tA (T : TuningData) (A : List T.P → ℕ) (w : List T.P) : ℝ :=
  A w / ((2 : ℝ) ^ T.wordPeriod w - 1)

/-- the wake of the component `T.main w` -/
noncomputable def Wak (T : TuningData) (Φ : ℂ → ℂ) (A B : List T.P → ℕ) (w : List T.P) :
    Set ℂ :=
  Crossing.wake Φ (tA T A w) (tA T B w) (T.root w) (T.center w)

/--
**The parameter rays at the roots of the components of satellite words.** ALL FIELDS ARE PROVED
where used (`ParamFacts.param`). `A w < B w` are the binary words of the angles of the two
parameter rays
that land at the root of `T.main w`. -/
structure Param (T : TuningData) (rot : T.P → ℝ) (Φ : ℂ → ℂ) (A B : List T.P → ℕ) :
    Prop where
  /--
  the two angles have period `n` under doubling, and `0` is not one of them [Mil00b, Theorem 1.2]
  -/
  lt : ∀ w, w ≠ [] → (∀ j ∈ w, T.satellite j) → A w < B w
  lt_max : ∀ w, w ≠ [] → (∀ j ∈ w, T.satellite j) → B w < 2 ^ T.wordPeriod w - 1
  /-- [Mil00b, Theorem 1.2] -/
  land₀ :
    ∀ w,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) → Tendsto (rayG Φ (tA T A w)) (𝓝[>] 0) (𝓝 (T.root w))
  land₁ :
    ∀ w,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) → Tendsto (rayG Φ (tA T B w)) (𝓝[>] 0) (𝓝 (T.root w))
  /--
  no other ray lands at the root [Mil00b, Theorem 1.2 and Remark 9.4]; here for the angles that
  are periodic or preperiodic under doubling
  -/
  only :
    ∀ w,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) →
          ∀ x : ℝ,
            (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) →
              Tendsto (rayG Φ x) (𝓝[>] 0) (𝓝 (T.root w)) →
                ∃ m : ℤ, x = tA T A w + m ∨ x = tA T B w + m
  /-- the rays in the wake are those with angles in `(ϑ₀, ϑ₁)` [Mil00b, Theorem 1.2] -/
  out :
    ∀ w,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) →
          ∀ x ∈ Ioo (tA T B w) (tA T A w + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ Wak T Φ A B w
  /--
  [Mil00b, Corollary 9.2]: the cycle that is attracting in the parent continues over the wake, and
  is repelling there. As `MLC.CopyWake`, with the wake named.
  -/
  wake :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {ξ : ℂ} {V : ℂ → ℂ},
            κ ∈ Ioo (0 : ℝ) (1 / 2) →
              SatCore κ εF ψp ψ (T.wordPeriod w) (T.period i) ξ V →
                ψp '' ball 0 1 = T.main w →
                  ψ '' ball 0 1 = T.main (w ++ [i]) →
                    ∃ mm,
                      Wake ψp ψ mm (Wak T Φ A B (w ++ [i])) ∧
                        DifferentiableOn ℂ mm (Wak T Φ A B (w ++ [i]))
  /-- the copy lies in the wake, except its root [Mil00b, Section 8 and Theorem 8.2] -/
  copy :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          Subtype.val '' T.copy (w ++ [i]) ⊆
            insert (T.root (w ++ [i])) (Wak T Φ A B (w ++ [i]))
  /--
  Douady's tuning of angles [Dou86, Section 7, Theorem 2], for the angle with the purely periodic
  binary expansion `0.x x x ...`: if its ray lands at `y ∈ M`, then the ray of the
    angle in which the digits `0`, `1` are replaced by the words `A w`, `B w` lands at the tuned
    point.
  -/
  tune :
    ∀ w,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) →
          ∀ x : List ℕ,
            x ≠ [] →
              (∀ b ∈ x, b = 0 ∨ b = 1) →
                ∀ y : M,
                  Tendsto (rayG Φ (Sib.ang 1 x)) (𝓝[>] 0) (𝓝 (y : ℂ)) →
                    Tendsto
                      (rayG Φ
                        (Sib.ang (T.wordPeriod w)
                          (x.map fun b => if b = 0 then A w else B w)))
                      (𝓝[>] 0) (𝓝 ((T.comp w y : M) : ℂ))
  /--
  the ray of angle `1/(2^q - 1)` lands at the point of internal angle `1/q` of the main cardioid
  (classical, Douady-Hubbard; it follows from [Mil00b, Theorem 1.2, Lemmas 2.5, 2.6], see
    [Jas26b, proof of Proposition 14.1(b)]) -/
  first :
    ∀ q : ℕ,
      2 ≤ q →
        Tendsto (rayG Φ (1 / (2 ^ q - 1))) (𝓝[>] 0) (𝓝 (Chart.cardioid (Chart.e (1 / q))))
  /-- every satellite of the main cardioid belongs to `T` -/
  all : ∀ q : ℕ, 2 ≤ q → ∃ i, T.satellite i ∧ Chart.e (rot i) = Chart.e (1 / q)

lemma sat_snoc {T : TuningData} {w : List T.P} {i : T.P} (hw : ∀ j ∈ w, T.satellite j)
    (hi : T.satellite i) : ∀ j ∈ w ++ [i], T.satellite j := fun j hj =>
  by
  rcases List.mem_append.1 hj with h | h
  · exact hw j h
  · rw [List.mem_singleton.1 h]; exact hi

lemma root_ne {T : TuningData} [T.Quarter] (w : List T.P) (i : T.P) :
    T.root w ≠ T.root (w ++ [i]) := fun h =>
  ne_root (T := T) (w := w) (i := i) ⟨_, ⟨_, rfl⟩, rfl⟩ h.symm

/-- two rays that meet have the same angle, so they are the same -/
lemma ray_meet {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) {x y G G' : ℝ} (hG : 0 < G) (hG' : 0 < G')
    (h : rayG Φ x G = rayG Φ y G') : rayG Φ x = rayG Φ y :=
  by
  have h1 :=
    hΦ.inj (by rw [mem_ofPred_eq, Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG)
      (by rw [mem_ofPred_eq, Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG') h
  have h2 : G = G' := by have := congrArg norm h1; rwa [Crossing.norm_exp_ray,
      Crossing.norm_exp_ray, Real.exp_eq_exp] at this
  subst h2
  rw [exp_add, exp_add] at h1
  have h3 := mul_left_cancel₀ (exp_ne_zero _) h1
  funext t
  rw [rayG, rayG, exp_add, exp_add, h3]

/-- **The wakes of a chain are nested.** -/
lemma nest {T : TuningData} [T.Quarter] {rot : T.P → ℝ} {Φ : ℂ → ℂ} (hΦ : ExtMap Φ)
    {A B : List T.P → ℕ} (P : Param T rot Φ A B) {v : List T.P} {j i : T.P}
    (hv : ∀ j ∈ v, T.satellite j) (hj : T.satellite j) (hi : T.satellite i) {κ : ℝ}
    (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} (hp : DifferentiableOn ℂ ψp (ball 0 (1 + κ)))
    (hp1 : ψp 1 = T.root (v ++ [j])) (hψ : ψ '' ball 0 1 = T.main (v ++ [j] ++ [i]))
    {mm : ℂ → ℂ} (hW : Wake ψp ψ mm (Wak T Φ A B (v ++ [j] ++ [i])))
    (hd : DifferentiableOn ℂ mm (Wak T Φ A B (v ++ [j] ++ [i]))) :
    Wak T Φ A B (v ++ [j] ++ [i]) ⊆ Wak T Φ A B (v ++ [j]) :=
  by
  set w := v ++ [j]
  have hw : ∀ j ∈ w, T.satellite j := sat_snoc hv hj
  have hw0 : w ≠ [] := by simp [w]
  set W' := Wak T Φ A B (w ++ [i])
  have hc' : T.center (w ++ [i]) ∈ W' :=
    hW.sub
      (hψ ▸ T.center_mem_main _)
        -- the root of `w` is not in the smaller wake
  have hroot : T.root w ∉ W' := fun h =>
    by
    have h1 : ContinuousAt ψp 1 :=
      (hp.differentiableAt
          (isOpen_ball.mem_nhds
            (by rw [mem_ball_zero_iff, norm_one]; linarith))).continuousAt
    have h2 : ContinuousAt mm (ψp 1) := by rw [hp1]; exact (hd.differentiableAt
        (hW.isOpen.mem_nhds h)).continuousAt
    have h3 : Tendsto (fun μ => ‖mm (ψp μ)‖) (𝓝[ball 0 1] 1) (𝓝 ‖mm (ψp 1)‖) :=
      ((ContinuousAt.comp (g := mm) h2 h1).norm).tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff, norm_one]
    have h4 : ‖mm (ψp 1)‖ ≤ 1 :=
      le_of_tendsto h3
        (by
          filter_upwards [self_mem_nhdsWithin] with μ hμ using (hW.par _ ⟨μ, hμ, rfl⟩).1.le)
    rw [hp1] at h4
    exact absurd (hW.rep _ h) (not_lt.2 h4)
  have hrM : ∀ u : List T.P, T.root u ∈ M := fun u =>
    (T.comp u _).property
      -- no ray of `w` meets the smaller wake
  have hray :
    ∀ ϑ : ℝ,
      Tendsto (rayG Φ ϑ) (𝓝[>] 0) (𝓝 (T.root w)) → ∀ G : ℝ, 0 < G → rayG Φ ϑ G ∉ W' :=
    fun ϑ hl G hG hx =>
    by
    set R := (fun G => if 0 < G then rayG Φ ϑ G else T.root w) '' Ici 0
    have hR : IsPreconnected R :=
      isPreconnected_Ici.image _
        (Crossing.continuousOn_landing (Crossing.continuousOn_rayG hΦ ϑ) hl)
    have ne :
      ∀ ϑ' : ℝ,
        Tendsto (rayG Φ ϑ') (𝓝[>] 0) (𝓝 (T.root (w ++ [i]))) →
          ∀ s t : ℝ, 0 < s → 0 < t → rayG Φ ϑ' s ≠ rayG Φ ϑ t :=
      fun ϑ' hl' s t hs ht h => by
      rw [ray_meet hΦ hs ht h] at hl'
      exact root_ne w i (tendsto_nhds_unique hl hl')
    have hsub : R ⊆ (cut Φ (tA T A (w ++ [i])) (tA T B (w ++ [i])) (T.root (w ++ [i])))ᶜ :=
      by
      have hne : w ++ [i] ≠ [] := by simp
      rintro _ ⟨t, ht, rfl⟩ hcut
      by_cases h0 : 0 < t
      · simp only [ite_eq_left h0] at hcut
        rcases hcut with (⟨s, hs, h⟩ | ⟨s, hs, h⟩) | h
        · exact ne _ (P.land₀ _ hne (sat_snoc hw hi)) s t hs h0 h
        · exact ne _ (P.land₁ _ hne (sat_snoc hw hi)) s t hs h0 h
        · exact Crossing.rayG_notMem hΦ ϑ h0 (h ▸ hrM _)
      · simp only [ite_eq_right h0] at hcut
        rcases hcut with (⟨s, hs, h⟩ | ⟨s, hs, h⟩) | h
        · exact Crossing.rayG_notMem hΦ _ hs (h ▸ hrM _)
        · exact Crossing.rayG_notMem hΦ _ hs (h ▸ hrM _)
        · exact root_ne w i h
    have h1 :=
      hR.subset_connectedComponentIn (x := rayG Φ ϑ G)
        ⟨G, hG.le, by simp only [ite_eq_left hG]⟩ hsub
    rw [← connectedComponentIn_eq hx] at h1
    exact hroot (h1 ⟨0, self_mem_Ici, by simp⟩)
  have hcw : T.center (w ++ [i]) ∈ Wak T Φ A B w :=
    by
    have h1 : T.center (w ++ [i]) ∈ Subtype.val '' T.copy (w ++ [i]) := ⟨_, ⟨_, rfl⟩, rfl⟩
    rcases P.copy v j hv hj (copy_sub w [i] h1) with h | h
    · exact absurd h (ne_root h1)
    · exact h
  have h2 : W' ⊆ (cut Φ (tA T A w) (tA T B w) (T.root w))ᶜ :=
    by
    rintro x hx ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | rfl)
    exacts [hray _ (P.land₀ w hw0 hw) s hs hx, hray _ (P.land₁ w hw0 hw) s hs hx, hroot hx]
  have h3 :=
    (isPreconnected_connectedComponentIn : IsPreconnected W').subset_connectedComponentIn
      hc' h2
  rwa [← connectedComponentIn_eq hcw] at h3

lemma gam_ang {n : ℕ} (hn : 1 ≤ n) (A B : ℕ) {q j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q) :
    Sib.ang n (List.replicate (j - 1) A ++ B :: List.replicate (q - j) A) = Sib.gam n A B q j := by
  have := Sib.ang_sub (A := A) (B := B) hn h1 hj
  unfold Sib.gam; linarith

/--
**Proposition 14.1(b)**: the ray of angle `γ = 0.(A^{q-1} B)` lands at the root of the component
attached to `T.main w` at the internal angle `1/q`.
-/
lemma land_gam {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {A B : List T.P → ℕ}
    (P : Param T rot Φ A B) {ψ : List T.P → ℂ → ℂ} (h0 : ψ [] = Chart.cardioid)
    (hR :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i)))
    {w : List T.P} (hw0 : w ≠ []) (hw : ∀ j ∈ w, T.satellite j) (hn : 1 ≤ T.wordPeriod w)
    {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (rayG Φ (Sib.gam (T.wordPeriod w) (A w) (B w) q q)) (𝓝[>] 0)
      (𝓝 (ψ w (Chart.e (1 / q)))) :=
  by
  obtain ⟨i, hi, he⟩ := P.all q hq
  have h1 := hR [] i (by simp) hi
  rw [h0, he, List.nil_append] at h1
  have h2 := P.first q hq
  rw [← h1] at h2
  set x : List ℕ := List.replicate (q - 1) 0 ++ 1 :: List.replicate (q - q) 0 with hx
  have e1 : Sib.ang 1 x = 1 / (2 ^ q - 1) := by
    rw [hx, gam_ang le_rfl 0 1 (by omega) le_rfl, Sib.gam]; simp
  rw [← e1] at h2
  have h3 :=
    P.tune w hw0 hw x (by simp [hx])
      (fun b hb =>
        by
        simp only [hx, Nat.sub_self, List.replicate_zero, List.mem_append,
          List.mem_replicate, List.mem_singleton] at hb
        rcases hb with h | h
        exacts [Or.inl h.2, Or.inr h])
      (T.comp [i] ⟨1 / 4, quarter_mem_M⟩) h2
  have e2 :
    x.map (fun b => if b = 0 then A w else B w) =
      List.replicate (q - 1) (A w) ++ B w :: List.replicate (q - q) (A w) :=
    by simp [hx]
  rw [e2, gam_ang hn _ _ (by omega) le_rfl] at h3
  have e3 :
    ((T.comp w (T.comp [i] ⟨1 / 4, quarter_mem_M⟩) : M) : ℂ) = ψ w (Chart.e (1 / q)) := by
    rw [← he, ← hR w i hw hi, TuningData.root, T.comp_append]; rfl
  rwa [e3] at h3

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)

/-! ## 6. `Attached`, chains, `Par`, `Wk`, `Lem2` for the components of satellite words -/

/-- a larger constant can be used in `Chart.Attached` -/
lemma att_mono {κ C C' : ℝ} (hC : 0 < C) (h : C ≤ C') {ψp ψ : ℂ → ℂ} {k : ℕ} {ξ : ℂ}
    {Z m : ℂ → ℂ} {W : Set ℂ} (A : Chart.Attached κ C ψp ψ k ξ Z m W) :
    Chart.Attached κ C' ψp ψ k ξ Z m W :=
  by
  have h1 : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC h
  exact
    { A with
      Z_diff := A.Z_diff.mono (ball_subset_ball (by linarith))
      Z_near := fun μ hμ => (A.Z_near μ (hμ.trans_le h1)).trans (by gcongr)
      Z_bdd := fun μ hμ => (A.Z_bdd μ (hμ.trans_le (by linarith))).trans h }

/-- `Chart.Attached` for a given wake, with a constant `≥ 2` -/
lemma exists_att (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C₁ : ℝ,
      2 ≤ C₁ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
          SatCore κ εF ψp ψ nm k ξ V →
            Comp κ ψp nm →
              ∀ mm W, Wake ψp ψ mm W → ∃ Z, Chart.Attached κ C₁ ψp ψ k ξ Z mm W :=
  by
  obtain ⟨C, hC, H⟩ := AMap.attached_fields hS hB hP hκ hεF hFκ
  refine ⟨max C 2, le_max_right _ _, fun ψp ψ nm k ξ V D hpar mm W hW => ?_⟩
  obtain ⟨Z, h1, h2, h3, h4, h5⟩ := H ψp ψ nm k ξ V D
  exact
    ⟨Z,
      att_mono (by linarith) (le_max_left _ _)
        ⟨D.parent, D.chart, D.two_le, D.prim, D.root, h1, h2, h3, h4,
          h5 mm hW.an (mm_eq hκ.1 D hpar hW), hW.an, hW.par, hW.isOpen, hW.sub, hW.rep⟩⟩

/-- the component of a satellite word is in a chain -/
lemma chain_word {T : TuningData} {rot : T.P → ℝ} {κ εF C₁ : ℝ} {ψ : List T.P → ℂ → ℂ}
    (h0 : ψ [] = Chart.cardioid)
    (hX :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X)
    (hD :
      ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
        SatCore κ εF ψp ψ nm k ξ V →
          Comp κ ψp nm →
            Comp κ ψ (k * nm) → (∃ mm W, Wake ψp ψ mm W) → Delay.Sat κ C₁ ψp ψ nm k)
    {p : ℕ} (w : List T.P) :
    (∀ j ∈ w, T.satellite j) →
      (∀ j ∈ w, T.period j ≤ p) → Delay.Chain κ C₁ p (ψ w) (T.wordPeriod w) :=
  by
  induction w using List.reverseRecOn with
  | nil => intro _ _; rw [h0]; exact Delay.Chain.cardioid
  | append_singleton w i ih =>
    intro hw hp
    have hw' : ∀ j ∈ w, T.satellite j := fun j hj => hw j (by simp [hj])
    obtain ⟨X, e1, e2, e3, e4, -⟩ := hX w i hw' (hw i (by simp))
    have h := hD _ _ _ _ _ _ X.core X.par X.comp X.wake
    rw [e1, e2, e3, e4] at h
    rw [Prim.wordPeriod_snoc, mul_comm]
    exact Delay.Chain.sat (ih hw' fun j hj => hp j (by simp [hj])) h (hp i (by simp))

section
variable {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {A B : List T.P → ℕ} {Cδ ε κ : ℝ}
  {Y : ℂ → ℂ → ℂ} {w : List T.P} {ψ : ℂ → ℂ}

/-- **`ParamRays.Par`** -/
lemma par_of (P : Param T rot Φ A B) (hΦ : ExtMap Φ)
    (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (hε : 0 < ε) (hεκ : ε ≤ κ) (hw0 : w ≠ [])
    (hw : ∀ j ∈ w, T.satellite j) (hc : Chart.IsChart κ ψ) (h1 : ψ 1 = T.root w)
    (X : Full Cδ (Real.log ε)) (hψ : X.Y.ψ = ψ) (hn : X.n = T.wordPeriod w)
    (hB : X.B = fun v ζ => Y (exp ζ) (ψ (exp v))) : Par X Φ (tA T A w) (tA T B w) :=
  by
  have h2 := P.lt w hw0 hw
  have h3 := P.lt_max w hw0 hw
  have h4 : (B w : ℝ) < 2 ^ T.wordPeriod w - 1 :=
    by
    have : B w + 1 < 2 ^ T.wordPeriod w := by omega
    have : (B w : ℝ) + 1 < 2 ^ T.wordPeriod w := by exact_mod_cast this
    linarith
  have h5 : (0 : ℝ) < 2 ^ T.wordPeriod w - 1 := (Nat.cast_nonneg _).trans_lt h4
  exact
    { ext := hΦ
      inj := by rw [hψ, Real.exp_log hε]; exact (hc.inj_circle 1 norm_one).mono (ball_subset_ball
          hεκ)
      crit := fun v L _ hL he => by
        rw [hψ] at he ⊢
        rw [hB]
        simp only
        rw [he]
        exact hYΦ _ (by rw [norm_exp]; exact Real.one_lt_exp_iff.2 hL)
      nonneg := div_nonneg (Nat.cast_nonneg _) h5.le
      lt := div_lt_div_of_pos_right (by exact_mod_cast h2) h5
      lt_one := (div_lt_one h5).2 h4
      per₀ := ⟨A w, by rw [hn, tA, mul_div_cancel₀ _ h5.ne']; simp⟩
      per₁ := ⟨B w, by rw [hn, tA, mul_div_cancel₀ _ h5.ne']; simp⟩
      land₀ := by rw [hψ, h1]; exact P.land₀ w hw0 hw
      land₁ := by rw [hψ, h1]; exact P.land₁ w hw0 hw
      only := by rw [hψ, h1]; exact P.only w hw0 hw }

/-- **`ParamRays.Wk`** -/
lemma wk_of (P : Param T rot Φ A B) (hκ : 0 < κ) (hw0 : w ≠ [])
    (hw : ∀ j ∈ w, T.satellite j) (hc : Chart.IsChart κ ψ) (h1 : ψ 1 = T.root w)
    (hi : ψ '' ball 0 1 = T.main w) (X : Full Cδ (Real.log ε)) (hψ : X.Y.ψ = ψ) :
    Wk X Φ (tA T A w) (tA T B w) (T.center w)
    where
  cont := by rw [hψ]; exact hc.diff.continuousOn.mono (ball_subset_ball (by linarith))
  sub := by rw [hψ, hi]; exact T.main_subset_M w
  mem := by rw [hψ, hi]; exact T.center_mem_main w
  root := by
    rw [hψ, hi, h1]
    rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have := T.comp_injective _ (Subtype.val_injective h)
    rw [this] at hx; exact Crossing.quarter_notMem_Card hx
  out := by rw [hψ, h1]; exact P.out w hw0 hw

/-- **`ParamRays.Lem2`**, from Lemmas 2.2(a) and 2.3(b) -/
lemma lem2_of {C₁ C₂ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 2 ≤ C₁) (hε : 0 < ε)
    (hεκ : ε ≤ κ / 2)
    (h22 :
      0 < ‖deriv ψ 0‖ ∧
        ∀ μ : ℂ,
          ‖μ‖ < 1 + κ / 2 → ‖deriv ψ 0‖ / C₂ ≤ ‖deriv ψ μ‖ ∧ ‖deriv ψ μ‖ ≤ C₂ * ‖deriv ψ 0‖)
    {ψp : ℂ → ℂ} {k : ℕ} {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ}
    (At : Chart.Attached κ C₁ ψp ψ k ξ Z m W) (hpM : ψp '' ball 0 1 ⊆ M)
    (X : Full Cδ (Real.log ε)) (hψ : X.Y.ψ = ψ) :
    Lem2 X ‖deriv ψ 0‖ C₂ (Chart.C₀ C₁) (Chart.RT κ C₁) :=
  by
  have hb : ∀ μ ∈ ball (1 : ℂ) (Real.exp (Real.log ε)), ‖μ‖ < 1 + κ / 2 := fun μ hμ =>
    by
    rw [Real.exp_log hε, mem_ball_iff_norm] at hμ
    have := norm_add_le (μ - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  exact
    ⟨h22.1, fun μ hμ => by rw [hψ]; exact (h22.2 μ (hb μ hμ)).1, fun μ hμ => by
      rw [hψ]
      exact (h22.2 μ (hb μ hμ)).2, fun T hT him => by
      rw [hψ]
      exact hpM (((Chart.lemma_2_3 hκ hC₁ At).2.2.1 T _ _ hT rfl rfl).2.2.1 him).1⟩

end

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)

/-! ## 7. `RecordInputs` -/

/--
**[Jas26b, Proposition 21.5]**, NEW: at every large record with (1.2) and `0 < t` the points of
depth at least `n (q - 4)` of the parameter ray of the sibling, of angle
`γ = 0.(A^{q-1} B)`, have a coordinate `T` with `|T - q| < q^{1/4}`. `ψ` is the chart of the
component of the record (Theorem 2.1, extended to `|μ| < 1 + κ`).
-/
def Prop215 (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) (Φ : ℂ → ℂ) (A B : List T.P → ℕ)
    (κ : ℝ) : Prop :=
  ∃ p₀ : ℕ,
    ∀ l : ℕ → T.P,
      (∀ n, T.satellite (l n)) →
        ∀ n,
          1 ≤ n →
            p₀ ≤ T.period (l n) →
              (∀ k < n, T.period (l k) < T.period (l n)) →
                (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) →
                  0 < rot (l n) →
                    rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
                      ∀ ψ : ℂ → ℂ,
                        WordChart T κ (T.pre l n) ψ →
                          ∀ d : ℝ,
                            (qp θ (T.period (l n)) : ℝ) - 4 ≤ d →
                              ∃ τ : ℂ,
                                coord ψ τ =
                                    rayPt Φ (T.lvlPeriod l n)
                                      (Sib.gam (T.lvlPeriod l n) (A (T.pre l n))
                                        (B (T.pre l n)) (qp θ (T.period (l n)))
                                        (qp θ (T.period (l n))))
                                      d ∧
                                  ‖τ - qp θ (T.period (l n))‖ <
                                    (qp θ (T.period (l n)) : ℝ) ^ (1 / 4 : ℝ)

/-- `Prop215` for the records in the weak sense: no earlier period is larger. -/
def Prop215W (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) (Φ : ℂ → ℂ) (A B : List T.P → ℕ)
    (κ : ℝ) : Prop :=
  ∃ p₀ : ℕ,
    ∀ l : ℕ → T.P,
      (∀ n, T.satellite (l n)) →
        ∀ n,
          1 ≤ n →
            p₀ ≤ T.period (l n) →
              (∀ k < n, T.period (l k) ≤ T.period (l n)) →
                (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) →
                  0 < rot (l n) →
                    rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
                      ∀ ψ : ℂ → ℂ,
                        WordChart T κ (T.pre l n) ψ →
                          ∀ d : ℝ,
                            (qp θ (T.period (l n)) : ℝ) - 4 ≤ d →
                              ∃ τ : ℂ,
                                coord ψ τ =
                                    rayPt Φ (T.lvlPeriod l n)
                                      (Sib.gam (T.lvlPeriod l n) (A (T.pre l n))
                                        (B (T.pre l n)) (qp θ (T.period (l n)))
                                        (qp θ (T.period (l n))))
                                      d ∧
                                  ‖τ - qp θ (T.period (l n))‖ <
                                    (qp θ (T.period (l n)) : ℝ) ^ (1 / 4 : ℝ)

lemma consts {κ C₁ C : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 2 ≤ C₁) (hC : 1 ≤ C) :
    Crossing.Consts C (Chart.C₀ C₁) (Chart.RT κ C₁) (Chart.r₁ κ C₁) :=
  by
  have h0 : 0 < C₁ := by linarith
  have h1 := Chart.r₁_pos hκ.1 h0
  have h2 := Chart.RT_pos (κ := κ) h0
  refine ⟨hC, Chart.C₀_pos h0, le_max_left _ _, ?_, ?_⟩
  · rw [div_lt_iff₀ h2]
    have h3 : 4 * π / Chart.r₁ κ C₁ + 1 ≤ Chart.RT κ C₁ := le_max_right _ _
    have h4 : 4 * π / Chart.r₁ κ C₁ * Chart.r₁ κ C₁ = 4 * π := div_mul_cancel₀ _ h1.ne'
    nlinarith
  · linarith [(Chart.r₁_le κ C₁).1, hκ.2]

/-- **The inputs of Section 22.1 for one record.** `v ++ [j]` is the word of the component `H`,
`v` that of its parent, `v ++ [j] ++ [i]` that of the copy. -/
theorem inputs_of {T : TuningData} [T.Quarter] {rot : T.P → ℝ} {Φ : ℂ → ℂ} {A B : List T.P → ℕ}
    (P : Param T rot Φ A B) (hΦ : ExtMap Φ) {κ εF C₁ C₂ C Cδ ε : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hC₁ : 2 ≤ C₁) (hC : C₂ ≤ C) (hε : 0 < ε) (hεκ : ε ≤ κ / 2) {ψ : List T.P → ℂ → ℂ}
        {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P → T.P → Set ℂ} (hψ0 : ψ [] = Chart.cardioid)
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) (hSC : SatCharts T rot κ ψ μ U)
    (hX : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → ∃ X : SatComp κ εF, IsSatComp T rot ψ
        w i X)
    (hAt : ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ), SatCore κ εF ψp ψ nm k ξ V → Comp κ ψp
        nm → ∀ mm W, Wake ψp ψ mm W → ∃ Z, Chart.Attached κ C₁ ψp ψ k ξ Z mm W)
    (h22 : ∀ ψ : ℂ → ℂ, Chart.IsChart κ ψ → 0 < ‖deriv ψ 0‖ ∧ ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ‖deriv ψ
        0‖ / C₂ ≤ ‖deriv ψ μ‖ ∧ ‖deriv ψ μ‖ ≤ C₂ * ‖deriv ψ 0‖)
    {v : List T.P} {j i : T.P} (hv : ∀ j ∈ v, T.satellite j) (hj : T.satellite j)
        (hi : T.satellite i) {q : ℕ} {Up : ℝ} {J₀ : ℕ}
    (hL : Crossing.Large (rot i) q C (Chart.RT κ C₁) (Chart.r₁ κ C₁) Up J₀) {ψ₀ : ℂ → ℂ}
        (h₀ : Unif ψ₀ (T.main (v ++ [j])) (T.center (v ++ [j])))
    {Y : ℂ → ℂ → ℂ} (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (X : Full Cδ (Real.log ε))
        (hXψ : X.Y.ψ = ψ (v ++ [j])) (hXn : X.n = T.wordPeriod (v ++ [j])) (hXU : X.U = Up)
    (hXB : X.B = fun s ζ => Y (exp ζ) (ψ (v ++ [j]) (exp s)))
    (hgr : ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, ‖J * s‖ ≤ 3 * π / 2 → ∀ g, IsGreen (X.Y.ψ (exp s))
        g → g ≤ C * (2 : ℝ) ^ (-(J * X.n : ℝ)))
    (hcr : ∀ (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a →
      (∀ d : ℝ, C * X.U ≤ d → ∃ T : ℂ, Chart.RT κ C₁ < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₀ d ∧ ‖T
          - d‖ ≤ C * X.U) ∧
      (∀ d : ℝ, C * X.U ≤ d → ∃ T : ℂ, Chart.RT κ C₁ < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₁ d ∧ ‖T
          + d‖ ≤ d / 2) ∧
      ∀ s : ℝ, Lem2 X s C₂ (Chart.C₀ C₁) (Chart.RT κ C₁) → ∀ q : ℕ, C * X.U ≤ q → ∀ γ : ℝ,
          ϑ₀ < γ → γ - ϑ₀ < (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
        ∃ T₀ : ℂ, Chart.RT κ C₁ < ‖T₀‖ ∧ coord X.Y.ψ T₀ = rayPt Φ X.n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ C *
            X.U ∧
          ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, Chart.RT κ C₁ < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n x (q - 4)
              ∧ ‖T - T₀‖ ≤ C * (2 : ℝ) ^ (-(3 * X.n : ℝ)))
    (hsib : ∀ d : ℝ, (q : ℝ) - 4 ≤ d → ∃ τ : ℂ, coord (ψ (v ++ [j])) τ = rayPt Φ (T.wordPeriod (v
        ++ [j]))
      (Sib.gam (T.wordPeriod (v ++ [j])) (A (v ++ [j])) (B (v ++ [j])) q q) d ∧ ‖τ - q‖ < (q : ℝ)
          ^ (1 / 4 : ℝ)) :
    Crossing.Inputs (T.main (v ++ [j])) (T.main v) (Subtype.val '' T.copy (v ++ [j] ++ [i]))
        (T.root (v ++ [j])) (T.center (v ++ [j])) (T.root (v ++ [j] ++ [i])) ‖deriv ψ₀ 0‖
      (ψ (v ++ [j])) (μ (v ++ [j]) i) Φ (rot i) (tA T A (v ++ [j])) (tA T B (v ++ [j]))
          (Sib.gam (T.wordPeriod (v ++ [j])) (A (v ++ [j])) (B (v ++ [j])) q q) (T.wordPeriod (v
          ++ [j])) q
      C (Chart.C₀ C₁) (Chart.RT κ C₁) (Chart.r₁ κ C₁) Up J₀ := by
  have hκ0 := hκ.1
  have hκ2 := hκ.2
  set w := v ++ [j] with hwdef
  have hw : ∀ j ∈ w, T.satellite j := sat_snoc hv hj
  have hw0 : w ≠ [] := by simp [w]
  have hroot : T.root w = ψ v (Chart.e (rot j)) := hSC.root v j hv hj
  have hroot' : T.root (w ++ [i]) = ψ w (Chart.e (rot i)) := hSC.root w i hw hi
  -- the two components
  obtain ⟨S, e1, e2, e3, e4, e5⟩ := hX v j hv hj
  have D := S.core
  have Dp := S.par
  rw [e1, e2, e3, e4, e5] at D
  rw [e1, e3] at Dp
  obtain ⟨S', f1, f2, f3, f4, f5⟩ := hX w i hw hi
  have D' := S'.core
  have Dp' := S'.par
  rw [f1, f2, f3, f4, f5] at D'
  rw [f1, f3] at Dp'
  obtain ⟨mm, hWk, hWd⟩ := P.wake v j hv hj hκ D (hW v hv).image (hW w hw).image
  obtain ⟨mm', hWk', hWd'⟩ := P.wake w i hw hi hκ D' (hW w hw).image (hW _ (sat_snoc hw hi)).image
  obtain ⟨Z, At⟩ := hAt _ _ _ _ _ _ D Dp mm _ hWk
  obtain ⟨Z', At'⟩ := hAt _ _ _ _ _ _ D' Dp' mm' _ hWk'
  have h1 : ψ w 1 = T.root w := by rw [hroot]; exact D.root
  have hch : Chart.IsChart κ (ψ w) := D.chart
  have hchi : ψ w '' ball 0 1 = T.main w := (hW w hw).image
  have hr₁ := (Chart.r₁_le κ C₁).1
  -- the conformal radius
  have hs : ‖deriv ψ₀ 0‖ = ‖deriv (ψ w) 0‖ := by
    have hu : Unif (ψ w) (T.main w) (T.center w) := ⟨hch.diff.mono (ball_subset_ball (by
        linarith)), hch.inj, hchi, hSC.center w hw⟩
    exact le_antisymm (Chart.deriv_le_of_unif koebe h₀ hu) (Chart.deriv_le_of_unif koebe hu h₀)
  have h23 := Chart.lemma_2_3 hκ hC₁ At
  have hnest : Wak T Φ A B (w ++ [i]) ⊆ Wak T Φ A B w := nest hΦ P hv hj hi hκ0 hch.diff h1 (hW _
      (sat_snoc hw hi)).image hWk' hWd'
  have h26 := Chart.lemma_2_6 hκ At' (N := Subtype.val '' T.copy (w ++ [i]))
      (by rw [← hroot']; exact ⟨_, ⟨_, rfl⟩, rfl⟩) (by rw [← hroot']; exact P.copy w i hw hi)
  have hPar := par_of (Y := Y) P hΦ hYΦ hε (by linarith) hw0 hw hch h1 X hXψ hXn hXB
  have hWkk := wk_of P hκ0 hw0 hw hch h1 hchi X hXψ
  have hL2 := lem2_of hκ hC₁ hε hεκ (h22 _ hch)
    At (by rw [(hW v hv).image]; exact T.main_subset_M v) X hXψ
  obtain ⟨c1, c2, c3⟩ := hcr _ _ _ hPar hWkk
  have hn1 : 1 ≤ T.wordPeriod w := (hW w hw).comp.n_pos
  have hq100 := hL.q_ge
  have hq2 : 2 ≤ q := by have : (2 : ℝ) ≤ q := by linarith
                         exact_mod_cast this
  obtain ⟨g1, g2, -⟩ := Sib.gam_bounds hn1 (P.lt w hw0 hw) (P.lt_max w hw0 hw) hq2 (by omega)
      (le_refl q)
  have g2' : Sib.gam (T.wordPeriod w) (A w) (B w) q q - tA T A w < (2 : ℝ) ^ (-(X.n * (q - 1)
      : ℝ)) := by
    refine g2.trans_le (le_of_eq ?_)
    rw [hXn, Real.rpow_neg two_pos.le, one_div, ← Real.rpow_natCast]
    congr 2
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hCU : C * X.U ≤ q := by rw [hXU]; linarith [hL.CU_le]
  have c4 := c3 _ hL2 q hCU _ (sub_pos.1 g1) g2'
  rw [hXψ, hXn, hXU] at c1 c2 c4
  have hSat := hSC.sat w i hw hi
  exact {
    chart_diff := fun z hz => by
      have hz' : ‖z‖ < 1 + κ / 2 := by
        rw [mem_ball_iff_norm] at hz
        have := norm_add_le (z - 1) 1
        rw [sub_add_cancel, norm_one] at this; linarith
      refine ⟨hch.diff.differentiableAt (isOpen_ball.mem_nhds
        (by rw [mem_ball_zero_iff]; linarith)), ?_⟩
      rw [hs]
      exact ((h22 _ hch).2 z hz').2.trans (by gcongr)
    chart_inj := (hch.inj_circle 1 norm_one).mono (ball_subset_ball (by linarith))
    chart_disk := hchi
    chart_one := h1
    chart_attach := hroot'.symm
    parent_side := fun τ hτ him => by
      have := (h23.2.2.1 τ _ _ hτ rfl rfl).2.2.1 him
      rw [(hW v hv).image] at this
      exact this
    copy_closure := by rw [← hchi, hroot']; exact h26.2.1
    copy_parent := by rw [← (hW v hv).image]; exact Set.disjoint_iff_inter_eq_empty.1 (h26.2.2 At
        hnest)
    mult_cont := hSat.diff.continuousOn.mono hSat.sub
    mult_root := by rw [hroot']; exact hSat.μ_root
    mult_chart := fun r hr hr' => by
      rw [hroot']
      exact Chart.lemma_2_7_a hκ0 (Or.inl hch) hSat hr (Chart.closedBall_one_sub hκ0 hr')
    land₀ := P.land₀ w hw0 hw
    land₁ := P.land₁ w hw0 hw
    landγ := by
      have := land_gam P hψ0 hSC.root hw0 hw hn1 hq2
      rwa [show Chart.e (1 / q) = exp (2 * π * I / q) by rw [Chart.e]; congr 1; push_cast; ring]
          at this
    angle_lt := sub_pos.1 g1
    green_le := fun J hJ s hs g hg => by
      have := hgr J hJ s hs g (by rw [hXψ]; exact hg)
      rwa [hXn] at this
    ray₀ := c1
    ray₁ := c2
    connector := c4
    sibling := fun d hd => by
      obtain ⟨τ, h3, h4⟩ := hsib d hd
      refine ⟨τ, ?_, h3, h4⟩
      have h5 := hL.pow_le
      have h6 := hL.RT_le
      have h7 := norm_sub_norm_le (q : ℂ) (q - τ)
      rw [sub_sub_cancel, norm_natCast, norm_sub_rev] at h7
      linarith }

end MLC.RecordWire

namespace MLC.RecordWire
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)

/-- [Mil00b, Corollary 9.2] in the form of `MLC/CopyMult.lean` -/
lemma Param.copyWake {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {A B : List T.P → ℕ}
    (P : Param T rot Φ A B) : CopyWake T := fun w i hw hi {_ _ _ _ _ _} hκ D h1 h2 =>
  by
  obtain ⟨mm, h3, h4⟩ := P.wake w i hw hi hκ D h1 h2
  exact ⟨mm, _, h3, h4, P.copy w i hw hi⟩

end MLC.RecordWire

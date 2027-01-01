/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdC
public import LeanPool.MandelbrotLocalConnectivity.TnAA
public import LeanPool.MandelbrotLocalConnectivity.QchA
public import LeanPool.MandelbrotLocalConnectivity.MilSD

/-! # A continuum of repelling parameters in a wake does not contain the root (`root_off`)

Suppose that it does. Near the satellite root `r` it contains a connected set `E`, `r ∉ E`, with
`r` in the closure (`arm`). Over `E` the cycle of period `n` that is born at `r` repels, so rays
land on it. Their
period is `n q`. `q = 1` is impossible near `r` (`no_short`). If `q ≥ 2`, the ray and its rotation
number `a/q` are the same for all of `E` (`Bd.lands_const`), and by Yoccoz's inequality the
multiplier tends to `e(a/q) ≠ 1`
at `r` (`lim_rot`). But it tends to `1`.
* `arm`: a continuum `K` with `r ∈ K` contains connected sets near `r` that do not contain `r` and
  have `r` in the closure;
* `lim_rot`: in Yoccoz's inequality with a fixed rotation number `a/q`, `q ≥ 2`, the multiplier
  does not tend to `1`;
* `new_sec`: over a simply connected `W`, near a satellite root `r ∉ W`, the new cycle has a
  continuous point `x c`. It tends to the parabolic cycle and its multiplier to `1`;
* `fix_root`: if the ray `t` lands at a fixed point for parameters of `M` near `r`, it does so for
  `r`;
* `no_short`: near `r` no ray of period `n` lands on the new cycle;
* **`root_off`**. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Sep
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.LitRen MLC.ParamFacts MLC.WakeD MLC.MilS
  MLC.StarRot MLC.SatRoot
open MLC.Pseudo (Lands)

variable {W : Set ℂ} {r y l : ℂ} {p q n : ℕ} {t t' : ℝ}

/-- **Boundary bumping at a point**, in the form used here -/
lemma arm {K : Set ℂ} {b : ℂ} {ε : ℝ} (hK : IsCompact K) (hc : IsPreconnected K)
    (hr : r ∈ K) (hb : b ∈ K) (hbr : b ≠ r) (hε : 0 < ε) :
    ∃ E ⊆ K \ { r }, E ⊆ ball r ε ∧ IsPreconnected E ∧ r ∈ closure E :=
  by
  have hd : 0 < dist b r := dist_pos.2 hbr
  obtain ⟨ρ, h0, hρε, hρb⟩ : ∃ ρ, 0 < ρ ∧ ρ < ε ∧ ρ ≤ dist b r :=
    ⟨min (ε / 2) (dist b r), lt_min (by positivity) hd,
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨K₁, h1, h2, h3, h4, h5, c₀, h6, h7⟩ :=
    Crossing.bump hK hc (u := fun z => dist z r) (by fun_prop) hr hb (ρ := ρ)
      (by simp [h0.le]) hρb
  refine
    ⟨connectedComponentIn (K₁ \ { r }) c₀, fun z hz => ?_, fun z hz => ?_,
      isPreconnected_connectedComponentIn, ?_⟩
  · have := connectedComponentIn_subset _ _ hz; exact ⟨h1 this.1, this.2⟩
  · exact (h5 z (connectedComponentIn_subset _ _ hz).1).trans_lt hρε
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨σ, s0, s1, s2⟩ : ∃ σ, 0 < σ ∧ σ < δ ∧ σ ≤ ρ :=
      ⟨min (δ / 2) ρ, lt_min (by positivity) h0, (min_le_left _ _).trans_lt (by linarith),
        min_le_right _ _⟩
    obtain ⟨K₂, k1, -, k3, k4, k5, c₁, k6, k7⟩ :=
      Crossing.bump h2 h3 (u := fun z => -dist z r) (by fun_prop) h6 h4 (ρ := -σ)
        (by simp only [h7]; linarith) (by simp only [dist_self]; linarith)
    have hs : K₂ ⊆ connectedComponentIn (K₁ \ {r}) c₀ := k3.subset_connectedComponentIn k4 fun z
        hz => ⟨k1 hz, fun h => by
      have := k5 z hz; simp only [mem_singleton_iff.1 h, dist_self] at this; linarith⟩
    exact ⟨c₁, hs k6, by rw [dist_comm]; linarith⟩

/--
**The numerical part**: the disk of Yoccoz's inequality touches the unit circle at `e(a/q) ≠ 1`.
-/
lemma lim_rot {F : Filter ℂ} [F.NeBot] {m L : ℂ → ℂ} {a : ℕ} {C : ℝ} (hq : 2 ≤ q)
    (ha : a.Coprime q)
    (h1 : ∀ᶠ c in F, exp (L c) = m c ∧ ‖L c - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ C * (L c).re)
    (hm : Tendsto m F (𝓝 1)) : False :=
  by
  have hre : Tendsto (fun c => C * (L c).re) F (𝓝 0) :=
    by
    have h2 : Tendsto (fun c => C * Real.log ‖m c‖) F (𝓝 (C * Real.log ‖(1 : ℂ)‖)) :=
      (hm.norm.log (by simp)).const_mul C
    rw [norm_one, Real.log_one, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with c hc
    rw [← hc.1, norm_exp, Real.log_exp]
  have hL : Tendsto L F (𝓝 (2 * Real.pi * I * (a / q))) :=
    by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun c => ‖L c - 2 * Real.pi * I * (a / q)‖ ^ 2) F (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ => sq_nonneg _) (h1.mono fun c hc => hc.2) hre
    have := h3.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  have h4 : exp (2 * Real.pi * I * (a / q)) = 1 :=
    tendsto_nhds_unique
      (((continuous_exp.tendsto _).comp hL).congr' (h1.mono fun c hc => hc.1)) hm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h4
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h5 : (a : ℂ) = k * q :=
    by
    have h6 : (2 * Real.pi * I : ℂ) * (a / q) = (2 * Real.pi * I) * k := by rw [hk]; ring
    have h7 := mul_left_cancel₀ Complex.two_pi_I_ne_zero h6
    rw [← h7]; field_simp
  have h6 : (a : ℤ) = k * q := by exact_mod_cast h5
  have h7 : q ∣ a := Int.natCast_dvd_natCast.1 ⟨k, by rw [h6, mul_comm]⟩
  have h8 := Nat.dvd_gcd h7 dvd_rfl
  rw [ha] at h8
  have := Nat.le_of_dvd one_pos h8
  omega

/-- **The new cycle over `W`**, near the satellite root `r` -/
theorem new_sec (hW : IsOpen W) (hs : IsSimplyConnected W) (hr : r ∉ W)
    (D : IsCycle r p y l) (hl : IsPrimitiveRoot l q) (hq : 2 ≤ q) :
    ∃ ε > 0,
      ∃ x m : ℂ → ℂ,
        ∃ i : ℕ,
          Bd.Sec (W ∩ ball r ε) (p * q) x m ∧
            Tendsto x (𝓝[W] r) (𝓝 ((f r)^[i] y)) ∧ Tendsto m (𝓝[W] r) (𝓝 1) :=
  by
  have hq0 : 0 < q := by omega
  have h1 := hl.norm'_eq_one hq0.ne'
  obtain ⟨Ψ, e1, hΨ, hdΨ, hG⟩ :=
    exists_sheet Tn.cuspU (Near.schottky Uz.planeUnif) Qch.charts D h1
      (hl.ne_one (by omega))
  obtain ⟨α, ζ, m, N⟩ := Flw.flower.leauFatou.newCycle hq hl hΨ hG
  obtain ⟨S, hS, hS0, hSd, -, hS1⟩ := exists_inverse hΨ hdΨ
  rw [e1] at hS hS0 hSd hS1
  have C0 : IsCycle r p (α l) l := by have := N.α_cyc.self_of_nhds; rwa [e1] at this
  obtain ⟨i, hi⟩ :=
    RootMap.oneCycle Flw.flower r y l p q D hq0 hl (α l) p C0.pos C0.fix
      (by rw [C0.mult, h1])
        -- the `q`-th root of `S c - l`
  have hh : AnalyticAt ℂ (dslope S r) r :=
    by
    obtain ⟨P, hP⟩ := hS
    exact ⟨_, hP.dslope_fslope⟩
  obtain ⟨R, hR, -, hRq⟩ :=
    exists_root hh (by rw [dslope_same, hSd.deriv]; exact inv_ne_zero hdΨ) hq0
  obtain ⟨L, hL, hLe⟩ :=
    RayL.exists_log hW hs (h := fun c => c - r) (by fun_prop) fun c hc h =>
      hr (by rw [← sub_eq_zero.1 h]; exact hc)
  let T : ℂ → ℂ := fun c => exp (L c / q) * R c
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hT : ∀ c ∈ W, T c ^ q = S c - l := fun c hc =>
    by
    have h2 := sub_smul_dslope S r c
    rw [hS0, smul_eq_mul] at h2
    rw [mul_pow, hRq, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hqC, hLe c hc, h2]
  have hSt : Tendsto S (𝓝[W] r) (𝓝 l) := by
    have hlim := hS.continuousAt.tendsto
    rw [hS0] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hT0 : Tendsto T (𝓝[W] r) (𝓝 0) :=
    by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hSt (ε ^ q) (by positivity),
      self_mem_nhdsWithin] with c h2 h3
    rw [dist_eq_norm, ← hT c h3, norm_pow] at h2
    rw [dist_zero_right]; exact lt_of_pow_lt_pow_left₀ q hε.le h2
  have hTc : ∀ᶠ c in 𝓝[W] r, ContinuousAt T c :=
    by
    filter_upwards [nhdsWithin_le_nhds hR.eventually_continuousAt, self_mem_nhdsWithin] with
      c h2 h3
    exact ((((hL.differentiableAt (hW.mem_nhds h3)).continuousAt).div_const _).cexp).mul h2
  have hSne : Tendsto S (𝓝[W] r) (𝓝[≠] l) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨hSt, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hS1, self_mem_nhdsWithin] with c h2 h3 h4
    rw [mem_singleton_iff.1 h4, e1] at h2; exact hr (h2 ▸ h3)
  have key :
    ∀ᶠ c in 𝓝[W] r,
      IsCycle c (p * q) (ζ (T c)) (m (S c)) ∧ ContinuousAt (fun c => ζ (T c)) c :=
    by
    filter_upwards [hSne.eventually N.cyc, nhdsWithin_le_nhds hS1, hTc,
      hT0.eventually N.ζ_an.eventually_continuousAt, self_mem_nhdsWithin] with c h2 h3 h4 h5
      h6
    have h7 := h2 (T c) (hT c h6)
    rw [h3] at h7
    exact ⟨h7, ContinuousAt.comp (g := ζ) (f := T) h5 h4⟩
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 key)
  refine
    ⟨ε, hε, fun c => ζ (T c), fun c => m (S c), i,
      ⟨hW.inter isOpen_ball, Nat.mul_pos D.pos hq0, fun c hc => (h2 c hc.2 hc.1).1,
        fun c hc => (h2 c hc.2 hc.1).2⟩,
      ?_, ?_⟩
  · rw [← hi, ← N.ζ0]; exact N.ζ_an.continuousAt.tendsto.comp hT0
  · rw [← N.m_one]; exact N.m_an.continuousAt.tendsto.comp hSt

lemma cyc_one {c z : ℂ} (h : f c z = z) : IsCycle c 1 z (deriv (f c)^[1] z) :=
  ⟨one_pos, Function.minimalPeriod_eq_one_iff_isFixedPt.2 h, rfl⟩

/-- a point of a cycle whose orbit meets a fixed point is this fixed point -/
lemma eq_of_orbit {β : ℂ} (D : IsCycle r p y l) (hβ : f r β = β) {j : ℕ}
    (h : (f r)^[j] y = β) : y = β :=
  by
  have b1 : (f r)^[p * j] y = y := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed D.fix j
  obtain ⟨d, hd⟩ : ∃ d, p * j = d + j :=
    ⟨p * j - j, (Nat.sub_add_cancel (Nat.le_mul_of_pos_left j D.pos)).symm⟩
  rw [hd, Function.iterate_add_apply, h, Function.iterate_fixed hβ] at b1
  exact b1.symm

/--
**The ray `t` lands at a fixed point for `r`**, if it does so for parameters of `M` near `r`.
-/
theorem fix_root {α : ℂ → ℂ} (hne : (𝓝[W ∩ M] r).NeBot) (hrM : r ∈ M) (hn : 2 ≤ n)
    (ht : PerAng n t) (D : IsCycle r p y l) (hl : IsPrimitiveRoot l q) (hq : 0 < q)
    (hy : Lands Btt.Rb r t y) (hα : ∀ c ∈ W ∩ M, f c (α c) = α c ∧ Lands Btt.Rb c t (α c)) :
    f r y = y := by
  set U := Ultrafilter.of (𝓝[W ∩ M] r)
  have hU : (U : Filter ℂ) ≤ 𝓝[W ∩ M] r := Ultrafilter.of_le _
  have hUr : (U : Filter ℂ) ≤ 𝓝 r := hU.trans nhdsWithin_le_nhds
  have hUW : ∀ᶠ c in (U : Filter ℂ), c ∈ W ∩ M := hU self_mem_nhdsWithin
  obtain ⟨β, hβ⟩ : ∃ β, Tendsto α U (𝓝 β) :=
    by
    have hb : ∀ᶠ c in (U : Filter ℂ), α c ∈ closedBall (0 : ℂ) (3 + ‖r‖) :=
      by
      filter_upwards [hUW, hUr (ball_mem_nhds r one_pos)] with c h1 h2
      have h3 := (cyc_one (hα c h1).1).norm_le
      have h4 := norm_le_norm_add_norm_sub' c r
      rw [mem_ball, dist_eq_norm] at h2
      rw [mem_closedBall_zero_iff]; linarith
    obtain ⟨β, -, h⟩ :=
      (isCompact_closedBall (0 : ℂ) (3 + ‖r‖)).ultrafilter_le_nhds (U.map α)
        (le_principal_iff.2 hb)
    exact ⟨β, h⟩
  have hβf : f r β = β :=
    by
    have h1 : Tendsto (fun c => f c (α c)) U (𝓝 (f r β)) := (hβ.pow 2).add hUr
    exact tendsto_nhds_unique (h1.congr' (hUW.mono fun c hc => (hα c hc).1)) hβ
  by_cases hrep : 1 < ‖deriv (f r)^[1] β‖
  · -- a ray that lands at `β` is stable, so it is on the orbit of `t`
    obtain ⟨s, ⟨k, hk, hs⟩, hls⟩ := McL.landing_per r hrM β 1 one_pos hβf hrep
    have hrep' : 1 < ‖deriv (f r)^[k] β‖ := by have := (Bd.rep_mul (n := 1) hβf hrep hk).2; rwa
        [one_mul] at this
    obtain ⟨v, va, v0, v1, -⟩ :=
      stab_per itf.boe hk hs (def_conn itf.boe (Gr_eq_zero hrM) s)
        ((lands_M itf.boe itf.eq hrM).2 hls) hrep'
    obtain ⟨ρ, hρ, hu⟩ :=
      loc_uniq (n := k) (c₀ := r) (w := β) fun h => by
        rw [h, norm_one] at hrep'
        exact lt_irrefl _ hrep'
    have k2 : ∀ᶠ c in (U : Filter ℂ), c ∈ ball r ρ := hUr (ball_mem_nhds r hρ)
    have k3 : ∀ᶠ c in (U : Filter ℂ), α c ∈ ball β ρ := hβ.eventually (ball_mem_nhds β hρ)
    have k4 : ∀ᶠ c in (U : Filter ℂ), v c ∈ ball β ρ :=
      hUr (va.continuousAt.preimage_mem_nhds (by rw [v0]; exact ball_mem_nhds β hρ))
    obtain ⟨c, h1, h2, h3, h4, h5⟩ :=
      (hUW.and (k2.and (k3.and (k4.and (v1.filter_mono hUr))))).exists
    obtain ⟨a1, a2⟩ := hα c h1
    have e : α c = v c := hu c h2 _ h3 _ h4 (Function.iterate_fixed a1 k) h5.2.1
    have h6 := (lands_M itf.boe itf.eq h1.2).1 h5.2.2.2
    rw [← e] at h6
    rcases
      cases_of itf.jan itf.rays itf.boe itf.eq itf.land c h1.2 (α c) 1 t one_pos
        (cyc_one a1).per ⟨n, by omega, ht⟩ a2 with
      ⟨h7, -⟩ | h7
    · obtain ⟨j, hj⟩ := h7 t a2
      exact absurd hj (ht.2 1 one_pos (by omega) j)
    · obtain ⟨j, k', hj⟩ := h7 s h6
      have X := itf.dyn hrM
      have h8 := X.ld_add k' (X.ld_iter hy j)
      rw [← hj] at h8
      rw [eq_of_orbit D hβf (tendsto_nhds_unique h8 hls)]; exact hβf
  · obtain ⟨i, hi⟩ :=
      RootMap.oneCycle Flw.flower r y l p q D hq hl β 1 one_pos hβf (not_lt.1 hrep)
    rw [eq_of_orbit D hβf hi.symm]; exact hβf

/-- **No ray of period `n` lands on the new cycle near `r`.** -/
theorem no_short {x : ℂ → ℂ} (hrM : r ∈ M) (hn : 2 ≤ n) (ht : PerAng n t)
    (D : IsCycle r 1 y l) (hl : IsPrimitiveRoot l n) (hy : Lands Btt.Rb r t y)
    (hα : ∀ c ∈ W ∩ M, ∃ w, f c w = w ∧ Lands Btt.Rb c t w)
    (hx : ∀ᶠ c in 𝓝[W] r, f c (x c) ≠ x c) (hxy : Tendsto x (𝓝[W] r) (𝓝 y)) :
    ∀ᶠ c in 𝓝[W] r, c ∈ M → ∀ θ, PerAng n θ → ¬Lands Btt.Rb c θ (x c) :=
  by
  have hn0 : 0 < n := by omega
  have hyf : f r y = y := D.fix
  have key : ∀ θ ∈ Fx n, ∀ᶠ c in 𝓝[W] r, c ∈ M → ¬Lands Btt.Rb c θ (x c) :=
    by
    rintro θ ⟨-, -, hθ⟩
    obtain ⟨w, hw, hwf, -⟩ := itf.rays.land_per r hrM θ n hn0 hθ
    by_cases hrep : 1 < ‖deriv (f r)^[n] w‖
    · obtain ⟨v, va, v0, v1, -⟩ :=
        stab_per itf.boe hn0 hθ (def_conn itf.boe (Gr_eq_zero hrM) θ)
          ((lands_M itf.boe itf.eq hrM).2 hw) hrep
      have hwy : w ≠ y := by
        rintro rfl
        have := RootP.mult_pow (q := n) D.fix
        rw [one_mul, D.mult, hl.pow_eq_one] at this
        rw [this, norm_one] at hrep; exact lt_irrefl _ hrep
      have h1 : Tendsto v (𝓝[W] r) (𝓝 w) := by
        have := va.continuousAt.tendsto
        rw [v0] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [(h1.prodMk_nhds hxy).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds (show (w, y) ∈ (diagonal ℂ)ᶜ from hwy)),
        nhdsWithin_le_nhds v1] with c h2 h3 hcM h4
      exact h2 (tendsto_nhds_unique ((lands_M itf.boe itf.eq hcM).1 h3.2.2.2) h4)
    · obtain ⟨i, hi⟩ :=
        RootMap.oneCycle Flw.flower r y l 1 n D hn0 hl w n hn0 hwf (not_lt.1 hrep)
      rw [Function.iterate_fixed hyf] at hi
      subst hi
      rcases
        cases_of itf.jan itf.rays itf.boe itf.eq itf.land r hrM w 1 t one_pos D.per
          ⟨n, hn0, ht⟩ hy with
        ⟨h7, -⟩ | h7
      · obtain ⟨j, hj⟩ := h7 t hy
        exact absurd hj (ht.2 1 one_pos (by omega) j)
      · obtain ⟨j, k, hj⟩ := h7 θ hw
        filter_upwards [hx, self_mem_nhdsWithin] with c h1 h2 hcM h3
        obtain ⟨w', a1, a2⟩ := hα c ⟨h2, hcM⟩
        have X := itf.dyn hcM
        have h8 := X.ld_add k (X.ld_iter a2 j)
        rw [← hj, Function.iterate_fixed a1] at h8
        have : x c = w' := tendsto_nhds_unique h3 h8
        exact h1 (by rw [this]; exact a1)
  filter_upwards [((Fx_card (by omega : 1 ≤ n)).1.eventually_all).2 key] with c h1 hcM θ hθ
    h2
  have h0 : Int.fract θ ≠ 0 := fun h =>
    by
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 h
    exact hθ.2 1 one_pos (by omega) m (by rw [← hm]; ring)
  have e : θ + ((-⌊θ⌋ : ℤ) : ℝ) = Int.fract θ := by rw [Int.fract]; push_cast; ring
  refine
    h1 (Int.fract θ) ⟨lt_of_le_of_ne (Int.fract_nonneg _) h0.symm, Int.fract_lt_one _, ?_⟩
      hcM (by rw [← e]; exact (itf.dyn hcM).ld_add _ h2)
  obtain ⟨m, hm⟩ := hθ.1
  exact ⟨m - (2 ^ n - 1) * ⌊θ⌋, by rw [Int.fract]; push_cast; linarith⟩

/-- **A continuum of repelling parameters in `W ∪ {r}` does not contain the root `r`.** `W` is the
wake of `r`, or a simply connected part of it; `α c` is the fixed point at which the ray `t`
lands. -/
theorem root_off {α : ℂ → ℂ} (P : Tun.Po n t t' r) (hW : IsOpen W) (hs : IsSimplyConnected W)
  (hr : r ∉ W) (hα : ∀ c ∈ W ∩ M, f c (α c) = α c ∧ Lands Btt.Rb c t (α c))
    {K : Set ℂ} (hKM : K ⊆ M) (hK : IsCompact K) (hKc : IsPreconnected K) (hKW : K ⊆ W ∪ {r})
      (hrep : ∀ c ∈ K ∩ W, Fib.AllRep c) (hne : (K ∩ W).Nonempty) : r ∉ K := fun hrK => by
  obtain ⟨b, hbK, hbW⟩ := hne
  have hbr : b ≠ r := fun h => hr (h ▸ hbW)
  have sub : ∀ {E : Set ℂ}, E ⊆ K \ {r} → E ⊆ W := fun h z hz => (hKW (h hz).1).resolve_right (h
    hz).2
  have ht : PerAng n t := ⟨P.per, P.exact⟩
  have hn := P.two_le
  obtain ⟨p, q, y, l, D, hl, hq, e, C, -⟩ := Tn.root_data P
  -- `y` is a fixed point
  obtain ⟨E₀, a1, -, -, a4⟩ := arm hK hKc hrK hbK hbr one_pos
  have hE₀ : E₀ ⊆ W ∩ M := fun z hz => ⟨sub a1 hz, hKM (a1 hz).1⟩
  have hyf : f r y = y := fix_root (mem_closure_iff_nhdsWithin_neBot.1 (closure_mono hE₀ a4))
    P.root_mem hn ht D hl hq C.land hα
  obtain rfl : p = 1 := by rw [← D.per]; exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 hyf
  obtain rfl : q = n := by rw [← e, one_mul]
  -- the new cycle
  obtain ⟨ε, hε, x, m, i, S, hx, hm⟩ := new_sec hW hs hr D hl hn
  rw [one_mul] at S
  rw [Function.iterate_fixed hyf] at hx
  have hfx : ∀ᶠ c in 𝓝[W] r, f c (x c) ≠ x c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds r hε)] with c h1 h2 h3
    have h4 := (S.cyc c ⟨h1, h2⟩).per
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 h3] at h4; omega
  have hsh := no_short P.root_mem hn ht D hl C.land (fun c hc => ⟨_, hα c hc⟩) hfx hx
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hsh)
  -- the connected set
  obtain ⟨E, b1, b2, b3, b4⟩ := arm hK hKc hrK hbK hbr (lt_min hε hδ)
  have hEW := sub b1
  have hEM : E ⊆ M := fun z hz => hKM (b1 hz).1
  have hEN : E ⊆ W ∩ ball r ε := fun z hz => ⟨hEW hz, ball_subset_ball (min_le_left _ _) (b2 hz)⟩
  have hEr : ∀ c ∈ E, 1 < ‖deriv (f c)^[q] (x c)‖ := fun c hc => hrep c ⟨(b1 hc).1, hEW hc⟩
    q S.pos (x c) (S.cyc c (hEN hc)).fix
  have hEm : ∀ c ∈ E, 1 < ‖m c‖ := fun c hc => by rw [← (S.cyc c (hEN hc)).mult]; exact hEr c hc
  have hF : (𝓝[E] r).NeBot := mem_closure_iff_nhdsWithin_neBot.1 b4
  obtain ⟨c₁, hc₁⟩ : E.Nonempty := closure_nonempty_iff.1 ⟨r, b4⟩
  have C₁ := S.cyc c₁ (hEN hc₁)
  obtain ⟨θ, ⟨k, hk, hθ⟩, hlt⟩ := McL.landing_per c₁ (hEM hc₁) (x c₁) q S.pos C₁.fix (hEr c₁ hc₁)
  obtain ⟨d, d0, -, hd⟩ := exists_perAng hk hθ
  obtain ⟨u, hu, rfl⟩ := Bd.period_mul (hEM hc₁) C₁.per d0 hd hlt
  have hu2 : 2 ≤ u := by
    by_contra! h
    obtain rfl : u = 1 := by omega
    rw [mul_one] at hd
    exact h1 c₁ (ball_subset_ball (min_le_right _ _) (b2 hc₁)) (hEW hc₁) (hEM hc₁) θ hd hlt
  obtain ⟨a, s, s1, s2, s3, s4⟩ := Bd.rep_data (hEM hc₁) S.pos hu C₁.fix (hEr c₁ hc₁) hd hlt
  have h2 : ∀ c ∈ E, ∃ L : ℂ, exp L = m c ∧ ‖L - 2 * Real.pi * I * (a / u)‖ ^ 2 ≤ 2 * (q * Real.log
    2) / u * L.re := fun c hc => by
    have := Bd.ineq (hEM hc) S.pos hu (S.cyc c (hEN hc)).fix (hEr c hc) (Bd.lands_const S b3 hEM hEN
      hEm hu2 hd hc₁ hlt c hc) s1 s2 s3 s4
    rwa [(S.cyc c (hEN hc)).mult] at this
  choose! L hL using h2
  exact lim_rot (F := 𝓝[E] r) hu2 s1
    (by filter_upwards [self_mem_nhdsWithin] with c hc using hL c hc)
    (hm.mono_left (nhdsWithin_mono _ hEW))

end MLC.Sep

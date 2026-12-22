/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import LeanPool.LiYau.TheoremDWeak

/-!
# Regularity of weak solutions (paper, proof of Proposition `hub-LY`(a), "General solutions")

Under (PHI) up to `r₀`, a positive weak solution `u` on `Qbar_R(t₀,x₀)` has a continuous version
whose time derivative is jointly continuous on the open cylinder `Q°`. The paper obtains the
continuous version from (PHI) and the Harnack oscillation argument [Sturm96, Prop. 3.1], and the
time derivative from the time mollifications `u_ε`:

* `temporal_sol_at`: Lemma `temporal` for solutions at every point of `Qbar_r`, `r < R`;
* `dt_bound`: for a signed regular solution `v` on `Qbar_r(s,z)`, `r ≤ r₀`,
  `‖∂ₜv‖_{L^∞(Qbar_{r/2}(s,z))} ≤ (8θ₀/r²) ‖v‖_{L^∞(Qbar_r(s,z))}`, `θ₀ = θ₀(3, C_PH)`
  (Lemma `temporal` applied to `M ± v`, `M ↓ ‖v‖_∞`);
* `WeakSolData`: positive weak solutions with the two analytic inputs (continuous version
  [Sturm96, Prop. 3.1]; time mollification);
* `hub_weak`: Proposition `hub-LY`(a) for weak solutions (regularity and the local Li–Yau
  inequality `ds dμ`-a.e.); `LinkKernel.weak_of_LY`: the same under (i) (Theorem D, closing
  statement);
* `deriv_of_approx`: if regular solutions `u_n` (eventually regular on every closed cylinder in
  an open set `O`) converge locally uniformly to `u` on `O`, then `∂ₜu_n` converges locally
  uniformly on `O` to a continuous `w`, and `w = ∂ₜu` on `O`.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau



namespace SolClass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X)

/-- Lemma `temporal` for solutions, with (H) from (PHI), at every point of `Qbar_r(t₁,x₁)`:
`∂ₜ log u ≥ -θ₀/(R-r)²`, `θ₀ = θ₀(3, C_PH)`. -/
theorem temporal_sol_at {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hCPH : 1 ≤ CPH) {t1 : ℝ} {x1 : X}
    {R : ℝ} (hR : 0 < R) (hRr0 : R ≤ r0) [ProperSpace X] {u ut : ℝ → X → ℝ}
    (hu : S.Sol (cyl t1 x1 R) u ut) (hpos : ∀ q ∈ cyl t1 x1 R, 0 < u q.1 q.2)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) {q : ℝ × X} (hq : q ∈ cyl t1 x1 r) :
    -(theta0 3 CPH / (R - r) ^ 2) ≤ ut q.1 q.2 / u q.1 q.2 := by
  obtain ⟨hcu, hcut, hder⟩ := S.sol_cont hu
  have hsub3 : ∀ s z h, 0 < h → cyl s z (3 * Real.sqrt h) ⊆ cyl t1 x1 R →
      3 * Real.sqrt h ≤ r0 := fun s z h hh hc =>
    (cyl_radius_le (by positivity) hR.le hc).trans hRr0
  refine temporal (by norm_num) hCPH hR hpos hcu hcut hder ?_ ?_ hr hrR hq
  · intro s z h hh hc
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hu hc)
      (fun q hq => (hpos q (hc hq)).le)
  · intro m s z h hh hc hw
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hwt hc) hw

/-- The time-derivative bound of the proof of Proposition `hub-LY`(a): for a signed regular
solution `v` on `Qbar_r(s,z)`, `r ≤ r₀`, with `|v| ≤ M` there,
`|∂ₜv| ≤ (8θ₀/r²) M` on `Qbar_{r/2}(s,z)`. -/
theorem dt_bound [ProperSpace X] {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hCPH : 1 ≤ CPH)
    {s : ℝ} {z : X} {r : ℝ} (hr : 0 < r) (hrr0 : r ≤ r0) {v vt : ℝ → X → ℝ}
    (hv : S.Sol (cyl s z r) v vt) {M : ℝ} (hM : ∀ q ∈ cyl s z r, |v q.1 q.2| ≤ M)
    {q : ℝ × X} (hq : q ∈ cyl s z (r / 2)) :
    |vt q.1 q.2| ≤ 8 * theta0 3 CPH / r ^ 2 * M := by
  have hθ := theta0_nonneg (b := 3) hCPH
  have hqr : q ∈ cyl s z r := cyl_mono (by positivity) (half_le_self hr.le) hq
  have hMq := hM q hqr
  set c := theta0 3 CPH / (r - r / 2) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hce : c * 2 = 8 * theta0 3 CPH / r ^ 2 := by
    rw [hc]; field_simp; ring
  have key : ∀ η : ℝ, 0 < η → |vt q.1 q.2| ≤ 8 * theta0 3 CPH / r ^ 2 * (M + η) := by
    intro η hη
    have side : ∀ a : ℝ, (a = 1 ∨ a = -1) → -(c * (2 * (M + η))) ≤ a * vt q.1 q.2 := by
      intro a ha
      have hsol := S.sol_affine hv a (M + η)
      have hpos : ∀ p ∈ cyl s z r, 0 < a * v p.1 p.2 + (M + η) := fun p hp => by
        have h1 := abs_le.1 (hM p hp)
        rcases ha with rfl | rfl <;> linarith [h1.1, h1.2]
      have ht := S.temporal_sol_at hPHI hCPH hr hrr0 hsol hpos (half_pos hr) (half_lt_self hr) hq
      beta_reduce at ht
      have hu := hpos q hqr
      rw [← hc, le_div_iff₀ hu] at ht
      have hub : a * v q.1 q.2 + (M + η) ≤ 2 * (M + η) := by
        have h1 := abs_le.1 hMq
        rcases ha with rfl | rfl <;> linarith [h1.1, h1.2]
      calc -(c * (2 * (M + η))) ≤ -(c * (a * v q.1 q.2 + (M + η))) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hub hc0)
        _ = -c * (a * v q.1 q.2 + (M + η)) := by ring
        _ ≤ a * vt q.1 q.2 := ht
    have h1 := side 1 (Or.inl rfl)
    have h2 := side (-1) (Or.inr rfl)
    have e : c * (2 * (M + η)) = 8 * theta0 3 CPH / r ^ 2 * (M + η) := by
      rw [← hce]; ring
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun η : ℝ => 8 * theta0 3 CPH / r ^ 2 * (M + η)) (𝓝[>] 0)
      (𝓝 (8 * theta0 3 CPH / r ^ 2 * M)) := by
    have : Tendsto (fun η : ℝ => 8 * theta0 3 CPH / r ^ 2 * (M + η)) (𝓝 0)
        (𝓝 (8 * theta0 3 CPH / r ^ 2 * (M + 0))) :=
      (continuous_const.mul (continuous_const.add continuous_id)).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη => key η hη)

omit [MeasurableSpace X] in
/-- Every point of an open set `O ⊆ ℝ × X` has a cylinder `Qbar_r(t + r²/8, y)`, `0 < r ≤ r₀`,
contained in `O`; the half cylinder `Qbar_{r/2}(t + r²/8, y)` is a neighbourhood of the point. -/
lemma exists_cyl {O : Set (ℝ × X)} (hO : IsOpen O) {r0 : ℝ} (hr0 : 0 < r0) {q : ℝ × X}
    (hq : q ∈ O) :
    ∃ r, 0 < r ∧ r ≤ r0 ∧ cyl (q.1 + r ^ 2 / 8) q.2 r ⊆ O ∧
      cyl (q.1 + r ^ 2 / 8) q.2 (r / 2) ∈ 𝓝 q := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO q hq
  set r := min r0 (min (ε / 2) (1 / 2)) with hr
  have hr0' : 0 < r := lt_min hr0 (lt_min (by linarith) (by norm_num))
  have hrε : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr12 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr2 : r ^ 2 ≤ r / 2 := by nlinarith
  refine ⟨r, hr0', min_le_left _ _, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3⟩
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    rw [mem_closedBall] at h3
    refine ⟨?_, by linarith⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith
  · have hδ : 0 < r ^ 2 / 8 := by positivity
    refine Filter.mem_of_superset (ball_mem_nhds q hδ) ?_
    rintro ⟨t, y⟩ hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨⟨by nlinarith, by linarith⟩, ?_⟩
    rw [mem_closedBall]
    nlinarith

/-- Differences of regular solutions are regular solutions. -/
lemma sol_sub {K : Set (ℝ × X)} {u ut v vt : ℝ → X → ℝ} (hu : S.Sol K u ut) (hv : S.Sol K v vt) :
    S.Sol K (fun t y => u t y + (-1 * v t y + 0)) (fun t y => ut t y + -1 * vt t y) :=
  S.sol_add hu (S.sol_affine hv (-1) 0)

/-- **Convergence of the time derivatives** (paper, proof of Proposition `hub-LY`(a)): if
regular solutions `u_n`, eventually regular on every closed cylinder contained in the open set
`O`, converge to `u` locally uniformly on `O`, then `∂ₜu_n` converges locally uniformly on `O` to
a continuous function `w`, and `∂ₜu = w` on `O`. -/
theorem deriv_of_approx [ProperSpace X] {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hCPH : 1 ≤ CPH)
    (hr0 : 0 < r0) {O : Set (ℝ × X)} (hO : IsOpen O) {u : ℝ → X → ℝ} (un utn : ℕ → ℝ → X → ℝ)
    (hreg : ∀ s z r, 0 < r → cyl s z r ⊆ O → ∀ᶠ n in atTop, S.Sol (cyl s z r) (un n) (utn n))
    (hconv : TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => un n q.1 q.2)
      (fun q => u q.1 q.2) atTop O) :
    ∃ w : ℝ × X → ℝ, ContinuousOn w O ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => utn n q.1 q.2) w atTop O ∧
      ∀ q ∈ O, HasDerivAt (fun t => u t q.2) (w q) q.1 := by
  have hθ := theta0_nonneg (b := 3) hCPH
  -- uniform Cauchy property on the half cylinders
  have hcauchy : ∀ s z r, 0 < r → r ≤ r0 → cyl s z r ⊆ O →
      UniformCauchySeqOn (fun n (q : ℝ × X) => utn n q.1 q.2) atTop (cyl s z (r / 2)) := by
    intro s z r hr hrr0 hsub
    have hK : IsCompact (cyl s z r) := isCompact_Icc.prod (isCompact_closedBall z r)
    have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hconv _ hsub hK
    have hC := hU.uniformCauchySeqOn
    rw [Metric.uniformCauchySeqOn_iff] at hC ⊢
    intro ε hε
    set K := 8 * theta0 3 CPH / r ^ 2 with hKdef
    have hK0 : 0 ≤ K := by positivity
    obtain ⟨N1, hN1⟩ := hC (ε / (2 * (K + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := (hreg s z r hr hsub).exists_forall_of_atTop
    refine ⟨max N1 N2, fun m hm n hn q hq => ?_⟩
    have hsol := S.sol_sub (hN2 m (le_of_max_le_right hm)) (hN2 n (le_of_max_le_right hn))
    have hb := S.dt_bound hPHI hCPH hr hrr0 hsol (M := ε / (2 * (K + 1))) (fun p hp => by
      have := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn) p hp
      rw [Real.dist_eq] at this
      have e : un m p.1 p.2 + (-1 * un n p.1 p.2 + 0) = un m p.1 p.2 - un n p.1 p.2 := by ring
      rw [e]; exact this.le) hq
    beta_reduce at hb
    rw [Real.dist_eq]
    have e : utn m q.1 q.2 + -1 * utn n q.1 q.2 = utn m q.1 q.2 - utn n q.1 q.2 := by ring
    rw [e, ← hKdef] at hb
    calc |utn m q.1 q.2 - utn n q.1 q.2| ≤ K * (ε / (2 * (K + 1))) := hb
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  -- the limit
  have hpt : ∀ q ∈ O, ∃ l, Tendsto (fun n => utn n q.1 q.2) atTop (𝓝 l) := by
    intro q hq
    obtain ⟨r, hr, hrr0, hsub, hnb⟩ := exists_cyl hO hr0 hq
    have hqC : q ∈ cyl (q.1 + r ^ 2 / 8) q.2 (r / 2) := mem_of_mem_nhds hnb
    have hcs := (hcauchy _ _ r hr hrr0 hsub).cauchySeq hqC
    exact cauchySeq_tendsto_of_complete hcs
  set w : ℝ × X → ℝ := fun q => limUnder atTop (fun n => utn n q.1 q.2) with hw
  have hwt : ∀ q ∈ O, Tendsto (fun n => utn n q.1 q.2) atTop (𝓝 (w q)) := fun q hq =>
    tendsto_nhds_limUnder (hpt q hq)
  -- uniform convergence on the half cylinders
  have hunif : ∀ q ∈ O, ∃ r, 0 < r ∧ cyl (q.1 + r ^ 2 / 8) q.2 r ⊆ O ∧
      cyl (q.1 + r ^ 2 / 8) q.2 (r / 2) ∈ 𝓝 q ∧
      TendstoUniformlyOn (fun n (p : ℝ × X) => utn n p.1 p.2) w atTop
        (cyl (q.1 + r ^ 2 / 8) q.2 (r / 2)) := by
    intro q hq
    obtain ⟨r, hr, hrr0, hsub, hnb⟩ := exists_cyl hO hr0 hq
    refine ⟨r, hr, hsub, hnb, (hcauchy _ _ r hr hrr0 hsub).tendstoUniformlyOn_of_tendsto
      fun p hp => hwt p (hsub (cyl_mono (by positivity) (half_le_self hr.le) hp))⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, hsub, hnb, hU⟩ := hunif q hq
    have hcont : ContinuousOn w (cyl (q.1 + r ^ 2 / 8) q.2 (r / 2)) := by
      refine hU.continuousOn (Eventually.frequently ?_)
      filter_upwards [hreg _ _ r hr hsub] with n hn
      exact (S.sol_cont hn).2.1.mono (cyl_mono (by positivity) (half_le_self hr.le))
    exact (hcont.continuousAt hnb).continuousWithinAt
  · exact tendstoLocallyUniformlyOn_of_forall_exists_nhds fun q hq =>
      let ⟨_, _, _, hnb, hU⟩ := hunif q hq
      ⟨_, nhdsWithin_le_nhds hnb, hU⟩
  · intro q hq
    obtain ⟨r, hr, hsub, hnb, hU⟩ := hunif q hq
    set T := Ioo (q.1 - r ^ 2 / 8) (q.1 + r ^ 2 / 8) with hT
    have hδ : 0 < r ^ 2 / 8 := by positivity
    have hTC : ∀ τ ∈ T, ((τ, q.2) : ℝ × X) ∈ cyl (q.1 + r ^ 2 / 8) q.2 (r / 2) := by
      intro τ hτ
      refine ⟨⟨?_, hτ.2.le⟩, mem_closedBall_self (by positivity)⟩
      have := hτ.1
      nlinarith
    have hTC' : ∀ τ ∈ T, ((τ, q.2) : ℝ × X) ∈ cyl (q.1 + r ^ 2 / 8) q.2 r := fun τ hτ =>
      cyl_mono (by positivity) (half_le_self hr.le) (hTC τ hτ)
    have hqT : q.1 ∈ T := ⟨by linarith, by linarith⟩
    have hU' : TendstoUniformlyOn (fun n τ => utn n τ q.2) (fun τ => w (τ, q.2)) atTop T :=
      (hU.comp (fun τ : ℝ => ((τ, q.2) : ℝ × X))).mono fun τ hτ => hTC τ hτ
    have hd : ∀ᶠ n in atTop, ∀ τ ∈ T, HasDerivAt (fun t => un n t q.2) (utn n τ q.2) τ := by
      filter_upwards [hreg _ _ r hr hsub] with n hn τ hτ
      exact (S.sol_cont hn).2.2 _ (hTC' τ hτ)
    have hp : ∀ τ ∈ T, Tendsto (fun n => un n τ q.2) atTop (𝓝 (u τ q.2)) := fun τ hτ =>
      hconv.tendsto_at (hsub (hTC' τ hτ))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hU' hd hp hqT

/-- Positive weak solutions and the two analytic inputs of the "General solutions" step of
Proposition `hub-LY`(a) (paper, Definition `hub` and proof of Proposition `hub-LY`(a)).

* `Weak t₀ x₀ R u`: `u` is a positive weak solution of the heat equation on `Qbar_R(t₀,x₀)`;
  `sol_weak`: positive regular solutions are weak solutions; `NonnegWeak`: nonnegative weak
  solutions, with `weak_nonneg` and `nonneg_add` (`u + c` is positive for `c > 0`).
* `version` (literature, [Sturm96, Prop. 3.1]): under (PHI) up to some `r₀ > 0`, `u` has a
  version which is continuous and strictly positive on the open cylinder
  `Q° = (t₀-R², t₀) × B(x₀,R)` (local regularity: (PHI) is applied on cylinders of radius
  `r ≤ r₀` around each point of `Q°`, as in the paper's proof; the local versions agree a.e.).
* `mollify` (standard): the time mollifications `u_n = ζ_{ε_n} * u` are regular solutions on
  every closed cylinder in `Q°` for `n` large (time convolution commutes with the weak equation,
  Lemma `Lipschitz-calculus`(b)), converge locally uniformly on `Q°` to the continuous version
  `v`, are jointly measurable, and `Γ(log u_n) → Γ(log v)` in `L¹_loc(Q°)` (by locality, the
  chain rule and `χu_n → χv` in `L²_loc(ds; 𝓕)`). -/
structure WeakSolData {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X) where
  /-- The chosen class of weak heat solutions on a parabolic cylinder. -/
  Weak : ℝ → X → ℝ → (ℝ → X → ℝ) → Prop
  /-- A positive regular solution on `Qbar_R(t₀,x₀)` is a positive weak solution there
  (Definitions `weak-solution` and `regular-solution`). -/
  sol_weak : ∀ {t0 : ℝ} {x0 : X} {R : ℝ} {v vt : ℝ → X → ℝ}, 0 < R → S.Sol (cyl t0 x0 R) v vt →
    (∀ q ∈ cyl t0 x0 R, 0 < v q.1 q.2) → Weak t0 x0 R v
  /-- `NonnegWeak t₀ x₀ R u`: `u` is a nonnegative weak solution of the heat equation on
  `Qbar_R(t₀,x₀)`. -/
  NonnegWeak : ℝ → X → ℝ → (ℝ → X → ℝ) → Prop
  /-- Positive weak solutions are nonnegative weak solutions. -/
  weak_nonneg : ∀ {t0 : ℝ} {x0 : X} {R : ℝ} {u : ℝ → X → ℝ}, Weak t0 x0 R u →
    NonnegWeak t0 x0 R u
  /-- A nonnegative weak solution plus a positive constant is a positive weak solution
  (constants are solutions and the equation is linear). -/
  nonneg_add : ∀ {t0 : ℝ} {x0 : X} {R : ℝ} {u : ℝ → X → ℝ} {c : ℝ}, NonnegWeak t0 x0 R u →
    0 < c → Weak t0 x0 R (fun t y => u t y + c)
  version : ∀ {r0 CPH : ℝ}, S.PHI r0 CPH → 0 < r0 → ∀ {t0 : ℝ} {x0 : X} {R : ℝ}, 0 < R →
    ∀ {u : ℝ → X → ℝ}, Weak t0 x0 R u → ∃ v : ℝ → X → ℝ,
      (∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 R), v p.1 p.2 = u p.1 p.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl t0 x0 R) ∧
      ∀ q ∈ ocyl t0 x0 R, 0 < v q.1 q.2
  mollify : ∀ {t0 : ℝ} {x0 : X} {R : ℝ} {u v : ℝ → X → ℝ}, Weak t0 x0 R u →
    (∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 R), v p.1 p.2 = u p.1 p.2) →
    ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl t0 x0 R) →
    ∃ un utn : ℕ → ℝ → X → ℝ,
      (∀ s z r, 0 < r → cyl s z r ⊆ ocyl t0 x0 R →
        ∀ᶠ n in atTop, S.Sol (cyl s z r) (un n) (utn n)) ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => un n q.1 q.2) (fun q => v q.1 q.2) atTop
        (ocyl t0 x0 R) ∧
      (∀ n, Measurable (fun p : ℝ × X => un n p.1 p.2)) ∧
      (∀ n, Measurable (fun p : ℝ × X => utn n p.1 p.2)) ∧
      (∀ n, Measurable (fun p : ℝ × X => S.Γ (fun y => Real.log (un n p.1 y)) p.2)) ∧
      Measurable (fun p : ℝ × X => S.Γ (fun y => Real.log (v p.1 y)) p.2) ∧
      ∀ K ⊆ ocyl t0 x0 R, IsCompact K →
        IntegrableOn (fun p : ℝ × X => S.Γ (fun y => Real.log (v p.1 y)) p.2) K
          ((volume : Measure ℝ).prod S.μ) ∧
        Tendsto (fun n => ∫⁻ p in K, ‖S.Γ (fun y => Real.log (un n p.1 y)) p.2 -
          S.Γ (fun y => Real.log (v p.1 y)) p.2‖ₑ ∂((volume : Measure ℝ).prod S.μ)) atTop (𝓝 0)

omit [MeasurableSpace X] in
lemma ocyl_subset_cyl (t : ℝ) (x : X) (r : ℝ) : ocyl t x r ⊆ cyl t x r :=
  prod_mono Ioo_subset_Icc_self ball_subset_closedBall

/-- **Regularity and the local Li–Yau inequality for weak solutions**, general form: under
(PHI) up to some `r₀ > 0` and the local Li–Yau inequality (c) for regular solutions up to `R₀`,
every positive weak solution `u` on `Qbar_R(t₀,x₀)`, `R ≤ R₀`, has a version `v` which is
continuous and strictly positive on `Q°`, with jointly continuous time derivative `w` there, and
`Γ(log v) - δ ∂ₜ log v ≤ C/R²` `ds dμ`-a.e. on `Q_{R/4}(t₀,x₀)`. -/
theorem hub_weak_gen [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [IsFiniteMeasureOnCompacts S.μ] (W : WeakSolData S)
    {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hCPH : 1 ≤ CPH) (hr0 : 0 < r0)
    {R0 C δ : ℝ} (hL : S.LocLY R0 C δ)
    {t0 : ℝ} {x0 : X} {R : ℝ} (hR : 0 < R) (hRR0 : R ≤ R0) {u : ℝ → X → ℝ}
    (hu : W.Weak t0 x0 R u) :
    ∃ (v : ℝ → X → ℝ) (w : ℝ × X → ℝ),
      (∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 R), v p.1 p.2 = u p.1 p.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl t0 x0 R) ∧
      (∀ q ∈ ocyl t0 x0 R, 0 < v q.1 q.2) ∧
      ContinuousOn w (ocyl t0 x0 R) ∧
      (∀ q ∈ ocyl t0 x0 R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
      ∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 (R / 4)),
        S.Γ (fun y => Real.log (v p.1 y)) p.2 - δ * (w p / v p.1 p.2) ≤ C / R ^ 2 := by
  set ν := (volume : Measure ℝ).prod S.μ with hν
  obtain ⟨v, hvae, hvc, hvpos⟩ := W.version hPHI hr0 hR hu
  obtain ⟨un, utn, hreg, hconv, hmu, hmut, hmG, hmg, hL1⟩ := W.mollify hu hvae hvc
  set O := ocyl t0 x0 R with hOdef
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_ball
  obtain ⟨w, hwc, hwconv, hder⟩ := S.deriv_of_approx hPHI hCPH hr0 hO un utn hreg hconv
  refine ⟨v, w, hvae, hvc, hvpos, hwc, hder, ?_⟩
  -- the exhausting cylinders `Qbar_{R_j}(t_j, x₀) ⊆ Q°`
  set Rj : ℕ → ℝ := fun j => R * (1 - 1 / ((j : ℝ) + 2)) with hRjdef
  set tj : ℕ → ℝ := fun j => t0 - (R ^ 2 - Rj j ^ 2) / 32 with htjdef
  have hfrac : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 2) ∧ 1 / ((j : ℝ) + 2) ≤ 1 / 2 := fun j =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  have hRjpos : ∀ j, 0 < Rj j := fun j => by
    have := hfrac j; change 0 < R * (1 - 1 / ((j : ℝ) + 2)); nlinarith
  have hRjlt : ∀ j, Rj j < R := fun j => by
    have := hfrac j; change R * (1 - 1 / ((j : ℝ) + 2)) < R; nlinarith
  have hRjr0 : ∀ j, Rj j ≤ R0 := fun j => (hRjlt j).le.trans hRR0
  have hsq : ∀ j, Rj j ^ 2 < R ^ 2 := fun j => by
    have := hRjpos j; have := hRjlt j; nlinarith
  have h1lim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hRlim : Tendsto Rj atTop (𝓝 R) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1lim).const_mul R
    rw [sub_zero, mul_one] at this
    exact this
  have htlim : Tendsto tj atTop (𝓝 t0) := by
    have := (tendsto_const_nhds (x := t0)).sub
      (((tendsto_const_nhds (x := R ^ 2)).sub (hRlim.pow 2)).div_const 32)
    rw [sub_self, zero_div, sub_zero] at this
    exact this
  have hcylO : ∀ j, cyl (tj j) x0 (Rj j) ⊆ O := by
    intro j
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3⟩
    have hs := hsq j
    rw [mem_closedBall] at h3
    refine ⟨⟨?_, ?_⟩, mem_ball.2 (h3.trans_lt (hRjlt j))⟩
    · change t0 - R ^ 2 < t
      have : tj j - Rj j ^ 2 = t0 - (R ^ 2 - Rj j ^ 2) / 32 - Rj j ^ 2 := rfl
      nlinarith
    · change t < t0
      have : tj j = t0 - (R ^ 2 - Rj j ^ 2) / 32 := rfl
      nlinarith
  have hKc : ∀ j r, IsCompact (cyl (tj j) x0 r) := fun j r =>
    isCompact_Icc.prod (isCompact_closedBall x0 r)
  have hK'K : ∀ j, cyl (tj j) x0 (Rj j / 4) ⊆ cyl (tj j) x0 (Rj j) := fun j =>
    cyl_mono (by linarith [hRjpos j]) (by linarith [hRjpos j])
  have hK'O : ∀ j, cyl (tj j) x0 (Rj j / 4) ⊆ O := fun j => (hK'K j).trans (hcylO j)
  have hO'K' : ∀ j, ocyl (tj j) x0 (Rj j / 4) ⊆ cyl (tj j) x0 (Rj j / 4) := fun j =>
    ocyl_subset_cyl _ _ _
  have hO'meas : ∀ j, MeasurableSet (ocyl (tj j) x0 (Rj j / 4)) := fun j =>
    measurableSet_Ioo.prod measurableSet_ball
  -- lower bound of `v` and bound of `w` on `Qbar_{R_j}`
  have hmin : ∀ j, ∃ c > 0, ∀ q ∈ cyl (tj j) x0 (Rj j), c ≤ v q.1 q.2 := by
    intro j
    obtain ⟨q0, hq0, hmin⟩ := (hKc j (Rj j)).exists_isMinOn
      ⟨(tj j, x0), mem_cyl_self (hRjpos j).le⟩ (hvc.mono (hcylO j))
    exact ⟨v q0.1 q0.2, hvpos q0 (hcylO j hq0), fun q hq => hmin hq⟩
  choose c hc0 hcle using hmin
  have hbd : ∀ j, ∃ B, ∀ q ∈ cyl (tj j) x0 (Rj j), ‖w q‖ ≤ B := fun j =>
    (hKc j (Rj j)).exists_bound_of_continuousOn (hwc.mono (hcylO j))
  choose B hB using hbd
  -- eventually in `n`
  have hev : ∀ j, ∀ᶠ n in atTop, S.Sol (cyl (tj j) x0 (Rj j)) (un n) (utn n) ∧
      (∀ q ∈ cyl (tj j) x0 (Rj j), c j / 2 ≤ un n q.1 q.2) ∧
      (∀ q ∈ cyl (tj j) x0 (Rj j), |utn n q.1 q.2| ≤ B j + 1) ∧
      ∫⁻ p in cyl (tj j) x0 (Rj j / 4), ‖S.Γ (fun y => Real.log (un n p.1 y)) p.2 -
        S.Γ (fun y => Real.log (v p.1 y)) p.2‖ₑ ∂ν < 1 := by
    intro j
    have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hconv _ (hcylO j) (hKc j _)
    have hW := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hwconv _ (hcylO j) (hKc j _)
    rw [Metric.tendstoUniformlyOn_iff] at hU hW
    filter_upwards [hreg _ _ _ (hRjpos j) (hcylO j), hU (c j / 2) (half_pos (hc0 j)),
      hW 1 one_pos, (tendsto_order.1 (hL1 _ (hK'O j) (hKc j _)).2).2 1 one_pos]
      with n h1 h2 h3 h4
    refine ⟨h1, fun q hq => ?_, fun q hq => ?_, h4⟩
    · have := h2 q hq
      rw [Real.dist_eq, abs_lt] at this
      have := hcle j q hq
      linarith
    · have := h3 q hq
      rw [Real.dist_eq] at this
      have hb := hB j q hq
      rw [Real.norm_eq_abs] at hb
      calc |utn n q.1 q.2| = |w q - (w q - utn n q.1 q.2)| := by ring_nf
        _ ≤ |w q| + |w q - utn n q.1 q.2| := abs_sub _ _
        _ ≤ B j + 1 := by linarith
  choose N hN using fun j => (hev j).exists_forall_of_atTop
  have hN' : ∀ j n, _ := fun j n => hN j (n + N j) (Nat.le_add_left _ _)
  -- the limit passage
  refine S.locLY_weak hL hR Rj tj hRjpos hRjr0 hRlim htlim
    (fun j n => un (n + N j)) (fun j n => utn (n + N j)) (fun j n => (hN' j n).1)
    (fun j n q hq => lt_of_lt_of_le (half_pos (hc0 j)) ((hN' j n).2.1 q hq))
    (fun j n => hmG _) (fun j n => (hmut _).div (hmu _))
    (fun j => (measure_mono (hO'K' j)).trans_lt ((hKc j _).measure_lt_top))
    (fun j => ((hL1 _ (hK'O j) (hKc j _)).1).mono_set (hO'K' j))
    (fun j => (((hwc.mono (hK'O j)).div (hvc.mono (hK'O j)) fun q hq =>
      (hvpos q (hK'O j hq)).ne').integrableOn_compact (hKc j _)).mono_set (hO'K' j))
    (fun j n => ?_) (fun j n => ?_) (fun j A hA => ?_) (fun j A hA => ?_)
  · -- `Γ(log u_n)` is integrable on `Q_{R_j/4}`
    have hd : IntegrableOn (fun p : ℝ × X => S.Γ (fun y => Real.log (un (n + N j) p.1 y)) p.2 -
        S.Γ (fun y => Real.log (v p.1 y)) p.2) (cyl (tj j) x0 (Rj j / 4)) ν :=
      ⟨((hmG _).sub hmg).aestronglyMeasurable, (hN' j n).2.2.2.trans ENNReal.one_lt_top⟩
    have hI : IntegrableOn (fun p : ℝ × X => S.Γ (fun y => Real.log (un (n + N j) p.1 y)) p.2)
        (cyl (tj j) x0 (Rj j / 4)) ν := by
      refine (hd.add (hL1 _ (hK'O j) (hKc j _)).1).congr (ae_of_all _ fun p => ?_)
      simp only [Pi.add_apply, sub_add_cancel]
    exact hI.mono_set (hO'K' j)
  · -- `∂ₜ log u_n` is integrable on `Q_{R_j/4}`
    have hs := S.sol_cont (hN' j n).1
    exact ((hs.2.1.div hs.1 fun q hq => (lt_of_lt_of_le (half_pos (hc0 j))
      ((hN' j n).2.1 q hq)).ne').mono (hK'K j) |>.integrableOn_compact (hKc j _)).mono_set (hO'K' j)
  · -- convergence of the energy densities
    refine tendsto_setIntegral_of_L1 _ (((hL1 _ (hK'O j) (hKc j _)).1).mono_set
      (hO'K' j)).aestronglyMeasurable (Eventually.of_forall fun n => ?_) ?_ A
    · have hd : IntegrableOn (fun p : ℝ × X =>
          S.Γ (fun y => Real.log (un (n + N j) p.1 y)) p.2 -
          S.Γ (fun y => Real.log (v p.1 y)) p.2) (cyl (tj j) x0 (Rj j / 4)) ν :=
        ⟨((hmG _).sub hmg).aestronglyMeasurable, (hN' j n).2.2.2.trans ENNReal.one_lt_top⟩
      have hI : IntegrableOn (fun p : ℝ × X => S.Γ (fun y => Real.log (un (n + N j) p.1 y)) p.2)
          (cyl (tj j) x0 (Rj j / 4)) ν := by
        refine (hd.add (hL1 _ (hK'O j) (hKc j _)).1).congr (ae_of_all _ fun p => ?_)
        simp only [Pi.add_apply, sub_add_cancel]
      exact hI.mono_set (hO'K' j)
    · have hlim := (hL1 _ (hK'O j) (hKc j _)).2.comp (tendsto_add_atTop_nat (N j))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => bot_le) (fun n => lintegral_mono_set (hO'K' j))
  · -- convergence of the logarithmic time derivatives (dominated convergence)
    rw [Measure.restrict_restrict hA]
    have : IsFiniteMeasure (ν.restrict (A ∩ ocyl (tj j) x0 (Rj j / 4))) :=
      isFiniteMeasure_restrict.2 (ne_of_lt
        ((measure_mono (inter_subset_right.trans (hO'K' j))).trans_lt ((hKc j _).measure_lt_top)))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B j + 1) / (c j / 2))
      (Eventually.of_forall fun n => ((hmut _).div (hmu _)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ?_) (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem (hA.inter (hO'meas j))] with p hp
      have hpK : p ∈ cyl (tj j) x0 (Rj j) := hK'K j (hO'K' j hp.2)
      have h1 := (hN' j n).2.1 p hpK
      have h2 := (hN' j n).2.2.1 p hpK
      have hc := half_pos (hc0 j)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hc h1)]
      exact div_le_div₀ (by linarith [abs_nonneg (utn (n + N j) p.1 p.2)]) h2 hc h1
    · filter_upwards [ae_restrict_mem (hA.inter (hO'meas j))] with p hp
      have hpO : p ∈ O := hK'O j (hO'K' j hp.2)
      exact ((hwconv.tendsto_at hpO).comp (tendsto_add_atTop_nat (N j))).div
        ((hconv.tendsto_at hpO).comp (tendsto_add_atTop_nat (N j))) (hvpos p hpO).ne'

/-- **Proposition `hub-LY`(a) for weak solutions** (paper, "General solutions"): under (PHI)
and (PE) up to `r₀`, every positive weak solution `u` on `Qbar_R(t₀,x₀)`, `R ≤ r₀`, has a version
`v` which is continuous and strictly positive on `Q° = (t₀-R², t₀) × B(x₀,R)`, whose time
derivative `w` exists and is jointly continuous on `Q°`, and
`Γ(log v) - δ ∂ₜ log v ≤ δ(4θ₀ + 144)/R²` `ds dμ`-a.e. on `Q_{R/4}(t₀,x₀)`,
`δ = max(1, 9C_Γ²)`, `C_Γ = 8C_PE C_PH(1+θ₀)`. -/
theorem hub_weak [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [IsFiniteMeasureOnCompacts S.μ] (W : WeakSolData S)
    {r0 CPH CPE : ℝ} (hPHI : S.PHI r0 CPH) (hPE : S.PE r0 CPE) (hCPH : 1 ≤ CPH) (hCPE : 0 ≤ CPE)
    {t0 : ℝ} {x0 : X} {R : ℝ} (hR : 0 < R) (hRr0 : R ≤ r0) {u : ℝ → X → ℝ}
    (hu : W.Weak t0 x0 R u) :
    ∃ (v : ℝ → X → ℝ) (w : ℝ × X → ℝ),
      (∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 R), v p.1 p.2 = u p.1 p.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl t0 x0 R) ∧
      (∀ q ∈ ocyl t0 x0 R, 0 < v q.1 q.2) ∧
      ContinuousOn w (ocyl t0 x0 R) ∧
      (∀ q ∈ ocyl t0 x0 R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
      ∀ᵐ p ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl t0 x0 (R / 4)),
        S.Γ (fun y => Real.log (v p.1 y)) p.2 -
            max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) * (w p / v p.1 p.2) ≤
          max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
            (4 * theta0 3 CPH + 16 * 3 ^ 2) / R ^ 2 := by
  have hL : S.LocLY r0 (max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
      (4 * theta0 3 CPH + 16 * 3 ^ 2)) (max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2)) :=
    fun t1 x1 R1 hR1 hR1r0 u1 ut1 hu1 hpos1 s hs1 hs2 =>
      S.hub_regular hPHI hPE hCPH hCPE hR1 hR1r0 hu1 hpos1 hs1 hs2
  exact S.hub_weak_gen W hPHI hCPH (hR.trans_le hRr0) hL hR hRr0 hu

end SolClass

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)



/-- The measure of a `LinkKernel` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_S : IsFiniteMeasureOnCompacts G.S.μ :=
  ⟨fun K hK => by
    rw [G.S_μ]
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, -⟩
    · simp
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball x
    exact (measure_mono hr).trans_lt (G.measure_ball_lt_top x r)⟩

/-- **Theorem `local-characterizations`, weak solutions** (closing statement of Theorem D): if
(i) holds at the scale `R₀`, there are `C` and `δ ≥ 1` such that every positive weak solution `u`
on `Qbar_R(t₀,x₀)`, `0 < R ≤ R₀`, has a version `v` which is continuous and strictly positive on
`Q°`, with jointly continuous time derivative `w` there, and `Γ(log v) - δ ∂ₜ log v ≤ C/R²`
`ds dμ`-a.e. on `Q_{R/4}(t₀,x₀)`. ((PHI) up to `c'R₀` gives the regularity, the local Li–Yau
inequality (c) for regular solutions at the scale `R₀` gives the estimate.) -/
theorem weak_of_LY (W : SolClass.WeakSolData G.S) {R0 : ℝ} (hR0 : 0 < R0)
    (h : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 1 ≤ δ ∧ ∀ (t0 : ℝ) (x0 : X) (R : ℝ), 0 < R → R ≤ R0 →
      ∀ u, W.Weak t0 x0 R u → ∃ (v : ℝ → X → ℝ) (w : ℝ × X → ℝ),
        (∀ᵐ p ∂((volume : Measure ℝ).prod G.S.μ).restrict (ocyl t0 x0 R), v p.1 p.2 = u p.1 p.2) ∧
        ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl t0 x0 R) ∧
        (∀ q ∈ ocyl t0 x0 R, 0 < v q.1 q.2) ∧
        ContinuousOn w (ocyl t0 x0 R) ∧
        (∀ q ∈ ocyl t0 x0 R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
        ∀ᵐ p ∂((volume : Measure ℝ).prod G.S.μ).restrict (ocyl t0 x0 (R / 4)),
          G.S.Γ (fun y => Real.log (v p.1 y)) p.2 - δ * (w p / v p.1 p.2) ≤ C / R ^ 2 := by
  obtain ⟨r0, CPH, CPE, hr0, hrR, hCPH, hCPE, hPHI, hPE⟩ := G.i_to_PHI_PE hR0 h
  obtain ⟨C, δ, hC, hδ, hL⟩ := (G.localChar_i_iff_c hR0).1 h
  exact ⟨C, δ, hC, hδ, fun t0 x0 R hR hRR0 u hu =>
    G.S.hub_weak_gen W hPHI hCPH hr0 hL hR hRR0 hu⟩

end LinkKernel

end LiYau

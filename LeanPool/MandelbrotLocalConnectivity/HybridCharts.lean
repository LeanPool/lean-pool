/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Contracting
public import LeanPool.MandelbrotLocalConnectivity.Return

/-! # [Jas26a, Section 8]: charts along one hybrid class

`chartsAt'` proves `ChartsAt T (Omega T L)`, `L > 2 D² / b²`, from `Lit8'` and `New8` (NEW:
Proposition 6.1,
Proposition 7.4, Lemma 7.1, Lemma 7.2 of [Jas26a]). `Lit8'` contains `Lyu417`, which is proved in
`MLC.HybridLeaf`; there the
final forms `chartsAt` and `mlc_of_section8`, from accepted facts (`Lit8`) and `New8`, are derived.

What is proved here: Lemma 8.1 (`box_compact`, `limclass`, `compact_cls`), the estimate that
Section 9 uses from Lemma 8.2
(`compare`), the charts and Lemma 8.3 (`exists_chart`, `OO_open`, `weak_of_closure`), Lemma 8.4
(`zero_lemma`),
Proposition 8.5 (`prop85`), "Limits in a chart" (`mem_OO`, `catch_limit`), (8.3)
(`boundary_lemma`), the finite choice of
charts (`family`), and the fields `transfer` and `small` of `Charts` (`transfer_lemma`,
`small_lemma`).

Differences from the paper:
* A disk with a marked point is the image of a univalent map of the unit disk, and a
  quadratic-like map is given by the
  relation (8.1), `g(ψ(t)) = φ(t²)`; its critical point is `0`.
* The modulus bound of Proposition 6.1 is stated as its consequence `V' ⊆ φ(D_θ)`, which is how
  Section 8.1 uses it (by
  [Jas26a, Lemma 6.5]). See `Bd.well`.
* Pairs `(ψ, φ)` are pairs of sequences of Taylor coefficients, with the product topology.
* `𝒞_p` is replaced by the space `Cp p` of pairs (parameter, path); see its docstring.
* In (c) of the definition of `𝒪_i` the source is replaced by a fixed compact set `T` between it
  and `Q`, and
  disjointness of the images from each other is not required, since it follows from disjointness
  from `V`.
* Lemma 8.2 is proved as an inequality `|Ψ₂| ≤ K |Ψ₁|` near a zero; the continuous factor along `c
  ↦ R_c` is `ratio`. -/

@[expose] public section

namespace MLC
namespace HC

section
open Set Filter Topology Metric

/-- The function with Taylor coefficients `a`. -/
noncomputable def ev (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' n, a n * t ^ n

lemma ev_summable {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun n => a n * t ^ n :=
  by
  refine
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left M)
      fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

lemma ev_tendsto {ι : Type*} {l : Filter ι} {a : ι → ℕ → ℂ} {a₀ : ℕ → ℂ} {τ : ι → ℂ} {t : ℂ} {M : ℝ}
    (hb : ∀ᶠ i in l, ∀ n, ‖a i n‖ ≤ M) (ha : ∀ n, Tendsto (fun i => a i n) l (𝓝 (a₀ n)))
    (hτ : Tendsto τ l (𝓝 t)) (ht : ‖t‖ < 1) :
    Tendsto (fun i => ev (a i) (τ i)) l (𝓝 (ev a₀ t)) := by
  obtain ⟨ρ, h1, h2⟩ := exists_between ht
  have hρ : 0 ≤ ρ := (norm_nonneg t).trans h1.le
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => M * ρ ^ n)
    ((summable_geometric_of_lt_one hρ h2).mul_left M) (fun n => (ha n).mul (hτ.pow n)) ?_
  filter_upwards [hb, hτ.norm.eventually_lt_const h1] with i hi h3 n
  rw [norm_mul, norm_pow]
  have : 0 ≤ M := (norm_nonneg _).trans (hi 0)
  gcongr
  exact hi n

lemma ev_diff {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M) :
    DifferentiableOn ℂ (ev a) (ball 0 1) :=
  by
  intro t ht
  rw [mem_ball_zero_iff] at ht
  obtain ⟨ρ, h1, h2⟩ := exists_between ht
  have hρ : 0 ≤ ρ := (norm_nonneg t).trans h1.le
  have h :=
    Complex.differentiableOn_tsum_of_summable_norm (F := fun n t => a n * t ^ n) (U :=
      ball 0 ρ) ((summable_geometric_of_lt_one hρ h2).mul_left M) (fun n => by fun_prop)
      isOpen_ball
      (fun n w hw => by
        rw [norm_mul, norm_pow]
        have : 0 ≤ M := (norm_nonneg _).trans (ha 0)
        rw [mem_ball_zero_iff] at hw
        gcongr
        exact ha n)
  exact
    (h.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).differentiableWithinAt

lemma ev_split {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M) {t : ℂ} (ht : ‖t‖ < 1) :
    ev a t = a 0 + a 1 * t + t ^ 2 * ev (fun n => a (n + 2)) t := by
  have h := (ev_summable ha ht).sum_add_tsum_nat_add 2
  rw [ev, ← h, ev, ← tsum_mul_left]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  congr 1
  exact tsum_congr fun n => by ring

lemma ev_zero (a : ℕ → ℂ) : ev a 0 = a 0 := by
  rw [ev, tsum_eq_single 0 fun n hn => by simp [hn]]; simp

lemma ev_deriv {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M) : HasDerivAt (ev a) (a 1) 0 :=
  by
  have h1 :
    HasDerivAt (fun t => a 0 + a 1 * t + t ^ 2 * ev (fun n => a (n + 2)) t) (a 1) 0 :=
    by
    have h2 : DifferentiableAt ℂ (ev fun n => a (n + 2)) 0 :=
      (ev_diff fun n => ha (n + 2)).differentiableAt (ball_mem_nhds 0 one_pos)
    have :=
      (((hasDerivAt_id (0 : ℂ)).const_mul (a 1)).const_add (a 0)).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul h2.hasDerivAt)
    refine this.congr_deriv ?_
    simp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using
    ev_split ha (mem_ball_zero_iff.1 ht)

/-- Taylor coefficients of a bounded function on the disk. -/
lemma exists_ev {ψ : ℂ → ℂ} {M : ℝ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hM : ∀ t ∈ ball (0 : ℂ) 1, ‖ψ t‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ M) ∧ ∀ t ∈ ball (0 : ℂ) 1, ψ t = ev a t :=
  by
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0, fun n => ?_, fun t ht => ?_⟩
  · have h1 :
      ∀ r ∈ Ioo (0 : ℝ) 1, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0‖ * r ^ n ≤ M :=
      by
      intro r hr
      have :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) n hr.1
          ((hψ.mono (closedBall_subset_ball hr.2)).diffContOnCl_ball Subset.rfl)
          (fun z hz => hM z (closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)))
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hf : (0 : ℝ) < n.factorial := by positivity
      have hr' := pow_pos hr.1 n
      rw [le_div_iff₀ hr'] at this
      calc
        _ = (n.factorial : ℝ)⁻¹ * (‖iteratedDeriv n ψ 0‖ * r ^ n) := by ring
        _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * M) := by gcongr
        _ = M := by field_simp
    have h2 :
      Tendsto (fun r : ℝ => ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0‖ * r ^ n) (𝓝[<] 1)
        (𝓝 (‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0‖ * 1 ^ n)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at h2
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr using h1 r hr
  · have := (Complex.hasSum_taylorSeries_on_ball hψ ht).tsum_eq
    rw [← this, ev]
    exact tsum_congr fun n => by simp only [sub_zero, smul_eq_mul]; ring

/-- Hurwitz's theorem, for a filter: zeros of a non-constant limit persist. -/
lemma hurwitz {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {t₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball t₀ r))
    (hc : ∀ t ∈ ball t₀ r, Tendsto (fun q : ι × ℂ => F q.1 q.2) (l ×ˢ 𝓝 t) (𝓝 (g t)))
    (hg : DifferentiableOn ℂ g (ball t₀ r)) (h0 : g t₀ = 0) (hne : ¬∀ᶠ t in 𝓝 t₀, g t = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∃ t ∈ ball t₀ ε, F i t = 0 :=
  by
  have han : AnalyticAt ℂ g t₀ := hg.analyticAt (ball_mem_nhds t₀ hr)
  have h1 := han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set s := min (min ε r) ρ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsε : s < ε := by
    have : min (min ε r) ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hsr : s < r := by
    have : min (min ε r) ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hsρ : s < ρ := by have : min (min ε r) ρ ≤ ρ := min_le_right _ _; linarith
  have hsub : closedBall t₀ s ⊆ ball t₀ r := closedBall_subset_ball hsr
  have hne' : ∀ z ∈ sphere t₀ s, g z ≠ 0 := fun z hz =>
    h2
      ⟨mem_ball.2 (by rw [mem_sphere.1 hz]; exact hsρ), fun h => by
        rw [mem_singleton_iff] at h; subst h; rw [mem_sphere, dist_self] at hz;
        exact hs0.ne hz⟩
  obtain ⟨m, hm, hmg⟩ : ∃ m > 0, ∀ z ∈ sphere t₀ s, m < ‖g z‖ :=
    by
    have hcont : ContinuousOn (fun z => ‖g z‖) (sphere t₀ s) :=
      (hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm
    obtain ⟨z, hz, hzm⟩ :=
      (isCompact_sphere t₀ s).exists_isMinOn (NormedSpace.sphere_nonempty.2 hs0.le) hcont
    have := norm_pos_iff.2 (hne' z hz)
    exact
      ⟨‖g z‖ / 2, by positivity, fun w hw => by have := isMinOn_iff.1 hzm w hw; linarith⟩
  have h3 : ∀ᶠ i in l, ∀ z ∈ sphere t₀ s, m < ‖F i z‖ :=
    by
    have : ∀ z ∈ sphere t₀ s, ∃ t ∈ 𝓝 z, ∀ᶠ i in l, ∀ w ∈ t, m < ‖F i w‖ :=
      by
      intro z hz
      have h4 :=
        ((hc z (hsub (sphere_subset_closedBall hz))).norm).eventually_const_lt (hmg z hz)
      obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h4
      exact ⟨{w | q w}, hq, hp.mono fun i hi w hw => hpq hi hw⟩
    choose! t ht1 ht2 using this
    obtain ⟨u, hu, hcov⟩ := (isCompact_sphere t₀ s).elim_nhds_subcover t ht1
    filter_upwards [(eventually_all_finset u).2 fun z hz => ht2 z (hu z hz)] with i hi z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
    exact hi w hw z hzw
  have h4 : ∀ᶠ i in l, ‖F i t₀‖ < m :=
    by
    have h5 : Tendsto (fun i => F i t₀) l (𝓝 (g t₀)) :=
      (hc t₀ (mem_ball_self hr)).comp (tendsto_id.prodMk tendsto_const_nhds)
    rw [h0] at h5
    simpa using h5.norm.eventually_lt_const (by simpa using hm)
  filter_upwards [hF, h3, h4] with i hi h3 h4
  by_contra hcon
  push Not at hcon
  have hnz : ∀ z ∈ closedBall t₀ s, F i z ≠ 0 := fun z hz =>
    hcon z (closedBall_subset_ball hsε hz)
  have hd : DiffContOnCl ℂ (fun z => (F i z)⁻¹) (ball t₀ s) :=
    by
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall t₀ s) ?_ Subset.rfl
    exact fun z hz => ((hi z (hsub hz)).mono hsub).inv (hnz z hz)
  have :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := m⁻¹)
      (fun z hz => by
        rw [frontier_ball _ hs0.ne'] at hz
        rw [norm_inv]; exact inv_anti₀ hm (h3 z hz).le)
      (subset_closure (mem_ball_self hs0))
  rw [norm_inv] at this
  exact
    absurd ((inv_le_inv₀ (norm_pos_iff.2 (hnz _ (mem_closedBall_self hs0.le))) hm).1 this)
      (not_le.2 h4)

end

section
open Set Filter Topology Metric Asymptotics

/--
A quadratic-like map `g : U' → U` with critical point `0`: `U'` and `U` are disks (images of
univalent maps of the
unit disk), `U'` is relatively compact in `U`, and `g` is proper of degree two and ramified over
`g 0`. The last is
stated as `g (ψ t) = φ (t²)` for Riemann maps `ψ, φ` of `U', U`; this is equivalent, see (8.1) of
[Jas26a].
-/
def QL (g : ℂ → ℂ) (U' U : Set ℂ) : Prop :=
  (∃ ψ φ, Unif ψ U' 0 ∧ Unif φ U (g 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)) ∧
    IsCompact (closure U') ∧ closure U' ⊆ U

/-- The filled Julia set of `g : U' → U`. -/
def Kf (g : ℂ → ℂ) (U' : Set ℂ) : Set ℂ := {z | ∀ n : ℕ, g^[n] z ∈ U'}

/-- `g(z) = g(0) + z² + O(z³)`. -/
def Nrm (g : ℂ → ℂ) : Prop := (fun z => g z - g 0 - z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3

lemma sq_mem_ball {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : t ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at *
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero

lemma tube {ι : Type*} {l : Filter ι} {C : Set ℂ} (hC : IsCompact C) {P : ι → ℂ → Prop}
    (h : ∀ z ∈ C, ∀ᶠ q : ι × ℂ in l ×ˢ 𝓝 z, P q.1 q.2) : ∀ᶠ i in l, ∀ z ∈ C, P i z := by
  have : ∀ z ∈ C, ∃ t ∈ 𝓝 z, ∀ᶠ i in l, ∀ w ∈ t, P i w := by
    intro z hz
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h z hz)
    exact ⟨{w | q w}, hq, hp.mono fun i hi w hw => hpq hi hw⟩
  choose! t ht1 ht2 using this
  obtain ⟨u, hu, hcov⟩ := hC.elim_nhds_subcover t ht1
  filter_upwards [(eventually_all_finset u).2 fun z hz => ht2 z (hu z hz)] with i hi z hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
  exact hi w hw z hzw

/-- Source and target coordinate maps represented by their power series coefficients. -/
abbrev Co := (ℕ → ℂ) × (ℕ → ℂ)

/--
The pairs of Riemann maps `(ψ, φ)` of [Jas26a, Section 8.1], given by their Taylor coefficients,
with the bounds that
Proposition 6.1 gives. -/
def Box (M δ θ : ℝ) : Set Co :=
  {s |
    (∀ n, ‖s.1 n‖ ≤ M ∧ ‖s.2 n‖ ≤ M) ∧
      s.1 0 = 0 ∧
        δ ≤ ‖s.1 1‖ ∧
          s.2 1 = s.1 1 ^ 2 ∧
            InjOn (ev s.1) (ball 0 1) ∧
              InjOn (ev s.2) (ball 0 1) ∧
                (∀ t ∈ ball (0 : ℂ) 1, ∃ u ∈ closedBall (0 : ℂ) θ, ev s.1 t = ev s.2 u) ∧
                  ∀ t ∈ ball (0 : ℂ) 1, ‖ev s.2 t‖ ≤ M}

/-- source, target and map of a pair -/
noncomputable def src (s : Co) : Set ℂ := ev s.1 '' ball 0 1
/-- The image of the unit disk under the target coordinate map. -/
noncomputable def tgt (s : Co) : Set ℂ := ev s.2 '' ball 0 1
/-- The inverse of the source coordinate map on its unit-disk image. -/
noncomputable def inv (s : Co) (z : ℂ) : ℂ := Function.invFunOn (ev s.1) (ball 0 1) z
/-- The quadratic-like map obtained by squaring in source coordinates. -/
noncomputable def G (s : Co) (z : ℂ) : ℂ := ev s.2 (inv s z ^ 2)

lemma inv_mem {s : Co} {z : ℂ} (hz : z ∈ src s) : inv s z ∈ ball (0 : ℂ) 1 :=
  Function.invFunOn_mem hz
lemma ev_inv {s : Co} {z : ℂ} (hz : z ∈ src s) : ev s.1 (inv s z) = z := Function.invFunOn_eq hz

section
variable {M δ θ : ℝ} {s : Co}

lemma inv_ev (hs : s ∈ Box M δ θ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : inv s (ev s.1 t) = t :=
  hs.2.2.2.2.1 (inv_mem (mem_image_of_mem _ ht)) ht (ev_inv (mem_image_of_mem _ ht))

lemma G_ev (hs : s ∈ Box M δ θ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    G s (ev s.1 t) = ev s.2 (t ^ 2) := by rw [G, inv_ev hs ht]

lemma nonconst {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ M) (h1 : a 1 ≠ 0) {t₀ : ℂ}
    (ht : t₀ ∈ ball (0 : ℂ) 1) (c : ℂ) : ¬∀ᶠ t in 𝓝 t₀, ev a t - c = 0 :=
  by
  intro h
  have han : AnalyticOnNhd ℂ (ev a) (ball 0 1) := (ev_diff ha).analyticOnNhd isOpen_ball
  have h2 :=
    han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => c) analyticOnNhd_const
      (convex_ball _ _).isPreconnected ht (h.mono fun t ht => sub_eq_zero.1 ht)
  have h3 : HasDerivAt (ev a) 0 0 :=
    (hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq
      (h2.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos))
  exact h1 ((ev_deriv ha).unique h3)

lemma inj_limit {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → ℕ → ℂ} {a₀ : ℕ → ℂ}
    (hb : ∀ᶠ i in l, ∀ n, ‖a i n‖ ≤ M) (ha : ∀ n, Tendsto (fun i => a i n) l (𝓝 (a₀ n)))
    (hb0 : ∀ n, ‖a₀ n‖ ≤ M) (h1 : a₀ 1 ≠ 0) (hi : ∀ᶠ i in l, InjOn (ev (a i)) (ball 0 1)) :
    InjOn (ev a₀) (ball 0 1) := by
  intro t₁ ht₁ t₂ ht₂ he
  by_contra hne
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball t₂ ht₂
  have h :=
    hurwitz (l := l) (F := fun i t => ev (a i) t - ev (a i) t₁) (g := fun t =>
      ev a₀ t - ev a₀ t₁) hr (hb.mono fun i hi => ((ev_diff hi).mono hrs).sub_const _)
      (fun t ht =>
        ((ev_tendsto (l := l ×ˢ 𝓝 t) (a := fun q => a q.1) (τ := fun q => q.2)
              (tendsto_fst.eventually hb) (fun n => (ha n).comp tendsto_fst) tendsto_snd
              (mem_ball_zero_iff.1 (hrs ht))).sub
          (ev_tendsto (l := l ×ˢ 𝓝 t) (a := fun q => a q.1) (τ := fun _ => t₁)
            (tendsto_fst.eventually hb) (fun n => (ha n).comp tendsto_fst)
            tendsto_const_nhds (mem_ball_zero_iff.1 ht₁))))
      (((ev_diff hb0).mono hrs).sub_const _) (by simp [he]) (nonconst hb0 h1 ht₂ _) (ε :=
      min r (dist t₁ t₂)) (lt_min hr (dist_pos.2 hne))
  obtain ⟨i, ⟨t, ht, h0⟩, h2⟩ := (h.and hi).exists
  have h3 := h2 (hrs (ball_subset_ball (min_le_left _ _) ht)) ht₁ (sub_eq_zero.1 h0)
  subst h3
  exact absurd (mem_ball.1 ht) (not_lt.2 (min_le_right _ _))

lemma box_closed (hδ : 0 < δ) (hθ : θ < 1) : IsClosed (Box M δ θ) :=
  by
  refine isClosed_of_closure_subset fun s hs => ?_
  have : (𝓝[Box M δ θ] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs
  have hmem : ∀ᶠ s' in 𝓝[Box M δ θ] s, s' ∈ Box M δ θ := self_mem_nhdsWithin
  have hid : Tendsto (fun s' : Co => s') (𝓝[Box M δ θ] s) (𝓝 s) := nhdsWithin_le_nhds
  have hc1 : ∀ n, Tendsto (fun s' : Co => s'.1 n) (𝓝[Box M δ θ] s) (𝓝 (s.1 n)) := fun n =>
    ((continuous_apply n).comp continuous_fst).tendsto s |>.comp hid
  have hc2 : ∀ n, Tendsto (fun s' : Co => s'.2 n) (𝓝[Box M δ θ] s) (𝓝 (s.2 n)) := fun n =>
    ((continuous_apply n).comp continuous_snd).tendsto s |>.comp hid
  have hb : ∀ n, ‖s.1 n‖ ≤ M ∧ ‖s.2 n‖ ≤ M := fun n =>
    ⟨le_of_tendsto (hc1 n).norm (hmem.mono fun s' h => (h.1 n).1),
      le_of_tendsto (hc2 n).norm (hmem.mono fun s' h => (h.1 n).2)⟩
  have h10 : s.1 0 = 0 :=
    tendsto_nhds_unique (hc1 0)
      (tendsto_const_nhds.congr' (hmem.mono fun s' h => h.2.1.symm))
  have h11 : δ ≤ ‖s.1 1‖ := ge_of_tendsto (hc1 1).norm (hmem.mono fun s' h => h.2.2.1)
  have h12 : s.2 1 = s.1 1 ^ 2 :=
    tendsto_nhds_unique (hc2 1)
      (((hc1 1).pow 2).congr' (hmem.mono fun s' h => h.2.2.2.1.symm))
  have hne1 : s.1 1 ≠ 0 := norm_pos_iff.1 (hδ.trans_le h11)
  have hb1 : ∀ᶠ s' : Co in 𝓝[Box M δ θ] s, ∀ n, ‖s'.1 n‖ ≤ M :=
    hmem.mono fun s' h n => (h.1 n).1
  have hb2 : ∀ᶠ s' : Co in 𝓝[Box M δ θ] s, ∀ n, ‖s'.2 n‖ ≤ M :=
    hmem.mono fun s' h n => (h.1 n).2
  have hi1 := inj_limit hb1 hc1 (fun n => (hb n).1) hne1 (hmem.mono fun s' h => h.2.2.2.2.1)
  have hi2 :=
    inj_limit hb2 hc2 (fun n => (hb n).2) (by rw [h12]; exact pow_ne_zero 2 hne1)
      (hmem.mono fun s' h => h.2.2.2.2.2.1)
  refine ⟨hb, h10, h11, h12, hi1, hi2, fun t ht => ?_, fun t ht => ?_⟩
  · -- compactness of the closed disk
    have h1 :
      ∀ᶠ s' : Co in 𝓝[Box M δ θ] s, ∃ u ∈ closedBall (0 : ℂ) θ, ev s'.1 t = ev s'.2 u :=
      hmem.mono fun s' h => h.2.2.2.2.2.2.1 t ht
    by_contra hcon
    push Not at hcon
    have h2 :=
      tube (l := 𝓝[Box M δ θ] s) (isCompact_closedBall (0 : ℂ) θ) (P := fun s' u =>
        ev s'.1 t ≠ ev s'.2 u)
        (fun u hu =>
          ((ev_tendsto (l := 𝓝[Box M δ θ] s ×ˢ 𝓝 u) (a := fun q => q.1.1) (τ := fun _ => t)
                    (tendsto_fst.eventually hb1) (fun n => (hc1 n).comp tendsto_fst)
                    tendsto_const_nhds (mem_ball_zero_iff.1 ht)).prodMk_nhds
                (ev_tendsto (l := 𝓝[Box M δ θ] s ×ˢ 𝓝 u) (a := fun q => q.1.2) (τ :=
                  fun q => q.2) (tendsto_fst.eventually hb2)
                  (fun n => (hc2 n).comp tendsto_fst) tendsto_snd
                  ((mem_closedBall_zero_iff.1 hu).trans_lt hθ))).eventually
            ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hcon u hu)))
    obtain ⟨s', ⟨u, hu, h3⟩, h4⟩ := (h1.and h2).exists
    exact h4 u hu h3
  · exact
      le_of_tendsto
        (ev_tendsto (l := 𝓝[Box M δ θ] s) (a := fun s' => s'.2) (τ := fun _ => t) hb2 hc2
            tendsto_const_nhds (mem_ball_zero_iff.1 ht)).norm
        (hmem.mono fun s' h => h.2.2.2.2.2.2.2 t ht)

lemma box_compact (hδ : 0 < δ) (hθ : θ < 1) : IsCompact (Box M δ θ) :=
  by
  have h :
    IsCompact
      ((univ.pi fun _ : ℕ => closedBall (0 : ℂ) M) ×ˢ
        (univ.pi fun _ : ℕ => closedBall (0 : ℂ) M)) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  refine h.of_isClosed_subset (box_closed hδ hθ) fun s hs => ⟨fun n _ => ?_, fun n _ => ?_⟩
  · exact mem_closedBall_zero_iff.2 (hs.1 n).1
  · exact mem_closedBall_zero_iff.2 (hs.1 n).2

lemma unif_src (hs : s ∈ Box M δ θ) : Unif (ev s.1) (src s) 0 :=
  ⟨ev_diff fun n => (hs.1 n).1, hs.2.2.2.2.1, rfl, by rw [ev_zero]; exact hs.2.1⟩

lemma unif_tgt (hs : s ∈ Box M δ θ) : Unif (ev s.2) (tgt s) (s.2 0) :=
  ⟨ev_diff fun n => (hs.1 n).2, hs.2.2.2.2.2.1, rfl, ev_zero _⟩

lemma zero_mem_src (hs : s ∈ Box M δ θ) : (0 : ℂ) ∈ src s :=
  ⟨0, mem_ball_self one_pos, (unif_src hs).zero⟩

lemma G_zero (hs : s ∈ Box M δ θ) : G s 0 = s.2 0 := by
  have := G_ev hs (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  rw [(unif_src hs).zero] at this
  rw [this]; norm_num [ev_zero]

lemma inv_diff (hs : s ∈ Box M δ θ) : DifferentiableOn ℂ (inv s) (src s) := by
  obtain ⟨g, hg, hm, hl, hr⟩ := (unif_src hs).exists_inv
  refine hg.congr fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := hz
  rw [inv_ev hs ht, hl t ht]

lemma isOpen_unif {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) : IsOpen U := by
  rw [← h.image, isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  have h1 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj ht
  have h2 := (h.diff.analyticAt (isOpen_ball.mem_nhds ht)).hasStrictDerivAt.map_nhds_eq h1
  rw [← h2]
  exact image_mem_map (isOpen_ball.mem_nhds ht)

lemma isPreconnected_unif {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) : IsPreconnected U := by
  rw [← h.image]
  exact (convex_ball _ _).isPreconnected.image _ h.diff.continuousOn

lemma mem_unif {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) : a ∈ U := by
  rw [← h.image, ← h.zero]; exact mem_image_of_mem _ (mem_ball_self one_pos)

lemma G_diff (hs : s ∈ Box M δ θ) : DifferentiableOn ℂ (G s) (src s) :=
  (ev_diff fun n => (hs.1 n).2).comp ((inv_diff hs).pow 2) fun _ hz => sq_mem_ball (inv_mem hz)

lemma G_norm_le (hs : s ∈ Box M δ θ) {z : ℂ} (hz : z ∈ src s) : ‖G s z‖ ≤ M :=
  hs.2.2.2.2.2.2.2 _ (sq_mem_ball (inv_mem hz))

lemma src_subset (hs : s ∈ Box M δ θ) : src s ⊆ ev s.2 '' closedBall 0 θ := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨u, hu, h⟩ := hs.2.2.2.2.2.2.1 t ht
  exact ⟨u, hu, h.symm⟩

lemma isCompact_ev {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ M) (hθ : θ < 1) :
    IsCompact (ev a '' closedBall 0 θ) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((ev_diff ha).continuousOn.mono (closedBall_subset_ball hθ))

lemma ql_G (hθ : θ < 1) (hs : s ∈ Box M δ θ) : QL (G s) (src s) (tgt s) :=
  by
  have hC := isCompact_ev (fun n => (hs.1 n).2) hθ
  have hcl : closure (src s) ⊆ ev s.2 '' closedBall 0 θ :=
    closure_minimal (src_subset hs) hC.isClosed
  exact
    ⟨⟨ev s.1, ev s.2, unif_src hs, by rw [G_zero hs]; exact unif_tgt hs, fun t ht =>
        G_ev hs ht⟩,
      hC.of_isClosed_subset isClosed_closure hcl,
      hcl.trans (image_mono (closedBall_subset_ball hθ))⟩

/--
Convergence of pairs gives convergence of the inverse Riemann maps ([Jas26a, Lemma 8.1]). -/
lemma kern (hδ : 0 < δ) (hs : s ∈ Box M δ θ) {z : ℂ} (hz : z ∈ src s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : Co × ℂ in 𝓝[Box M δ θ] s ×ˢ 𝓝 z,
      q.1 ∈ Box M δ θ ∧ q.2 ∈ src q.1 ∧ dist (inv q.1 q.2) (inv s z) < ε :=
  by
  have hmem : ∀ᶠ s' in 𝓝[Box M δ θ] s, s' ∈ Box M δ θ := self_mem_nhdsWithin
  have hid : Tendsto (fun s' : Co => s') (𝓝[Box M δ θ] s) (𝓝 s) := nhdsWithin_le_nhds
  have hc1 : ∀ n, Tendsto (fun s' : Co => s'.1 n) (𝓝[Box M δ θ] s) (𝓝 (s.1 n)) := fun n =>
    ((continuous_apply n).comp continuous_fst).tendsto s |>.comp hid
  have hb1 : ∀ᶠ s' : Co in 𝓝[Box M δ θ] s, ∀ n, ‖s'.1 n‖ ≤ M :=
    hmem.mono fun s' h n => (h.1 n).1
  have hne1 : s.1 1 ≠ 0 := norm_pos_iff.1 (hδ.trans_le hs.2.2.1)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball _ (inv_mem hz)
  have h :=
    hurwitz (l := 𝓝[Box M δ θ] s ×ˢ 𝓝 z) (F := fun q t => ev q.1.1 t - q.2) (g := fun t =>
      ev s.1 t - z) hr
      ((tendsto_fst.eventually hb1).mono fun q hq => ((ev_diff hq).mono hrs).sub_const _)
      (fun t ht =>
        (ev_tendsto (l := (𝓝[Box M δ θ] s ×ˢ 𝓝 z) ×ˢ 𝓝 t) (a := fun q => q.1.1.1) (τ :=
              fun q => q.2) ((tendsto_fst.comp tendsto_fst).eventually hb1)
              (fun n => (hc1 n).comp (tendsto_fst.comp tendsto_fst)) tendsto_snd
              (mem_ball_zero_iff.1 (hrs ht))).sub
          (tendsto_snd.comp tendsto_fst))
      (((ev_diff fun n => (hs.1 n).1).mono hrs).sub_const _) (by simp [ev_inv hz])
      (nonconst (fun n => (hs.1 n).1) hne1 (inv_mem hz) _) (ε := min r ε) (lt_min hr hε)
  filter_upwards [h, tendsto_fst.eventually hmem] with q ⟨t, ht, h0⟩ hq
  have ht' := hrs (ball_subset_ball (min_le_left _ _) ht)
  have h1 : ev q.1.1 t = q.2 := sub_eq_zero.1 h0
  refine ⟨hq, ⟨t, ht', h1⟩, ?_⟩
  rw [← h1, inv_ev hq ht']
  exact mem_ball.1 (ball_subset_ball (min_le_right _ _) ht)

lemma tendsto_G (hδ : 0 < δ) (hs : s ∈ Box M δ θ) {z : ℂ} (hz : z ∈ src s) :
    Tendsto (fun q : Co × ℂ => G q.1 q.2) (𝓝[Box M δ θ] s ×ˢ 𝓝 z) (𝓝 (G s z)) :=
  by
  have h1 : Tendsto (fun q : Co × ℂ => inv q.1 q.2) (𝓝[Box M δ θ] s ×ˢ 𝓝 z) (𝓝 (inv s z)) :=
    Metric.tendsto_nhds.2 fun ε hε => (kern hδ hs hz hε).mono fun q h => h.2.2
  have hid : Tendsto (fun s' : Co => s') (𝓝[Box M δ θ] s) (𝓝 s) := nhdsWithin_le_nhds
  have hmem : ∀ᶠ s' in 𝓝[Box M δ θ] s, s' ∈ Box M δ θ := self_mem_nhdsWithin
  exact
    ev_tendsto (l := 𝓝[Box M δ θ] s ×ˢ 𝓝 z) (a := fun q => q.1.2) (τ := fun q =>
      inv q.1 q.2 ^ 2) (tendsto_fst.eventually (hmem.mono fun s' h n => (h.1 n).2))
      (fun n =>
        (((continuous_apply n).comp continuous_snd).tendsto s |>.comp hid).comp tendsto_fst)
      (h1.pow 2) (mem_ball_zero_iff.1 (sq_mem_ball (inv_mem hz)))

/--
Convergence of pairs gives uniform convergence of the maps on compact subsets of the source
([Jas26a, Lemma 8.1]).
-/
lemma near_compact (hδ : 0 < δ) (hs : s ∈ Box M δ θ) {C : Set ℂ} (hC : IsCompact C)
    (hCs : C ⊆ src s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s' in 𝓝[Box M δ θ] s, C ⊆ src s' ∧ ∀ z ∈ C, ‖G s' z - G s z‖ < ε :=
  by
  have h :=
    tube (l := 𝓝[Box M δ θ] s) hC (P := fun s' z => z ∈ src s' ∧ ‖G s' z - G s z‖ < ε)
      fun z hz =>
      by
      have h1 :=
        (tendsto_G hδ hs (hCs hz)).sub
          ((((G_diff hs).differentiableAt
                  ((isOpen_unif (unif_src hs)).mem_nhds
                    (hCs hz))).continuousAt.tendsto).comp
            (tendsto_snd (f := 𝓝[Box M δ θ] s)))
      rw [sub_self] at h1
      filter_upwards [kern hδ hs (hCs hz) one_pos,
        h1.norm.eventually_lt_const (by simpa using hε)] with q h2 h3
      exact ⟨h2.2.1, h3⟩
  exact h.mono fun s' h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩

lemma nrm_G (hδ : 0 < δ) (hs : s ∈ Box M δ θ) : Nrm (G s) :=
  by
  have hne1 : s.1 1 ≠ 0 := norm_pos_iff.1 (hδ.trans_le hs.2.2.1)
  have h0 := zero_mem_src hs
  have hopen := (isOpen_unif (unif_src hs)).mem_nhds h0
  have hi0 : inv s 0 = 0 :=
    by
    have := inv_ev hs (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)
    rwa [(unif_src hs).zero] at this
  have hχd : DifferentiableAt ℂ (inv s) 0 := (inv_diff hs).differentiableAt hopen
  have hχ : (inv s) =O[𝓝 0] fun z : ℂ => z := by simpa [hi0] using hχd.isBigO_sub
  have hbd :
    ∀ {a : ℕ → ℂ},
      (∀ n, ‖a n‖ ≤ M) →
        ∀ {τ : ℂ → ℂ},
          ContinuousAt τ 0 → τ 0 = 0 → (fun z => ev a (τ z)) =O[𝓝 0] fun _ => (1 : ℂ) :=
    by
    intro a ha τ hτ hτ0
    have : ContinuousAt (ev a) (τ 0) := by
      rw [hτ0]; exact ((ev_diff ha).differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
    exact (this.comp hτ).tendsto.isBigO_one ℂ
  have hH := hbd (a := fun n => s.1 (n + 2)) (fun n => (hs.1 _).1) hχd.continuousAt hi0
  have hE :=
    hbd (a := fun n => s.2 (n + 2)) (fun n => (hs.1 _).2) (hχd.continuousAt.pow 2)
      (by simp [hi0])
  set H := fun z => ev (fun n => s.1 (n + 2)) (inv s z)
  set E := fun z => ev (fun n => s.2 (n + 2)) (inv s z ^ 2)
  have key :
    (fun z => G s z - G s 0 - z ^ 2) =ᶠ[𝓝 0] fun z =>
      -2 * (z * inv s z ^ 2 * H z) + inv s z ^ 4 * (H z ^ 2 * 1) + inv s z ^ 4 * E z :=
    by
    filter_upwards [hopen] with z hz
    have h1 := ev_split (fun n => (hs.1 n).1) (mem_ball_zero_iff.1 (inv_mem hz))
    rw [ev_inv hz, hs.2.1, zero_add] at h1
    have h2 :=
      ev_split (fun n => (hs.1 n).2) (mem_ball_zero_iff.1 (sq_mem_ball (inv_mem hz)))
    rw [G_zero hs, G, h2, hs.2.2.2.1]
    change z = s.1 1 * inv s z + inv s z ^ 2 * H z at h1
    change _ + (inv s z ^ 2) ^ 2 * E z - _ - _ = _
    have h3 : s.1 1 * inv s z = z - inv s z ^ 2 * H z := by linear_combination -h1
    linear_combination (s.1 1 * inv s z + z - inv s z ^ 2 * H z) * h3
  have h43 : (fun z : ℂ => z ^ 4) =O[𝓝 0] fun z : ℂ => z ^ 3 :=
    by
    have : (fun z : ℂ => z ^ 3 * z) =O[𝓝 0] fun z : ℂ => z ^ 3 * 1 :=
      (isBigO_refl _ _).mul (continuousAt_id.tendsto.isBigO_one ℂ)
    simpa [pow_succ] using this
  refine key.trans_isBigO (((IsBigO.const_mul_left ?_ _).add ?_).add ?_)
  · have := ((isBigO_refl (fun z : ℂ => z) (𝓝 0)).mul (hχ.pow 2)).mul hH
    exact this.congr_right fun z => by ring
  · have := ((hχ.pow 4).mul ((hH.pow 2).mul (isBigO_refl (fun _ : ℂ => (1 : ℂ)) (𝓝 0))))
    exact (this.congr_right fun z => by ring).trans h43
  · exact ((hχ.pow 4).mul hE |>.congr_right fun z => by ring).trans h43

/--
Kernel convergence: a domain that is locally in the sources lies in the source of the limit.
-/
lemma carath (hδ : 0 < δ) (hs : s ∈ Box M δ θ) {S : ℕ → Co} (hS : ∀ n, S n ∈ Box M δ θ)
    (hlim : Tendsto S atTop (𝓝 s)) {N : Set ℂ} (hN : IsPreconnected N) (h0 : (0 : ℂ) ∈ N)
    (h : ∀ z ∈ N, ∃ ε > 0, ∀ᶠ n in atTop, ball z ε ⊆ src (S n)) : N ⊆ src s :=
  by
  have hS' : Tendsto S atTop (𝓝[Box M δ θ] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hS⟩
  have hso := isOpen_unif (unif_src hs)
  have hcl : ∀ z ∈ N, z ∈ closure (src s) → z ∈ src s :=
    by
    intro z hz hzc
    obtain ⟨ε, hε, hev⟩ := h z hz
    obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 hzc (ε / 4) (by positivity)
    set t := inv s z' with ht
    have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.1 (inv_mem hz')
    obtain ⟨ρ, h1, h2⟩ := exists_between ht1
    have hinv : Tendsto (fun n => inv (S n) z') atTop (𝓝 t) :=
      Metric.tendsto_nhds.2 fun ε hε =>
        by
        have := (hS'.prodMk (tendsto_const_nhds (x := z'))).eventually (kern hδ hs hz' hε)
        exact
          this.mono fun n h =>
            h.2.2
              -- Schwarz-Pick
    have hbound : ∀ᶠ n in atTop, z ∈ src (S n) ∧ ‖inv (S n) z‖ ≤ 1 - (1 - ρ) / 4 :=
      by
      filter_upwards [hev, hinv.norm.eventually_lt_const h1] with n hn hρ
      have hz's : z' ∈ ball z ε := by rw [mem_ball, dist_comm]; linarith
      set τ := inv (S n) z' with hτ
      have hτ1 : ‖τ‖ < 1 := hρ.trans h2
      have hτ' : ‖-τ‖ < 1 := by rwa [norm_neg]
      have hsub : ball z' (ε / 2) ⊆ ball z ε :=
        ball_subset_ball' (by rw [dist_comm]; linarith)
      have hm : MapsTo (inv (S n)) (ball z' (ε / 2)) (ball 0 1) := fun w hw =>
        inv_mem (hn (hsub hw))
      have hφd : DifferentiableOn ℂ (moeb (-τ) ∘ inv (S n)) (ball z' (ε / 2)) :=
        (moeb_diff hτ').comp ((inv_diff (hS n)).mono (hsub.trans hn)) hm
      have hφ0 : (moeb (-τ) ∘ inv (S n)) z' = 0 := by simp [moeb, ← hτ]
      have hzz : z ∈ ball z' (ε / 2) := by rw [mem_ball]; linarith
      have hSch :=
        Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) hφd
          (fun w hw => by rw [hφ0]; exact ball_subset_closedBall (moeb_maps hτ' (hm hw)))
          hzz
      rw [hφ0, dist_zero_right] at hSch
      have h3 : ‖moeb (-τ) (inv (S n) z)‖ ≤ 1 / 2 :=
        by
        refine hSch.trans ?_
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
      refine
        ⟨hn (mem_ball_self hε), ?_⟩
          -- invert the disk automorphism
      set v := moeb (-τ) (inv (S n) z) with hv
      set u := inv (S n) z with hu
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (inv_mem (hn (mem_ball_self hε)))
      have hvn : ‖-v‖ < 1 := by rw [norm_neg]; linarith
      have hd1 := moeb_den hτ' hu1
      have hd2 : 1 - (starRingEnd ℂ) (-v) * τ ≠ 0 :=
        by
        have := moeb_den (t := v) (z := τ) (by linarith) hτ1
        simpa using this
      have hd3 := moeb_den hτ1 (z := v) (by linarith)
      have h4 : (v + τ) / (1 + (starRingEnd ℂ) τ * v) = u :=
        by
        have hv' : v * (1 + (starRingEnd ℂ) (-τ) * u) = u + -τ := div_mul_cancel₀ _ hd1
        rw [map_neg] at hv'
        rw [div_eq_iff hd3]
        linear_combination hv'
      have h5 := norm_moebius_le (t := -τ) (s := v) hτ' (by linarith) (by simpa using hd3)
      have h6 : (v - -τ) / (1 - (starRingEnd ℂ) (-τ) * v) = u := by rw [← h4]; simp
      rw [h6, norm_neg] at h5
      refine h5.trans ?_
      have h7 : (1 - ρ) * (1 / 2) ≤ (1 - ‖τ‖) * (1 - ‖v‖) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
        -- extract a limit
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hbound
    obtain ⟨τ, hτ, φ, hφ, hlimφ⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 - (1 - ρ) / 4)).tendsto_subseq (x := fun n =>
        inv (S (n + n₀)) z) fun n =>
        mem_closedBall_zero_iff.2 (hn₀ _ (Nat.le_add_left _ _)).2
    have hτ1 : ‖τ‖ < 1 := (mem_closedBall_zero_iff.1 hτ).trans_lt (by linarith)
    have hidx : Tendsto (fun n => φ n + n₀) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop
    have h8 :=
      ev_tendsto (l := atTop) (a := fun n => (S (φ n + n₀)).1) (τ := fun n =>
        inv (S (φ n + n₀)) z) (M := M) (Eventually.of_forall fun n k => ((hS _).1 k).1)
        (fun k =>
          (((continuous_apply k).comp continuous_fst).tendsto s |>.comp hlim).comp hidx)
        hlimφ hτ1
    have h9 : ev s.1 τ = z :=
      tendsto_nhds_unique h8
        (tendsto_const_nhds.congr fun n => (ev_inv (hn₀ _ (Nat.le_add_left _ _)).1).symm)
    exact ⟨τ, mem_ball_zero_iff.2 hτ1, h9⟩
  exact
    hN.subset_of_closure_inter_subset hso ⟨0, h0, zero_mem_src hs⟩ fun z hz =>
      hcl z hz.2 hz.1

end

end

section
open Set Filter Topology Metric Asymptotics MeasureTheory Polynomial

/-! ## Quadratic-like maps -/

section ql
variable {g g' : ℂ → ℂ} {U' U V : Set ℂ}

lemma QL.zero_mem (h : QL g U' U) : (0 : ℂ) ∈ U' := by
  obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact mem_unif h1

lemma QL.isOpen (h : QL g U' U) : IsOpen U' := by
  obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact isOpen_unif h1

lemma QL.isPreconnected (h : QL g U' U) : IsPreconnected U' := by
  obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact isPreconnected_unif h1

lemma QL.subset (h : QL g U' U) : U' ⊆ U := subset_closure.trans h.2.2

lemma QL.mapsTo (h : QL g U' U) : MapsTo g U' U := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  intro z hz
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [h3 t ht, ← h2.image]
  exact mem_image_of_mem _ (sq_mem_ball ht)

lemma QL.diff (h : QL g U' U) : DifferentiableOn ℂ g U' := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
  refine (h2.diff.comp (hχ.pow 2) fun z hz => sq_mem_ball (hm hz)).congr fun z hz => ?_
  rw [Function.comp_apply, Pi.pow_apply, ← h3 _ (hm hz), hr z hz]

lemma QL.congr (h : QL g U' U) (he : EqOn g g' U') : QL g' U' U := by
  have h0 := h.zero_mem
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨ψ, φ, h1, by rwa [← he h0], fun t ht => ?_⟩, h4⟩
  rw [← h3 t ht, he]
  rw [← h1.image]; exact mem_image_of_mem _ ht

/-- conjugation by `z ↦ l z` -/
noncomputable def sc (l : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := l⁻¹ * g (l * z)

/-- The inverse image of a set under multiplication by a complex scalar. -/
def pre (l : ℂ) (U : Set ℂ) : Set ℂ := {z | l * z ∈ U}

lemma pre_eq {l : ℂ} (hl : l ≠ 0) (U : Set ℂ) : pre l U = Homeomorph.mulLeft₀ l hl ⁻¹' U := rfl

lemma Unif.sc {ψ : ℂ → ℂ} {a l : ℂ} (hl : l ≠ 0) (h : Unif ψ U a) :
    Unif (fun t => l⁻¹ * ψ t) (pre l U) (l⁻¹ * a) :=
  by
  refine
    ⟨h.diff.const_mul _, fun s hs t ht he =>
      h.inj hs ht (mul_left_cancel₀ (inv_ne_zero hl) he), ?_, by simp only [h.zero]⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    change l * (l⁻¹ * ψ t) ∈ U
    rw [mul_inv_cancel_left₀ hl, ← h.image]; exact mem_image_of_mem _ ht
  · intro hz
    change l * z ∈ U at hz
    rw [← h.image] at hz
    obtain ⟨t, ht, he⟩ := hz
    exact ⟨t, ht, by simp only [he, inv_mul_cancel_left₀ hl]⟩

lemma QL.sc {l : ℂ} (hl : l ≠ 0) (h : QL g U' U) : QL (sc l g) (pre l U') (pre l U) := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  have hcl : closure (pre l U') = pre l (closure U') := by
    rw [pre_eq hl, pre_eq hl, Homeomorph.preimage_closure]
  refine ⟨⟨fun t => l⁻¹ * ψ t, fun t => l⁻¹ * φ t, by simpa using Unif.sc hl h1, by
    simpa [HC.sc] using Unif.sc hl h2, fun t ht => ?_⟩, ?_, ?_⟩
  · simp only [HC.sc, mul_inv_cancel_left₀ hl, h3 t ht]
  · rw [hcl, pre_eq hl]; exact (Homeomorph.isCompact_preimage _).2 h4
  · rw [hcl]; exact fun z hz => h5 hz

lemma sc_iterate {l : ℂ} (hl : l ≠ 0) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (sc l g)^[n] z = l⁻¹ * g^[n] (l * z) := by
  induction n with
  | zero => simp [inv_mul_cancel_left₀ hl]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sc, mul_inv_cancel_left₀ hl,
      Function.iterate_succ_apply']

lemma Kf_sc {l : ℂ} (hl : l ≠ 0) (g : ℂ → ℂ) (U' : Set ℂ) :
    Kf (sc l g) (pre l U') = pre l (Kf g U') :=
  by
  ext z
  simp only [Kf, pre, mem_ofPred_eq, sc_iterate hl, mul_inv_cancel_left₀ hl]

lemma Kf_subset : Kf g U' ⊆ U' := fun _ hz => hz 0

lemma Kf_maps {z : ℂ} (hz : z ∈ Kf g U') : g z ∈ Kf g U' := fun n => by
  have := hz (n + 1); rwa [Function.iterate_succ_apply] at this

lemma Kf_iterate_congr (he : EqOn g g' U') {z : ℂ} (hz : z ∈ Kf g U') (n : ℕ) :
    g'^[n] z = g^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', he (hz n)]

lemma Kf_congr (he : EqOn g g' U') : Kf g U' = Kf g' U' := by
  ext z
  constructor
  · intro hz n; rw [Kf_iterate_congr he hz]; exact hz n
  · intro hz n; rw [Kf_iterate_congr he.symm hz]; exact hz n

/-- The filled Julia set is compact. -/
lemma QL.isCompact_Kf (h : QL g U' U) : IsCompact (Kf g U') := by
  have hd := h.diff
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  -- the closure of the source lies in `φ (D_θ)`
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ < 1, ∀ z ∈ closure U', ‖χ z‖ ≤ θ := by
    rcases (closure U').eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨z, hz, hmax⟩ := h4.exists_isMaxOn hne ((hχ.continuousOn.mono h5).norm)
      exact ⟨‖χ z‖, mem_ball_zero_iff.1 (hm (h5 hz)), fun w hw => isMaxOn_iff.1 hmax w hw⟩
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ 0 (subset_closure (mem_unif h1)))
  set C := ψ '' closedBall 0 (Real.sqrt θ) with hC
  have hsq : Real.sqrt θ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hθ1
  have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    (h1.diff.continuousOn.mono (closedBall_subset_ball hsq))
  have hCU : C ⊆ U' := by
    rw [hC, ← h1.image]; exact image_mono (closedBall_subset_ball hsq)
  have hKC : Kf g U' ⊆ C := by
    intro z hz
    have h6 := hz 0
    rw [Function.iterate_zero_apply, ← h1.image] at h6
    obtain ⟨t, ht, rfl⟩ := h6
    have h7 : g (ψ t) ∈ U' := hz 1
    have h8 := hθ _ (subset_closure h7)
    rw [h3 t ht, hl _ (sq_mem_ball ht), norm_pow] at h8
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le h8))
  refine hCc.of_isClosed_subset (IsSeqClosed.isClosed fun u z hu hz => ?_) hKC
  have key : ∀ n, g^[n] z ∈ U' ∧ Tendsto (fun k => g^[n] (u k)) atTop (𝓝 (g^[n] z)) := by
    intro n
    induction n with
    | zero => exact ⟨hCU (hCc.isClosed.mem_of_tendsto hz (Eventually.of_forall fun k => hKC (hu
        k))), hz⟩
    | succ n ih =>
      have h6 : Tendsto (fun k => g^[n + 1] (u k)) atTop (𝓝 (g^[n + 1] z)) := by
        simp only [Function.iterate_succ_apply']
        exact ((hd.differentiableAt ((isOpen_unif h1).mem_nhds ih.1)).continuousAt.tendsto).comp
            ih.2
      refine ⟨hCU (hCc.isClosed.mem_of_tendsto h6 (Eventually.of_forall fun k => hKC ?_)), h6⟩
      intro m
      rw [← Function.iterate_add_apply]; exact hu k _
  exact fun n => (key n).1

end ql

/-! ## Hybrid equivalence -/

/-- `g`, near the compact set `K`, is hybrid equivalent to `f_y` near its filled Julia set: `h` is
a homeomorphism of a
neighborhood `N` of `K` onto its image, quasiconformal (metric definition, the third condition),
orientation preserving
(positive Jacobian almost everywhere), it conjugates `g` to `f_y` and maps `K` onto the filled
Julia set of `f_y`, and
`∂Barh = 0` almost everywhere on `K` (the last condition). -/
def Hyb (g : ℂ → ℂ) (K : Set ℂ) (y : ℂ) : Prop :=
  ∃ (N : Set ℂ) (h : ℂ → ℂ) (H : ℝ), IsOpen N ∧ K ⊆ N ∧ ContinuousOn h N ∧ InjOn h N ∧
    (∀ z ∈ N, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, dist a z = r → dist b z = r → dist (h a) (h z)
        ≤ H * dist (h b) (h z)) ∧
    (∀ᵐ z ∂(volume.restrict N), 0 < (fderiv ℝ h z).det) ∧
    (∀ z ∈ N, g z ∈ N → h (g z) = f y (h z)) ∧
    h '' K = {z | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} ∧
    ∀ᵐ z ∂(volume.restrict K), DifferentiableAt ℂ h z

/--
"`g : U' → U` has class `y`" ([Jas26a, Section 8.1]), for a quadratic-like map with source `U'`:
the filled Julia set
is connected (and contains the critical point `0`), and `g` is hybrid equivalent to `f_y`.
-/
def Cls (y : ℂ) (g : ℂ → ℂ) (U' : Set ℂ) : Prop :=
  0 ∈ Kf g U' ∧ IsConnected (Kf g U') ∧ Hyb g (Kf g U') y

lemma Hyb.congr {g g' : ℂ → ℂ} {K V : Set ℂ} {y : ℂ} (h : Hyb g K y) (hV : IsOpen V)
    (hKV : K ⊆ V) (he : EqOn g g' V) : Hyb g' K y :=
  by
  obtain ⟨N, h, H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine
    ⟨N ∩ V, h, H, h1.inter hV, subset_inter h2 hKV, h3.mono inter_subset_left,
      h4.mono inter_subset_left, fun z hz => h5 z hz.1,
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) h6, fun z hz hz' => ?_, h8,
      h9⟩
  rw [← he hz.2] at hz' ⊢
  exact h7 z hz.1 hz'.1

lemma qmp_mul {l : ℂ} (hl : l ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ => l * z) volume volume :=
  by
  have :=
    Measure.ContinuousLinearMap.quasiMeasurePreserving (volume : Measure ℂ)
      (((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) ?_
  · exact this
  · have h :=
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 l hl) : ℂ ≃L[ℂ] ℂ).restrictScalars
          ℝ).toLinearEquiv.isUnit_det'
    exact h.ne_zero

lemma det_mul_pos {l : ℂ} (hl : l ≠ 0) (L : ℂ →L[ℝ] ℂ) (hL : 0 < L.det) :
    0 < (L.comp ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ)).det := by
  have h1 : ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det = ‖l‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : (L.comp ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ)).det
      = L.det * ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det :=
    LinearMap.det_comp _ _
  rw [h2, h1]
  have := norm_pos_iff.2 hl
  positivity

lemma Hyb.sc {g : ℂ → ℂ} {K : Set ℂ} {y l : ℂ} (hl : l ≠ 0) (h : Hyb g K y) :
    Hyb (sc l g) (pre l K) y :=
  by
  obtain ⟨N, h, H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hm : Continuous fun z : ℂ => l * z := continuous_const_mul l
  refine
    ⟨pre l N, fun z => h (l * z), H, h1.preimage hm, fun z hz => h2 hz,
      h3.comp hm.continuousOn fun z hz => hz, fun a ha b hb he =>
      mul_left_cancel₀ hl (h4 ha hb he), fun z hz => ?_, ?_, fun z hz hz' => ?_, ?_, ?_⟩
  · have hp : 0 < ‖l‖ := norm_pos_iff.2 hl
    have h10 : Tendsto (fun r : ℝ => ‖l‖ * r) (𝓝[>] 0) (𝓝[>] 0) :=
      by
      refine
        tendsto_nhdsWithin_iff.2
          ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hp hr⟩
      have : Tendsto (fun r : ℝ => ‖l‖ * r) (𝓝 0) (𝓝 (‖l‖ * 0)) :=
        (continuous_const_mul _).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h10.eventually (h5 _ hz)] with r hr a b ha hb
    exact
      hr _ _ (by rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, ha])
        (by rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, hb])
  · have := ((qmp_mul hl).restrict (s := pre l N) (t := N) fun z hz => hz).ae h6
    filter_upwards [this] with z hz
    have hd : DifferentiableAt ℝ h (l * z) :=
      by
      by_contra hcon
      rw [fderiv_zero_of_not_differentiableAt hcon] at hz
      simp [ContinuousLinearMap.det] at hz
    have h11 :
      HasFDerivAt (fun z : ℂ => l * z)
        ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ) z :=
      ((l • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).hasFDerivAt (x := z)).restrictScalars ℝ
    have h13 : HasFDerivAt (fun z => h (l * z)) _ z := hd.hasFDerivAt.comp z h11
    rw [h13.fderiv]
    exact det_mul_pos hl _ hz
  · have h12 : l * HC.sc l g z = g (l * z) := by rw [HC.sc, mul_inv_cancel_left₀ hl]
    change l * HC.sc l g z ∈ N at hz'
    simp only [h12] at hz' ⊢
    exact h7 _ hz hz'
  · rw [← h8]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨l * w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact
        ⟨l⁻¹ * w, by change l * (l⁻¹ * w) ∈ K; rwa [mul_inv_cancel_left₀ hl], by
          simp only [mul_inv_cancel_left₀ hl]⟩
  · have := ((qmp_mul hl).restrict (s := pre l K) (t := K) fun z hz => hz).ae h9
    filter_upwards [this] with z hz
    exact hz.comp z ((differentiableAt_id.const_mul l))

lemma Cls.sc {g : ℂ → ℂ} {U' : Set ℂ} {y l : ℂ} (hl : l ≠ 0) (h : Cls y g U') :
    Cls y (sc l g) (pre l U') := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Cls, Kf_sc hl]
  refine ⟨by simpa [pre] using h1, ?_, h3.sc hl⟩
  rw [pre_eq hl]
  exact ((Homeomorph.mulLeft₀ l hl).isConnected_preimage).2 h2

/-- Change of the restriction and of the map, for the same filled Julia set. -/
lemma Cls.transfer {g g' : ℂ → ℂ} {U' V' N : Set ℂ} {y : ℂ} (h : Cls y g U')
    (hK : Kf g' V' = Kf g U') (hN : IsOpen N) (hKN : Kf g U' ⊆ N) (he : EqOn g g' N) :
    Cls y g' V' := by
  rw [Cls, hK]
  exact ⟨h.1, h.2.1, h.2.2.congr hN hKN he⟩

/-- A map of class `y ≠ 0` has `g(0) ≠ 0`. -/
lemma Cls.ne_zero {g : ℂ → ℂ} {U' U : Set ℂ} {y : ℂ} (hq : QL g U' U) (h : Cls y g U')
    (hy : y ≠ 0) : g 0 ≠ 0 := by
  intro h0
  obtain ⟨hK, -, N, h, H, h1, h2, h3, h4, -, -, h7, -, -⟩ := h
  have hN0 : (0 : ℂ) ∈ N := h2 hK
  have hgc : ContinuousAt g 0 :=
    (hq.diff.differentiableAt (hq.isOpen.mem_nhds hq.zero_mem)).continuousAt
  obtain ⟨⟨ψ, φ, hψ, hφ, hψφ⟩, -⟩ := hq
  have hfix : h 0 = f y (h 0) := by have := h7 0 hN0 (by rwa [h0]); rwa [h0] at this
  by_cases hw : h 0 = 0
  · rw [hw] at hfix; simp [f] at hfix; exact hy hfix.symm
  · have hψc : ContinuousAt ψ 0 :=
      (hψ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
    have hhc : ContinuousAt h (ψ 0) := by rw [hψ.zero]; exact h3.continuousAt (h1.mem_nhds hN0)
    have hgc' : ContinuousAt g (ψ 0) := by rwa [hψ.zero]
    have e1 :
      ∀ᶠ t in 𝓝 (0 : ℂ),
        t ∈ ball (0 : ℂ) 1 ∧ ψ t ∈ N ∧ g (ψ t) ∈ N ∧ dist (h (ψ t)) (h 0) < ‖h 0‖ / 2 :=
      by
      have p1 := ball_mem_nhds (0 : ℂ) one_pos
      have p2 := hψc.eventually_mem (h1.mem_nhds (by rwa [hψ.zero]))
      have p3 :=
        (hgc'.comp hψc).eventually_mem
          (h1.mem_nhds (by rwa [Function.comp_apply, hψ.zero, h0]))
      have p4 :=
        (hhc.comp hψc).eventually_mem (ball_mem_nhds _ (half_pos (norm_pos_iff.2 hw)))
      filter_upwards [p1, p2, p3, p4] with t a b c d
      rw [Function.comp_apply, Function.comp_apply, hψ.zero] at d
      exact ⟨a, b, c, d⟩
    have e2 :
      ∀ᶠ t in 𝓝 (0 : ℂ),
        -t ∈ ball (0 : ℂ) 1 ∧
          ψ (-t) ∈ N ∧ g (ψ (-t)) ∈ N ∧ dist (h (ψ (-t))) (h 0) < ‖h 0‖ / 2 :=
      by
      have : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℂ)).tendsto 0
      exact this.eventually e1
    obtain ⟨t, ⟨⟨a1, b1, c1, d1⟩, a2, b2, c2, d2⟩, ht⟩ :=
      (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
          (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    have he : g (ψ t) = g (ψ (-t)) := by rw [hψφ t a1, hψφ _ a2, neg_sq]
    have h8 := h7 _ b1 c1
    rw [he, h7 _ b2 c2] at h8
    simp only [f, add_left_inj] at h8
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h8 with h9 | h9
    · have := hψ.inj a2 a1 (h4 b2 b1 h9)
      exact ht (by simpa using (self_eq_neg.1 this.symm))
    · rw [h9, dist_eq_norm] at d2
      rw [dist_eq_norm] at d1
      have : ‖(h (ψ t) - h 0) + (-h (ψ t) - h 0)‖ < ‖h 0‖ :=
        (norm_add_le _ _).trans_lt (by linarith)
      have h10 : (h (ψ t) - h 0) + (-h (ψ t) - h 0) = -(2 * h 0) := by ring
      rw [h10, norm_neg, norm_mul] at this
      norm_num at this
      linarith [norm_nonneg (h 0)]

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-! ## Banach slices and Lyubich's equation -/

/--
The tangent space of the affine Banach space `B(U)` of [Jas26a, Section 8.2]: functions `h`
continuous on the closure
of `U`, holomorphic in `U`, with `h(z) = h(0) + O(z³)`, with the supremum norm. A map `f(z) = f(0)
+ z² + O(z³)` in
`B(U)` is given by `h = f - z²`, see `fn`. -/
def Tan (U : Set ℂ) : Submodule ℂ (BoundedContinuousFunction (closure U) ℂ)
    where
  carrier :=
    {h |
      ∃ F : ℂ → ℂ,
        DiffContOnCl ℂ F U ∧
          (∀ z, h z = F z) ∧ (fun z => F z - F 0) =O[𝓝 0] fun z : ℂ => z ^ 3}
  zero_mem' := ⟨0, diffContOnCl_const, fun _ => rfl, by simpa using isBigO_zero _ _⟩
  add_mem' := by
    rintro a b ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩
    refine
      ⟨F + F', h1.add h1', fun z => by simp [h2, h2'], (h3.add h3').congr_left fun z => ?_⟩
    simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c a ⟨F, h1, h2, h3⟩
    refine
      ⟨c • F, h1.const_smul c, fun z => by simp [h2],
        (h3.const_mul_left c).congr_left fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The map `f = z² + h` on the closure of `U`. -/
noncomputable def fn {U : Set ℂ} (h : Tan U) (z : ℂ) : ℂ :=
  open Classical in if hz : z ∈ closure U then h.val ⟨z, hz⟩ + z ^ 2 else 0

lemma fn_of {U : Set ℂ} (h : Tan U) {z : ℂ} (hz : z ∈ closure U) :
    fn h z = h.val ⟨z, hz⟩ + z ^ 2 := by rw [fn, dite_eq_left hz]

/-- The source over `Q`: the component of the preimage of `Q` that contains `0`. -/
noncomputable def cs (g : ℂ → ℂ) (U Q : Set ℂ) : Set ℂ := connectedComponentIn {z ∈ U | g z ∈ Q} 0

/-- An equation `Ψ` of the class `y` in the slice `B(U)`, on an open set `W` of it ([Jas26a,
Section 8.2], after
[Lyu99, Lemma 4.17]): `Ψ` is holomorphic without critical points, every `f` in `W` restricts to a
quadratic-like map onto
`Q ⋐ U` (the "continued restriction"), whose source stays inside one compact subset `T` of `Q`,
and the zeros of `Ψ` are
exactly the maps whose restriction has class `y`. The last field is the theorem of Walsh and
Mergelyan for the Jordan
disk `U`: polynomials are dense in the functions holomorphic in `U` and continuous on its closure.
-/
structure Eqn (y : ℂ) (U Q T : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ) : Prop where
  openU : IsOpen U
  bdd : Bornology.IsBounded U
  conn : IsPreconnected U
  openQ : IsOpen Q
  subQ : closure Q ⊆ U
  compT : IsCompact T
  subT : T ⊆ Q
  openW : IsOpen W
  an : AnalyticOnNhd ℂ Ψ W
  subm : ∀ h ∈ W, fderiv ℂ Ψ h ≠ 0
  ql : ∀ h ∈ W, QL (fn h) (cs (fn h) U Q) Q
  trap : ∀ h ∈ W, closure (cs (fn h) U Q) ⊆ interior T
  zero : ∀ h ∈ W, Ψ h = 0 ↔ Cls y (fn h) (cs (fn h) U Q)
  poly : ∀ F : ℂ → ℂ, DiffContOnCl ℂ F U → ∀ ε > 0, ∃ P : ℂ[X], ∀ z ∈ closure U, ‖F z - P.eval z‖
      ≤ ε

/-- **The equation of a hybrid class**, as used in [Jas26a, Section 8.2] with reference to [Lyu99,
Lemma 4.17 and its proof].
PROVED in `MLC.HybridLeaf` (`lyu417`) from accepted facts; it is an assumption only inside this
file. For every quadratic-like `g` of class `y`,
normalized by `g(z) = g(0) + z² + O(z³)`, there are arbitrarily small `U` about its filled Julia
set with an equation of
the class near `g`. That the zeros of `Ψ` near `g` are ALL maps of class `y` (the direction `Cls y
→ Ψ h = 0` in `Eqn.zero`) is
not stated by Lyubich's Lemma 4.17; [Jas26a, Section 8.2] derives it from [DH85, Theorem 4], and
so does the proof. -/
def Lyu417 : Prop :=
  ∀ (y : M) (g : ℂ → ℂ) (V' V : Set ℂ), QL g V' V → Nrm g → Cls y g V' → ∀ N : Set ℂ,
      IsOpen N → Kf g V' ⊆ N →
    ∃ (U Q T : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ) (h₀ : Tan U), Eqn y U Q T W Ψ ∧ h₀ ∈ W ∧
        closure U ⊆ N ∩ V' ∧
      Kf g V' ⊆ Q ∧ ∀ z ∈ closure U, fn h₀ z = g z

/--
**[McM94, Theorem 5.11]**: two quadratic-like restrictions, one inside the other, have the same
filled Julia set.
PROVED (`McM.mcm511`). -/
def McM511 : Prop :=
  ∀ (g : ℂ → ℂ) (U' U V' V : Set ℂ), QL g U' U → QL g V' V → V' ⊆ U' → Kf g V' = Kf g U'

/-- **[Lyu99, Theorem 4.13]** (continuity of the straightening, from Douady-Hubbard 1985), in the
form used in
[Jas26a, Lemma 8.1]: if `gₙ → g` uniformly on compact subsets of the source of `g`, the `gₙ` have
classes `yₙ → y` and the
critical point of `g` does not escape, then `g` has class `y`. PROVED (`TnE.lyu413`). -/
def Lyu413 : Prop :=
  ∀ (y : ℕ → M) (y₀ : M) (g : ℕ → ℂ → ℂ) (g₀ : ℂ → ℂ) (U' U : ℕ → Set ℂ) (V' V : Set ℂ),
      Tendsto y atTop (𝓝 y₀) →
    (∀ n, QL (g n) (U' n) (U n)) → (∀ n, Nrm (g n)) → (∀ n, Cls (y n) (g n) (U' n)) →
    QL g₀ V' V → Nrm g₀ → 0 ∈ Kf g₀ V' →
    (∀ C ⊆ V', IsCompact C → (∀ᶠ n in atTop, C ⊆ U' n) ∧ TendstoUniformlyOn g g₀ atTop C)
        → Cls y₀ g₀ V'

section
variable {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

lemma exists_tan (hb : Bornology.IsBounded U) {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F U)
    (h3 : (fun z => F z - F 0) =O[𝓝 0] fun z : ℂ => z ^ 3) :
    ∃ h : Tan U, ∀ z : closure U, h.val z = F z :=
  by
  have hc : IsCompact (closure U) := hb.isCompact_closure
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  let h : BoundedContinuousFunction (closure U) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => F z, hF.continuousOn.domRestrict⟩
  exact ⟨⟨h, F, hF, fun z => rfl, h3⟩, fun z => rfl⟩

lemma fn_sub_le (h h' : Tan U) {z : ℂ} (hz : z ∈ closure U) : ‖fn h z - fn h' z‖ ≤ ‖h - h'‖ := by
  have := (h - h').val.norm_coe_le_norm ⟨z, hz⟩
  rw [fn_of h hz, fn_of h' hz, add_sub_add_right_eq_sub]
  exact this

lemma tan_dist_le {h h' : Tan U} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z ∈ closure U, ‖fn h z - fn h' z‖ ≤ C) : ‖h - h'‖ ≤ C :=
  by
  refine (BoundedContinuousFunction.norm_le hC).2 fun z => ?_
  have := hh z z.property
  rwa [fn_of h z.property, fn_of h' z.property, add_sub_add_right_eq_sub] at this

lemma fn_diff (h : Tan U) : DifferentiableOn ℂ (fn h) U ∧ ContinuousOn (fn h) (closure U) :=
  by
  obtain ⟨F, h1, h2, h3⟩ := h.property
  have he : EqOn (fn h) (fun z => F z + z ^ 2) (closure U) := fun z hz => by
    rw [fn_of h hz]; congr 1; exact h2 _
  exact
    ⟨(h1.differentiableOn.add (differentiable_pow 2).differentiableOn).congr fun z hz =>
        he (subset_closure hz),
      (h1.continuousOn.add (continuous_pow 2).continuousOn).congr he⟩

lemma fn_nrm (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (h : Tan U) : Nrm (fn h) :=
  by
  obtain ⟨F, h1, h2, h3⟩ := h.property
  refine (EventuallyEq.trans_isBigO ?_ h3)
  filter_upwards [hU.mem_nhds h0] with z hz
  have e : ∀ w ∈ U, fn h w = F w + w ^ 2 := fun w hw => by
    rw [fn_of h (subset_closure hw)]
    congr 1
    exact h2 _
  rw [e z hz, e 0 h0]; ring

lemma Eqn.cs_sub (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) : cs (fn h) U Q ⊆ Q :=
  (E.ql h hh).subset
lemma Eqn.QU (E : Eqn y U Q T W Ψ) : Q ⊆ U := subset_closure.trans E.subQ
lemma Eqn.zero_Q (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) : (0 : ℂ) ∈ Q :=
  E.cs_sub hh (E.ql h hh).zero_mem

lemma cs_congr {g g' : ℂ → ℂ} (he : EqOn g g' U) : cs g U Q = cs g' U Q := by
  have : {z ∈ U | g z ∈ Q} = {z ∈ U | g' z ∈ Q} := by
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← he h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [he h1]⟩
  rw [cs, this, cs]

end

/-! ## Taylor coefficients -/

lemma pow_O_aux {a b : ℂ}
    (h : (fun t : ℂ => a * t + b * t ^ 2) =O[𝓝 0] fun t : ℂ => t ^ 3) : a = 0 ∧ b = 0 :=
  by
  obtain ⟨C, hC⟩ := h.bound
  have hC' : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a + b * t‖ ≤ C * t ^ 2 :=
    by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      by
      have :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    filter_upwards [h1.eventually hC, self_mem_nhdsWithin] with t ht h0
    have h0' : 0 < t := h0
    have e : a * t + b * (t : ℂ) ^ 2 = t * (a + b * t) := by ring
    rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0'.le] at ht
    have : t * ‖a + b * t‖ ≤ t * (C * t ^ 2) := by linarith
    exact le_of_mul_le_mul_left this h0'
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    by
    have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hid
    rwa [Complex.ofReal_zero] at this
  have ha : a = 0 :=
    by
    have h1 : Tendsto (fun t : ℝ => ‖a + b * t‖) (𝓝[>] 0) (𝓝 ‖a + b * 0‖) :=
      ((hcast.const_mul b).const_add a).norm
    have h2 : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[>] 0) (𝓝 (C * 0 ^ 2)) :=
      (hid.pow 2).const_mul C
    have := le_of_tendsto_of_tendsto h1 h2 hC'
    simpa using this
  refine ⟨ha, ?_⟩
  subst ha
  have h2 : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 (C * 0)) := hid.const_mul C
  have :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖b‖)) h2
      (by
        filter_upwards [hC', self_mem_nhdsWithin] with t ht h0
        have h0' : 0 < t := h0
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0'.le] at ht
        have : t * ‖b‖ ≤ t * (C * t) := by linarith
        exact le_of_mul_le_mul_left this h0')
  simpa using this

/-- Cauchy's estimates for the coefficients of degrees one and two. -/
lemma coef_le {F : ℂ → ℂ} {p₁ p₂ : ℂ} {ρ η : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hη : ∀ z ∈ ball (0 : ℂ) ρ, ‖F z‖ ≤ η)
    (h : (fun z => F z - F 0 - p₁ * z - p₂ * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3) :
    ‖p₁‖ ≤ η / ρ ∧ ‖p₂‖ ≤ η / ρ ^ 2 :=
  by
  have hm : ∀ t ∈ ball (0 : ℂ) 1, (ρ : ℂ) * t ∈ ball (0 : ℂ) ρ := fun t ht =>
    by
    rw [mem_ball_zero_iff] at *
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  obtain ⟨a, ha, he⟩ :=
    exists_ev (ψ := fun t => F (ρ * t)) (M := η)
      (hF.comp (differentiable_id.const_mul (ρ : ℂ)).differentiableOn hm)
      (fun t ht => hη _ (hm t ht))
  have hcomp : Tendsto (fun t : ℂ => (ρ : ℂ) * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul (ρ : ℂ)).tendsto 0
  have h1 :
    (fun t : ℂ => F (ρ * t) - F 0 - p₁ * (ρ * t) - p₂ * (ρ * t) ^ 2) =O[𝓝 0] fun t : ℂ =>
      t ^ 3 :=
    by
    refine (h.comp_tendsto hcomp).trans ?_
    refine
      ((isBigO_refl (fun t : ℂ => t ^ 3) (𝓝 0)).const_mul_left ((ρ : ℂ) ^ 3)).congr_left
        fun t => ?_
    simp only [Function.comp_apply]; ring
  have hE : (fun t : ℂ => t ^ 3 * ev (fun n => a (n + 3)) t) =O[𝓝 0] fun t : ℂ => t ^ 3 :=
    by
    have :=
      (((ev_diff fun n => ha (n + 3)).differentiableAt
              (ball_mem_nhds 0 one_pos)).continuousAt).tendsto.isBigO_one
        ℂ
    simpa using (isBigO_refl (fun t : ℂ => t ^ 3) (𝓝 0)).mul this
  have key :
    (fun t : ℂ => (a 1 - p₁ * ρ) * t + (a 2 - p₂ * ρ ^ 2) * t ^ 2) =O[𝓝 0] fun t : ℂ =>
      t ^ 3 :=
    by
    refine EventuallyEq.trans_isBigO ?_ (h1.sub hE)
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    have ht' := mem_ball_zero_iff.1 ht
    have e1 := he t ht
    have e0 := he 0 (mem_ball_self one_pos)
    simp only [mul_zero, ev_zero] at e0
    have h2 := ev_split ha ht'
    have h3 := (ev_summable (fun n => ha (n + 2)) ht').tsum_eq_zero_add
    have h4 : ev (fun n => a (n + 2)) t = a 2 + t * ev (fun n => a (n + 3)) t :=
      by
      rw [ev, h3, ev, ← tsum_mul_left]
      congr 1
      · simp
      · exact tsum_congr fun n => by simp only [show n + 1 + 2 = n + 3 by ring]; ring
    rw [e1, h2, h4, e0]; ring
  obtain ⟨h5, h6⟩ := pow_O_aux key
  constructor
  · have e : ‖p₁ * (ρ : ℂ)‖ = ‖p₁‖ * ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rw [le_div_iff₀ hρ, ← e, ← sub_eq_zero.1 h5]
    exact ha 1
  · have e : ‖p₂ * (ρ : ℂ) ^ 2‖ = ‖p₂‖ * ρ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rw [le_div_iff₀ (by positivity), ← e, ← sub_eq_zero.1 h6]
    exact ha 2

lemma poly_O {P : ℂ[X]} :
    (fun z => P.eval z - P.eval 0 - P.coeff 1 * z - P.coeff 2 * z ^ 2) =O[𝓝 0] fun z : ℂ =>
      z ^ 3 :=
  by
  obtain ⟨P', hP'⟩ :
    ∃ P' : ℂ[X],
      P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 + X ^ 3 * P' :=
    by
    refine ⟨P.divX.divX.divX, ?_⟩
    have h1 := P.X_mul_divX_add
    have h2 := P.divX.X_mul_divX_add
    have h3 := P.divX.divX.X_mul_divX_add
    simp only [coeff_divX, zero_add] at h1 h2 h3
    norm_num at h2 h3
    calc
      P =
          X * (X * (X * P.divX.divX.divX + C (P.coeff 2)) + C (P.coeff 1)) +
            C (P.coeff 0) :=
        by rw [h3, h2, h1]
      _ = _ := by ring
  have h1 : (fun z : ℂ => z ^ 3 * P'.eval z) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
    simpa using
      (isBigO_refl (fun t : ℂ => t ^ 3) (𝓝 0)).mul ((P'.continuous.tendsto 0).isBigO_one ℂ)
  refine h1.congr_left fun z => ?_
  have e :
    ∀ w, P.eval w = P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2 + w ^ 3 * P'.eval w :=
    fun w => by
    conv_lhs => rw [hP']
    simp
  rw [e z, e 0]; ring

section
variable {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

/-- There is a polynomial direction transverse to the class ([Jas26a, proof of Lemma 8.2]).
-/
lemma Eqn.exists_poly (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) :
    ∃ (P : ℂ[X]) (v : Tan U),
      (fun z => P.eval z - P.eval 0) =O[𝓝 0] (fun z : ℂ => z ^ 3) ∧
        (∀ z : closure U, v.val z = P.eval (z : ℂ)) ∧ fderiv ℂ Ψ h v ≠ 0 :=
  by
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℂ Ψ h u ≠ 0 := by
    by_contra hcon; push Not at hcon; exact E.subm h hh (ContinuousLinearMap.ext hcon)
  set D := fderiv ℂ Ψ h
  obtain ⟨F, h1, h2, h3⟩ := u.property
  have h0U : (0 : ℂ) ∈ U := E.QU (E.zero_Q hh)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 E.openU 0 h0U
  obtain ⟨R, hR⟩ := E.bdd.closure.subset_closedBall 0
  have hR0 : 0 ≤ R := by have := hR (subset_closure h0U); simpa using this
  set A : ℝ := 1 + R / ρ + R ^ 2 / ρ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set η : ℝ := ‖D u‖ / (2 * (‖D‖ + 1) * A) with hη
  have hη0 : 0 < η := by have := norm_pos_iff.2 hu; positivity
  obtain ⟨P, hP⟩ := E.poly F h1 η hη0
  have hcoef :=
    coef_le (F := fun z => P.eval z - F z) (p₁ := P.coeff 1) (p₂ := P.coeff 2) (η := η) hρ
      (P.differentiable.differentiableOn.sub (h1.differentiableOn.mono hρU))
      (fun z hz => by rw [norm_sub_rev]; exact hP z (subset_closure (hρU hz)))
      ((poly_O.sub h3).congr_left fun z => by ring)
  set P' : ℂ[X] := P - C (P.coeff 1) * X - C (P.coeff 2) * X ^ 2 with hP'
  have e : ∀ z, P'.eval z = P.eval z - P.coeff 1 * z - P.coeff 2 * z ^ 2 := fun z => by
    simp [hP']
  have hO : (fun z => P'.eval z - P'.eval 0) =O[𝓝 0] fun z : ℂ => z ^ 3 :=
    (poly_O (P := P)).congr_left fun z => by rw [e, e]; ring
  obtain ⟨v, hv⟩ := exists_tan E.bdd P'.differentiable.diffContOnCl hO
  refine ⟨P', v, hO, hv, fun h0 => ?_⟩
  have hvu : ‖u - v‖ ≤ η * A :=
    by
    refine tan_dist_le (by positivity) fun z hz => ?_
    rw [fn_of u hz, fn_of v hz, add_sub_add_right_eq_sub]
    have h4 :
      u.val ⟨z, hz⟩ - v.val ⟨z, hz⟩ = (F z - P.eval z) + P.coeff 1 * z + P.coeff 2 * z ^ 2 := by
      rw [h2, hv, e]; ring
    rw [h4]
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
    calc
      ‖(F z - P.eval z) + P.coeff 1 * z + P.coeff 2 * z ^ 2‖ ≤
          ‖F z - P.eval z‖ + ‖P.coeff 1‖ * ‖z‖ + ‖P.coeff 2‖ * ‖z‖ ^ 2 :=
        by refine (norm_add₃_le).trans ?_; rw [norm_mul, norm_mul, norm_pow]
      _ ≤ η + η / ρ * R + η / ρ ^ 2 * R ^ 2 :=
        by
        gcongr
        exacts [hP z hz, hcoef.1, hcoef.2]
      _ = η * A := by rw [hA]; ring
  have h5 : ‖D u‖ ≤ ‖D‖ * (η * A) :=
    by
    have : D u = D (u - v) := by rw [map_sub, h0, sub_zero]
    rw [this]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvu (norm_nonneg _))
  have h6 : ‖D‖ * (η * A) = ‖D u‖ * (‖D‖ / (2 * (‖D‖ + 1))) := by rw [hη]; field_simp
  have h7 : ‖D‖ / (2 * (‖D‖ + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [norm_nonneg D]
  have := norm_pos_iff.2 hu
  rw [h6] at h5
  nlinarith

/-- Newton's method in one direction: near a zero `g` of `Ψ` where `DΨ(v) ≠ 0`, one can move from
`h` by a multiple
of `v` of size `O(|Ψ(h)|)` to a zero. -/
lemma move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ψ : E → ℂ} {D : E →L[ℂ] ℂ}
  {g v : E}
    (hD : HasStrictFDerivAt Ψ D g) (h0 : Ψ g = 0) (hv : D v ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝 g, ∃ t : ℂ, ‖t‖ ≤ K * ‖Ψ h‖ ∧ Ψ (h + t • v) = 0 := by
  set κ := D v with hκ
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hv
  have hc : 0 < ‖κ‖ / (2 * (‖v‖ + 1)) := by positivity
  have h1 := (hasStrictFDerivAt_iff_isLittleO.1 hD).def hc
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  set ρ := ε / (2 * (‖v‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨2 / ‖κ‖, by positivity, ?_⟩
  have h2 : ∀ᶠ h in 𝓝 g, ‖Ψ h‖ < ρ * ‖κ‖ / 2 := by
    have := hD.continuousAt.norm.eventually_lt_const (u := ρ * ‖κ‖ / 2)
      (by simp only [h0, norm_zero]; positivity)
    exact this
  filter_upwards [h2, ball_mem_nhds g (half_pos hε)] with h h3 h4
  set r := 2 / ‖κ‖ * ‖Ψ h‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrρ : r ≤ ρ := by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hκ0]; linarith
  have hin : ∀ t : ℂ, ‖t‖ ≤ r → dist (h + t • v) g < ε := fun t ht => by
    have h5 : ‖t • v‖ ≤ ε / 2 := by
      rw [norm_smul]
      calc ‖t‖ * ‖v‖ ≤ ρ * (‖v‖ + 1) := by gcongr; exacts [ht.trans hrρ, by linarith]
        _ = ε / 2 := by rw [hρ]; field_simp
    calc dist (h + t • v) g = ‖(h - g) + t • v‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖h - g‖ + ‖t • v‖ := norm_add_le _ _
      _ < ε := by have := mem_ball_iff_norm.1 h4; linarith
  let Φ : ℂ → ℂ := fun t => t - Ψ (h + t • v) / κ
  have hlip : ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖Φ a - Φ b‖ ≤ 1 / 2 * ‖a - b‖ := by
    intro a b ha hb
    have h5 := h1 (y := (h + a • v, h + b • v))
      (by rw [Prod.dist_eq]; exact max_lt (hin a ha) (hin b hb))
    simp only [add_sub_add_left_eq_sub, ← sub_smul, map_smul, smul_eq_mul, ← hκ] at h5
    have h6 : Φ a - Φ b = -((Ψ (h + a • v) - Ψ (h + b • v) - (a - b) * κ) / κ) := by
      simp only [Φ]; field_simp; ring
    rw [h6, norm_neg, norm_div, div_le_iff₀ hκ0]
    refine h5.trans ?_
    rw [norm_smul]
    calc ‖κ‖ / (2 * (‖v‖ + 1)) * (‖a - b‖ * ‖v‖) ≤ ‖κ‖ / (2 * (‖v‖ + 1)) * (‖a - b‖ * (‖v‖ + 1))
      := by gcongr; linarith
      _ = 1 / 2 * ‖a - b‖ * ‖κ‖ := by field_simp
  have hΦ0 : ‖Φ 0‖ = r / 2 := by
    simp only [Φ, zero_smul, add_zero, zero_sub, norm_neg, norm_div, hr]; ring
  have hmaps : MapsTo Φ (closedBall 0 r) (closedBall 0 r) := fun a ha => by
    rw [mem_closedBall_zero_iff] at *
    have h5 := hlip a 0 ha (by simpa using hr0)
    rw [sub_zero] at h5
    calc ‖Φ a‖ = ‖(Φ a - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ a - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ r := by rw [hΦ0]; linarith
  have hcon : ContractingWith (1 / 2) (hmaps.restrict Φ (closedBall 0 r) (closedBall 0 r)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := hlip a b (mem_closedBall_zero_iff.1 a.property) (mem_closedBall_zero_iff.1 b.property)
    simpa [Subtype.dist_eq, dist_eq_norm] using this
  obtain ⟨t, ht, hfix, -⟩ := hcon.exists_fixedPoint' (isCompact_closedBall _ _).isComplete hmaps
    (mem_closedBall_self hr0) (edist_ne_top _ _)
  refine ⟨t, mem_closedBall_zero_iff.1 ht, ?_⟩
  have h7 : Φ t = t := hfix
  have h8 : Ψ (h + t • v) / κ = 0 := by simp only [Φ] at h7; linear_combination -h7
  exact (div_eq_zero_iff.1 h8).resolve_right hv

end

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-- Restriction to a smaller disk. -/
lemma tan_res {U U' : Set ℂ} (hb : Bornology.IsBounded U') (hU : U' ⊆ U) (h : Tan U) :
    ∃ h' : Tan U', ∀ z ∈ closure U', fn h' z = fn h z := by
  obtain ⟨F, h1, h2, h3⟩ := h.property
  obtain ⟨h', hh'⟩ := exists_tan hb (h1.mono hU) h3
  refine ⟨h', fun z hz => ?_⟩
  rw [fn_of h' hz, fn_of h (closure_mono hU hz), hh' ⟨z, hz⟩, h2]

section
variable {y : M} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

lemma Eqn.isOpen_cs (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) :
    IsOpen (cs (fn h) U Q) :=
  (E.ql h hh).isOpen

lemma cs_subset (g : ℂ → ℂ) (U Q : Set ℂ) : cs g U Q ⊆ {z ∈ U | g z ∈ Q} :=
  connectedComponentIn_subset _ _

/-- The continued restriction has the filled Julia set of a restriction with larger source.
-/
lemma Eqn.Kf_eq (M5 : McM511) (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) {g : ℂ → ℂ}
    {V' V : Set ℂ} (hg : QL g V' V) (hUV : U ⊆ V') (he : EqOn (fn h) g U) :
    Kf (fn h) (cs (fn h) U Q) = Kf g V' :=
  by
  have h1 : EqOn (fn h) g (cs (fn h) U Q) := fun z hz => he (cs_subset _ _ _ hz).1
  rw [Kf_congr h1]
  exact M5 g V' V _ Q hg ((E.ql h hh).congr h1) fun z hz => hUV (cs_subset _ _ _ hz).1

lemma Eqn.zero_iff (M5 : McM511) (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) {g : ℂ → ℂ}
    {V' V : Set ℂ} (hg : QL g V' V) (hUV : U ⊆ V') (he : EqOn (fn h) g U) :
    Ψ h = 0 ↔ Cls y g V' := by
  have hK := E.Kf_eq M5 hh hg hUV he
  have hKU : Kf (fn h) (cs (fn h) U Q) ⊆ U := fun z hz => (cs_subset _ _ _ (Kf_subset hz)).1
  rw [E.zero h hh]
  exact
    ⟨fun h1 => h1.transfer hK.symm E.openU hKU he, fun h1 =>
      h1.transfer hK E.openU (hK ▸ hKU) he.symm⟩

end

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-! ## The normalized return -/

/-- `A(c) = ½ (f_c^p)''(0) = 2^{p-1} z_1 ⋯ z_{p-1}`. -/
noncomputable def A (p : ℕ) (c : ℂ) : ℂ := 2 ^ (p - 1) * ∏ j ∈ Finset.Ico 1 p, (f c)^[j] 0

/-- `R_c(Z) = A f_c^p(Z / A)`, [Jas26a, Section 8]. -/
noncomputable def Ret (p : ℕ) (c : ℂ) : ℂ → ℂ := sc (A p c)⁻¹ ((f c)^[p])

lemma Ret_apply (p : ℕ) (c z : ℂ) : Ret p c z = A p c * (f c)^[p] (z / A p c) := by
  rw [Ret, sc, inv_inv, div_eq_inv_mul]

lemma Ret_zero (p : ℕ) (c : ℂ) : Ret p c 0 = (Bpoly p).eval c := by
  rw [Ret_apply, zero_div, Bpoly, eval_mul, eval_mul, eval_C, eval_prod, eval_Zpoly]
  simp only [eval_Zpoly, A]

lemma continuous_A (p : ℕ) : Continuous (A p) :=
  continuous_const.mul (continuous_finsetProd _ fun j _ => continuous_orbit j)

lemma continuous_iter (n : ℕ) : Continuous fun q : ℂ × ℂ => (f q.1)^[n] q.2 :=
  (contDiff_iterate n).continuous

lemma A_diff (p : ℕ) : Differentiable ℂ (A p) := by
  have h : A p = fun c => (Polynomial.C (2 ^ (p - 1)) * ∏ j ∈ Finset.Ico 1 p, Zpoly j).eval c := by
    funext c; simp [A, eval_prod, eval_Zpoly]
  rw [h]; exact Polynomial.differentiable _

lemma iter_expand {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    (fun z => (f c)^[n] z - (f c)^[n] 0 - A n c * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact (isBigO_zero _ _).congr_left fun z => by simp [A, f]
  | succ n hn
    ih =>
    have hA : A (n + 1) c = 2 * (f c)^[n] 0 * A n c :=
      by
      rw [A, A, Finset.prod_Ico_succ_top hn, Nat.add_sub_cancel]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel]; ring
    set E := fun z => (f c)^[n] z - (f c)^[n] 0 - A n c * z ^ 2 with hE
    have hbd : ∀ {g : ℂ → ℂ}, ContinuousAt g 0 → (fun z => g z) =O[𝓝 0] fun _ => (1 : ℂ) :=
      fun hg => hg.tendsto.isBigO_one ℂ
    have hc : Continuous ((f c)^[n]) := (continuous_iter n).comp (Continuous.prodMk_right c)
    have h1 :
      (fun z => E z * ((f c)^[n] z + (f c)^[n] 0 + A n c * z ^ 2)) =O[𝓝 0] fun z : ℂ =>
        z ^ 3 :=
      by
      simpa using
        ih.mul (hbd (g := fun z => (f c)^[n] z + (f c)^[n] 0 + A n c * z ^ 2) (by fun_prop))
    have h2 : (fun z : ℂ => z ^ 3 * (A n c ^ 2 * z)) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
      simpa using
        (isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).mul
          (hbd (g := fun z => A n c ^ 2 * z) (by fun_prop))
    refine (h1.add h2).congr_left fun z => ?_
    simp only [Function.iterate_succ_apply', hA, hE]
    simp only [f]; ring

lemma nrm_Ret {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) : Nrm (Ret p c) :=
  by
  have h1 : Tendsto (fun z : ℂ => z / A p c) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (A p c)).tendsto 0
  have h2 := ((iter_expand hp c).comp_tendsto h1).const_mul_left (A p c)
  have h3 : (fun z : ℂ => (z / A p c) ^ 3) =O[𝓝 0] fun z : ℂ => z ^ 3 :=
    ((isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).const_mul_left ((A p c)⁻¹ ^ 3)).congr_left
      fun z => by ring
  refine (h2.trans h3).congr_left fun z => ?_
  simp only [Function.comp_apply, Ret_apply, zero_div]
  field_simp

/-- `f_c^p(z)` as a polynomial in `z` with coefficients polynomials in `c`. -/
noncomputable def FF : ℕ → ℂ[X][X]
  | 0 => X
  | n + 1 => FF n ^ 2 + C X

lemma eval_FF (n : ℕ) (c z : ℂ) : ((FF n).map (evalRingHom c)).eval z = (f c)^[n] z := by
  induction n with
  | zero => simp [FF]
  | succ n ih => rw [Function.iterate_succ_apply']; simp [FF, f, ih]

/-- The `k`-th Taylor coefficient of `R_c`. -/
noncomputable def rc (p k : ℕ) (c : ℂ) : ℂ := A p c * (((FF p).coeff k).eval c * (A p c)⁻¹ ^ k)

lemma rc_diff (p k : ℕ) {c : ℂ} (hA : A p c ≠ 0) : DifferentiableAt ℂ (rc p k) c :=
  ((A_diff p) c).mul ((((FF p).coeff k).differentiable c).mul ((((A_diff p) c).inv hA).pow k))

/-- `R_c` as a polynomial. -/
noncomputable def RP (p : ℕ) (c : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range ((FF p).natDegree + 3), Polynomial.monomial k (rc p k c)

lemma eval_RP (p : ℕ) (c z : ℂ) : (RP p c).eval z = Ret p c z := by
  have h := eval_FF p c (z / A p c)
  rw [eval_eq_sum_range' (n := (FF p).natDegree + 3) ((natDegree_map_le).trans_lt (by omega))] at h
  rw [Ret_apply, ← h, Finset.mul_sum, RP, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial, coeff_map, rc, coe_evalRingHom, div_eq_mul_inv, mul_pow]; ring

lemma coeff_RP (p k : ℕ) (c : ℂ) : (RP p c).coeff k = rc p k c := by
  rw [RP, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range _) k]
  split_ifs with h
  · rfl
  · rw [rc, coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]; simp

lemma rc_one_two {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) : rc p 1 c = 0 ∧ rc p 2 c = 1 := by
  have h1 := (nrm_Ret hp hA).sub (poly_O (P := RP p c))
  have h2 : (fun t : ℂ => rc p 1 c * t + (rc p 2 c - 1) * t ^ 2) =O[𝓝 0] fun t : ℂ => t ^ 3 := by
    refine h1.congr_left fun z => ?_
    simp only [eval_RP, coeff_RP]; ring
  obtain ⟨h3, h4⟩ := pow_O_aux h2
  exact ⟨h3, sub_eq_zero.1 h4⟩

/-- `z^k` in the slice. -/
noncomputable def mono (U : Set ℂ) (k : ℕ) : Tan U :=
  open Classical in if h : ∃ h : Tan U, ∀ z : closure U, h.val z = (z : ℂ) ^ k then h.choose else 0

lemma mono_apply {U : Set ℂ} (hb : Bornology.IsBounded U) {k : ℕ} (hk : k = 0 ∨ 3 ≤ k)
    (z : closure U) : (mono U k).val z = (z : ℂ) ^ k :=
  by
  have h : ∃ h : Tan U, ∀ z : closure U, h.val z = (z : ℂ) ^ k :=
    by
    refine exists_tan hb (F := fun z => z ^ k) (differentiable_pow k).diffContOnCl ?_
    rcases hk with rfl | hk
    · simpa using isBigO_zero _ _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have : (fun z : ℂ => z ^ 3 * z ^ m) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
        simpa using
          (isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).mul
            (((continuous_pow m).tendsto (0 : ℂ)).isBigO_one ℂ)
      refine this.congr_left fun z => ?_
      simp [pow_add]
  rw [mono, dite_eq_left h]
  exact h.choose_spec z

/-- The return `R_c` as a point of the slice `B(U)`. -/
noncomputable def hR (p : ℕ) (U : Set ℂ) (c : ℂ) : Tan U :=
  ∑ k ∈ Finset.range ((FF p).natDegree + 3), if k = 1 ∨ k = 2 then 0 else rc p k c • mono U k

lemma hR_diff (p : ℕ) (U : Set ℂ) {c : ℂ} (hA : A p c ≠ 0) : DifferentiableAt ℂ (hR p U) c := by
  refine DifferentiableAt.fun_sum fun k _ => ?_
  split_ifs
  · exact differentiableAt_const _
  · exact (rc_diff p k hA).smul_const _

lemma fn_hR {p : ℕ} (hp : 1 ≤ p) {U : Set ℂ} (hb : Bornology.IsBounded U) {c : ℂ}
    (hA : A p c ≠ 0) {z : ℂ} (hz : z ∈ closure U) : fn (hR p U c) z = Ret p c z :=
  by
  obtain ⟨h1, h2⟩ := rc_one_two hp hA
  have h3 :
    (hR p U c).val ⟨z, hz⟩ =
      ∑ k ∈ Finset.range ((FF p).natDegree + 3),
        if k = 1 ∨ k = 2 then 0 else rc p k c * z ^ k :=
    by
    rw [hR]
    simp only [AddSubmonoidClass.coe_finsetSum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · have h4 : k = 0 ∨ 3 ≤ k := by omega
      change rc p k c * (mono U k).val ⟨z, hz⟩ = _
      rw [mono_apply hb h4]
  have h5 : z ^ 2 = ∑ k ∈ Finset.range ((FF p).natDegree + 3), if k = 2 then z ^ 2 else 0 :=
    by rw [Finset.sum_ite_eq' (Finset.range _) 2 fun _ => z ^ 2, ite_eq_left (by simp)]
  rw [fn_of _ hz, h3, ← eval_RP, RP, eval_finsetSum, h5, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [h1]
  rcases eq_or_ne k 2 with rfl | hk2
  · simp [h2]
  · simp [hk1, hk2]

/-! ## Admissible pairs and path classes -/

/-- An admissible pair for `c` ([Jas26a, Section 7.3]). -/
structure Adm (p : ℕ) (c : ℂ) (E V : Set ℂ) : Prop where
  ql : QL ((f c)^[p]) E V
  sub : V ⊆ ball 0 8
  zp : (f c)^[p] 0 ∈ E
  disj :
    ∀ i ∈ Finset.Ico 1 p,
      ∀ j ∈ Finset.Ico 1 p, i ≠ j → Disjoint ((f c)^[i] '' E) ((f c)^[j] '' E)
  disjV : ∀ i ∈ Finset.Ico 1 p, Disjoint ((f c)^[i] '' E) V
  im : ∀ i ∈ Finset.Ico 1 p, (f c)^[i] '' E ⊆ ball 0 8

/--
`X_p`, [Jas26a, Section 7.1]: `z_0, …, z_{p-1}` are pairwise distinct and `z_p ≠ z_i` for `1 ≤ i <
p`.
-/
def Xp (p : ℕ) : Set ℂ :=
  {c |
    (∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j → (f c)^[i] 0 ≠ (f c)^[j] 0) ∧
      ∀ i ∈ Finset.Ico 1 p, (f c)^[p] 0 ≠ (f c)^[i] 0}

/-- Pairs of a parameter `c ∈ X_p` and a path from `0` to `z_p` in `Y_c = ℂ ∖ {z_1, …, z_{p-1}}`.
The covering `𝒞_p` of
[Jas26a, Section 7.1] is the quotient of this space by homotopy; two points of it lie in one
component exactly when
representatives are joined by a path in `Cp p` ("a path in `𝒞_p` is represented by a path `c_s` in
`X_p` and paths `γ_s` in
`Y_{c_s}` from `0` to `z_p(c_s)`, continuous in `s`"). -/
def Cp (p : ℕ) : Set (ℂ × C(unitInterval, ℂ)) :=
  {q | q.1 ∈ Xp p ∧ q.2 0 = 0 ∧ q.2 1 = (f q.1)^[p] 0 ∧ ∀ i ∈ Finset.Ico 1 p, ∀ t,
      q.2 t ≠ (f q.1)^[i] 0}

/--
The class of paths from `0` to `z_p` in `V` lies in the component of `𝒞_p` that contains the
constant class at `a`.
-/
def Linked (p : ℕ) (c : ℂ) (V : Set ℂ) (a : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ℂ),
    (∀ t, γ t ∈ V) ∧
      γ 0 = 0 ∧ γ 1 = (f c)^[p] 0 ∧ JoinedIn (Cp p) (c, γ) (a, ContinuousMap.const _ 0)

lemma Adm.mark {p : ℕ} {c : ℂ} {E V : Set ℂ} (h : Adm p c E V) {i : ℕ} (hi : i ∈ Finset.Ico 1 p) :
    (f c)^[i] 0 ∉ V := fun hV =>
  disjoint_left.1 (h.disjV i hi) (mem_image_of_mem _ h.ql.zero_mem) hV

lemma Adm.mem_Xp {p : ℕ} {c : ℂ} {E V : Set ℂ} (h : Adm p c E V) : c ∈ Xp p :=
  by
  have h0 := h.ql.zero_mem
  refine ⟨fun i hi j hj hij he => ?_, fun i hi he => h.mark hi (he ▸ h.ql.subset h.zp)⟩
  rw [Finset.mem_range] at hi hj
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h.mark (i := j) (Finset.mem_Ico.2 ⟨by omega, hj⟩) (he ▸ h.ql.subset h0)
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h.mark (i := i) (Finset.mem_Ico.2 ⟨hi0, hi⟩) (he ▸ h.ql.subset h0)
    · exact
        disjoint_left.1
          (h.disj i (Finset.mem_Ico.2 ⟨hi0, hi⟩) j (Finset.mem_Ico.2 ⟨hj0, hj⟩) hij)
          (mem_image_of_mem _ h0) (he ▸ mem_image_of_mem _ h0)

lemma joined_of {p : ℕ} (F : unitInterval × unitInterval → ℂ) (hF : Continuous F)
    (cs : unitInterval → ℂ) (hcs : Continuous cs)
    (h : ∀ s, (cs s, (⟨fun t => F (s, t), by fun_prop⟩ : C(unitInterval, ℂ))) ∈ Cp p)
    {γ₀ γ₁ : C(unitInterval, ℂ)} {c₀ c₁ : ℂ} (h0 : cs 0 = c₀) (h1 : cs 1 = c₁)
    (h0' : ∀ t, F (0, t) = γ₀ t) (h1' : ∀ t, F (1, t) = γ₁ t) :
    JoinedIn (Cp p) (c₀, γ₀) (c₁, γ₁) :=
  by
  let P : unitInterval → ℂ × C(unitInterval, ℂ) := fun s =>
    (cs s, ⟨fun t => F (s, t), by fun_prop⟩)
  have hP : Continuous P := hcs.prodMk (ContinuousMap.curry ⟨F, hF⟩).continuous
  exact
    ⟨⟨⟨P, hP⟩, Prod.ext h0 (ContinuousMap.ext h0'), Prod.ext h1 (ContinuousMap.ext h1')⟩, h⟩

/-- In a disk that misses the marked points all paths from `0` to `z_p` have one class. -/
lemma link_disk {p : ℕ} {c b : ℂ} {V : Set ℂ} {φ : ℂ → ℂ} (hφ : Unif φ V b) (hc : c ∈ Xp p)
    (hV : ∀ i ∈ Finset.Ico 1 p, (f c)^[i] 0 ∉ V) {γ γ' : C(unitInterval, ℂ)}
    (hγ : ∀ t, γ t ∈ V) (hγ' : ∀ t, γ' t ∈ V) (h0 : γ 0 = 0) (h1 : γ 1 = (f c)^[p] 0)
    (h0' : γ' 0 = 0) (h1' : γ' 1 = (f c)^[p] 0) : JoinedIn (Cp p) (c, γ) (c, γ') :=
  by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := hφ.exists_inv
  have hg : ∀ {δ : C(unitInterval, ℂ)}, (∀ t, δ t ∈ V) → Continuous fun t => χ (δ t) :=
    fun hδ => hχ.continuousOn.comp_continuous (map_continuous _) hδ
  let L : unitInterval × unitInterval → ℂ := fun q =>
    (1 - (q.1 : ℝ)) • χ (γ q.2) + (q.1 : ℝ) • χ (γ' q.2)
  have hLm : ∀ q, L q ∈ ball (0 : ℂ) 1 := fun q =>
    convex_ball (0 : ℂ) 1 (hm (hγ _)) (hm (hγ' _)) (sub_nonneg.2 q.1.property.2) q.1.property.1
        (by ring)
  have hLc : Continuous L :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
          ((hg hγ).comp continuous_snd)).add
      ((continuous_subtypeVal.comp continuous_fst).smul ((hg hγ').comp continuous_snd))
  have hFc : Continuous fun q => φ (L q) := hφ.diff.continuousOn.comp_continuous hLc hLm
  have hFV : ∀ q, φ (L q) ∈ V := fun q => by
    rw [← hφ.image]
    exact mem_image_of_mem _ (hLm q)
  refine
    joined_of (fun q => φ (L q)) hFc (fun _ => c) continuous_const
      (fun s => ⟨hc, ?_, ?_, fun i hi t he => ?_⟩) rfl rfl (fun t => ?_) (fun t => ?_)
  · have e : L (s, 0) = χ 0 := by simp only [L, h0, h0', ← add_smul]; simp
    simp only [ContinuousMap.coe_mk, e]; exact hr _ (h0 ▸ hγ 0)
  · have e : L (s, 1) = χ ((f c)^[p] 0) := by simp only [L, h1, h1', ← add_smul]; simp
    simp only [ContinuousMap.coe_mk, e]; exact hr _ (h1 ▸ hγ 1)
  · exact hV i hi (he ▸ hFV (s, t))
  · simp only [L]; simp [hr _ (hγ t)]
  · simp only [L]; simp [hr _ (hγ' t)]

/-- The path `γ` with its end point moved to `z_p(c)`. -/
noncomputable def mv (p : ℕ) (c₀ : ℂ) (γ : C(unitInterval, ℂ)) (c : ℂ) (t : unitInterval) : ℂ :=
  γ t + (t : ℝ) * ((f c)^[p] 0 - (f c₀)^[p] 0)

lemma mv_cont (p : ℕ) (c₀ : ℂ) (γ : C(unitInterval, ℂ)) :
    Continuous fun q : ℂ × unitInterval => mv p c₀ γ q.1 q.2 :=
  by
  have h := (continuous_orbit p).comp (continuous_fst (X := ℂ) (Y := unitInterval))
  have h2 : Continuous fun q : ℂ × unitInterval => ((q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((map_continuous γ).comp continuous_snd).add (h2.mul (h.sub continuous_const))

/-- The motion of a continuous path to another parameter. -/
noncomputable def mvC (p : ℕ) (c₀ : ℂ) (γ : C(unitInterval, ℂ)) (c : ℂ) : C(unitInterval, ℂ) :=
  ⟨fun t => mv p c₀ γ c t, (map_continuous γ).add
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)⟩

lemma eventually_forall_I {P : ℂ → unitInterval → Prop} {c₀ : ℂ}
    (hP : IsOpen {q : ℂ × unitInterval | P q.1 q.2}) (h : ∀ t, P c₀ t) :
    ∀ᶠ c in 𝓝 c₀, ∀ t, P c t :=
  by
  have :=
    isCompact_univ (X := unitInterval).eventually_forall_of_forall_eventually (x₀ := c₀)
      (P := P) fun t _ => hP.mem_nhds (h t)
  exact this.mono fun c hc t => hc t (mem_univ t)

/-- `X_p` is open. -/
lemma isOpen_Xp (p : ℕ) : IsOpen (Xp p) :=
  by
  have h :
    Xp p =
      (⋂ i ∈ Finset.range p,
          ⋂ j ∈ Finset.range p, ⋂ _ : i ≠ j, {c | (f c)^[i] 0 ≠ (f c)^[j] 0}) ∩
        ⋂ i ∈ Finset.Ico 1 p, {c | (f c)^[p] 0 ≠ (f c)^[i] 0} :=
    by ext c; simp only [Xp, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [h]
  refine IsOpen.inter ?_ ?_
  · refine
      isOpen_biInter_finset fun i _ =>
        isOpen_biInter_finset fun j _ => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_ne_fun (continuous_orbit i) (continuous_orbit j)
  · exact
      isOpen_biInter_finset fun i _ =>
        isOpen_ne_fun (continuous_orbit p) (continuous_orbit i)

lemma joined_seg {p : ℕ} (F : ℂ → C(unitInterval, ℂ))
    (hF : Continuous fun q : ℂ × unitInterval => F q.1 q.2) {c₀ c : ℂ} {ε : ℝ}
    (hc : c ∈ ball c₀ ε) (h : ∀ x ∈ ball c₀ ε, (x, F x) ∈ Cp p) :
    JoinedIn (Cp p) (c, F c) (c₀, F c₀) :=
  by
  have hε : 0 < ε := pos_of_mem_ball hc
  obtain ⟨γ, hγ⟩ :=
    ((convex_ball c₀ ε).isPathConnected ⟨c₀, mem_ball_self hε⟩).joinedIn c hc c₀
      (mem_ball_self hε)
  have hP : Continuous fun s : unitInterval => (γ s, F (γ s)) :=
    γ.continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _
        (hF.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)))
  exact ⟨⟨⟨_, hP⟩, by simp, by simp⟩, fun t => h _ (hγ t)⟩

/-- Transport of a class to nearby parameters. -/
lemma link_local {p : ℕ} {c₀ : ℂ} {γ : C(unitInterval, ℂ)} (h : (c₀, γ) ∈ Cp p) :
    ∀ᶠ c in 𝓝 c₀, JoinedIn (Cp p) (c, mvC p c₀ γ c) (c₀, γ) :=
  by
  obtain ⟨hX, h0, h1, h2⟩ := h
  have e1 : ∀ᶠ c in 𝓝 c₀, c ∈ Xp p := (isOpen_Xp p).mem_nhds hX
  have e2 : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.Ico 1 p, ∀ t, mv p c₀ γ c t ≠ (f c)^[i] 0 :=
    by
    rw [eventually_all_finset]
    intro i hi
    refine
      eventually_forall_I (P := fun c t => mv p c₀ γ c t ≠ (f c)^[i] 0)
        (isOpen_ne_fun (mv_cont p c₀ γ) ((continuous_orbit i).comp continuous_fst)) fun t =>
        ?_
    simpa [mv] using h2 i hi t
  have e3 : ∀ x, mvC p c₀ γ x 0 = 0 := fun x => by simp [mvC, mv, h0]
  have e4 : ∀ x, mvC p c₀ γ x 1 = (f x)^[p] 0 := fun x => by simp [mvC, mv, h1]
  have e5 : mvC p c₀ γ c₀ = γ := by ext t; simp [mvC, mv]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
  filter_upwards [ball_mem_nhds c₀ hε] with c hc
  have :=
    joined_seg (p := p) (mvC p c₀ γ) (mv_cont p c₀ γ) hc fun x hx =>
      ⟨(hball x hx).1, e3 x, e4 x, (hball x hx).2⟩
  rwa [e5] at this

lemma mvC_mem {p : ℕ} {c₀ : ℂ} {γ : C(unitInterval, ℂ)} {Q : Set ℂ} (hQ : IsOpen Q)
    (h : ∀ t, γ t ∈ pre (A p c₀) Q) : ∀ᶠ c in 𝓝 c₀, ∀ t, mvC p c₀ γ c t ∈ pre (A p c) Q :=
  by
  refine
    eventually_forall_I (P := fun c t => A p c * mv p c₀ γ c t ∈ Q)
      (hQ.preimage (((continuous_A p).comp continuous_fst).mul (mv_cont p c₀ γ))) fun t =>
      ?_
  have h' : A p c₀ * γ t ∈ Q := h t
  simpa [mv] using h'

lemma mvC_ends {p : ℕ} {c₀ c : ℂ} {γ : C(unitInterval, ℂ)} (h0 : γ 0 = 0)
    (h1 : γ 1 = (f c₀)^[p] 0) : mvC p c₀ γ c 0 = 0 ∧ mvC p c₀ γ c 1 = (f c)^[p] 0 := by
  constructor <;> simp [mvC, mv, h0, h1]

/-- Condition (d) of [Jas26a, Section 8.3] is open. -/
lemma linked_open {p : ℕ} {c₀ a : ℂ} {Q : Set ℂ} (hQ : IsOpen Q)
    (h : Linked p c₀ (pre (A p c₀) Q) a) : ∀ᶠ c in 𝓝 c₀, Linked p c (pre (A p c) Q) a :=
  by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  filter_upwards [link_local h4.source_mem, mvC_mem hQ h1] with c h5 h6
  exact ⟨mvC p c₀ γ c, h6, (mvC_ends h2 h3).1, (mvC_ends h2 h3).2, h5.trans h4⟩

/-- Condition (d) passes to limits ([Jas26a, Lemma 8.3]). -/
lemma linked_closure {p : ℕ} {c₀ a b : ℂ} {Q : Set ℂ} {φ : ℂ → ℂ} (hφ : Unif φ Q b)
    (hX : c₀ ∈ Xp p) (hA : A p c₀ ≠ 0) (h0 : (0 : ℂ) ∈ Q)
    (hz : (f c₀)^[p] 0 ∈ pre (A p c₀) Q)
    (hm : ∀ i ∈ Finset.Ico 1 p, (f c₀)^[i] 0 ∉ pre (A p c₀) Q)
    (h :
      ∃ᶠ c in 𝓝 c₀,
        Linked p c (pre (A p c) Q) a ∧ ∀ i ∈ Finset.Ico 1 p, (f c)^[i] 0 ∉ pre (A p c) Q) :
    Linked p c₀ (pre (A p c₀) Q) a :=
  by
  have hφ' := Unif.sc hA hφ
  have hpc : IsPathConnected (pre (A p c₀) Q) :=
    by
    rw [← hφ'.image]
    exact
      ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, mem_ball_self one_pos⟩).image'
        hφ'.diff.continuousOn
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (by simpa [pre] using h0) _ hz
  have hmem : (c₀, γ.toContinuousMap) ∈ Cp p :=
    ⟨hX, γ.source, γ.target, fun i hi t he => hm i hi (he ▸ hγ t)⟩
  have hAn : ∀ᶠ c in 𝓝 c₀, A p c ≠ 0 := (continuous_A p).continuousAt.eventually_ne hA
  obtain ⟨c, ⟨⟨γ', h1, h2, h3, h4⟩, h5⟩, h6, h7, h8⟩ :=
    (h.and_eventually
        ((link_local hmem).and ((mvC_mem (isOpen_unif hφ) hγ).and hAn))).exists
  obtain ⟨e0, e1⟩ :=
    mvC_ends (p := p) (c₀ := c₀) (c := c) (γ := γ.toContinuousMap) γ.source γ.target
  refine
    ⟨γ.toContinuousMap, hγ, γ.source, γ.target,
      h6.symm.trans
        ((link_disk (Unif.sc h8 hφ) h4.source_mem.1 h5 h7 h1 e0 e1 h2 h3).trans h4)⟩

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-- The bounds of [Jas26a, Proposition 6.1] for a restriction `f_c^p : E → V` about a
non-degenerate continuum `K₀`, with
`z₁ = f_c^p(0)`: `E` contains the closed `b diam K₀`-neighborhood of `K₀`, and `diam V ≤ D diam
K₀`. The bound
`mod (V ∖ E) ≥ m₀` of the paper is used in Section 8.1 only through [Jas26a, Lemma 6.5], which
turns it into the last field,
`E ⊆ φ(D_θ)` with `θ = 1 - e^{-2π/m₀}/8`, for the Riemann map `φ` of `V` with `φ(0) = z₁`. -/
structure Bd (b D θ : ℝ) (z₁ : ℂ) (K₀ E V : Set ℂ) : Prop where
  pos : 0 < diam K₀
  inner : ∀ k ∈ K₀, closedBall k (b * diam K₀) ⊆ E
  outer : ∀ x ∈ V, ∀ x' ∈ V, dist x x' ≤ D * diam K₀
  well : ∃ φ, Unif φ V z₁ ∧ E ⊆ φ '' closedBall 0 θ

lemma second_coef {p : ℕ} (hp : 1 ≤ p) {c : ℂ} {ψ φ : ℂ → ℂ} {E V : Set ℂ} {z₁ : ℂ}
    (hψ : Unif ψ E 0) (hφ : Unif φ V z₁)
    (h : ∀ t ∈ ball (0 : ℂ) 1, (f c)^[p] (ψ t) = φ (t ^ 2)) :
    deriv φ 0 = A p c * deriv ψ 0 ^ 2 :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdψ := (hψ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hdφ := (hφ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have t1 : Tendsto (fun t : ℂ => (ψ t / t) ^ 2) (𝓝[≠] 0) (𝓝 (deriv ψ 0 ^ 2)) :=
    by
    refine ((hasDerivAt_iff_tendsto_slope.1 hdψ).pow 2).congr fun t => ?_
    rw [slope_def_field, hψ.zero, sub_zero, sub_zero]
  have t2 :
    Tendsto (fun z : ℂ => ((f c)^[p] z - (f c)^[p] 0) / z ^ 2) (𝓝[≠] 0) (𝓝 (A p c)) :=
    by
    have h1 :=
      (iter_expand hp c).trans_isLittleO (g := fun z : ℂ => z ^ 3) (k := fun z : ℂ => z ^ 2)
        (isLittleO_pow_pow (by norm_num))
    have h2 := (h1.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero
    have h3 := h2.add_const (A p c)
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    field_simp; ring
  have hψ0 : Tendsto ψ (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hdψ.continuousAt.tendsto; rw [hψ.zero] at this;
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with t ht ht1 he
      exact ht (hψ.inj ht1 h0 (by rw [he, hψ.zero]))
  have hsq : Tendsto (fun t : ℂ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_pow 2 (M := ℂ)).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero 2 ht
  have t3 : Tendsto (fun t : ℂ => (φ (t ^ 2) - φ 0) / t ^ 2) (𝓝[≠] 0) (𝓝 (deriv φ 0)) :=
    by
    refine ((hasDerivAt_iff_tendsto_slope.1 hdφ).comp hsq).congr fun t => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero]
  refine tendsto_nhds_unique t3 (((t2.comp hψ0).mul t1).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos),
    hψ0.eventually self_mem_nhdsWithin] with t ht ht1 hψt
  have ht' : t ≠ 0 := ht
  have hψt' : ψ t ≠ 0 := hψt
  have e0 : (f c)^[p] 0 = φ 0 := by have := h 0 h0; rwa [hψ.zero, zero_pow two_ne_zero] at this
  rw [Function.comp_apply, h t ht1, e0]
  field_simp

/--
If a disk about `ψ(0)` lies in the image, the derivative of a Riemann map is at least its radius.
-/
lemma le_deriv {ψ : ℂ → ℂ} {E : Set ℂ} {a : ℂ} (hψ : Unif ψ E a) {r : ℝ} (hr : 0 < r)
    (h : ball a r ⊆ E) : r ≤ ‖deriv ψ 0‖ :=
  by
  obtain ⟨χ, hχ, hm, hl, hrr⟩ := hψ.exists_inv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hχa : χ a = 0 := by rw [← hψ.zero]; exact hl 0 h0
  have ha : a ∈ ball a r := mem_ball_self hr
  have h1 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 1) (hχ.mono h)
      (fun z hz => by rw [hχa]; exact ball_subset_closedBall (hm (h hz))) hr
  have hdχ : HasDerivAt χ (deriv χ a) (ψ 0) :=
    by
    rw [hψ.zero]
    exact ((hχ.mono h).differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have h2 :=
    (hdχ.comp 0 (hψ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt).unique
      ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using hl t ht))
  have h3 : ‖deriv χ a‖ * ‖deriv ψ 0‖ = 1 := by rw [← norm_mul, h2, norm_one]
  rw [le_div_iff₀ hr] at h1
  have := norm_nonneg (deriv ψ 0)
  nlinarith [norm_nonneg (deriv χ a)]

/--
**[Jas26a, (8.1), (8.2)]**: the Riemann maps of a pair with the bounds of Proposition 6.1, in the
`A`-coordinate, lie
in `Box`, with constants that do not depend on the copy. -/
lemma to_box {p : ℕ} (hp : 1 ≤ p) {c : ℂ} {E V K₀ : Set ℂ} {b D θ : ℝ} (hb : 0 < b)
    (h : Adm p c E V) (h0 : 0 ∈ K₀) (h1 : (f c)^[p] 0 ∈ K₀)
    (hB : Bd b D θ ((f c)^[p] 0) K₀ E V) :
    A p c ≠ 0 ∧
      ∃ s ∈ Box (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ,
        src s = pre (A p c)⁻¹ E ∧ tgt s = pre (A p c)⁻¹ V ∧ EqOn (G s) (Ret p c) (src s) :=
  by
  have hq := h.ql
  obtain ⟨⟨ψ, φ, hψ, hφ, hψφ⟩, -, -⟩ := hq
  set d := diam K₀ with hd
  have hd0 : 0 < d := hB.pos
  have hEV := h.ql.subset
  have h0E := h.ql.zero_mem
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbd : 0 < b * d := by positivity
  have l1 := le_deriv hψ hbd (ball_subset_closedBall.trans (hB.inner 0 h0))
  have l2 := le_deriv hφ hbd ((ball_subset_closedBall.trans (hB.inner _ h1)).trans hEV)
  have hψm : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ E := fun t ht => by
    rw [← hψ.image]
    exact mem_image_of_mem _ ht
  have hφm : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ V := fun t ht => by
    rw [← hφ.image]
    exact mem_image_of_mem _ ht
  have u1 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := D * d) hψ.diff
      (fun t ht => mem_closedBall.2 (hB.outer _ (hEV (hψm t ht)) _ (hEV (hψm 0 h00))))
      one_pos
  have u2 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := D * d) hφ.diff
      (fun t ht => mem_closedBall.2 (hB.outer _ (hφm t ht) _ (hφm 0 h00))) one_pos
  rw [div_one] at u1 u2
  have hD : 0 < D := by
    have := hbd.trans_le (l1.trans u1); exact pos_of_mul_pos_left this hd0.le
  have hsc := second_coef hp hψ hφ hψφ
  have hsc' : ‖deriv φ 0‖ = ‖A p c‖ * ‖deriv ψ 0‖ ^ 2 := by rw [hsc, norm_mul, norm_pow]
  have hA : A p c ≠ 0 := fun hA => by rw [hA, norm_zero, zero_mul] at hsc'; linarith
  have hA0 : 0 < ‖A p c‖ := norm_pos_iff.2 hA
  have a1 : ‖A p c‖ * d ≤ D / b ^ 2 :=
    by
    have : ‖A p c‖ * (b * d) ^ 2 ≤ D * d := by
      calc
        _ ≤ ‖A p c‖ * ‖deriv ψ 0‖ ^ 2 := by gcongr
        _ ≤ D * d := hsc' ▸ u2
    rw [le_div_iff₀ (by positivity)]
    have h3 : ‖A p c‖ * d * b ^ 2 * d ≤ D * d := by
      calc
        _ = ‖A p c‖ * (b * d) ^ 2 := by ring
        _ ≤ _ := this
    exact le_of_mul_le_mul_right h3 hd0
  have a2 : b / D ^ 2 ≤ ‖A p c‖ * d :=
    by
    have : b * d ≤ ‖A p c‖ * (D * d) ^ 2 := by
      calc
        _ ≤ ‖A p c‖ * ‖deriv ψ 0‖ ^ 2 := hsc' ▸ l2
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ (by positivity)]
    have h3 : b * d ≤ ‖A p c‖ * d * D ^ 2 * d := this.trans_eq (by ring)
    exact le_of_mul_le_mul_right h3 hd0
  have hAi : (A p c)⁻¹ ≠ 0 := inv_ne_zero hA
  have hψ' := Unif.sc hAi hψ
  have hφ' := Unif.sc hAi hφ
  rw [mul_zero] at hψ'
  simp only [inv_inv] at hψ' hφ'
  have hbound : ∀ x ∈ V, ‖A p c * x‖ ≤ D ^ 2 / b ^ 2 := fun x hx =>
    by
    have h3 := hB.outer x hx 0 (hEV h0E)
    rw [dist_zero_right] at h3
    rw [norm_mul]
    calc
      _ ≤ ‖A p c‖ * (D * d) := by gcongr
      _ = ‖A p c‖ * d * D := by ring
      _ ≤ D / b ^ 2 * D := by gcongr
      _ = _ := by ring
  obtain ⟨a, ha, hae⟩ := exists_ev hψ'.diff fun t ht => hbound _ (hEV (hψm t ht))
  obtain ⟨a', ha', hae'⟩ := exists_ev hφ'.diff fun t ht => hbound _ (hφm t ht)
  have hda : a 1 = A p c * deriv ψ 0 :=
    by
    refine (ev_deriv ha).unique ?_
    refine
      ((hψ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.const_mul
            (A p c)).congr_of_eventuallyEq
        ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (hae t ht).symm
  have hda' : a' 1 = A p c * deriv φ 0 :=
    by
    refine (ev_deriv ha').unique ?_
    refine
      ((hφ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.const_mul
            (A p c)).congr_of_eventuallyEq
        ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (hae' t ht).symm
  have hbox : ((a, a') : Co) ∈ Box (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ :=
    by
    refine ⟨fun n => ⟨ha n, ha' n⟩, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := hae 0 h00; rw [hψ.zero, mul_zero, ev_zero] at this; exact this.symm
    · simp only [hda, norm_mul]
      calc
        b ^ 2 / D ^ 2 = b / D ^ 2 * b := by ring
        _ ≤ ‖A p c‖ * d * b := by gcongr
        _ = ‖A p c‖ * (b * d) := by ring
        _ ≤ _ := by gcongr
    · simp only [hda, hda', hsc]; ring
    · exact hψ'.inj.congr fun t ht => hae t ht
    · exact hφ'.inj.congr fun t ht => hae' t ht
    · -- the source is well inside the target
      obtain ⟨φ₁, hφ₁, hE⟩ := hB.well
      obtain ⟨χ, hχ, hm, hl, hr⟩ := hφ.exists_inv
      obtain ⟨u, hu, hue⟩ := hE (hψm t ht)
      have hθu : ‖u‖ ≤ θ := mem_closedBall_zero_iff.1 hu
      by_cases hu1 : ‖u‖ < 1
      · have hm1 : MapsTo φ₁ (ball 0 1) V := fun t ht => by
          rw [← hφ₁.image]
          exact mem_image_of_mem _ ht
        have hS :=
          Complex.norm_le_norm_of_mapsTo_ball (f := χ ∘ φ₁) (hχ.comp hφ₁.diff hm1)
            (fun z hz => ball_subset_closedBall (hm (hm1 hz)))
            (by rw [Function.comp_apply, hφ₁.zero, ← hφ.zero]; exact hl 0 h00) hu1
        rw [Function.comp_apply, hue] at hS
        have hχm := hm (hEV (hψm t ht))
        refine ⟨χ (ψ t), mem_closedBall_zero_iff.2 (hS.trans hθu), ?_⟩
        change ev a t = ev a' _
        rw [← hae t ht, ← hae' _ hχm, hr _ (hEV (hψm t ht))]
      · have hχm := hm (hEV (hψm t ht))
        refine ⟨χ (ψ t), mem_closedBall_zero_iff.2 ?_, ?_⟩
        · exact (mem_ball_zero_iff.1 hχm).le.trans ((not_lt.1 hu1).trans hθu)
        · change ev a t = ev a' _
          rw [← hae t ht, ← hae' _ hχm, hr _ (hEV (hψm t ht))]
    · change ‖ev a' t‖ ≤ _
      rw [← hae' t ht]; exact hbound _ (hφm t ht)
  refine ⟨hA, _, hbox, ?_, ?_, ?_⟩
  · rw [← hψ'.image]; exact (image_congr fun t ht => hae t ht).symm
  · rw [← hφ'.image]; exact (image_congr fun t ht => hae' t ht).symm
  · rintro _ ⟨t, ht, rfl⟩
    rw [G_ev hbox ht]
    change ev a' _ = Ret p c (ev a t)
    rw [← hae t ht, ← hae' _ (sq_mem_ball ht), Ret_apply, mul_div_cancel_left₀ _ hA,
      hψφ t ht]

/-! ## Charts -/

section
variable {y : M} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

/-- Compact connected subsets of the continued source stay in it for nearby maps. -/
lemma Eqn.cs_lower (E : Eqn y U Q T W Ψ) {h₀ : Tan U} {C : Set ℂ} (hC : IsCompact C)
    (hCp : IsPreconnected C) (h0 : (0 : ℂ) ∈ C) (hCs : C ⊆ cs (fn h₀) U Q) :
    ∀ᶠ h in 𝓝 h₀, C ⊆ cs (fn h) U Q :=
  by
  have hCU : C ⊆ U := fun z hz => (cs_subset _ _ _ (hCs hz)).1
  have hcont : ContinuousOn (fn h₀) C := (fn_diff h₀).2.mono (hCU.trans subset_closure)
  obtain ⟨ε, hε, hεQ⟩ :=
    (hC.image_of_continuousOn hcont).exists_thickening_subset_open E.openQ
      (by rintro _ ⟨z, hz, rfl⟩; exact (cs_subset _ _ _ (hCs hz)).2)
  filter_upwards [ball_mem_nhds h₀ hε] with h hh
  refine hCp.subset_connectedComponentIn h0 fun z hz => ⟨hCU hz, hεQ ?_⟩
  refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩
  rw [dist_eq_norm]
  rw [mem_ball, dist_eq_norm] at hh
  exact (fn_sub_le h h₀ (subset_closure (hCU hz))).trans_lt hh

/--
A compact subset of a disk lies in a compact connected one, the image of a closed disk, with room.
-/
lemma exists_exhaust {ψ : ℂ → ℂ} {E K : Set ℂ} {a : ℂ} (h : Unif ψ E a) (hK : IsCompact K)
    (hKE : K ⊆ E) :
    ∃ O C : Set ℂ,
      IsOpen O ∧
        IsCompact C ∧ IsPreconnected C ∧ IsPreconnected O ∧ a ∈ O ∧ K ⊆ O ∧ O ⊆ C ∧ C ⊆ E :=
  by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h.exists_inv
  obtain ⟨ρ, hρ, hρ1, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ K, ‖χ z‖ < ρ :=
    by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [he]⟩
    · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne ((hχ.continuousOn.mono hKE).norm)
      have h1 : ‖χ z‖ < 1 := mem_ball_zero_iff.1 (hm (hKE hz))
      have h2 := norm_nonneg (χ z)
      exact
        ⟨(1 + ‖χ z‖) / 2, by linarith, by linarith, fun w hw => by
          have := isMaxOn_iff.1 hmax w hw; linarith⟩
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hcont := h.diff.continuousOn.mono hsub
  refine
    ⟨ψ '' ball 0 ρ, ψ '' closedBall 0 ρ, ?_,
      (isCompact_closedBall _ _).image_of_continuousOn hcont,
      (convex_closedBall _ _).isPreconnected.image _ hcont,
      (convex_ball _ _).isPreconnected.image _ (hcont.mono ball_subset_closedBall),
      ⟨0, mem_ball_self hρ, h.zero⟩, fun z hz =>
      ⟨χ z, mem_ball_zero_iff.2 (hKρ z hz), hr z (hKE hz)⟩,
      image_mono ball_subset_closedBall, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    have ht1 := hsub (ball_subset_closedBall ht)
    have h1 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj ht1
    rw [← (h.diff.analyticAt (isOpen_ball.mem_nhds ht1)).hasStrictDerivAt.map_nhds_eq h1]
    exact image_mem_map (isOpen_ball.mem_nhds ht)
  · rw [← h.image]; exact image_mono hsub

end

/--
A chart of [Jas26a, Section 8.3], centered at the map `G s₀` of a pair `s₀` of class `y`. `Up` is
`𝒰⁺`.
-/
structure Chart (y : M) (b M' δ θ : ℝ) where
  /-- The reference pair of power series defining the quadratic-like map. -/
  s₀ : Co
  /-- The domain for the holomorphic perturbations. -/
  U : Set ℂ
  /-- The open enlargement with compact closure inside the reference source. -/
  Up : Set ℂ
  /-- The auxiliary set in the chart equation. -/
  Q : Set ℂ
  /-- The target set in the chart equation. -/
  T : Set ℂ
  /-- The neighborhood of perturbations on which the chart is defined. -/
  W : Set (Tan U)
  /-- The parameter map of the chart. -/
  Ψ : Tan U → ℂ
  /-- The perturbation corresponding to the reference map on `U`. -/
  h₀ : Tan U
  /-- The radius of the closed ball of perturbations contained in the chart domain. -/
  r : ℝ
  E : Eqn y U Q T W Ψ
  box : s₀ ∈ Box M' δ θ
  cls : Cls y (G s₀) (src s₀)
  r_pos : 0 < r
  ballW : closedBall h₀ r ⊆ W
  center : ∀ z ∈ closure U, fn h₀ z = G s₀ z
  openUp : IsOpen Up
  compUp : IsCompact (closure Up)
  UUp : closure U ⊆ Up
  Upsrc : closure Up ⊆ src s₀
  Upthick : closure Up ⊆ thickening (b / 2 * diam (Kf (G s₀) (src s₀))) (Kf (G s₀) (src s₀))
  nz : ∀ h ∈ closedBall h₀ r, fn h 0 ≠ 0 ∧ fn h 0 ∈ cs (fn h) U Q

lemma diam_pos_of {g : ℂ → ℂ} {U' V' : Set ℂ} (hq : QL g U' V') (h0 : 0 ∈ Kf g U')
    (hz : g 0 ≠ 0) : 0 < diam (Kf g U') :=
  by
  have := dist_le_diam_of_mem hq.isCompact_Kf.isBounded (Kf_maps h0) h0
  rw [dist_zero_right] at this
  exact (norm_pos_iff.2 hz).trans_le this

end

section
open Set Filter Topology Metric Asymptotics Polynomial

lemma isOpenMap_f (c : ℂ) : IsOpenMap (f c) := by
  have han : AnalyticOnNhd ℂ (f c) univ := fun z _ => by
    have : Differentiable ℂ (f c) := (differentiable_pow 2).add_const c
    exact this.analyticAt z
  rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · have h0 := hw 0 trivial
    have h1 := hw 1 trivial
    simp only [f] at h0 h1
    exact absurd (h1.trans h0.symm) (by norm_num)
  · exact fun s hs => h s (subset_univ _) hs

lemma isOpenMap_iter (c : ℂ) (i : ℕ) : IsOpenMap ((f c)^[i]) := by
  induction i with
  | zero => exact IsOpenMap.id
  | succ i ih => rw [Function.iterate_succ]; exact ih.comp (isOpenMap_f c)

section
variable {y : M} {b M' δ θ L : ℝ}

/--
The open set `𝒪_i` of parameters of the chart, [Jas26a, Section 8.3]; `Q'` is replaced in (c) by
the fixed compact set
`T` between it and `Q`, and pairwise disjointness, which follows, is left out. -/
def OO (X : Chart y b M' δ θ) (L : ℝ) (p : ℕ) (a : ℂ) : Set ℂ :=
  {c |
    A p c ≠ 0 ∧
      ‖c‖ < 4 ∧
        ‖hR p X.U c - X.h₀‖ < X.r ∧
          (∀ z ∈ closure X.Up, ‖Ret p c z‖ < L / 2) ∧
            (∀ z ∈ closure X.Q, ‖z / A p c‖ < 8) ∧
              (∀ i ∈ Finset.Ico 1 p,
                  ∀ z ∈ X.T,
                    ‖(f c)^[i] (z / A p c)‖ < 8 ∧
                      A p c * (f c)^[i] (z / A p c) ∉ closure X.Q) ∧
                Linked p c (pre (A p c) X.Q) a}

/-- What holds on the closure of `𝒪_i` ([Jas26a, Lemma 8.3]). -/
structure Weak (X : Chart y b M' δ θ) (L : ℝ) (p : ℕ) (a c : ℂ) : Prop where
  A0 : A p c ≠ 0
  lt : ‖c‖ < 4
  near : ‖hR p X.U c - X.h₀‖ ≤ X.r
  bd : ∀ z ∈ closure X.Up, ‖Ret p c z‖ ≤ L / 2
  adm : Adm p c (pre (A p c) (cs (fn (hR p X.U c)) X.U X.Q)) (pre (A p c) X.Q)
  link : Linked p c (pre (A p c) X.Q) a

variable (X : Chart y b M' δ θ)

lemma Chart.h₀W : X.h₀ ∈ X.W := X.ballW (mem_closedBall_self X.r_pos.le)
lemma Chart.UUp' : X.U ⊆ closure X.Up := subset_closure.trans (X.UUp.trans subset_closure)
lemma Chart.zeroQ : (0 : ℂ) ∈ X.Q := X.E.zero_Q X.h₀W
lemma Chart.zeroU : (0 : ℂ) ∈ X.U := X.E.QU X.zeroQ

lemma cont_comp {g : ℂ × ℂ → ℂ} (hg : Continuous g) {u : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
    (hu : ContinuousAt u x) : ContinuousAt (fun q => g (q.1, u q)) x :=
  hg.continuousAt.comp (continuousAt_fst.prodMk hu)

lemma cont_div' {B : ℂ → ℂ} (hB : Continuous B) {c₀ : ℂ} (hA : B c₀ ≠ 0) (z : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => q.2 / B q.1) (c₀, z) := by
  have h0 : ContinuousAt (fun q : ℂ × ℂ => B q.1) (c₀, z) := (hB.comp continuous_fst).continuousAt
  exact ContinuousAt.div continuousAt_snd h0 hA

lemma cont_iter_comp (i : ℕ) {u : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hu : ContinuousAt u x) :
    ContinuousAt (fun q : ℂ × ℂ => (f q.1)^[i] (u q)) x :=
  cont_comp (g := fun q : ℂ × ℂ => (f q.1)^[i] q.2) (continuous_iter i) hu
lemma cont_div {p : ℕ} (i : ℕ) {c₀ : ℂ} (hA : A p c₀ ≠ 0) (z : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => (f q.1)^[i] (q.2 / A p q.1)) (c₀, z) :=
  cont_iter_comp i (cont_div' (continuous_A p) hA z)

lemma cont_Ret {p : ℕ} {c₀ : ℂ} (hA : A p c₀ ≠ 0) (z : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => Ret p q.1 q.2) (c₀, z) :=
  by
  have h :=
    (((continuous_A p).comp continuous_fst).continuousAt (x := (c₀, z))).mul
      (cont_div p hA z)
  exact h.congr (Eventually.of_forall fun q => (Ret_apply p q.1 q.2).symm)

lemma OO_open (p : ℕ) (a : ℂ) : IsOpen (OO X L p a) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro c₀ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have e1 : ∀ᶠ c in 𝓝 c₀, A p c ≠ 0 := (continuous_A p).continuousAt.eventually_ne h1
  have e2 : ∀ᶠ c in 𝓝 c₀, ‖c‖ < 4 := continuous_norm.continuousAt.eventually_lt_const h2
  have e3 : ∀ᶠ c in 𝓝 c₀, ‖hR p X.U c - X.h₀‖ < X.r :=
    ((hR_diff p X.U h1).continuousAt.sub continuousAt_const).norm.eventually_lt_const h3
  have hQc : IsCompact (closure X.Q) := (X.E.bdd.subset X.E.QU).isCompact_closure
  have e4 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ closure X.Up, ‖Ret p c z‖ < L / 2 :=
    X.compUp.eventually_forall_of_forall_eventually fun z hz =>
      (cont_Ret h1 z).norm.eventually_lt_const (h4 z hz)
  have e5 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ closure X.Q, ‖z / A p c‖ < 8 :=
    hQc.eventually_forall_of_forall_eventually fun z hz =>
      (cont_div 0 h1 z).norm.eventually_lt_const (h5 z hz)
  have e6 :
    ∀ᶠ c in 𝓝 c₀,
      ∀ i ∈ Finset.Ico 1 p,
        ∀ z ∈ X.T,
          ‖(f c)^[i] (z / A p c)‖ < 8 ∧ A p c * (f c)^[i] (z / A p c) ∉ closure X.Q :=
    by
    rw [eventually_all_finset]
    intro i hi
    refine
      X.E.compT.eventually_forall_of_forall_eventually fun z hz =>
        ((cont_div i h1 z).norm.eventually_lt_const (h6 i hi z hz).1).and ?_
    exact
      ((((continuous_A p).comp continuous_fst).continuousAt (x := (c₀, z))).mul
            (cont_div i h1 z)).eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds (h6 i hi z hz).2)
  filter_upwards [e1, e2, e3, e4, e5, e6, linked_open X.E.openQ h7] with c k1 k2 k3 k4 k5 k6
    k7
  exact ⟨k1, k2, k3, k4, k5, k6, k7⟩

/-- **[Jas26a, Lemma 8.3]** -/
lemma weak_of_closure {p : ℕ} (hp : 3 ≤ p) {a c : ℂ} (hc : c ∈ closure (OO X L p a)) :
    Weak X L p a c :=
  by
  have hne : (𝓝[OO X L p a] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have hmem : ∀ᶠ c' in 𝓝[OO X L p a] c, c' ∈ OO X L p a := self_mem_nhdsWithin
  have hle : 𝓝[OO X L p a] c ≤ 𝓝 c := nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.isOpen_iff.1 X.E.openQ 0 X.zeroQ
  have hAc := ((continuous_A p).tendsto c).mono_left hle
  have hA : A p c ≠ 0 :=
    by
    have hz : ((ρ / 2 : ℝ) : ℂ) ∈ X.Q := hρQ (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)];
          linarith)
    have h1 : ∀ᶠ c' in 𝓝[OO X L p a] c, ρ / 16 ≤ ‖A p c'‖ :=
      by
      filter_upwards [hmem] with c' h
      have h2 := h.2.2.2.2.1 _ (subset_closure hz)
      have h3 := norm_pos_iff.2 h.1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_lt_iff₀ h3] at h2
      linarith
    have := ge_of_tendsto hAc.norm h1
    exact norm_pos_iff.1 ((by positivity : 0 < ρ / 16).trans_le this)
  have hlim :
    ∀ i z,
      Tendsto (fun c' => (f c')^[i] (z / A p c')) (𝓝[OO X L p a] c)
        (𝓝 ((f c)^[i] (z / A p c))) :=
    fun i z =>
    ((cont_div i hA z).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
      hle
  have hnear : ‖hR p X.U c - X.h₀‖ ≤ X.r :=
    by
    have h1 :
      Tendsto (fun c' => ‖hR p X.U c' - X.h₀‖) (𝓝[OO X L p a] c) (𝓝 ‖hR p X.U c - X.h₀‖) :=
      ((hR_diff p X.U hA).continuousAt.tendsto.mono_left hle).sub_const _ |>.norm
    exact le_of_tendsto h1 (hmem.mono fun c' h => h.2.2.1.le)
  have hball : hR p X.U c ∈ closedBall X.h₀ X.r := mem_closedBall_iff_norm.2 hnear
  have hW := X.ballW hball
  set S := cs (fn (hR p X.U c)) X.U X.Q with hS
  have hSU : S ⊆ X.U := fun z hz => (cs_subset _ _ _ hz).1
  have hp1 : 1 ≤ p := by omega
  have hRet : EqOn (fn (hR p X.U c)) (Ret p c) (closure X.U) := fun z hz =>
    fn_hR hp1 X.E.bdd hA hz
  have hqS : QL (Ret p c) S X.Q :=
    (X.E.ql _ hW).congr fun z hz => hRet (subset_closure (hSU hz))
  have hfp : sc (A p c) (Ret p c) = (f c)^[p] :=
    by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hA, inv_mul_cancel_left₀ hA]
  have hql : QL ((f c)^[p]) (pre (A p c) S) (pre (A p c) X.Q) := by
    have := hqS.sc hA
    rwa [hfp] at this
  have hop : ∀ {B : Set ℂ}, IsOpen B → B ⊆ closedBall 0 8 → B ⊆ ball 0 8 := fun hB h => by
    rw [← interior_closedBall _ (by norm_num : (8 : ℝ) ≠ 0)];
    exact hB.subset_interior_iff.2 h
  have hdiv : ∀ {z : ℂ}, A p c * z / A p c = z := fun {z} => mul_div_cancel_left₀ z hA
  have hQo : IsOpen (pre (A p c) X.Q) := X.E.openQ.preimage (continuous_const_mul _)
  have hsub : pre (A p c) X.Q ⊆ ball 0 8 :=
    hop hQo fun z hz => by
      have h1 := hlim 0 (A p c * z)
      simp only [Function.iterate_zero, id_eq, hdiv] at h1
      rw [mem_closedBall_zero_iff]
      exact
        le_of_tendsto h1.norm (hmem.mono fun c' h => (h.2.2.2.2.1 _ (subset_closure hz)).le)
  have hT : ∀ {z}, z ∈ pre (A p c) S → A p c * z ∈ X.T := fun hz =>
    interior_subset (X.E.trap _ hW (subset_closure hz))
  have him : ∀ i ∈ Finset.Ico 1 p, (f c)^[i] '' pre (A p c) S ⊆ ball 0 8 := fun i hi =>
    by
    refine hop (isOpenMap_iter c i _ hql.isOpen) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hlim i (A p c * z)
    rw [hdiv] at h1
    rw [mem_closedBall_zero_iff]
    exact le_of_tendsto h1.norm (hmem.mono fun c' h => (h.2.2.2.2.2.1 i hi _ (hT hz)).1.le)
  have hdV :
    ∀ i ∈ Finset.Ico 1 p, Disjoint ((f c)^[i] '' pre (A p c) S) (pre (A p c) X.Q) :=
    fun i hi => by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hV
    have h1 := hAc.mul (hlim i (A p c * z))
    rw [hdiv] at h1
    obtain ⟨c', h2, h3⟩ := ((h1.eventually_mem (X.E.openQ.mem_nhds hV)).and hmem).exists
    exact (h3.2.2.2.2.2.1 i hi _ (hT hz)).2 (subset_closure h2)
  have hzp : (f c)^[p] 0 ∈ pre (A p c) S :=
    by
    have h1 := (X.nz _ hball).2
    rw [hRet (subset_closure X.zeroU), Ret_apply, zero_div] at h1
    exact h1
  have hadm : Adm p c (pre (A p c) S) (pre (A p c) X.Q) :=
    by
    refine ⟨hql, hsub, hzp, fun i hi j hj hij => ?_, hdV, him⟩
    have key :
      ∀ i ∈ Finset.Ico 1 p,
        ∀ j ∈ Finset.Ico 1 p,
          i < j → Disjoint ((f c)^[i] '' pre (A p c) S) ((f c)^[j] '' pre (A p c) S) :=
      by
      intro i hi j hj hij
      rw [Finset.mem_Ico] at hi hj
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      have h1 : (f c)^[p - j + i] z = (f c)^[p] w := by
        rw [Function.iterate_add_apply, ← he, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hj.2.le]
      exact
        disjoint_left.1 (hdV (p - j + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
          (mem_image_of_mem _ hz) (h1 ▸ hql.mapsTo hw)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i hi j hj h
    · exact (key j hj i hi h).symm
  refine ⟨hA, ?_, hnear, fun z hz => ?_, hadm, ?_⟩
  · -- `z₁ = c` and `z₂ = c² + c` lie in the disk of radius `8`
    have h1 : ‖c ^ 2 + c‖ < 8 :=
      by
      have :=
        him 2 (Finset.mem_Ico.2 ⟨by norm_num, by omega⟩) (mem_image_of_mem _ hql.zero_mem)
      rw [mem_ball_zero_iff] at this
      simpa [f] using this
    have h2 : ‖c‖ ≤ 4 :=
      le_of_tendsto ((continuous_norm.tendsto c).mono_left hle)
        (hmem.mono fun c' h => h.2.1.le)
    rcases h2.lt_or_eq with h3 | h3
    · exact h3
    · have h4 := norm_sub_le (c ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow, h3] at h4
      linarith
  · have h1 : Tendsto (fun c' => Ret p c' z) (𝓝[OO X L p a] c) (𝓝 (Ret p c z)) :=
      ((cont_Ret hA z).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
        hle
    exact le_of_tendsto h1.norm (hmem.mono fun c' h => (h.2.2.2.1 z hz).le)
  · obtain ⟨⟨ψ, φ, -, hφ, -⟩, -⟩ := X.E.ql _ X.h₀W
    refine
      linked_closure hφ hadm.mem_Xp hA X.zeroQ (hql.subset hzp) (fun i hi => hadm.mark hi)
        ?_
    refine Frequently.filter_mono (Eventually.frequently ?_) hle
    filter_upwards [hmem] with c' h
    refine ⟨h.2.2.2.2.2.2, fun i hi h' => ?_⟩
    have hT0 : (0 : ℂ) ∈ X.T :=
      interior_subset (X.E.trap _ X.h₀W (subset_closure (X.E.ql _ X.h₀W).zero_mem))
    have := (h.2.2.2.2.2.1 i hi 0 hT0).2
    rw [zero_div] at this
    exact this (subset_closure h')

/-- "Limits in a chart", [Jas26a, Section 8.4], for one parameter. -/
lemma mem_OO {p : ℕ} (hp : 1 ≤ p) {a c : ℂ} {E V : Set ℂ} (h : Adm p c E V)
    (hl : Linked p c V a) (hc : ‖c‖ < 4) (hA : A p c ≠ 0)
    (hUp : closure X.Up ⊆ pre (A p c)⁻¹ E) (hn : ‖hR p X.U c - X.h₀‖ < X.r)
    (hL : ∀ z ∈ closure X.Up, ‖Ret p c z‖ < L / 2) : c ∈ OO X L p a :=
  by
  have hE : ∀ z ∈ closure X.Up, z / A p c ∈ E := fun z hz => by
    have := hUp hz
    rw [div_eq_inv_mul]; exact this
  have hQ : ∀ z ∈ closure X.Q, z / A p c ∈ E := fun z hz => hE z (X.UUp' (X.E.subQ hz))
  have hEV := h.ql.subset
  have hz : (f c)^[p] 0 ∈ pre (A p c) X.Q :=
    by
    have h1 := (X.nz _ (mem_closedBall_iff_norm.2 hn.le)).2
    have h2 := X.E.cs_sub (X.ballW (mem_closedBall_iff_norm.2 hn.le)) h1
    rw [fn_hR hp X.E.bdd hA (subset_closure X.zeroU), Ret_apply, zero_div] at h2
    exact h2
  have hQE : ∀ z ∈ pre (A p c) X.Q, z ∈ E := fun z hz => by
    have := hQ _ (subset_closure hz); rwa [mul_div_cancel_left₀ _ hA] at this
  refine
    ⟨hA, hc, hn, hL, fun z hz => mem_ball_zero_iff.1 (h.sub (hEV (hQ z hz))),
      fun i hi z hz => ⟨?_, fun h' => ?_⟩, ?_⟩
  · exact
      mem_ball_zero_iff.1
        (h.im i hi (mem_image_of_mem _ (hQ z (subset_closure (X.E.subT hz)))))
  · have h1 := hQ _ h'
    rw [mul_div_cancel_left₀ _ hA] at h1
    exact
      disjoint_left.1 (h.disjV i hi)
        (mem_image_of_mem _ (hQ z (subset_closure (X.E.subT hz)))) (hEV h1)
  · -- the class of `Q / A` is the class of `V`
    obtain ⟨γ, g1, g2, g3, g4⟩ := hl
    obtain ⟨⟨ψ, φ, -, hφ, -⟩, -⟩ := X.E.ql _ X.h₀W
    have hφ' := Unif.sc hA hφ
    have hpc : IsPathConnected (pre (A p c) X.Q) :=
      by
      rw [← hφ'.image]
      exact
        ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, mem_ball_self one_pos⟩).image'
          hφ'.diff.continuousOn
    obtain ⟨γ', hγ'⟩ := hpc.joinedIn 0 (by simpa [pre] using X.zeroQ) _ hz
    obtain ⟨⟨-, φ₁, -, hφ₁, -⟩, -⟩ := h.ql
    exact
      ⟨γ'.toContinuousMap, hγ', γ'.source, γ'.target,
        (link_disk hφ₁ h.mem_Xp (fun i hi => h.mark hi) (γ := γ'.toContinuousMap)
              (γ' := γ) (fun t => hEV (hQE _ (hγ' t))) g1 γ'.source γ'.target g2 g3).trans
          g4⟩

end

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-! ## The inputs that concern the copies -/

/-- The point `τ(y)` of the copy `w ++ [i]`, its period, its center. -/
def pt (T : TuningData) (w : List T.P) (i : T.P) (y : M) : ℂ := (T.comp (w ++ [i]) y : M)
/-- The period of the tuning word obtained by appending one letter. -/
def per (T : TuningData) (w : List T.P) (i : T.P) : ℕ := T.wordPeriod (w ++ [i])
/-- The center of the tuning word obtained by appending one letter. -/
def cen (T : TuningData) (w : List T.P) (i : T.P) : ℂ := T.comp (w ++ [i]) ⟨0, zero_mem_M⟩

/--
**[Jas26a, Proposition 6.1]**, applied to `f_c` for `c` in a primitive copy (case (a) of [Jas26a,
Section 8.1]). NEW. The
statement contains that the restriction has class `y` when `c = τ(y)` and that it is the first
return of its own small
filled Julia set; that part is ACCEPTED (definition of the tuning map, [McM94, Theorem 7.1]).
-/
def Prop61 (T : TuningData) (b D θ : ℝ) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ y : M,
        ∃ E V,
          Adm (per T w i) (pt T w i y) E V ∧
            Cls y ((f (pt T w i y))^[per T w i]) E ∧
              Bd b D θ ((f (pt T w i y))^[per T w i] 0)
                (Kf ((f (pt T w i y))^[per T w i]) E) E V

/-- **[Jas26a, Proposition 7.4]** with the bounds of Proposition 6.1 for the new pair. NEW. `g :
S' → S` is the
quadratic-like restriction of the limit; `N` is the neighborhood `𝒩` of its filled Julia set. That
the critical point of `g`
is `0` is proved in the paper from the other hypotheses; here it is part of `QL`, which makes the
statement weaker. -/
def Prop74 (T : TuningData) (b D θ : ℝ) : Prop :=
  ∀ (w : ℕ → List T.P) (i : ℕ → T.P), (∀ n, ¬ T.satellite (i n)) → ∀ (c : ℕ → ℂ) (E V : ℕ → Set ℂ),
    (∀ n, ‖c n‖ < 4) → (∀ n, Adm (per T (w n) (i n)) (c n) (E n) (V n)) →
    (∀ n, Linked (per T (w n) (i n)) (c n) (V n) (cen T (w n) (i n))) →
    (∀ n, (f (c n))^[per T (w n) (i n)] 0 ≠ 0) →
    ∀ (g : ℂ → ℂ) (S' S N : Set ℂ), QL g S' S → 0 ∈ Kf g S' → IsConnected (Kf g S') → g 0 =
        1 → IsOpen N → Kf g S' ⊆ N →
    (∀ n, ∀ ζ ∈ N, (f (c n))^[per T (w n) (i n)] 0 * ζ ∈ E n) →
    TendstoUniformlyOn (fun n ζ => (f (c n))^[per T (w n) (i n)] ((f (c n))^[per T (w n) (i n)]
        0 * ζ) /
      (f (c n))^[per T (w n) (i n)] 0) g atTop N →
    ∀ᶠ n in atTop, ∃ E' V', Adm (per T (w n) (i n)) (c n) E' V' ∧
      Bd b D θ ((f (c n))^[per T (w n) (i n)] 0) ((fun ζ => (f (c n))^[per T (w n) (i n)] 0 * ζ)
          '' Kf g S') E' V' ∧
      Linked (per T (w n) (i n)) (c n) V' (cen T (w n) (i n))

/--
**[Jas26a, Lemma 7.1]**: the component of `𝒞_p` that contains the constant class at one center
contains no constant class
at another parameter. NEW, PROVED (`Prim.lemma71`). -/
def Lemma71 : Prop :=
  ∀ p,
    3 ≤ p →
      ∀ a a' : ℂ,
        JoinedIn (Cp p) (a, ContinuousMap.const _ 0) (a', ContinuousMap.const _ 0) → a = a'

/-- **[Jas26a, Lemma 7.2]**: for `c` in a primitive copy, the class of the paths in a disk about
the small filled Julia set
that misses `z_1, …, z_{p-1}` lies in the component of the constant class at the center. NEW. The
disk is the target `V` of a
return `f_c^p : E → V` of an admissible pair with non-escaping critical point; its filled Julia
set is the small one by
[McM94, Theorem 7.1]. -/
def Lemma72 (T : TuningData) : Prop :=
  ∀ w i, ¬ T.satellite i → ∀ (y : M) (E V : Set ℂ), Adm (per T w i) (pt T w i y) E V →
    0 ∈ Kf ((f (pt T w i y))^[per T w i]) E → Linked (per T w i) (pt T w i y) V (cen T w i)

/-- A parameter `c` with an admissible pair whose return has class `y` is the point `τ'(y)` of a
primitive copy of
period `p`. PROVED where used (`Primitive.renormCopy`): [Lyu99, Sections 5.1, 5.2], [DL26, 2.2.4],
[McM94, Theorem 7.1]; primitive because the small filled
Julia sets are disjoint ([Jas26a, Remark 5.2]); that part is proved in `MLC/RenormCopy.lean`. -/
def RenormCopy (T : TuningData) : Prop :=
  ∀ (p : ℕ) (c : ℂ) (E V : Set ℂ) (y : M), 3 ≤ p → Adm p c E V → Cls y ((f c)^[p]) E →
    ∃ w i, ¬ T.satellite i ∧ per T w i = p ∧ c = pt T w i y

/-- **[Lyu99, Theorem 4.11 and Lemma 5.3]**: the quadratic family is transverse to the hybrid
classes and renormalization
is transversally nonsingular, at every point of a primitive copy, its root included. So the curve
`c ↦ R_c` is transverse at
`x = τ(y)` to the class of `R_x`, on every sufficiently small slice: a GIVEN equation of the
class, on a slice `B(U)` with
`U` close to the filled Julia set (`closure U ⊆ N₀`), has a nonzero derivative along the curve.
The existence of such an equation
is not asserted; it comes from `Lyu417`. ACCEPTED. -/
def Transverse (T : TuningData) : Prop :=
  ∀ w i, ¬ T.satellite i → ∀ (y : M) (E V : Set ℂ), Adm (per T w i) (pt T w i y) E V →
    Cls y ((f (pt T w i y))^[per T w i]) E → A (per T w i) (pt T w i y) ≠ 0 →
    ∃ N₀ : Set ℂ, IsOpen N₀ ∧
      Kf (Ret (per T w i) (pt T w i y)) (pre (A (per T w i) (pt T w i y))⁻¹ E) ⊆ N₀ ∧
      ∀ (U Q Tc : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ), Eqn y U Q Tc W Ψ → hR (per T w i)
          U (pt T w i y) ∈ W →
        closure U ⊆ N₀ ∩ pre (A (per T w i) (pt T w i y))⁻¹ E →
        deriv (fun c => Ψ (hR (per T w i) U c)) (pt T w i y) ≠ 0

/--
The inputs of [Jas26a, Section 8] that do not come from Sections 6 and 7, in the form used inside
this file. All are
ACCEPTED except `lyu417`, which is proved in `MLC.HybridLeaf`. The final form is `Lit8` there.
-/
structure Lit8' (T : TuningData) : Prop where
  lyu417 : Lyu417
  lyu413 : Lyu413
  mcm511 : McM511
  renorm : RenormCopy T
  trans : Transverse T
  /--
  the only center of period two is `-1`, the center of a satellite copy ([Jas26a, Section 5.1])
  -/
  period : ∀ i, ¬T.satellite i → 3 ≤ T.period i

/-- NEW inputs of [Jas26a, Section 8]: statements of Sections 6 and 7.
PROVED where used (`Primitive.new8`); the labels give the origin. -/
structure New8 (T : TuningData) (b D θ : ℝ) : Prop where
  prop61 : Prop61 T b D θ
  prop74 : Prop74 T b D θ
  lemma71 : Lemma71
  lemma72 : Lemma72 T

lemma Lit8'.three_le {T : TuningData} (A8 : Lit8' T) {w : List T.P} {i : T.P}
    (hi : ¬T.satellite i) : 3 ≤ per T w i :=
  by
  have h1 := A8.period i hi
  have h2 := T.one_le_wordPeriod w
  have h3 : per T w i = T.wordPeriod w * T.period i := by simp [per, TuningData.wordPeriod]
  rw [h3]; nlinarith

/-! ## Montel -/

lemma tendsto_fn {U : Set ℂ} {ι : Type*} {l : Filter ι} {h : ι → Tan U} {k : Tan U}
    (hl : Tendsto h l (𝓝 k)) {z : ℂ} (hz : z ∈ closure U) :
    Tendsto (fun n => fn (h n) z) l (𝓝 (fn k z)) :=
  by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => fn_sub_le (h n) k hz) hl

/--
Maps bounded on a neighborhood of the closure of `U` have a subsequence that converges in the slice.
-/
lemma montel {U Up : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    (hUp : IsOpen Up) (hUU : closure U ⊆ Up) {g : ℕ → ℂ → ℂ} {B : ℝ}
    (hg : ∀ n, DifferentiableOn ℂ (g n) Up) (hB : ∀ n, ∀ z ∈ Up, ‖g n z‖ ≤ B)
    {h : ℕ → Tan U} (hh : ∀ n, ∀ z ∈ closure U, fn (h n) z = g n z) :
    ∃ (k : Tan U) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 k) :=
  by
  have hc : IsCompact (closure U) := hb.isCompact_closure
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hval : ∀ n (z : closure U), (h n).val z = g n z - (z : ℂ) ^ 2 := fun n z => by
    have := hh n z z.property; rw [fn_of (h n) z.property] at this; rw [← this,
        add_sub_cancel_right]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 (hUU (subset_closure h0)))
  have hnorm : ∀ n (z : closure U), ‖(h n).val z‖ ≤ B + R ^ 2 := fun n z =>
    by
    have hz : ‖(z : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 (hR z.property)
    rw [hval]
    refine (norm_sub_le _ _).trans (add_le_add (hB n _ (hUU z.property)) ?_)
    rw [norm_pow]; gcongr
  have heq : Equicontinuous ((↑) : (range fun n => (h n).val) → closure U → ℂ) :=
    by
    intro z
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUp _ (hUU z.property)
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    have h1 :
      Tendsto
        (fun w : closure U => 2 * B / ε * dist (w : ℂ) z + dist ((w : ℂ) ^ 2) ((z : ℂ) ^ 2))
        (𝓝 z) (𝓝 (2 * B / ε * dist (z : ℂ) z + dist ((z : ℂ) ^ 2) ((z : ℂ) ^ 2))) :=
      by
      refine Continuous.tendsto ?_ z
      fun_prop
    rw [dist_self, dist_self, mul_zero, add_zero] at h1
    filter_upwards [h1.eventually_lt_const hη,
      continuous_subtypeVal.continuousAt.eventually_mem (ball_mem_nhds (z : ℂ) hε)] with w
      h2 h3
    rintro ⟨_, n, rfl⟩
    change dist ((h n).val z) ((h n).val w) < η
    have h4 :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * B) ((hg n).mono hεU)
        (fun u hu => by
          rw [mem_closedBall, dist_eq_norm]
          refine (norm_sub_le _ _).trans ?_
          have := hB n u (hεU hu); have := hB n z (hUU z.property); linarith)
        h3
    rw [dist_comm, hval, hval]
    refine lt_of_le_of_lt ?_ h2
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add h4 le_rfl)
  have hcomp :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (B + R ^ 2))
      (isCompact_closedBall _ _) (range fun n => (h n).val)
      (by rintro _ z ⟨n, rfl⟩; exact mem_closedBall_zero_iff.2 (hnorm n z)) heq
  obtain ⟨k, -, φ, hφ, hk⟩ :=
    hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let F : ℂ → ℂ := fun z => open Classical in if hz : z ∈ closure U then k ⟨z, hz⟩ else 0
  have hF : ∀ z : closure U, k z = F z := fun z => by simp only [F, dite_eq_left z.property]
  let Fn : ℕ → ℂ → ℂ := fun n z => g (φ n) z - z ^ 2
  have huni : TendstoUniformlyOn Fn F atTop (closure U) :=
    by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hk ε hε] with n hn z hz
    have h5 :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := (h (φ n)).val) (g := k)
            ⟨z, hz⟩).trans_lt
        hn
    rw [hval, hF] at h5
    rw [dist_comm]; exact h5
  have hFnd : ∀ n, DifferentiableOn ℂ (Fn n) U := fun n =>
    ((hg _).mono (subset_closure.trans hUU)).sub (differentiable_pow 2).differentiableOn
  have hFd : DifferentiableOn ℂ F U :=
    (huni.mono subset_closure).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hFnd) hU
  have hFc : ContinuousOn F (closure U) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (map_continuous k).congr fun z => hF z
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hO : (fun z => F z - F 0) =O[𝓝 0] fun z : ℂ => z ^ 3 :=
    by
    refine IsBigO.of_bound (2 * (B + R ^ 2) / ρ ^ 3) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    have h6 : ∀ n, ‖Fn n z - Fn n 0‖ ≤ 2 * (B + R ^ 2) / ρ ^ 3 * ‖z ^ 3‖ :=
      by
      intro n
      have hFnv : ∀ w (hw : w ∈ closure U), Fn n w = (h (φ n)).val ⟨w, hw⟩ := fun w hw =>
        (hval _ ⟨w, hw⟩).symm
      have h7 : (fun w => Fn n w - Fn n 0) =O[𝓝 0] fun w : ℂ => w ^ 3 :=
        by
        obtain ⟨F', k1, k2, k3⟩ := (h (φ n)).property
        refine EventuallyEq.trans_isBigO ?_ k3
        filter_upwards [hU.mem_nhds h0] with w hw
        rw [hFnv w (subset_closure hw), hFnv 0 (subset_closure h0), k2, k2]
      have h8 : (Fn n · - Fn n 0) =o[𝓝 0] fun w : ℂ => ‖w - 0‖ ^ 2 :=
        by
        have := h7.trans_isLittleO (isLittleO_pow_pow (by norm_num : 2 < 3) (𝕜 := ℂ))
        simpa using this.norm_right
      have h9 :=
        Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := 2 * (B + R ^ 2))
          ((hFnd n).mono hρU)
          (fun w hw =>
            by
            rw [mem_closedBall, dist_eq_norm, hFnv w (subset_closure (hρU hw)),
              hFnv 0 (subset_closure h0)]
            refine (norm_sub_le _ _).trans ?_
            have := hnorm (φ n) ⟨w, subset_closure (hρU hw)⟩
            have := hnorm (φ n) ⟨0, subset_closure h0⟩
            linarith)
          h8 hz
      rw [dist_eq_norm, dist_zero_right] at h9
      refine h9.trans (le_of_eq ?_)
      rw [norm_pow, div_pow]; ring
    have h7 :=
      ((huni.tendsto_at (subset_closure (hρU hz))).sub
          (huni.tendsto_at (subset_closure h0))).norm
    exact le_of_tendsto h7 (Eventually.of_forall h6)
  refine ⟨⟨k, F, ⟨hFd, hFc⟩, hF, hO⟩, φ, hφ, ?_⟩
  exact tendsto_subtype_rng.2 hk

end

section
open Set Filter Topology Metric Asymptotics Polynomial
open scoped Pointwise

lemma thick_conn {K : Set ℂ} (hK : IsPreconnected K) (ε : ℝ) : IsPreconnected (thickening ε K) := by
  have : thickening ε K = (fun q : ℂ × ℂ => q.1 + q.2) '' (K ×ˢ ball 0 ε) := by
    ext z
    rw [mem_thickening_iff]
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨(k, z - k), ⟨hk, by rwa [mem_ball_zero_iff, ← dist_eq_norm]⟩, by simp⟩
    · rintro ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
      exact ⟨k, hk, by simpa [dist_eq_norm] using hv⟩
  rw [this]
  exact (hK.prod (convex_ball _ _).isPreconnected).image _ (by fun_prop)

/-- The constants of (8.2). -/
noncomputable abbrev BoxD (b D θ : ℝ) : Set Co := Box (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ

/--
`s` represents an admissible pair for `c`, in the component of the constant class at `a`. -/
def Rep (p : ℕ) (c a : ℂ) (s : Co) : Prop :=
  ∃ E V,
    Adm p c E V ∧
      Linked p c V a ∧ A p c ≠ 0 ∧ src s = pre (A p c)⁻¹ E ∧ EqOn (G s) (Ret p c) (src s)

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/-! ## Taylor coefficients -/

/-- Taylor coefficient of a point of the slice. -/
noncomputable def tc {U : Set ℂ} (h : Tan U) (k : ℕ) : ℂ := iteratedDeriv k (fn h) 0 / k.factorial

lemma tc_sub_le {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ) (hρU : closedBall 0 ρ ⊆ U)
    (h h' : Tan U) (k : ℕ) : ‖tc h k - tc h' k‖ ≤ ‖h - h'‖ / ρ ^ k :=
  by
  have h0U : (0 : ℂ) ∈ U := hρU (mem_closedBall_self hρ.le)
  have hd : ∀ h : Tan U, ContDiffAt ℂ k (fn h) 0 := fun h =>
    ((fn_diff h).1.analyticAt (hU.mem_nhds h0U)).contDiffAt
  have h1 : tc h k - tc h' k = iteratedDeriv k (fn h - fn h') 0 / k.factorial := by
    rw [tc, tc, iteratedDeriv_sub (hd h) (hd h'), sub_div]
  have h2 :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (C :=
      ‖h - h'‖) (f := fn h - fn h') k hρ
      (((fn_diff h).1.sub (fn_diff h').1).mono
          (closure_ball (0 : ℂ) hρ.ne' ▸ hρU)).diffContOnCl
      fun z hz => fn_sub_le h h' (subset_closure (hρU (sphere_subset_closedBall hz)))
  have h3 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [h1, norm_div, Complex.norm_natCast, div_le_iff₀ h3]
  exact h2.trans (le_of_eq (by ring))

lemma tc_hR {p : ℕ} (hp : 1 ≤ p) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h0 : (0 : ℂ) ∈ U) {c : ℂ} (hA : A p c ≠ 0) (k : ℕ) : tc (hR p U c) k = rc p k c :=
  by
  have h1 : fn (hR p U c) =ᶠ[𝓝 0] fun z => (RP p c).eval z :=
    by
    filter_upwards [hU.mem_nhds h0] with z hz
    rw [fn_hR hp hb hA (subset_closure hz), eval_RP]
  have h2 :
    iteratedDeriv k (fun z => (RP p c).eval z) 0 = (derivative^[k] (RP p c)).eval 0 :=
    by
    rw [iteratedDeriv_eq_iterate]
    have :
      ∀ (k : ℕ) (P : ℂ[X]),
        deriv^[k] (fun z => P.eval z) = fun z => (derivative^[k] P).eval z :=
      by
      intro k
      induction k with
      | zero => intro P; rfl
      | succ k ih =>
        intro P
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        congr 1; funext z; exact P.deriv
    rw [this]
  have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [tc, h1.iteratedDeriv_eq, h2, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_RP, mul_div_cancel_left₀ _ h3]

lemma tc_bound {p : ℕ} (hp : 1 ≤ p) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρU : closedBall 0 ρ ⊆ U) {c : ℂ} (hA : A p c ≠ 0) {B : ℝ}
    (hB : ∀ z ∈ U, ‖Ret p c z‖ ≤ B) (k : ℕ) : ‖rc p k c‖ ≤ B / ρ ^ k :=
  by
  have h0U : (0 : ℂ) ∈ U := hρU (mem_closedBall_self hρ.le)
  rw [← tc_hR hp hU hb h0U hA, tc, norm_div, Complex.norm_natCast]
  have h2 :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (C := B) (f :=
      fn (hR p U c)) k hρ
      ((fn_diff _).1.mono (closure_ball (0 : ℂ) hρ.ne' ▸ hρU)).diffContOnCl fun z hz =>
      by
      have hz' := hρU (sphere_subset_closedBall hz)
      rw [fn_hR hp hb hA (subset_closure hz')]; exact hB z hz'
  have h3 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ h3]
  exact h2.trans (le_of_eq (by ring))

/-- Two points of the slice with the same Taylor coefficients agree. -/
lemma eq_of_tc {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) {h h' : Tan U}
    (he : ∀ k, tc h k = tc h' k) : h = h' := by
  have ha : ∀ h : Tan U, AnalyticOnNhd ℂ (fn h) U := fun h => (fn_diff h).1.analyticOnNhd hU
  have hd : ∀ k, iteratedDeriv k (fn h) 0 = iteratedDeriv k (fn h') 0 := fun k => by
    have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have := he k
    rwa [tc, tc, div_left_inj₀ h3] at this
  have h1 : fn h =ᶠ[𝓝 0] fn h' := by
    have e1 := (ha h 0 h0).hasFPowerSeriesAt
    have e2 := (ha h' 0 h0).hasFPowerSeriesAt
    have : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n (fn h) 0 / n.factorial) =
        FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n (fn h') 0 / n.factorial) := by
      congr 1; funext n; rw [hd]
    rw [this] at e1
    have h4 := e1.sub e2
    rw [sub_self] at h4
    filter_upwards [h4.eventually_eq_zero] with z hz using sub_eq_zero.1 hz
  have h2 := (ha h).eqOn_of_preconnected_of_eventuallyEq (ha h') hc h0 h1
  have h3 : EqOn (fn h) (fn h') (closure U) :=
    h2.of_subset_closure (fn_diff h).2 (fn_diff h').2 subset_closure subset_rfl
  have h4 : ‖h - h'‖ ≤ 0 := tan_dist_le le_rfl fun z hz => by rw [h3 hz, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

/-! ## Limits of pairs -/

lemma tendsto_G_seq {M' δ θ : ℝ} (hδ : 0 < δ) {S : ℕ → Co} {s : Co} (hs : s ∈ Box M' δ θ)
    (hSl : Tendsto S atTop (𝓝[Box M' δ θ] s)) {x : ℕ → ℂ} {z : ℂ} (hz : z ∈ src s)
    (hx : Tendsto x atTop (𝓝 z)) : Tendsto (fun n => G (S n) (x n)) atTop (𝓝 (G s z)) :=
  by
  have h1 : Tendsto (fun n => (S n, x n)) atTop (𝓝[Box M' δ θ] s ×ˢ 𝓝 z) := hSl.prodMk hx
  have h2 := tendsto_G hδ hs hz
  generalize G = H at h2 ⊢
  exact h2.comp h1

/-- **[Jas26a, Lemma 8.1]**, second part: classes pass to the limit in the compact set of pairs. -/
lemma limclass (L3 : Lyu413) {M' δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) {S : ℕ → Co} {s : Co}
    (hS : ∀ n, S n ∈ Box M' δ θ)
    (hs : s ∈ Box M' δ θ) (hlim : Tendsto S atTop (𝓝 s)) {y : ℕ → M} {y₀ : M} (hy : Tendsto y
        atTop (𝓝 y₀))
    (hc : ∀ n, Cls (y n) (G (S n)) (src (S n))) : Cls y₀ (G s) (src s) := by
  have hSl : Tendsto S atTop (𝓝[Box M' δ θ] s) := tendsto_nhdsWithin_iff.2 ⟨hlim,
      Eventually.of_forall hS⟩
  have hθ' : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hθ
  -- non-escaping points of `G (S n)` are well inside the source
  have hin : ∀ n, ∀ z ∈ Kf (G (S n)) (src (S n)), ∃ t ∈ closedBall (0 : ℂ) (Real.sqrt θ),
      ev (S n).1 t = z := by
    intro n z hz
    obtain ⟨t, ht, rfl⟩ := Kf_subset hz
    have h1 := Kf_subset (Kf_maps hz)
    rw [G_ev (hS n) ht] at h1
    obtain ⟨u, hu, hue⟩ := src_subset (hS n) h1
    have hu' : ‖u‖ ≤ θ := mem_closedBall_zero_iff.1 hu
    have h2 : u = t ^ 2 := (hS n).2.2.2.2.2.1 (mem_ball_zero_iff.2 (hu'.trans_lt hθ))
        (sq_mem_ball ht) hue
    refine ⟨t, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), rfl⟩
    rw [← norm_pow, ← h2]; exact hu'
  have horb : ∀ k, (G s)^[k] 0 ∈ src s ∧ Tendsto (fun n => (G (S n))^[k] 0) atTop (𝓝 ((G s)^[k]
      0)) := by
    intro k
    induction k with
    | zero => exact ⟨zero_mem_src hs, tendsto_const_nhds⟩
    | succ k ih =>
      have h1 : Tendsto (fun n => (G (S n))^[k + 1] 0) atTop (𝓝 ((G s)^[k + 1] 0)) := by
        simp only [Function.iterate_succ_apply']
        exact tendsto_G_seq hδ hs hSl ih.1 ih.2
      refine ⟨?_, h1⟩
      have h2 : ∀ n, ∃ t ∈ closedBall (0 : ℂ) (Real.sqrt θ), ev (S n).1 t = (G (S n))^[k + 1] 0 :=
          fun n => by
        refine hin n _ ?_
        have : ∀ m, (G (S n))^[m] 0 ∈ Kf (G (S n)) (src (S n)) := fun m => by
          induction m with
          | zero => exact (hc n).1
          | succ m ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
        exact this _
      choose t ht hte using h2
      obtain ⟨t₀, ht₀, φ, hφ, htl⟩ := (isCompact_closedBall (0 : ℂ) (Real.sqrt θ)).tendsto_subseq ht
      have ht1 : ‖t₀‖ < 1 := (mem_closedBall_zero_iff.1 ht₀).trans_lt hθ'
      have h3 : Tendsto (fun n => ev (S (φ n)).1 (t (φ n))) atTop (𝓝 (ev s.1 t₀)) := by
        refine ev_tendsto (M := M') (Eventually.of_forall fun n m => ((hS _).1 m).1) (fun m => ?_)
            htl ht1
        have h4 : Continuous fun s : Co => s.1 m := (continuous_apply m).comp continuous_fst
        exact (h4.tendsto s).comp (hlim.comp hφ.tendsto_atTop)
      have h5 := tendsto_nhds_unique (h3.congr fun n => hte _) (h1.comp hφ.tendsto_atTop)
      rw [← h5]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 ht1)
  refine L3 y y₀ (fun n => G (S n)) (G s) (fun n => src (S n)) (fun n => tgt (S n)) (src s)
      (tgt s) hy
    (fun n => ql_G hθ (hS n)) (fun n => nrm_G hδ (hS n)) hc (ql_G hθ hs) (nrm_G hδ hs)
        (fun k => (horb k).1)
    fun C hC hCc => ⟨?_, ?_⟩
  · exact (hSl.eventually (near_compact hδ hs hCc hC one_pos)).mono fun n h => h.1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hSl.eventually (near_compact hδ hs hCc hC hε)] with n hn z hz
    rw [dist_comm, dist_eq_norm]; exact hn.2 z hz

/-- The set of pairs of class `y` is compact. -/
lemma compact_cls (L3 : Lyu413) {M' δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) (y : M) :
    IsCompact {s | s ∈ Box M' δ θ ∧ Cls y (G s) (src s)} :=
  by
  refine
    (box_compact (M := M') hδ hθ).of_isClosed_subset (IsSeqClosed.isClosed ?_) fun s hs =>
      hs.1
  intro S s hS hlim
  have hs :=
    (box_closed (M := M') hδ hθ).mem_of_tendsto hlim
      (Eventually.of_forall fun n => (hS n).1)
  exact
    ⟨hs, limclass L3 hδ hθ (fun n => (hS n).1) hs hlim tendsto_const_nhds fun n => (hS n).2⟩

section
variable {T : TuningData} {b D θ L : ℝ} {y : M}

/--
**"Limits in a chart", [Jas26a, Section 8.4]**: if representatives converge to `s`, and `s` is
close to the center of the
chart, then the parameters lie in the open set of the chart and the returns converge in the slice.
-/
lemma catch_limit (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {ε : ℝ} (hεr : ε ≤ X.r) {p : ℕ → ℕ}
    (hp : ∀ n, 1 ≤ p n) {c a : ℕ → ℂ} (hc : ∀ n, ‖c n‖ < 4) {S : ℕ → Co} {s : Co}
    (hS : ∀ n, S n ∈ BoxD b D θ) (hs : s ∈ BoxD b D θ) (hlim : Tendsto S atTop (𝓝 s))
    (hRep : ∀ n, Rep (p n) (c n) (a n) (S n)) (h1 : closure X.Up ⊆ src s) {ε' : ℝ}
    (hε' : ε' < ε) (h2 : ∀ z ∈ closure X.U, ‖G s z - fn X.h₀ z‖ ≤ ε') (hε0 : 0 ≤ ε') :
    ∃ g : Tan X.U,
      g ∈ closedBall X.h₀ X.r ∧
        (∀ z ∈ closure X.U, fn g z = G s z) ∧
          Tendsto (fun n => hR (p n) X.U (c n)) atTop (𝓝 g) ∧
            ∀ᶠ n in atTop, c n ∈ OO X L (p n) (a n) ∧ ‖hR (p n) X.U (c n) - X.h₀‖ < ε :=
  by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  have hSl : Tendsto S atTop (𝓝[BoxD b D θ] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hS⟩
  have hUs : closure X.U ⊆ src s := (X.UUp.trans subset_closure).trans h1
  have hso := (ql_G hθ hs).isOpen
  obtain ⟨g₀, hg₀⟩ :=
    exists_tan (U := X.U) X.E.bdd (F := fun z => G s z - z ^ 2)
      (((G_diff hs).mono hUs).diffContOnCl.sub (differentiable_pow 2).diffContOnCl)
      (by
        refine (nrm_G hδ hs).congr_left fun z => ?_
        ring)
  have hg : ∀ z ∈ closure X.U, fn g₀ z = G s z := fun z hz => by
    rw [fn_of _ hz, hg₀ ⟨z, hz⟩]; ring
  have hgn : ‖g₀ - X.h₀‖ ≤ ε' := tan_dist_le hε0 fun z hz => by rw [hg z hz]; exact h2 z hz
  have hfn :
    ∀ n,
      closure X.Up ⊆ src (S n) → ∀ z ∈ closure X.U, fn (hR (p n) X.U (c n)) z = G (S n) z :=
    by
    intro n hn z hz
    obtain ⟨-, -, -, -, hA, -, h5⟩ := hRep n
    rw [fn_hR (hp n) X.E.bdd hA hz, h5 (hn (subset_closure (X.UUp hz)))]
  have hl : Tendsto (fun n => hR (p n) X.U (c n)) atTop (𝓝 g₀) :=
    by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hSl.eventually (near_compact hδ hs X.compUp h1 (half_pos hη))] with n hn
    rw [dist_eq_norm]
    refine (tan_dist_le (half_pos hη).le fun z hz => ?_).trans_lt (half_lt_self hη)
    rw [hfn n hn.1 z hz, hg z hz]; exact (hn.2 z (subset_closure (X.UUp hz))).le
  refine ⟨g₀, mem_closedBall_iff_norm.2 (hgn.trans (hε'.le.trans hεr)), hg, hl, ?_⟩
  have h6 : ∀ᶠ n in atTop, ‖hR (p n) X.U (c n) - X.h₀‖ < ε :=
    (hl.sub_const _).norm.eventually_lt_const (hgn.trans_lt hε')
  filter_upwards [h6, hSl.eventually (near_compact hδ hs X.compUp h1 one_pos)] with n h7 h8
  refine ⟨?_, h7⟩
  obtain ⟨E, V, h9, h10, hA, h11, h12⟩ := hRep n
  refine mem_OO X (hp n) h9 h10 (hc n) hA (h11 ▸ h8.1) (h7.trans_le hεr) fun z hz => ?_
  rw [← h12 (h8.1 hz)]
  exact (G_norm_le (hS n) (h8.1 hz)).trans_lt (by linarith)

/-! ## Lemma 8.4 -/

lemma word_eq {w w' : List T.P} {i i' : T.P} (hp : per T w i = per T w' i')
    (hc : cen T w i = cen T w' i') : w ++ [i] = w' ++ [i'] :=
  by
  have key : ∀ {v v' : List T.P}, T.wordPeriod v = T.wordPeriod v' → v <+: v' → v = v' :=
    by
    rintro v _ h ⟨t, rfl⟩
    cases t with
    | nil => simp
    | cons j t =>
      exfalso
      have h1 :
        T.wordPeriod (v ++ j :: t) = T.wordPeriod v * (T.period j * T.wordPeriod t) := by
        simp [TuningData.wordPeriod]
      have h2 := T.two_le_period j
      have h3 := T.one_le_wordPeriod t
      have h4 := T.one_le_wordPeriod v
      have h5 : 2 ≤ T.period j * T.wordPeriod t := by nlinarith
      rw [h1] at h; nlinarith
  rcases
    T.prefix_or_prefix (v := w ++ [i]) (w := w' ++ [i']) ⟨_, rfl⟩
      ⟨_, (Subtype.ext hc).symm⟩ with
    h | h
  · exact key hp h
  · exact (key hp.symm h).symm

end

end

section
open Set Filter Topology Metric Asymptotics Polynomial

/--
A holomorphic function bounded by a multiple of another one with simple zeros is a continuous
multiple of it.
-/
lemma ratio {F H : ℂ → ℂ} {c : ℂ} {K : ℝ} (hF : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ F z)
    (hH : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ H z) (hb : ∀ᶠ z in 𝓝 c, ‖H z‖ ≤ K * ‖F z‖)
    (h0 : F c = 0 → deriv F c ≠ 0) :
    ∃ q : ℂ → ℂ, ContinuousAt q c ∧ ‖q c‖ ≤ K ∧ ∀ᶠ z in 𝓝 c, H z = q z * F z :=
  by
  by_cases hc : F c = 0
  · have hHc : H c = 0 := by
      have := hb.self_of_nhds
      rw [hc, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    have h1 := h0 hc
    have hFs := hasDerivAt_iff_tendsto_slope.1 hF.self_of_nhds.hasDerivAt
    have hcF : ContinuousAt (dslope F c) c := continuousAt_dslope_same.2 hF.self_of_nhds
    have hcH : ContinuousAt (dslope H c) c := continuousAt_dslope_same.2 hH.self_of_nhds
    have hne : dslope F c c ≠ 0 := by rwa [dslope_same]
    have hq : ContinuousAt (fun z => dslope H c z / dslope F c z) c := hcH.div hcF hne
    have hF0 : ∀ᶠ z in 𝓝 c, dslope F c z ≠ 0 := hcF.eventually_ne hne
    have hFe : ∀ z, F z = (z - c) * dslope F c z := fun z => by
      have := sub_smul_dslope F c z; rw [smul_eq_mul, hc, sub_zero] at this; exact this.symm
    have hHe : ∀ z, H z = (z - c) * dslope H c z := fun z => by
      have := sub_smul_dslope H c z; rw [smul_eq_mul, hHc, sub_zero] at this;
      exact this.symm
    refine ⟨_, hq, ?_, ?_⟩
    · refine
        le_of_tendsto ((hq.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := { c }ᶜ))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb,
        nhdsWithin_le_nhds hF0] with z h2 h3 h4
      have h5 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
      rw [hFe, hHe, norm_mul, norm_mul] at h3
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h4)]
      refine le_of_mul_le_mul_left (h3.trans_eq (by ring)) h5
    · filter_upwards [hF0] with z hz
      rw [hFe, hHe]; field_simp
  · refine
      ⟨fun z => H z / F z, hH.self_of_nhds.continuousAt.div hF.self_of_nhds.continuousAt hc,
        ?_, ?_⟩
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hc)]; exact hb.self_of_nhds
    · filter_upwards [hF.self_of_nhds.continuousAt.eventually_ne hc] with z hz
      rw [div_mul_cancel₀ _ hz]

section
variable {T : TuningData} {b D θ L : ℝ} {y : M}

/-- The scale of the coefficients in a chart with `m` of them. -/
noncomputable def lam (m : ℕ) : ℂ := ((2 * (m + 1) : ℝ) : ℂ)

lemma norm_lam (m : ℕ) : ‖lam m‖ = 2 * (m + 1) := by
  rw [lam, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The limit of the maps `G (S n)` and the limit in the slice agree on the common domain.
-/
lemma agree (hb : 0 < b) (hD : 0 < D) {U : Set ℂ} (hU : Bornology.IsBounded U) {p : ℕ → ℕ}
    (hp : ∀ n, 1 ≤ p n) {c a : ℕ → ℂ} {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ BoxD b D θ)
    (hs : s ∈ BoxD b D θ) (hlim : Tendsto S atTop (𝓝 s))
    (hRep : ∀ n, Rep (p n) (c n) (a n) (S n)) {g : Tan U}
    (hg : Tendsto (fun n => hR (p n) U (c n)) atTop (𝓝 g)) {z : ℂ} (hz : z ∈ closure U)
    (hzs : z ∈ src s) : G s z = fn g z :=
  by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  have hSl : Tendsto S atTop (𝓝[BoxD b D θ] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hS⟩
  refine
    tendsto_nhds_unique (tendsto_G_seq hδ hs hSl hzs tendsto_const_nhds)
      ((tendsto_fn hg hz).congr' ?_)
  filter_upwards [hSl.eventually
      (near_compact hδ hs (isCompact_singleton (x := z)) (singleton_subset_iff.2 hzs)
        one_pos)] with
    n hn
  obtain ⟨-, -, -, -, hA, -, h5⟩ := hRep n
  rw [h5 (hn.1 rfl), fn_hR (hp n) hU hA hz]

lemma Chart.Ψ_zero (M5 : McM511) (hθ : θ < 1)
    (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) : X.Ψ X.h₀ = 0 :=
  (X.E.zero_iff M5 X.h₀W (ql_G hθ X.box) (X.UUp'.trans X.Upsrc) fun z hz =>
        X.center z (subset_closure hz)).2
    X.cls

lemma OO_diff (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {p : ℕ} {c : ℂ}
    (hA : A p c ≠ 0) (hW : hR p X.U c ∈ X.W) :
    ∀ᶠ c' in 𝓝 c, DifferentiableAt ℂ (fun c => X.Ψ (hR p X.U c)) c' :=
  by
  filter_upwards [(continuous_A p).continuousAt.eventually_ne hA,
    (hR_diff p X.U hA).continuousAt.eventually_mem (X.E.openW.mem_nhds hW)] with c' h1 h2
  exact (X.E.an _ h2).differentiableAt.comp c' (hR_diff p X.U h1)

/-- A closed set on which `|P| ≤ L/2` meets a component of `{|P| < L}` in a closed set. -/
lemma closed_inter {P : ℂ → ℂ} {L : ℝ} (hL : 0 < L) {C : Set ℂ} (hC : IsClosed C)
    (hCP : ∀ z ∈ C, ‖P z‖ ≤ L / 2) (x : ℂ) :
    IsClosed (C ∩ connectedComponentIn {c | ‖P c‖ < L} x) :=
  by
  by_cases hx : x ∈ {c | ‖P c‖ < L}
  · refine isClosed_of_closure_subset fun z hz => ?_
    have h1 : z ∈ C := hC.closure_subset_iff.2 inter_subset_left hz
    have h2 : z ∈ closure (connectedComponentIn {c | ‖P c‖ < L} x) :=
      closure_mono inter_subset_right hz
    refine ⟨h1, ?_⟩
    have h3 :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_insert z (connectedComponentIn {c | ‖P c‖ < L} x))
        (insert_subset h2 subset_closure)
    refine
      h3.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx)) ?_
        (mem_insert _ _)
    exact
      insert_subset (show ‖P z‖ < L by linarith [hCP z h1])
        (connectedComponentIn_subset _ _)
  · rw [connectedComponentIn_eq_empty hx, inter_empty]; exact isClosed_empty

end

end

end HC
end MLC

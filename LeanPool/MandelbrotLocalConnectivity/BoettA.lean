/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.RCLike.Sqrt
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.NoTwins
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The Böttcher map of `z² + c` in two variables, I: the functional equation

In the coordinate `s = 1/w` the inverse Böttcher map is `Y(w, c) = w v(1/w, c)`, and `f_c(Y(w)) =
Y(w²)` is the polynomial equation
  `v(s)² = v(s²) - c s²`,  `v(0) = 1`.
* `Sol c r v`: `v` is a holomorphic solution on `|s| < r`;
* `Sol.unique`: solutions are unique;
* `near_an`, `near_sol`: near `s = 0` there is a solution, analytic in `(s, c)` (iteration of the
  square root);
* `Sol.Gr`: `G_c(v(s)/s) = -log |s|`;
* `Sol.extend`, `exists_sol`: the solution extends to `|s| < exp(-G_c(0))`, one square root at a
  time;
* `cont_sqrt`, `an_sqrt`: a square root that is continuous on the rays from `0` is continuous, and
  analytic, in all variables.

The proof is written out in `notes-review/Boettcher-proof.md`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Btt
open MLC.FinOrb

variable {c s : ℂ} {r r' : ℝ} {v v' : ℂ → ℂ}

/-! ## 1. Square roots near `1` -/

lemma sqrt_re (z : ℂ) : 0 ≤ (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _

lemma sqrt_sq' (z : ℂ) : sqrt z ^ 2 = z := by
  rw [sqrt]; exact_mod_cast cpow_nat_inv_pow z two_ne_zero

lemma norm_add_one {q : ℂ} (h : 0 ≤ q.re) : 1 ≤ ‖q + 1‖ := by
  have := (le_abs_self _).trans (abs_re_le_norm (q + 1))
  rw [add_re, one_re] at this; linarith

lemma sqrt_near (x : ℂ) : ‖sqrt (1 + x) - 1‖ ≤ ‖x‖ :=
  by
  have h1 : (sqrt (1 + x) - 1) * (sqrt (1 + x) + 1) = x := by
    linear_combination sqrt_sq' (1 + x)
  calc
    ‖sqrt (1 + x) - 1‖ ≤ ‖sqrt (1 + x) - 1‖ * ‖sqrt (1 + x) + 1‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (norm_add_one (sqrt_re _))
    _ = ‖x‖ := by rw [← norm_mul, h1]

lemma sqrt_lip {x y : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
    ‖sqrt (1 + x) - sqrt (1 + y)‖ ≤ ‖x - y‖ :=
  by
  have h1 : (sqrt (1 + x) - sqrt (1 + y)) * (sqrt (1 + x) + sqrt (1 + y)) = x - y := by
    linear_combination sqrt_sq' (1 + x) - sqrt_sq' (1 + y)
  have h2 : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → 1 / 2 ≤ (sqrt (1 + z)).re := fun z hz =>
    by
    have := (abs_le.1 ((abs_re_le_norm _).trans ((sqrt_near z).trans hz))).1
    rw [sub_re, one_re] at this; linarith
  have h3 : 1 ≤ ‖sqrt (1 + x) + sqrt (1 + y)‖ :=
    by
    have := (le_abs_self _).trans (abs_re_le_norm (sqrt (1 + x) + sqrt (1 + y)))
    rw [add_re] at this; linarith [h2 x hx, h2 y hy]
  calc
    _ ≤ ‖sqrt (1 + x) - sqrt (1 + y)‖ * ‖sqrt (1 + x) + sqrt (1 + y)‖ :=
      le_mul_of_one_le_right (norm_nonneg _) h3
    _ = _ := by rw [← norm_mul, h1]

lemma slit_near {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : 1 + x ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := (abs_le.1 ((abs_re_le_norm x).trans hx)).1
  rw [add_re, one_re]; linarith

/-! ## 2. Solutions, and their uniqueness -/

/-- `v` is a holomorphic solution of `v(s)² = v(s²) - c s²`, `v(0) = 1`, on `|s| < r` -/
structure Sol (c : ℂ) (r : ℝ) (v : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ v (ball 0 r)
  one : v 0 = 1
  eqn : ∀ s : ℂ, ‖s‖ < r → v s ^ 2 = v (s ^ 2) - c * s ^ 2

lemma Sol.mono (h : Sol c r v) (hr : r' ≤ r) : Sol c r' v :=
  ⟨h.hol.mono (ball_subset_ball hr), h.one, fun s hs => h.eqn s (hs.trans_le hr)⟩

lemma Sol.at (h : Sol c r v) (hs : ‖s‖ < r) : AnalyticAt ℂ v s :=
  h.hol.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs))

lemma sq_lt (hs : ‖s‖ < r) (hr : r ≤ 1) : ‖s ^ 2‖ < r := by
  rw [norm_pow]; nlinarith [norm_nonneg s]

lemma eq_ball {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 r))
    (hh : DifferentiableOn ℂ h (ball 0 r)) (hr : 0 < r) (he : ∀ᶠ s in 𝓝 0, g s = h s)
    (hs : ‖s‖ < r) : g s = h s :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen_ball)
    (hh.analyticOnNhd isOpen_ball) (convex_ball 0 r).isPreconnected (mem_ball_self hr) he
    (mem_ball_zero_iff.2 hs)

/-- holomorphic functions on a disk with the same square and the value `1` at `0` agree -/
lemma eq_of_sq {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 r))
    (hh : DifferentiableOn ℂ h (ball 0 r)) (g0 : g 0 = 1) (h0 : h 0 = 1)
    (he : ∀ s : ℂ, ‖s‖ < r → g s ^ 2 = h s ^ 2) (hs : ‖s‖ < r) : g s = h s :=
  by
  have hr : 0 < r := (norm_nonneg s).trans_lt hs
  have hb := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) hr)
  have h5 : ∀ᶠ s in 𝓝 (0 : ℂ), g s + h s ≠ 0 :=
    by
    have c1 : ContinuousAt (fun s => g s + h s) 0 :=
      (hg.analyticAt hb).continuousAt.add (hh.analyticAt hb).continuousAt
    exact c1.eventually_ne (by rw [g0, h0]; norm_num)
  refine eq_ball hg hh hr ?_ hs
  filter_upwards [h5, hb] with s h6 h7
  have h8 : (g s - h s) * (g s + h s) = 0 := by
    linear_combination he s (mem_ball_zero_iff.1 h7)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right h6)

theorem Sol.unique (h : Sol c r v) (h' : Sol c r' v') (hs : ‖s‖ < r) (hs' : ‖s‖ < r') :
    v s = v' s := by
  set ρ := min r r'
  have hρ : 0 < ρ := (norm_nonneg s).trans_lt (lt_min hs hs')
  have k := h.mono (min_le_left r r'); have k' := h'.mono (min_le_right r r')
  have h0 : ‖(0 : ℂ)‖ < ρ := by rwa [norm_zero]
  refine
    eq_ball k.hol k'.hol hρ ?_
      (lt_min hs hs')
        -- near `0` the difference decreases along `s, s², s⁴, …`
  have h1 : Tendsto (fun s => ‖v s - v' s‖) (𝓝 0) (𝓝 0) :=
    by
    have := ((k.at h0).continuousAt.sub (k'.at h0).continuousAt).norm.tendsto
    simpa [h.one, h'.one] using this
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), 1 ≤ ‖v s + v' s‖ :=
    by
    have := ((k.at h0).continuousAt.add (k'.at h0).continuousAt).norm.tendsto
    rw [Pi.add_apply, h.one, h'.one] at this
    exact this.eventually (le_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ (lt_min hρ one_pos))] with s hs
  have hs := mem_ball_zero_iff.1 hs
  have hs1 : ‖s‖ < 1 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hle : ∀ n : ℕ, ‖s ^ 2 ^ n‖ ≤ ‖s‖ := fun n => by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hs1.le (by positivity)
  have h4 : ∀ n : ℕ, ‖v s - v' s‖ ≤ ‖v (s ^ 2 ^ n) - v' (s ^ 2 ^ n)‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      set t := s ^ 2 ^ n
      have ht : ‖t‖ < min δ (min ρ 1) := (hle n).trans_lt hs
      have e1 : (v t - v' t) * (v t + v' t) = v (t ^ 2) - v' (t ^ 2) := by
        linear_combination
          k.eqn t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))) -
            k'.eqn t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [show s ^ 2 ^ (n + 1) = t ^ 2 by rw [pow_succ, pow_mul], ← e1, norm_mul]
      exact
        le_mul_of_one_le_right (norm_nonneg _)
          (h3 t (mem_ball_zero_iff.2 (ht.trans_le (min_le_left _ _))))
  have h5 : Tendsto (fun n : ℕ => s ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (h1.comp h5) h4))

/-- the solution is even -/
lemma Sol.even (h : Sol c r v) (hs : ‖s‖ < r) : v (-s) = v s :=
  by
  refine
    eq_of_sq (g := fun s => v (-s)) (h.hol.comp (by fun_prop) fun s hs => by simpa using hs)
      h.hol (by simp [h.one]) h.one (fun s hs => ?_) hs
  rw [h.eqn (-s) (by rwa [norm_neg]), h.eqn s hs, neg_sq]

/-! ## 3. The solution near `s = 0` -/

/-- the domain of the iteration -/
def Nr : Set (ℂ × ℂ) := {p | ‖p.1‖ * (8 * (1 + ‖p.2‖)) < 1}

lemma Nr_open : IsOpen Nr := isOpen_lt (by fun_prop) continuous_const

lemma Nr_bd {p : ℂ × ℂ} (hp : p ∈ Nr) : ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ * ‖p.1‖ ^ 2 ≤ 1 / 64 := by
  have h : ‖p.1‖ * (8 * (1 + ‖p.2‖)) < 1 := hp
  have a := norm_nonneg p.1; have b := norm_nonneg p.2
  have h1 : ‖p.1‖ < 1 / 8 := by nlinarith [mul_nonneg a b]
  exact ⟨h1, by nlinarith [mul_nonneg a b]⟩

lemma Nr_sq {p : ℂ × ℂ} (hp : p ∈ Nr) : (p.1 ^ 2, p.2) ∈ Nr := by
  have h : ‖p.1‖ * (8 * (1 + ‖p.2‖)) < 1 := hp
  have h1 := (Nr_bd hp).1
  change ‖p.1 ^ 2‖ * (8 * (1 + ‖p.2‖)) < 1
  have h2 : ‖p.1 ^ 2‖ ≤ ‖p.1‖ := by rw [norm_pow]; nlinarith [norm_nonneg p.1]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_lt h

/-- the iteration -/
noncomputable def It : ℕ → ℂ × ℂ → ℂ
  | 0, _ => 1
  | n + 1, p => sqrt (1 + (It n (p.1 ^ 2, p.2) - 1 - p.2 * p.1 ^ 2))

lemma It_near (n : ℕ) :
    ∀ p ∈ Nr,
      ‖It n p - 1‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2) ∧
        ‖It n (p.1 ^ 2, p.2) - 1 - p.2 * p.1 ^ 2‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2) :=
  by
  have key :
    ∀ n,
      (∀ p ∈ Nr, ‖It n p - 1‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2)) →
        ∀ p ∈ Nr, ‖It n (p.1 ^ 2, p.2) - 1 - p.2 * p.1 ^ 2‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2) :=
    fun n ih p hp => by
    have h1 := ih _ (Nr_sq hp)
    have h2 := (Nr_bd hp).1
    simp only at h1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow] at *
    have h3 : ‖p.1‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg p.1]
    have h4 : 0 ≤ ‖p.2‖ * ‖p.1‖ ^ 2 := by positivity
    nlinarith
  have h : ∀ p ∈ Nr, ‖It n p - 1‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2) := by
    induction n with
    | zero => intro p _; simp only [It, sub_self, norm_zero]; positivity
    | succ n ih => exact fun p hp => (sqrt_near _).trans (key n ih p hp)
  exact fun p hp => ⟨h p hp, key n h p hp⟩

lemma It_small (n : ℕ) {p : ℂ × ℂ} (hp : p ∈ Nr) :
    ‖It n (p.1 ^ 2, p.2) - 1 - p.2 * p.1 ^ 2‖ ≤ 1 / 2 := by
  linarith [(It_near n p hp).2, (Nr_bd hp).2]

lemma It_an (n : ℕ) : ∀ p ∈ Nr, AnalyticAt ℂ (It n) p := by
  induction n with
  | zero => exact fun p _ => analyticAt_const
  | succ n ih =>
    intro p hp
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 ^ 2, q.2)) p :=
      (analyticAt_fst.pow 2).prod analyticAt_snd
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => It n (q.1 ^ 2, q.2)) p :=
      AnalyticAt.comp (g := It n) (f := fun q : ℂ × ℂ => (q.1 ^ 2, q.2)) (ih _ (Nr_sq hp))
        h1
    exact
      AnalyticAt.cpow
        (analyticAt_const.add
          ((h2.sub analyticAt_const).sub (analyticAt_snd.mul (analyticAt_fst.pow 2))))
        analyticAt_const (slit_near (It_small n hp))

lemma It_step (n : ℕ) :
    ∀ p ∈ Nr, ‖It (n + 1) p - It n p‖ ≤ 2 * (‖p.2‖ * ‖p.1‖ ^ 2) * (1 / 2) ^ n := by
  induction n with
  | zero => intro p hp; simpa [It] using (It_near 1 p hp).1
  | succ n ih =>
    intro p hp
    have h1 := ih _ (Nr_sq hp)
    refine (sqrt_lip (It_small (n + 1) hp) (It_small n hp)).trans ?_
    rw [show ∀ a b d : ℂ, a - 1 - d - (b - 1 - d) = a - b by intros; ring]
    refine h1.trans ?_
    have e : ‖(p.1 ^ 2, p.2).1‖ = ‖p.1‖ ^ 2 := norm_pow _ _
    rw [e]
    have h2 := (Nr_bd hp).1
    have h3 : ‖p.1‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg p.1]
    have h4 : 0 ≤ ‖p.2‖ * ‖p.1‖ ^ 2 := by positivity
    rw [pow_succ (1 / 2 : ℝ)]
    have h5 : ‖p.2‖ * (‖p.1‖ ^ 2) ^ 2 ≤ ‖p.2‖ * ‖p.1‖ ^ 2 * (1 / 2) := by nlinarith
    change 2 * (‖p.2‖ * (‖p.1‖ ^ 2) ^ 2) * (1 / 2) ^ n ≤ _
    have h6 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    nlinarith

/-- the limit of the iteration -/
noncomputable def Vn (p : ℂ × ℂ) : ℂ := limUnder atTop fun n => It n p

lemma It_dist {p : ℂ × ℂ} (hp : p ∈ Nr) (n : ℕ) :
    dist (It n p) (It (n + 1) p) ≤ 1 / 2 / 2 / 2 ^ n :=
  by
  rw [dist_comm, dist_eq_norm]
  refine (It_step n p hp).trans ?_
  have := (Nr_bd hp).2
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  gcongr; linarith

lemma It_lim {p : ℂ × ℂ} (hp : p ∈ Nr) : Tendsto (fun n => It n p) atTop (𝓝 (Vn p)) :=
  (cauchySeq_of_le_geometric_two (It_dist hp)).tendsto_limUnder

lemma It_unif : TendstoUniformlyOn It Vn atTop Nr :=
  by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn p hp
  rw [dist_comm]
  exact (dist_le_of_le_geometric_two_of_tendsto (It_dist hp) (It_lim hp) n).trans_lt hn

/-- analyticity in two variables from continuity and analyticity in each variable (Osgood)
-/
lemma osgood {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hc : ContinuousOn F U)
    (h1 : ∀ p ∈ U, DifferentiableAt ℂ (fun x => F (x, p.2)) p.1)
    (h2 : ∀ p ∈ U, DifferentiableAt ℂ (fun x => F (p.1, x)) p.2) : AnalyticOnNhd ℂ F U :=
  fun p hp => by
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  have h3 : AnalyticAt ℂ (F ∘ e) (e.symm p) :=
    by
    refine
      ContinuousOn.analyticAt_of_differentiableAt_update (s := e ⁻¹' U)
        (hc.comp e.continuous.continuousOn fun _ h => h)
        ((hU.preimage e.continuous).mem_nhds (by simpa using hp)) fun y hy i => ?_
    fin_cases i
    · have := h1 (e y) hy
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [e]
    · have := h2 (e y) hy
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [e]
  have h4 :=
    AnalyticAt.comp (g := F ∘ e) (f := e.symm) h3
      (e.symm.toContinuousLinearMap.analyticAt p)
  refine h4.congr (Eventually.of_forall fun x => by simp)

theorem near_an : AnalyticOnNhd ℂ Vn Nr :=
  by
  have hc : ContinuousOn Vn Nr :=
    It_unif.continuousOn
      (Frequently.of_forall fun n p hp => (It_an n p hp).continuousAt.continuousWithinAt)
  refine osgood Nr_open hc (fun p hp => ?_) fun p hp => ?_
  · have ho : IsOpen {x : ℂ | (x, p.2) ∈ Nr} := Nr_open.preimage (by fun_prop)
    refine
      (TendstoLocallyUniformlyOn.differentiableOn (F := fun n x => It n (x, p.2)) (φ :=
            atTop) ?_ (Eventually.of_forall fun n x hx => ?_) ho).differentiableAt
        (ho.mem_nhds hp)
    · exact (It_unif.comp fun x : ℂ => (x, p.2)).tendstoLocallyUniformlyOn
    · exact
        ((It_an n _ hx).differentiableAt.comp x (f := fun x : ℂ => (x, p.2))
            (by fun_prop)).differentiableWithinAt
  · have ho : IsOpen {x : ℂ | (p.1, x) ∈ Nr} := Nr_open.preimage (by fun_prop)
    refine
      (TendstoLocallyUniformlyOn.differentiableOn (F := fun n x => It n (p.1, x)) (φ :=
            atTop) ?_ (Eventually.of_forall fun n x hx => ?_) ho).differentiableAt
        (ho.mem_nhds hp)
    · exact (It_unif.comp fun x : ℂ => (p.1, x)).tendstoLocallyUniformlyOn
    · exact
        ((It_an n _ hx).differentiableAt.comp x (f := fun x : ℂ => (p.1, x))
            (by fun_prop)).differentiableWithinAt

/-- the radius of the first disk -/
noncomputable def r0 (c : ℂ) : ℝ := (8 * (1 + ‖c‖))⁻¹

lemma r0_pos (c : ℂ) : 0 < r0 c := by unfold r0; positivity

lemma mem_Nr : (s, c) ∈ Nr ↔ ‖s‖ < r0 c := by
  have h : 0 < 8 * (1 + ‖c‖) := by positivity
  rw [r0, ← one_div, lt_div_iff₀ h]; rfl

theorem near_sol (c : ℂ) : Sol c (r0 c) fun s => Vn (s, c) :=
  by
  have h0 : ((0 : ℂ), c) ∈ Nr := mem_Nr.2 (by rw [norm_zero]; exact r0_pos c)
  refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have hs : (s, c) ∈ Nr := mem_Nr.2 (mem_ball_zero_iff.1 hs)
    exact
      ((near_an _ hs).differentiableAt.comp s (f := fun x : ℂ => (x, c))
          (by fun_prop)).differentiableWithinAt
  · refine tendsto_nhds_unique (It_lim h0) (tendsto_const_nhds.congr fun n => ?_)
    have := (It_near n _ h0).1
    simp only [norm_zero] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))).symm
  · have hs := mem_Nr.2 hs
    have h1 := (((tendsto_add_atTop_iff_nat 1).2 (It_lim hs)).pow 2)
    refine
      tendsto_nhds_unique h1 (((It_lim (Nr_sq hs)).sub_const (c * s ^ 2)).congr fun n => ?_)
    simp only [It]; rw [sqrt_sq']; ring

/-! ## 4. The potential of `v(s)/s`, and the extension -/

lemma Sol.iter (h : Sol c r v) (hr : r ≤ 1) (h0 : s ≠ 0) (hs : ‖s‖ < r) (n : ℕ) :
    ‖s ^ 2 ^ n‖ < r ∧ (f c)^[n] (v s / s) = v (s ^ 2 ^ n) / s ^ 2 ^ n := by
  induction n with
  | zero => simpa using hs
  | succ n
    ih =>
    have e : s ^ 2 ^ (n + 1) = (s ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
    have h1 : s ^ 2 ^ n ≠ 0 := pow_ne_zero _ h0
    refine ⟨by rw [e]; exact sq_lt ih.1 hr, ?_⟩
    rw [iterate_succ_apply', ih.2, e, f, div_pow, h.eqn _ ih.1]; field_simp; ring

/-- the potential -/
theorem Sol.Gr (h : Sol c r v) (hr : r ≤ 1) (h0 : s ≠ 0) (hs : ‖s‖ < r) :
    FinOrb.Gr c (v s / s) = -Real.log ‖s‖ :=
  by
  have hs1 := hs.trans_le hr
  have hs0 := norm_pos_iff.2 h0
  refine tendsto_nhds_unique (Gr_tendsto c _) ?_
  have h5 : Tendsto (fun n : ℕ => s ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hv : Tendsto (fun n : ℕ => ‖v (s ^ 2 ^ n)‖) atTop (𝓝 1) :=
    by
    have :=
      ((h.at (s := 0) (by rw [norm_zero]; exact hs0.trans hs)).continuousAt.tendsto.comp
          h5).norm
    rwa [h.one, norm_one] at this
  have h6 :
    Tendsto (fun n : ℕ => Real.log ‖v (s ^ 2 ^ n)‖ / 2 ^ n - Real.log ‖s‖) atTop
      (𝓝 (0 - Real.log ‖s‖)) :=
    by
    refine Tendsto.sub_const ?_ _
    exact
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hv).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [zero_sub] at h6
  refine h6.congr' ?_
  filter_upwards [hv.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    h5.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by norm_num))] with n h7 h8
  have h9 : 0 < ‖s ^ 2 ^ n‖ := norm_pos_iff.2 (pow_ne_zero _ h0)
  rw [(h.iter hr h0 hs n).2, Lp, max_eq_right, norm_div, Real.log_div (by linarith) h9.ne',
    norm_pow, Real.log_pow]
  · push_cast; field_simp
  · rw [norm_div, le_div_iff₀ h9]; linarith

/-- the radius of the disk on which the solution is defined -/
noncomputable def rad (c : ℂ) : ℝ := Real.exp (-FinOrb.Gr c 0)

lemma rad_pos (c : ℂ) : 0 < rad c := Real.exp_pos _
lemma rad_le (c : ℂ) : rad c ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Gr_nonneg c 0))

lemma lt_rad (h0 : s ≠ 0) : ‖s‖ < rad c ↔ FinOrb.Gr c 0 < -Real.log ‖s‖ := by
  rw [rad, ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)];
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- `v(s²) - c s²` has no zero -/
lemma Sol.ne (h : Sol c r v) (hr : r ≤ 1) (hs : ‖s‖ < rad c) (hs2 : ‖s ^ 2‖ < r) :
    v (s ^ 2) - c * s ^ 2 ≠ 0 := fun h1 =>
  by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [h.one] at h1
  have h2 := pow_ne_zero 2 h0
  have h3 := h.Gr hr h2 hs2
  have h4 : v (s ^ 2) / s ^ 2 = f c 0 := by rw [sub_eq_zero.1 h1, f]; field_simp; ring
  rw [h4, Gr_f, norm_pow, Real.log_pow] at h3
  have := (lt_rad h0).1 hs
  push_cast at h3; linarith

theorem Sol.extend (h : Sol c r v) (hr : r ≤ 1) (h1 : 0 < r') (h2 : r' ≤ rad c)
    (h3 : r' ^ 2 ≤ r) : ∃ v', Sol c r' v' :=
  by
  have hr'1 := h2.trans (rad_le c)
  have hs2 : ∀ s : ℂ, ‖s‖ < r' → ‖s ^ 2‖ < r := fun s hs => by
    rw [norm_pow]
    exact (pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero).trans_le h3
  have hrp : 0 < r := (pow_pos h1 2).trans_le h3
  have hq : DifferentiableOn ℂ (fun s => v (s ^ 2) - c * s ^ 2) (ball 0 r') := by
    refine
      DifferentiableOn.sub
        (h.hol.comp (by fun_prop) fun s hs =>
          mem_ball_zero_iff.2 (hs2 s (mem_ball_zero_iff.1 hs)))
        (by fun_prop)
  obtain ⟨g, g1, g2⟩ :=
    Quad.NT.exists_sqrt h1 hq fun s hs =>
      h.ne hr ((mem_ball_zero_iff.1 hs).trans_le h2) (hs2 s (mem_ball_zero_iff.1 hs))
  obtain ⟨u, u1, u2, u3⟩ :
    ∃ u : ℂ → ℂ,
      DifferentiableOn ℂ u (ball 0 r') ∧
        (∀ s ∈ ball (0 : ℂ) r', u s ^ 2 = v (s ^ 2) - c * s ^ 2) ∧ u 0 = 1 :=
    by
    have h4 : g 0 ^ 2 = 1 := by rw [g2 0 (mem_ball_self h1)]; simp [h.one]
    rcases mul_eq_zero.1 (show (g 0 - 1) * (g 0 + 1) = 0 by linear_combination h4) with h |
      h
    · exact ⟨g, g1, g2, sub_eq_zero.1 h⟩
    · refine ⟨fun s => -g s, g1.neg, ?_, ?_⟩
      · intro s hs
        rw [neg_sq]
        exact g2 s hs
      · change -g 0 = 1
        linear_combination -h
  refine ⟨u, u1, u3, fun s hs => ?_⟩
  rw [u2 s (mem_ball_zero_iff.2 hs)]
  congr 1
  -- `u = v` where both are defined
  exact
    eq_of_sq (r := min r r') (h.hol.mono (ball_subset_ball (min_le_left _ _)))
      (u1.mono (ball_subset_ball (min_le_right _ _))) h.one u3
      (fun s h7 => by
        rw [h.eqn s (h7.trans_le (min_le_left _ _)),
          u2 s (mem_ball_zero_iff.2 (h7.trans_le (min_le_right _ _)))])
      (lt_min (hs2 s hs) (sq_lt hs hr'1))

theorem exists_sol (c : ℂ) : ∃ v, Sol c (rad c) v := by
  have h1 : ∀ k : ℕ, ∀ r' : ℝ, 0 < r' → r' ≤ rad c → r' ^ 2 ^ k ≤ min 1 (r0 c) → ∃ v,
      Sol c r' v := fun k => by
    induction k with
    | zero => intro r' _ _ h; exact ⟨_, (near_sol c).mono (by simpa using h.trans (min_le_right _
        _))⟩
    | succ k ih =>
      intro r' h1 h2 h3
      have h4 : r' ^ 2 ≤ r' := pow_le_of_le_one h1.le (h2.trans (rad_le c)) two_ne_zero
      obtain ⟨v, hv⟩ := ih (r' ^ 2) (pow_pos h1 2) (h4.trans h2) (by rwa [← pow_mul, ← pow_succ'])
      exact hv.extend ((h4.trans h2).trans (rad_le c)) h1 h2 le_rfl
  have h2 : ∀ ρ : ℝ, 0 < ρ → ρ < rad c → ∃ v, Sol c ρ v := fun ρ h3 h4 => by
    have h5 : Tendsto (fun n : ℕ => ρ ^ 2 ^ n) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one h3.le (h4.trans_le (rad_le c))).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨k, hk⟩ := (h5.eventually (ge_mem_nhds (lt_min one_pos (r0_pos c)))).exists
    exact h1 k ρ h3 h4.le hk
  choose! V hV using h2
  -- glue
  have hm : ∀ {s : ℂ}, ‖s‖ < rad c → 0 < (‖s‖ + rad c) / 2 ∧ (‖s‖ + rad c) / 2 < rad c ∧ ‖s‖ <
      (‖s‖ + rad c) / 2 := fun {s} hs => ⟨by linarith [norm_nonneg s, rad_pos c], by linarith,
      by linarith⟩
  have key : ∀ {s : ℂ} {ρ : ℝ}, ρ < rad c → ‖s‖ < ρ → V ((‖s‖ + rad c) / 2) s = V ρ s := fun {s ρ}
      h3 h4 => by
    obtain ⟨a, b, d⟩ := hm (h4.trans h3)
    exact (hV _ a b).unique (hV ρ ((norm_nonneg s).trans_lt h4) h3) d h4
  refine ⟨fun s => V ((‖s‖ + rad c) / 2) s, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨a, b, d⟩ := hm (mem_ball_zero_iff.1 hs)
    refine (((hV _ a b).at d).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 d)] with t ht using key b
        (mem_ball_zero_iff.1 ht)
  · obtain ⟨a, b, d⟩ := hm (s := 0) (by rw [norm_zero]; exact rad_pos c)
    exact (hV _ a b).one
  · obtain ⟨a, b, d⟩ := hm hs
    rw [key b (sq_lt d (b.le.trans (rad_le c)))]
    exact (hV _ a b).eqn s d

/-! ## 5. Joint continuity and analyticity of square roots -/

lemma an_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h p : E → ℂ} {x₀ : E}
    (hp : AnalyticAt ℂ p x₀) (hh : ContinuousAt h x₀) (he : ∀ᶠ x in 𝓝 x₀, h x ^ 2 = p x)
    (h0 : h x₀ ≠ 0) : AnalyticAt ℂ h x₀ :=
  by
  have e0 := he.self_of_nhds
  have p0 : p x₀ ≠ 0 := by rw [← e0]; exact pow_ne_zero 2 h0
  have h1 : AnalyticAt ℂ (fun x => p x / p x₀) x₀ := hp.div analyticAt_const p0
  have h2 : AnalyticAt ℂ (fun x => h x₀ * sqrt (p x / p x₀)) x₀ :=
    analyticAt_const.mul
      (AnalyticAt.cpow h1 analyticAt_const (by rw [div_self p0]; exact one_mem_slitPlane))
  refine h2.congr ?_
  have h3 : ContinuousAt (fun x => h x₀ * sqrt (p x / p x₀) + h x) x₀ :=
    h2.continuousAt.add hh
  have h4 : h x₀ * sqrt (p x₀ / p x₀) + h x₀ ≠ 0 := by
    rw [div_self p0, sqrt, one_cpow, mul_one, ← two_mul]; exact mul_ne_zero two_ne_zero h0
  filter_upwards [he, h3.eventually_ne h4] with x h5 h6
  have h7 : (h x₀ * sqrt (p x / p x₀) - h x) * (h x₀ * sqrt (p x / p x₀) + h x) = 0 :=
    by
    have h8 := sqrt_sq' (p x / p x₀)
    have h9 : p x₀ * (p x / p x₀) = p x := mul_div_cancel₀ _ p0
    linear_combination h x₀ ^ 2 * h8 + (p x / p x₀) * e0 + h9 - h5
  exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right h6)

/--
**A square root that is continuous along the rays from `s = 0` is continuous in all variables.**
-/
theorem cont_sqrt {h p : ℂ × ℂ → ℂ} {D : Set (ℂ × ℂ)} (hD : IsOpen D) {s₀ c₀ : ℂ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (t * s₀, c₀) ∈ D ∧ ContinuousAt p (t * s₀, c₀))
    (he : ∀ x ∈ D, h x ^ 2 = p x) (hp : ∀ x ∈ D, p x ≠ 0) (h1 : ∀ c, h (0, c) = 1)
    (hc :
      ∀ s c : ℂ,
        (∀ t ∈ Icc (0 : ℝ) 1, (t * s, c) ∈ D) →
          ContinuousOn (fun t : ℝ => h (t * s, c)) (Icc 0 1)) :
    ContinuousAt h (s₀, c₀) :=
  by
  have hD0 : ∀ t ∈ Icc (0 : ℝ) 1, h (t * s₀, c₀) ≠ 0 := fun t ht h2 =>
    hp _ (hs t ht).1 (by rw [← he _ (hs t ht).1, h2]; norm_num)
  have h10 : (s₀, c₀) = (((1 : ℝ) : ℂ) * s₀, c₀) := by
    simp
      -- the ratio of the squares is near `1`, uniformly on the ray
  have key :
    ∀ ε > 0,
      ∀ᶠ x : ℂ × ℂ in 𝓝 (s₀, c₀),
        ∀ t ∈ Icc (0 : ℝ) 1,
          ((t : ℂ) * x.1, x.2) ∈ D ∧ ‖p (t * x.1, x.2) / p (t * s₀, c₀) - 1‖ < ε :=
    fun ε hε =>
    by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have a1 :
      ContinuousAt (fun y : (ℂ × ℂ) × ℝ => ((y.2 : ℂ) * y.1.1, y.1.2)) ((s₀, c₀), t) := by
      fun_prop
    have a2 : ContinuousAt (fun y : (ℂ × ℂ) × ℝ => ((y.2 : ℂ) * s₀, c₀)) ((s₀, c₀), t) := by
      fun_prop
    have b1 :
      ContinuousAt (fun y : (ℂ × ℂ) × ℝ => p ((y.2 : ℂ) * y.1.1, y.1.2)) ((s₀, c₀), t) :=
      ContinuousAt.comp (g := p) (hs t ht).2 a1
    have b2 : ContinuousAt (fun y : (ℂ × ℂ) × ℝ => p ((y.2 : ℂ) * s₀, c₀)) ((s₀, c₀), t) :=
      ContinuousAt.comp (g := p) (hs t ht).2 a2
    have b3 := ((b1.div b2 (hp _ (hs t ht).1)).sub_const 1).norm
    have b4 :
      Tendsto
        (fun y : (ℂ × ℂ) × ℝ => ‖p ((y.2 : ℂ) * y.1.1, y.1.2) / p ((y.2 : ℂ) * s₀, c₀) - 1‖)
        (𝓝 ((s₀, c₀), t)) (𝓝 0) :=
      by
      have e : ‖p ((t : ℂ) * s₀, c₀) / p ((t : ℂ) * s₀, c₀) - 1‖ = 0 := by
        rw [div_self (hp _ (hs t ht).1), sub_self, norm_zero]
      rw [← e]; exact b3
    exact (a1.eventually (hD.mem_nhds (hs t ht).1)).and (b4.eventually (gt_mem_nhds hε))
  have hlim : Tendsto (fun x => h x / h (s₀, c₀)) (𝓝 (s₀, c₀)) (𝓝 1) :=
    by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [key (min ε 1) (lt_min hε one_pos)] with x hx
    let R : ℝ → ℂ := fun t => h (t * x.1, x.2) / h (t * s₀, c₀)
    have hR : ContinuousOn R (Icc 0 1) :=
      (hc _ _ fun t ht => (hx t ht).1).div (hc _ _ fun t ht => (hs t ht).1) hD0
    have hR2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖R t ^ 2 - 1‖ < min ε 1 := fun t ht => by
      simp only [R]
      rw [div_pow, he _ (hx t ht).1, he _ (hs t ht).1]; exact (hx t ht).2
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, (R t).re ≠ 0 := fun t ht h3 =>
      by
      have h4 := (hR2 t ht).trans_le (min_le_right _ _)
      have h5 : 1 ≤ ‖R t ^ 2 - 1‖ :=
        by
        refine le_trans ?_ (abs_re_le_norm _)
        rw [sub_re, one_re, sq, mul_re, h3, abs_of_nonpos] <;>
          nlinarith [sq_nonneg (R t).im]
      linarith
    have h0 : 0 < (R 0).re := by simp [R, h1]
    have hpos : 0 < (R 1).re := by
      by_contra! h3
      obtain ⟨t, ht, h4⟩ :=
        intermediate_value_Icc' zero_le_one (continuous_re.comp_continuousOn hR) ⟨h3, h0.le⟩
      exact hne t ht h4
    have h6 : h x / h (s₀, c₀) = R 1 := by simp [R]
    rw [h6, dist_eq_norm]
    have h7 := (hR2 1 (right_mem_Icc.2 zero_le_one)).trans_le (min_le_left _ _)
    refine lt_of_le_of_lt ?_ h7
    rw [show R 1 ^ 2 - 1 = (R 1 - 1) * (R 1 + 1) by ring, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (norm_add_one hpos.le)
  have hn : h (s₀, c₀) ≠ 0 := by have := hD0 1 (right_mem_Icc.2 zero_le_one); rwa [← h10] at this
  have := hlim.mul_const (h (s₀, c₀))
  rw [one_mul] at this
  exact this.congr fun x => div_mul_cancel₀ _ hn

end MLC.Btt

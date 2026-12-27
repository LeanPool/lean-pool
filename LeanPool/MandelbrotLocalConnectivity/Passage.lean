/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Topology.MetricSpace.Contracting
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-!
# Section 16 of [Jas26b]: the passage estimates

This file proves Lemmas 16.1, 16.6, 16.7, 16.8 and Proposition 16.9 of M. Jaswal, *Local
connectivity at
unbounded denominators* (`papers/jas26b.pdf`, pp. 77-90), from the hypotheses in `PassageHyp`.

* `lemma_16_1a`, `lemma_16_1b`: a nearly identical iteration follows a flow. No hypotheses.
* `lemma_16_6`: along one step the integral of `ω = (F' + 1)/(2(F - z)) dz` is `1 + O(η²)`. No
  hypotheses.
* `PassageHyp`: what is assumed about a family of components, abstracted from the dynamics. All
  fields are
  NEW (Jaswal) or notation of Sections 14 to 16. The `o(1)` terms are cutoffs, never rates.
* `prop_16_5a`: Proposition 16.5(a) in the phase 0, proved from the hypotheses.
* `lemma_16_7a`, `lemma_16_7bc`, `lemma_16_7d`, `lemma_16_8`, `prop_16_9`: the paper's statements.
* `model_hyp`: `PassageHyp` holds for an explicit family (one entire map for all `k`, with `V_0 =
  V`).

Where the rates come from. The error `O(j⁻²)` of one transition is Lemma 16.6 with `η = O(1/j)`;
for this
the displacement in the chart at the turn `j` only has to be bounded by `C₀/j`, so only the
boundedness of
the `o(1)` terms is used. The error `O(1/l)` of the passage is the sum of these errors over the
turns
`≥ l`, plus `O_ε(1/q)` from the middle part, whose main term comes from the residue at `w_0`.

Differences in the proofs. The contraction principle replaces Rouché's theorem in 16.1(b), 16.7(c)
and
16.9(b). In Step 1 of 16.9 the polygon is taken through the displaced orbit itself, not through
the critical
orbit, so the separate comparison of the two in Step 2 is not needed. The constants depend on the
family
`S`; they are absolute when `S` is the family of all components.
-/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real Interval

namespace MLC.Passage

/-! ## Tools -/

/-- The integral of `φ dz` along the segment from `a` to `b`. -/
noncomputable def segInt (φ : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, φ (a + t * (b - a)) * (b - a)

lemma seg_mem {U : Set ℂ} (hU : Convex ℝ U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ U := by
  have := hU.add_smul_sub_mem ha hb ht
  simpa using this

lemma segInt_eq {φ Φ : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hφ : ContinuousOn φ U)
    (h : ∀ z ∈ U, HasDerivAt Φ (φ z) z) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    segInt φ a b = Φ b - Φ a := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + (t : ℂ) * (b - a)) (b - a) t := by
    intro t
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)).const_add a
  have hm : ∀ t ∈ uIcc (0 : ℝ) 1, a + (t : ℂ) * (b - a) ∈ U := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact seg_mem hU ha hb ht
  unfold segInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Φ (a + (t : ℂ) * (b - a)))]
  · simp
  · intro t ht
    exact (h _ (hm t ht)).comp t (hline t)
  · apply ContinuousOn.intervalIntegrable
    exact (hφ.comp (fun t _ => (hline t).continuousAt.continuousWithinAt) hm).mul continuousOn_const

lemma exists_primitive {φ : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hU' : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) : ∃ Φ : ℂ → ℂ, ∀ z ∈ U, HasDerivAt Φ (φ z) z := by
  obtain ⟨Φ, h⟩ := hU.exists_forall_hasDerivWithinAt hφ
  exact ⟨Φ, fun z hz => (h z hz).hasDerivAt (hU'.mem_nhds hz)⟩

/-- Cauchy's estimate on a disk contained in the domain. -/
lemma cauchy {f : ℂ → ℂ} {U : Set ℂ} (_hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ}
    {r M : ℝ}
    (hr : 0 < r) (hz : closedBall z r ⊆ U) (hM : ∀ w ∈ closedBall z r, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M / r := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_
    (fun w hw => hM w (sphere_subset_closedBall hw))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball _ hr.ne']
  exact hf.mono hz

lemma incr {f f' : ℂ → ℂ} {B : Set ℂ} (hB : Convex ℝ B) (hf : ∀ x ∈ B, HasDerivAt f (f' x) x)
    {m : ℂ} {κ : ℝ} (hκ : ∀ x ∈ B, ‖f' x - m‖ ≤ κ) {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) :
    ‖f x - f y - m * (x - y)‖ ≤ κ * ‖x - y‖ := by
  have h : ∀ x ∈ B, HasDerivWithinAt (fun z => f z - m * z) (f' x - m) B x := by
    intro x hx
    simpa using ((hf x hx).fun_sub ((hasDerivAt_id x).const_mul m)).hasDerivWithinAt
  have := hB.norm_image_sub_le_of_norm_hasDerivWithin_le h hκ hy hx
  convert this using 2
  ring

/-- Banach's fixed point theorem in the form used for all inverse functions of the section (the
paper
uses Rouché's theorem): a map close to `x ↦ m x` takes every value close to its value at the
center. -/
lemma solve {f : ℂ → ℂ} {c m β : ℂ} {r : ℝ} (hr : 0 ≤ r) (hm : m ≠ 0)
    (h : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖f x - f y - m * (x - y)‖ ≤ ‖m‖ / 2 * ‖x - y‖)
    (hβ : ‖f c - β‖ ≤ ‖m‖ * r / 2) : ∃ x ∈ closedBall c r, f x = β := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
  set T : ℂ → ℂ := fun x => x - (f x - β) / m with hT
  have hL : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x hx y hy
    have e : T x - T y = -(f x - f y - m * (x - y)) / m := by
      simp only [hT]; field_simp; ring
    rw [e, norm_div, norm_neg, div_le_iff₀ hm']
    calc _ ≤ _ := h x hx y hy
      _ = _ := by ring
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    have h1 := hL x hx c hc
    have h2 : ‖T c - c‖ ≤ r / 2 := by
      have e : T c - c = -(f c - β) / m := by simp only [hT]; ring
      rw [e, norm_div, norm_neg, div_le_iff₀ hm']
      linarith
    have hx' : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hx
    rw [mem_closedBall, dist_eq_norm]
    calc ‖T x - c‖ = ‖(T x - T c) + (T c - c)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ r := by linarith
  have hcon : ContractingWith (1 / 2) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hL x hx y hy
  obtain ⟨y, hy, hfy, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hc
    (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have : T y = y := hfy
  simp only [hT] at this
  have h3 : (f y - β) / m = 0 := by linear_combination -this
  rcases div_eq_zero_iff.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 hm

/-- Lower and upper Lipschitz bounds of a map close to `x ↦ m x`. -/
lemma lips {a m d : ℂ} (h : ‖a - m * d‖ ≤ ‖m‖ / 2 * ‖d‖) :
    ‖m‖ / 2 * ‖d‖ ≤ ‖a‖ ∧ ‖a‖ ≤ 3 * ‖m‖ / 2 * ‖d‖ := by
  have h1 : ‖m * d‖ = ‖m‖ * ‖d‖ := norm_mul _ _
  constructor
  · have := norm_sub_norm_le (m * d) (m * d - a)
    have e : m * d - (m * d - a) = a := by ring
    rw [e, norm_sub_rev (m * d) a, h1] at this
    linarith
  · have := norm_le_norm_add_norm_sub' a (m * d)
    rw [h1] at this
    linarith

/-! ## Lemma 16.1 -/

/-- The closed `r`-neighborhood of the path `x([0, s₁])`. -/
def pathNhd (x : ℝ → ℂ) (s₁ r : ℝ) : Set ℂ := {y | ∃ s ∈ Icc (0 : ℝ) s₁, ‖y - x s‖ ≤ r}

/-- The open `r`-neighborhood of the path `x([0, s₁])`. -/
def pathNhd' (x : ℝ → ℂ) (s₁ r : ℝ) : Set ℂ := {y | ∃ s ∈ Icc (0 : ℝ) s₁, ‖y - x s‖ < r}

/-- One step of the flow, to second order. -/
lemma flow_step {x : ℝ → ℂ} {g : ℂ → ℂ} {s₁ ϱ Cg t h : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hx : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (g (x s)) (Icc 0 s₁) s)
    (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U) (hϱ : 0 < ϱ)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ s₁) :
    ‖x (t + h) - x t - h * g (x t)‖ ≤ Cg ^ 2 * h ^ 2 := by
  have hsub : Icc t (t + h) ⊆ Icc 0 s₁ := Icc_subset_Icc ht hth
  have hon : ∀ s ∈ Icc (0 : ℝ) s₁, x s ∈ pathNhd x s₁ (2 * ϱ) := fun s hs =>
    ⟨s, hs, by simp only [sub_self, norm_zero, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left]; positivity⟩
  have hx' : ∀ s ∈ Icc t (t + h), HasDerivWithinAt x (g (x s)) (Icc t (t + h)) s :=
    fun s hs => (hx s (hsub hs)).mono hsub
  have hC0 : 0 ≤ Cg := (norm_nonneg _).trans (hC1 _ (hon t (hsub ⟨le_rfl, by linarith⟩)))
  have hgx : ∀ s ∈ Icc t (t + h), HasDerivWithinAt (fun s => g (x s)) (deriv g (x s) * g (x s))
      (Icc t (t + h)) s := by
    intro s hs
    have h1 : HasDerivAt g (deriv g (x s)) (x s) :=
      (hg.differentiableAt (hU.mem_nhds (hNU (hon s (hsub hs))))).hasDerivAt
    exact h1.comp_hasDerivWithinAt s (hx' s hs)
  have hconv : Convex ℝ (Icc t (t + h)) := convex_Icc t (t + h)
  have hl : t ∈ Icc t (t + h) := ⟨le_rfl, by linarith⟩
  have hr : t + h ∈ Icc t (t + h) := ⟨by linarith, le_rfl⟩
  have h2 : ∀ s ∈ Icc t (t + h), ‖g (x s) - g (x t)‖ ≤ Cg ^ 2 * h := by
    intro s hs
    have : ‖g (x s) - g (x t)‖ ≤ Cg ^ 2 * ‖s - t‖ :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun s => g (x s))
          hgx (fun s hs => by
      rw [norm_mul, sq]
      exact mul_le_mul (hC2 _ (hon s (hsub hs))) (hC1 _ (hon s (hsub hs))) (norm_nonneg _) hC0)
          hl hs
    have h0 : ‖s - t‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
    exact this.trans (mul_le_mul_of_nonneg_left h0 (sq_nonneg Cg))
  have h3 : ∀ s ∈ Icc t (t + h), HasDerivWithinAt (fun s : ℝ => x s - s * g (x t))
      (g (x s) - g (x t)) (Icc t (t + h)) s := by
    intro s hs
    have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (g (x t))
    simpa using (hx' s hs).fun_sub this.hasDerivWithinAt
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le h3 h2 hl hr
  rw [show t + h - t = h by ring, Real.norm_of_nonneg hh] at this
  calc _ = ‖x (t + h) - ((t + h : ℝ) : ℂ) * g (x t) - (x t - (t : ℂ) * g (x t))‖ := by
        congr 1; push_cast; ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **Lemma 16.1(a)** of [Jas26b]. `N` may be any real number `≥ 1` (it is `1/λ` in Lemma 16.2). The
functions are holomorphic on an open set `U` that contains the closed neighborhood `N_{2ϱ}`. Since
the
bound is below `ϱ`, it contains the statement that all the iterates stay in `N_{2ϱ}`. -/
theorem lemma_16_1a {x : ℝ → ℂ} {g G : ℂ → ℂ} {s₁ ϱ Cg η d₀ N : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hs₁' : s₁ ≤ 1) (hN : 1 ≤ N)
    (hx : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (g (x s)) (Icc 0 s₁) s)
    (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U) (hCg : 1 ≤ Cg)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg) (hη : 0 ≤ η)
    (hG : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y - g y / N‖ ≤ η / N)
    {y₀ : ℂ} (hd : ‖y₀ - x 0‖ ≤ d₀) (hsmall : Real.exp Cg * (d₀ + η + Cg ^ 2 / N) < ϱ)
    (m : ℕ) (hm : m ≤ N * s₁) :
    ‖G^[m] y₀ - x (m / N)‖ ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by
  have hN0 : 0 < N := by linarith
  have hd0 : 0 ≤ d₀ := (norm_nonneg _).trans hd
  have hCg0 : 0 ≤ Cg := by linarith
  have hE0 : 0 ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by positivity
  have hϱ : 0 < ϱ := hE0.trans_lt hsmall
  have key : ∀ m : ℕ, (m : ℝ) ≤ N * s₁ →
      ‖G^[m] y₀ - x (m / N)‖ ≤ Real.exp (Cg * (m / N)) * (d₀ + m / N * (η + Cg ^ 2 / N)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hd
    | succ m ih =>
      intro hm1
      push_cast at hm1
      have hm0 : (m : ℝ) ≤ N * s₁ := by linarith
      have IH := ih hm0
      set t : ℝ := m / N with ht
      have ht0 : 0 ≤ t := by positivity
      have hth : t + 1 / N ≤ s₁ := by
        rw [ht, ← add_div, div_le_iff₀ hN0]; linarith
      have hNi : 0 < 1 / N := by positivity
      have hts : t ∈ Icc (0 : ℝ) s₁ := ⟨ht0, by linarith⟩
      have ht1 : t ≤ 1 := hts.2.trans hs₁'
      set y := G^[m] y₀ with hy
      have hb : Real.exp (Cg * t) * (d₀ + t * (η + Cg ^ 2 / N))
          ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by
        have h1 : Real.exp (Cg * t) ≤ Real.exp Cg := Real.exp_le_exp.2 (by nlinarith)
        have h2 : t * (η + Cg ^ 2 / N) ≤ 1 * (η + Cg ^ 2 / N) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
        have : 0 ≤ t * (η + Cg ^ 2 / N) := by positivity
        exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      have hyϱ : ‖y - x t‖ < ϱ := IH.trans_lt (hb.trans_lt hsmall)
      have hyN : y ∈ pathNhd x s₁ (2 * ϱ) := ⟨t, hts, by linarith⟩
      have hball : ball (x t) (2 * ϱ) ⊆ pathNhd x s₁ (2 * ϱ) := fun z hz =>
        ⟨t, hts, by rw [mem_ball, dist_eq_norm] at hz; exact hz.le⟩
      have hgl : ‖g y - g (x t)‖ ≤ Cg * ‖y - x t‖ := by
        refine (convex_ball (x t) (2 * ϱ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := deriv g) (fun z hz => ?_) (fun z hz => hC2 z (hball hz)) (mem_ball_self (by
              positivity))
          (by rw [mem_ball, dist_eq_norm]; linarith)
        exact ((hg.differentiableAt (hU.mem_nhds (hNU (hball hz)))).hasDerivAt).hasDerivWithinAt
      have hstep := flow_step hU hx hNU hg hϱ hC1 hC2 ht0 (h := 1 / N) (by positivity) hth
      have hGy := hG y hyN
      rw [Function.iterate_succ_apply', ← hy]
      have et : ((m + 1 : ℕ) : ℝ) / N = t + 1 / N := by rw [ht]; push_cast; ring
      rw [et]
      have e : G y - x (t + 1 / N) = (G y - y - g y / N) + (y - x t) + (g y - g (x t)) / N
          - (x (t + 1 / N) - x t - ((1 / N : ℝ) : ℂ) * g (x t)) := by push_cast; ring
      have h1 : ‖G y - x (t + 1 / N)‖ ≤ (1 + Cg / N) * ‖y - x t‖ + 1 / N * (η + Cg ^ 2 / N) := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h2 := norm_add₃_le (a := G y - y - g y / N) (b := y - x t) (c := (g y - g (x t)) / N)
        have h3 : ‖(g y - g (x t)) / (N : ℂ)‖ ≤ Cg * ‖y - x t‖ / N := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
          exact div_le_div_of_nonneg_right hgl hN0.le
        calc _ ≤ (η / N + ‖y - x t‖ + Cg * ‖y - x t‖ / N) + Cg ^ 2 * (1 / N) ^ 2 := by linarith
          _ = _ := by field_simp; ring
      have h4 : 1 + Cg / N ≤ Real.exp (Cg / N) := by linarith [Real.add_one_le_exp (Cg / N)]
      have h5 : Real.exp (Cg * (t + 1 / N)) = Real.exp (Cg * t) * Real.exp (Cg / N) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : (1 : ℝ) ≤ Real.exp (Cg * (t + 1 / N)) := Real.one_le_exp (by positivity)
      calc _ ≤ _ := h1
        _ ≤ Real.exp (Cg / N) * (Real.exp (Cg * t) * (d₀ + t * (η + Cg ^ 2 / N)))
            + Real.exp (Cg * (t + 1 / N)) * (1 / N * (η + Cg ^ 2 / N)) := by
            refine add_le_add (mul_le_mul h4 IH (norm_nonneg _) (by positivity)) ?_
            exact le_mul_of_one_le_left (by positivity) h6
        _ = _ := by rw [h5]; ring
  refine (key m hm).trans ?_
  have ht1 : (m : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; nlinarith
  have ht0 : 0 ≤ (m : ℝ) / N := by positivity
  have h1 : Real.exp (Cg * (m / N)) ≤ Real.exp Cg := Real.exp_le_exp.2 (by nlinarith)
  have h2 : (m : ℝ) / N * (η + Cg ^ 2 / N) ≤ 1 * (η + Cg ^ 2 / N) :=
    mul_le_mul_of_nonneg_right ht1 (by positivity)
  exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)

/-- **Lemma 16.1(b)** of [Jas26b]. -/
theorem lemma_16_1b {x : ℝ → ℂ} {g G : ℂ → ℂ} {s₁ ϱ Cg η N : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hN : 1 ≤ N) (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hGd : DifferentiableOn ℂ G U) (hCg : 1 ≤ Cg)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg) (hη : 0 ≤ η)
    (hG : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y - g y / N‖ ≤ η / N)
    (hsmall : (Cg + η) / N < ϱ / 4) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (pathNhd' x s₁ ϱ) ∧ ∀ y ∈ pathNhd' x s₁ ϱ,
      H y ∈ pathNhd x s₁ (2 * ϱ) ∧ G (H y) = y ∧
        ‖H y - y + g y / N‖ ≤ (η + 2 * Cg * (Cg + η) / N) / N := by
  have hN0 : 0 < N := by linarith
  set κ := (Cg + η) / N with hκ
  have hκ0 : 0 < κ := by positivity
  have hϱ : 0 < ϱ := by linarith
  have hnear : ∀ y ∈ pathNhd' x s₁ ϱ, closedBall y ϱ ⊆ pathNhd x s₁ (2 * ϱ) := by
    rintro y ⟨s, hs, hy⟩ z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨s, hs, ?_⟩
    calc ‖z - x s‖ = ‖(z - y) + (y - x s)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hdisp : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y‖ ≤ κ := by
    intro y hy
    calc ‖G y - y‖ = ‖(G y - y - g y / N) + g y / N‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ η / N + Cg / N := by
          refine add_le_add (hG y hy) ?_
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
          exact div_le_div_of_nonneg_right (hC1 y hy) hN0.le
      _ = κ := by rw [hκ]; ring
  have hGat : ∀ y ∈ pathNhd' x s₁ ϱ, ∀ z ∈ closedBall y (ϱ / 2), HasDerivAt G (deriv G z) z ∧
      ‖deriv G z - 1‖ ≤ 1 / 2 := by
    intro y hy z hz
    have hzU : closedBall z (ϱ / 2) ⊆ pathNhd x s₁ (2 * ϱ) :=
      (closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith)).trans (hnear y hy)
    have hz1 : DifferentiableAt ℂ G z :=
      hGd.differentiableAt (hU.mem_nhds (hNU (hzU (mem_closedBall_self (by positivity)))))
    refine ⟨hz1.hasDerivAt, ?_⟩
    have h1 := cauchy hU (hGd.sub differentiableOn_id) (r := ϱ / 2) (M := κ) (by positivity)
      (hzU.trans hNU) (fun w hw => hdisp w (hzU hw))
    have h2 : deriv (G - id) z = deriv G z - 1 := by
      rw [deriv_sub hz1 differentiableAt_id]; simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have hinc : ∀ y ∈ pathNhd' x s₁ ϱ, ∀ a ∈ closedBall y (ϱ / 2), ∀ b ∈ closedBall y (ϱ / 2),
      ‖G a - G b - 1 * (a - b)‖ ≤ ‖(1 : ℂ)‖ / 2 * ‖a - b‖ := by
    intro y hy a ha b hb
    have := incr (convex_closedBall y (ϱ / 2)) (fun z hz => (hGat y hy z hz).1)
      (fun z hz => (hGat y hy z hz).2) ha hb
    simpa using this
  have hex : ∀ y ∈ pathNhd' x s₁ ϱ, ∃ z ∈ closedBall y (2 * κ), G z = y := by
    intro y hy
    have hsub : closedBall y (2 * κ) ⊆ closedBall y (ϱ / 2) :=
      closedBall_subset_closedBall (by linarith)
    refine solve (m := 1) (by positivity) one_ne_zero
      (fun a ha b hb => hinc y hy a (hsub ha) b (hsub hb)) ?_
    have := hdisp y (hnear y hy (mem_closedBall_self hϱ.le))
    simp only [norm_one]; linarith
  choose! H hH1 hH2 using hex
  have hopen : IsOpen (pathNhd' x s₁ ϱ) := by
    have : pathNhd' x s₁ ϱ = ⋃ s ∈ Icc (0 : ℝ) s₁, ball (x s) ϱ := by
      ext y; simp [pathNhd', dist_eq_norm]
    rw [this]; exact isOpen_biUnion fun _ _ => isOpen_ball
  have hHs : ∀ y ∈ pathNhd' x s₁ ϱ, H y ∈ closedBall y (ϱ / 2) := fun y hy =>
    closedBall_subset_closedBall (by linarith) (hH1 y hy)
  refine ⟨H, ?_, fun y hy => ⟨hnear y hy (closedBall_subset_closedBall (by linarith) (hH1 y hy)),
    hH2 y hy, ?_⟩⟩
  · intro y hy
    obtain ⟨hd1, hd2⟩ := hGat y hy (H y) (hHs y hy)
    have hne : deriv G (H y) ≠ 0 := by
      intro h0; rw [h0] at hd2; norm_num at hd2
    have hcont : ContinuousAt H y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hgap : 0 < ϱ / 2 - 2 * κ := by linarith
      obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hopen y hy
      refine ⟨min δ (min (ϱ / 2 - 2 * κ) (ε / 2)), by positivity, fun {z} hz => ?_⟩
      have hz1 : z ∈ pathNhd' x s₁ ϱ := hδ' (hz.trans_le (min_le_left _ _))
      have hz2 : dist z y < ϱ / 2 - 2 * κ :=
        hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hz3 : dist z y < ε / 2 := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hz4 : H z ∈ closedBall y (ϱ / 2) := by
        have := hH1 z hz1
        rw [mem_closedBall] at this ⊢
        linarith [dist_triangle (H z) z y]
      have := (lips (hinc y hy _ hz4 _ (hHs y hy))).1
      rw [hH2 z hz1, hH2 y hy, norm_one] at this
      rw [dist_eq_norm] at hz3 ⊢
      linarith
    have := HasDerivAt.of_local_left_inverse hcont hd1 hne
      (by filter_upwards [hopen.mem_nhds hy] with z hz using hH2 z hz)
    exact this.differentiableAt.differentiableWithinAt
  · have hHN := hnear y hy (closedBall_subset_closedBall (by linarith) (hH1 y hy))
    have h1 := hG (H y) hHN
    rw [hH2 y hy] at h1
    have h2 : ‖g (H y) - g y‖ ≤ Cg * (2 * κ) := by
      have h3 := (convex_closedBall y ϱ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := deriv g) (f := g) (C := Cg) (fun z hz =>
          ((hg.differentiableAt (hU.mem_nhds (hNU (hnear y hy hz)))).hasDerivAt).hasDerivWithinAt)
        (fun z hz => hC2 z (hnear y hy hz)) (mem_closedBall_self hϱ.le)
        (closedBall_subset_closedBall (by linarith) (hH1 y hy))
      have h4 := hH1 y hy
      rw [mem_closedBall, dist_eq_norm] at h4
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have e : H y - y + g y / N = -(y - H y - g (H y) / N) - (g (H y) - g y) / N := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    calc _ ≤ η / N + Cg * (2 * κ) / N := add_le_add h1 (div_le_div_of_nonneg_right h2 hN0.le)
      _ = _ := by rw [hκ]; ring

/-! ## Lemma 16.6 -/

/-- The density of the form `ω = (F'(z) + 1) / (2 (F(z) - z)) dz` of (16.4). -/
noncomputable def om (F : ℂ → ℂ) (z : ℂ) : ℂ := (deriv F z + 1) / (2 * (F z - z))

lemma om_diffOn {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (h0 : ∀ z ∈ U, F z ≠ z) : DifferentiableOn ℂ (om F) U := by
  unfold om
  exact ((hF.deriv hU).add_const 1).div ((hF.sub differentiableOn_id).const_mul 2)
    (fun z hz => mul_ne_zero two_ne_zero (sub_ne_zero.2 (h0 z hz)))
/-- **Lemma 16.6** of [Jas26b], with the constant 100. -/
theorem lemma_16_6 : ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2 := by
  refine ⟨100, by norm_num, fun F x₀ ϱ η hϱ hη hF hb h0 => ?_⟩
  set Δ : ℂ → ℂ := fun z => F z - z with hΔ
  set d := Δ x₀ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 h0
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hdle : ‖d‖ ≤ η * ϱ := hb x₀ (mem_ball_self hϱ)
  have hη0 : 0 < η := by by_contra h; nlinarith
  have hdϱ : ‖d‖ ≤ ϱ / 8 := by nlinarith
  have hΔd : DifferentiableOn ℂ Δ (ball x₀ ϱ) := hF.sub differentiableOn_id
  have hΔ'd : DifferentiableOn ℂ (deriv Δ) (ball x₀ ϱ) := hΔd.deriv isOpen_ball
  have h1 : ∀ y ∈ closedBall x₀ (ϱ / 4), ‖deriv Δ y‖ ≤ 2 * η := by
    intro y hy
    have hs : closedBall y (ϱ / 2) ⊆ ball x₀ ϱ :=
      closedBall_subset_ball' (by rw [mem_closedBall] at hy; linarith)
    have := cauchy isOpen_ball hΔd (r := ϱ / 2) (by positivity) hs (fun w hw => hb w (hs hw))
    refine this.trans (le_of_eq ?_); field_simp
  have h2 : ∀ y ∈ closedBall x₀ (ϱ / 8), ‖deriv (deriv Δ) y‖ ≤ 16 * η / ϱ := by
    intro y hy
    have hs : closedBall y (ϱ / 8) ⊆ closedBall x₀ (ϱ / 4) :=
      closedBall_subset_closedBall' (by rw [mem_closedBall] at hy; linarith)
    have := cauchy isOpen_ball hΔ'd (r := ϱ / 8) (by positivity)
      (hs.trans (closedBall_subset_ball (by linarith))) (fun w hw => h1 w (hs hw))
    refine this.trans (le_of_eq ?_); field_simp; ring
  set p := deriv Δ x₀ with hp
  have hp2 : ‖p‖ ≤ 2 * η := h1 x₀ (mem_closedBall_self (by positivity))
  have hsub8 : closedBall x₀ (ϱ / 8) ⊆ ball x₀ ϱ := closedBall_subset_ball (by linarith)
  -- points of the segment
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s * d ∈ closedBall x₀ ‖d‖ := by
    intro s hs
    simp only [mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hsub : closedBall x₀ ‖d‖ ⊆ closedBall x₀ (ϱ / 8) := closedBall_subset_closedBall hdϱ
  have hder : ∀ y ∈ closedBall x₀ ‖d‖, ‖deriv Δ y - p‖ ≤ 16 * η ^ 2 := by
    intro y hy
    have := (convex_closedBall x₀ ‖d‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv Δ) (f' := deriv (deriv Δ)) (C := 16 * η / ϱ)
      (fun z hz => (hΔ'd.differentiableAt
        (isOpen_ball.mem_nhds (hsub8 (hsub hz)))).hasDerivAt.hasDerivWithinAt)
      (fun z hz => h2 z (hsub hz)) (mem_closedBall_self (norm_nonneg _)) hy
    rw [mem_closedBall, dist_eq_norm] at hy
    calc _ ≤ _ := this
      _ ≤ 16 * η / ϱ * (η * ϱ) := mul_le_mul_of_nonneg_left (hy.trans hdle) (by positivity)
      _ = _ := by field_simp
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ‖Δ (x₀ + s * d) / d - 1 - s * p‖ ≤ 16 * η ^ 2 := by
    intro s hs
    have := incr (f := Δ) (f' := deriv Δ) (convex_closedBall x₀ ‖d‖)
      (fun z hz => (hΔd.differentiableAt (isOpen_ball.mem_nhds (hsub8 (hsub hz)))).hasDerivAt)
      hder (hseg s hs) (mem_closedBall_self (norm_nonneg _))
    have e : Δ (x₀ + s * d) / d - 1 - s * p
        = (Δ (x₀ + s * d) - Δ x₀ - p * (x₀ + s * d - x₀)) / d := by
      rw [← hd]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ hdn]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := hseg s hs
    rwa [mem_closedBall, dist_eq_norm] at this
  have hη2 : 16 * η ^ 2 ≤ 1 / 4 := by nlinarith
  have hsp : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * p‖ ≤ 1 / 4 := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ _ := by linarith
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖Δ (x₀ + s * d) / d‖ := by
    intro s hs
    have h3 := hval s hs
    have h4 := hsp s hs
    have e : (1 : ℂ) = Δ (x₀ + s * d) / d - (Δ (x₀ + s * d) / d - 1 - s * p) - s * p := by ring
    have h5 : ‖(1 : ℂ)‖ ≤
        ‖Δ (x₀ + s * d) / d‖ + ‖Δ (x₀ + s * d) / d - 1 - s * p‖ + ‖(s : ℂ) * p‖ := by
      calc ‖(1 : ℂ)‖ = _ := congrArg norm e
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
    rw [norm_one] at h5; linarith
  have hΔne : ∀ s ∈ Icc (0 : ℝ) 1, Δ (x₀ + s * d) ≠ 0 := by
    intro s hs h; have := hlow s hs; rw [h] at this; norm_num at this
  have hF' : ∀ y ∈ closedBall x₀ ‖d‖, deriv F y = deriv Δ y + 1 := by
    intro y hy
    have h3 : DifferentiableAt ℂ F y := hF.differentiableAt (isOpen_ball.mem_nhds (hsub8 (hsub hy)))
    simp only [hΔ]
    rw [deriv_fun_sub h3 differentiableAt_fun_id]; simp
  have hFx : F x₀ - x₀ = d := rfl
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ‖om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)
      - (1 + (1 / 2 - s) * p)‖ ≤ 100 * η ^ 2 := by
    intro s hs
    rw [hFx]
    set y := x₀ + (s : ℂ) * d with hy
    set A := Δ y / d with hA
    have hA0 : A ≠ 0 := div_ne_zero (hΔne s hs) hd0
    set e1 := A - 1 - s * p with he1
    set e2 := (deriv Δ y - p) / 2 with he2
    have h3 : ‖e1‖ ≤ 16 * η ^ 2 := hval s hs
    have h4 : ‖e2‖ ≤ 8 * η ^ 2 := by
      rw [he2, norm_div, div_le_iff₀ (by norm_num)]
      have := hder y (hseg s hs)
      norm_num; linarith
    have e0 : om F y * d = (1 + deriv Δ y / 2) / A := by
      have : F y - y = Δ y := rfl
      have h5 := hΔne s hs
      rw [om, hF' y (hseg s hs), this, hA]
      rw [← hy] at h5
      field_simp; ring
    have e3 : om F y * d - (1 + (1 / 2 - s) * p)
        = (e2 - e1 * (1 + (1 / 2 - s) * p) - s * (1 / 2 - s) * (p * p)) / A := by
      rw [e0, eq_div_iff hA0, sub_mul, div_mul_cancel₀ _ hA0]
      have : A = 1 + s * p + e1 := by rw [he1]; ring
      have h6 : deriv Δ y = p + 2 * e2 := by rw [he2]; ring
      rw [h6]
      linear_combination -(1 + (1 / 2 - (s : ℂ)) * p) * this
    have hs2 : ‖(1 / 2 - s : ℂ)‖ ≤ 1 := by
      have : (1 / 2 - s : ℂ) = ((1 / 2 - s : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hs3 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
    have h7 : ‖1 + (1 / 2 - (s : ℂ)) * p‖ ≤ 5 / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      have := mul_le_mul hs2 (hp2.trans (by linarith : 2 * η ≤ 1 / 4)) (norm_nonneg _) zero_le_one
      linarith
    have h8 : ‖(s : ℂ) * (1 / 2 - s) * (p * p)‖ ≤ 4 * η ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul]
      have h9 : ‖(s : ℂ)‖ * ‖(1 / 2 - s : ℂ)‖ ≤ 1 := by
        nlinarith [norm_nonneg (s : ℂ), norm_nonneg (1 / 2 - s : ℂ)]
      have h10 : ‖p‖ * ‖p‖ ≤ 4 * η ^ 2 := by nlinarith [norm_nonneg p]
      calc _ ≤ 1 * (4 * η ^ 2) := mul_le_mul h9 h10 (by positivity) zero_le_one
        _ = _ := by ring
    rw [e3, norm_div, div_le_iff₀ (norm_pos_iff.2 hA0)]
    have h11 : ‖e1 * (1 + (1 / 2 - (s : ℂ)) * p)‖ ≤ 16 * η ^ 2 * (5 / 4) := by
      rw [norm_mul]; exact mul_le_mul h3 h7 (norm_nonneg _) (by positivity)
    have h12 : 1 / 2 ≤ ‖A‖ := hlow s hs
    calc _ ≤ ‖e2‖ + ‖e1 * (1 + (1 / 2 - (s : ℂ)) * p)‖ + ‖(s : ℂ) * (1 / 2 - s) * (p * p)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ 50 * η ^ 2 := by nlinarith
      _ ≤ _ := by nlinarith [sq_nonneg η]
  -- integrate
  have hc1 : ContinuousOn (fun s : ℝ => om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, hFx]
    have hln : Continuous (fun s : ℝ => x₀ + (s : ℂ) * d) := by fun_prop
    set S : Set ℂ := {z | z ∈ ball x₀ ϱ ∧ F z - z ≠ 0} with hS
    have h3 : ContinuousOn (om F) S := by
      have h4 : ContinuousOn (deriv F) S :=
        ((hF.deriv isOpen_ball).continuousOn).mono fun z hz => hz.1
      have h5 : ContinuousOn F S := hF.continuousOn.mono fun z hz => hz.1
      exact (h4.add continuousOn_const).div (continuousOn_const.mul (h5.sub continuousOn_id))
        (fun z hz => mul_ne_zero two_ne_zero hz.2)
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + (s : ℂ) * d ∈ S :=
      fun s hs => ⟨hsub8 (hsub (hseg s hs)), hΔne s hs⟩
    exact (h3.comp hln.continuousOn hm).mul continuousOn_const
  have hc2 : Continuous (fun s : ℝ => (1 + (1 / 2 - (s : ℂ)) * p)) := by fun_prop
  have hI : ∫ s in (0 : ℝ)..1, (1 + (1 / 2 - (s : ℂ)) * p) = 1 := by
    have h3 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ => (s : ℂ) + ((s : ℂ) - (s : ℂ) * s) / 2 * p) (1 + (1 / 2 - (s : ℂ)) * p) s := by
      intro s _
      have h4 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have := h4.add (((h4.sub (h4.mul h4)).div_const 2).mul_const p)
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (hc2.intervalIntegrable _ _)]
    simp
  have : segInt (om F) x₀ (F x₀) - 1 = ∫ s in (0 : ℝ)..1,
      (om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀) - (1 + (1 / 2 - (s : ℂ)) * p)) := by
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.intervalIntegrable _ _), hI]
    rfl
  rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 100 * η ^ 2) (f := fun s : ℝ => om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)
      - (1 + (1 / 2 - (s : ℂ)) * p)) (fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        exact hint s ⟨hs.1.le, hs.2⟩)
  simpa using this

/-! ## The functions `V`, `E`, `X`, `g_a` -/

/-- `V(x) = (e^{2πix} - 1) / (2πi)`, Section 15.7. -/
noncomputable def V (x : ℂ) : ℂ := (exp (2 * π * I * x) - 1) / (2 * π * I)

/-- `E(x) = 1 - e^{-2πix}`, Section 16.1. -/
noncomputable def E (x : ℂ) : ℂ := 1 - exp (-(2 * π * I * x))

/-- `(e^a - 1)/a`, with the value 1 at 0. -/
noncomputable def hq (a : ℂ) : ℂ := dslope exp 0 a

lemma tpi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma hq_mul (a : ℂ) : a * hq a = exp a - 1 := by
  have := sub_smul_dslope exp 0 a
  simpa [hq] using this

lemma hq_zero : hq 0 = 1 := by simp [hq]

lemma hq_diff : Differentiable ℂ hq := by
  intro a
  have : DifferentiableOn ℂ (dslope exp 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact (this a (mem_univ a)).differentiableAt univ_mem

lemma hq_ne {a : ℂ} (ha : ‖a‖ < 2 * π) : hq a ≠ 0 := by
  intro h
  have h1 := hq_mul a
  rw [h, mul_zero] at h1
  have h2 : exp a = 1 := by linear_combination -h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have h3 : ‖a‖ = |(n : ℝ)| * (2 * π) := by
    rw [hn, norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  have h4 : |(n : ℝ)| < 1 := by
    rw [h3] at ha
    by_contra h5
    push Not at h5
    nlinarith [Real.pi_pos]
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h5] at h
  simp [hq_zero] at h

/-- A continuous function with `exp f = 1` on a connected set is constant. -/
lemma const_of_exp {α : Type*} [TopologicalSpace α] {f : α → ℂ} {U : Set α} (hU : IsPreconnected U)
    (hf : ContinuousOn f U) (h1 : ∀ s ∈ U, exp (f s) = 1) {s t : α} (hs : s ∈ U) (ht : t ∈ U) :
    f s = f t := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  refine hU.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩ hf
    (fun z hz => ?_) hs ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 z hz)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩

lemma exists_ell : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 (2 * π)) ∧ l 0 = 0 ∧
    ∀ a ∈ ball (0 : ℂ) (2 * π), exp (l a) = hq a := by
  have hne : ∀ a ∈ ball (0 : ℂ) (2 * π), hq a ≠ 0 := fun a ha => hq_ne (by simpa using ha)
  obtain ⟨P, hP⟩ := exists_primitive (convex_ball (0 : ℂ) (2 * π)) isOpen_ball
    (φ := fun a => deriv hq a / hq a) ((hq_diff.differentiableOn.deriv isOpen_ball).div
      hq_diff.differentiableOn hne)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * π) := mem_ball_self (by positivity)
  refine ⟨fun a => P a - P 0, fun a ha => ((hP a ha).sub_const
      _).differentiableAt.differentiableWithinAt,
    by simp, fun a ha => ?_⟩
  have hd : ∀ a ∈ ball (0 : ℂ) (2 * π),
      HasDerivWithinAt (fun a => exp (-(P a - P 0)) * hq a) 0 (ball 0 (2 * π)) a := by
    intro a ha
    have h1 := (((hP a ha).sub_const (P 0)).neg.cexp).mul (hq_diff a).hasDerivAt
    have h2 := hne a ha
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  have h3 := (convex_ball (0 : ℂ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) h0 ha
  have h4 : exp (-(P a - P 0)) * hq a = 1 := by
    have h5 : exp (-(P a - P 0)) * hq a - exp (-(P 0 - P 0)) * hq 0 = 0 := by simpa using h3
    simp only [sub_self, neg_zero, Complex.exp_zero, hq_zero, mul_one] at h5
    exact sub_eq_zero.1 h5
  have h6 : exp (P a - P 0) * exp (-(P a - P 0)) = 1 := by rw [← Complex.exp_add]; simp
  calc exp (P a - P 0) = exp (P a - P 0) * (exp (-(P a - P 0)) * hq a) := by rw [h4, mul_one]
    _ = _ := by rw [← mul_assoc, h6, one_mul]

/-- The branch of `log((e^a - 1)/a)` on `|a| < 2π` that vanishes at 0. -/
noncomputable def ell : ℂ → ℂ := Classical.choose exists_ell

lemma ell_diff : DifferentiableOn ℂ ell (ball 0 (2 * π)) := (Classical.choose_spec exists_ell).1
lemma ell_zero : ell 0 = 0 := (Classical.choose_spec exists_ell).2.1
lemma exp_ell {a : ℂ} (ha : ‖a‖ < 2 * π) : exp (ell a) = hq a :=
  (Classical.choose_spec exists_ell).2.2 a (by simpa using ha)

/-- The function `X(a) = -(1/(2πi)) log(1 - e^a)` on the universal covering `𝒜` of `0 < |a| < 2π`.
The
covering is realized as the half-plane `Re σ < log 2π`, with `a = e^σ`; the interval `(-2π, 0)` is
lifted to the line `Im σ = π`, where the logarithm is real (`X_real`). Since `1 - e^a = -a
(e^a-1)/a`,
the logarithm is `σ - iπ + log((e^a-1)/a)`. -/
noncomputable def X (σ : ℂ) : ℂ := -(1 / (2 * π * I)) * (σ - π * I + ell (exp σ))

/-- The half-plane `Re σ < log 2π`. -/
def cover : Set ℂ := {σ | σ.re < Real.log (2 * π)}

lemma isOpen_cover : IsOpen cover := isOpen_lt continuous_re continuous_const

lemma norm_exp_lt {σ : ℂ} (hσ : σ ∈ cover) : ‖exp σ‖ < 2 * π := by
  rw [Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt (by positivity)).1 hσ

lemma X_contOn : ContinuousOn X cover := by
  have h : ContinuousOn (fun σ => ell (exp σ)) cover :=
    ell_diff.continuousOn.comp Complex.continuous_exp.continuousOn
      (fun σ hσ => by simpa using norm_exp_lt hσ)
  unfold X
  exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add h)

lemma exp_X {σ : ℂ} (hσ : σ ∈ cover) : exp (-(2 * π * I * X σ)) = 1 - exp (exp σ) := by
  have e : -(2 * π * I * X σ) = σ - π * I + ell (exp σ) := by
    unfold X; field_simp [tpi_ne]
  rw [e, Complex.exp_add, exp_ell (norm_exp_lt hσ), Complex.exp_sub, Complex.exp_pi_mul_I]
  linear_combination -hq_mul (exp σ)

/-- `E(X(a)) = e^a`. -/
lemma E_X {σ : ℂ} (hσ : σ ∈ cover) : E (X σ) = exp (exp σ) := by
  rw [E, exp_X hσ]; ring

/-- On the lift of `(-2π, 0)` the function `X` is given by the real logarithm. -/
lemma X_real {t : ℝ} (ht : t < Real.log (2 * π)) :
    X (t + π * I) = -(1 / (2 * π * I)) * (Real.log (1 - Real.exp (-Real.exp t)) : ℝ) := by
  have hlt : ∀ s : ℝ, s < 2 * π → 0 ≤ s → ‖(-s : ℂ)‖ < 2 * π := by
    intro s hs hs0; rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs
  have hreal : ∀ s : ℝ, hq (-s : ℂ) = ((hq (-s : ℂ)).re : ℂ) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hq_zero]
    · have h1 := hq_mul (-s : ℂ)
      have h2 : hq (-s : ℂ) = (((Real.exp (-s) - 1) / (-s) : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff (by simpa using hs)]
        linear_combination h1
      rw [h2, Complex.ofReal_re]
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < (hq (-s : ℂ)).re := by
    intro s hs0
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp [hq_zero]
    · have h1 := hq_mul (-s : ℂ)
      rw [hreal s] at h1
      have h2 : -s * (hq (-s : ℂ)).re = Real.exp (-s) - 1 := by exact_mod_cast h1
      have h3 : Real.exp (-s) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      nlinarith
  have key := const_of_exp (U := Ico (0 : ℝ) (2 * π))
    (f := fun s : ℝ => ell (-s) - (Real.log (hq (-s : ℂ)).re : ℂ)) isPreconnected_Ico ?_ ?_
    (s := Real.exp t) (t := 0) ⟨(Real.exp_pos t).le, (Real.lt_log_iff_exp_lt (by positivity)).1 ht⟩
    ⟨le_rfl, by positivity⟩
  · simp only [Complex.ofReal_zero, neg_zero, ell_zero, hq_zero, Complex.one_re, Real.log_one,
      sub_zero] at key
    have h1 : exp ((t : ℂ) + π * I) = -(Real.exp t : ℝ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
    have h2 : ell (-(Real.exp t : ℝ)) = (Real.log (hq (-(Real.exp t : ℝ) : ℂ)).re : ℂ) := by
      linear_combination key
    unfold X
    rw [h1, h2]
    have h3 := hq_mul (-(Real.exp t : ℝ) : ℂ)
    rw [hreal] at h3
    have h4 : -Real.exp t * (hq (-(Real.exp t : ℝ) : ℂ)).re = Real.exp (-Real.exp t) - 1 := by
      exact_mod_cast h3
    have h5 : 1 - Real.exp (-Real.exp t) = Real.exp t * (hq (-(Real.exp t : ℝ) : ℂ)).re :=
        by linarith
    rw [h5, Real.log_mul (Real.exp_pos t).ne' (hpos _ (Real.exp_pos t).le).ne', Real.log_exp]
    push_cast; ring
  · refine ContinuousOn.sub ?_ ?_
    · refine ell_diff.continuousOn.comp (by fun_prop) (fun s hs => ?_)
      rw [mem_ball_zero_iff]; exact hlt s hs.2 hs.1
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun s hs => (hpos s
        hs.1).ne')
      exact (Complex.continuous_re.comp (hq_diff.continuous.comp (by fun_prop))).continuousOn
  · intro s hs
    rw [Complex.exp_sub, exp_ell (hlt s hs.2 hs.1), ← Complex.ofReal_exp, Real.exp_log (hpos s
        hs.1),
      ← hreal, div_self (hq_ne (hlt s hs.2 hs.1))]

/-- `a/(1 - e^a)`, with the value `-1` at 0. -/
noncomputable def kap (a : ℂ) : ℂ := -(hq a)⁻¹

/-- The field `g_a` of Section 16.4. -/
noncomputable def g (a x : ℂ) : ℂ := (kap a * exp (2 * π * I * x) - a) / (2 * π * I)

lemma kap_diffOn : DifferentiableOn ℂ kap (ball 0 (2 * π)) :=
  (hq_diff.differentiableOn.inv fun a ha => hq_ne (by simpa using ha)).neg

lemma V_cont : Continuous V := by unfold V; fun_prop

/-- `a V(X(a) + x) = g_a(x)`. -/
lemma V_X {σ : ℂ} (hσ : σ ∈ cover) (x : ℂ) : exp σ * V (X σ + x) = g (exp σ) x := by
  have h1 := exp_X hσ
  have h2 := hq_ne (norm_exp_lt hσ)
  have h3 := hq_mul (exp σ)
  have h4 : exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) = 1 := by rw [← Complex.exp_add]; simp
  have h5 : 1 - exp (exp σ) = -(exp σ * hq (exp σ)) := by linear_combination h3
  rw [h1, h5] at h4
  have h6 : exp σ * exp (2 * π * I * X σ) = kap (exp σ) := by
    unfold kap; field_simp; linear_combination -h4
  unfold V g
  rw [mul_add, Complex.exp_add, ← h6]; ring

/-! ## The setting -/

/-- What Section 16 uses of a satellite component `H` near its root.
* `k` is the denominator of `H`.
* `F v` is the return map `f_c^n` at `c = ψ_H(e^v)`, so the multiplier is `μ = e^v`.
* `z0 v = 0` is the critical point and `zh v = z_h = f_c^h(0)`.
* `w0 s, wh s, w2h s` are the points `w_0, w_h, w_{2h}` of the cycle `W`. They are not single
  valued in
  `v`, so they are functions of a logarithm `s` of `v`, as in Section 15.4 (i). -/
structure Comp where
  /-- The satellite denominator of the component. -/
  k : ℕ
  /-- The return map as a function of the chart parameter. -/
  F : ℂ → ℂ → ℂ
  /-- The first marked point of the critical orbit in the passage. -/
  z0 : ℂ → ℂ
  /-- The critical orbit point at the shift index. -/
  zh : ℂ → ℂ
  /-- The first moving point of the satellite cycle. -/
  w0 : ℂ → ℂ
  /-- The moving satellite point at the shift index. -/
  wh : ℂ → ℂ
  /-- The moving satellite point at twice the shift index. -/
  w2h : ℂ → ℂ

namespace Comp
variable (c : Comp)

/-- The visit `u_j = u_{j,0} = z_{jn}`. -/
def u (j : ℕ) (v : ℂ) : ℂ := (c.F v)^[j] (c.z0 v)
/-- The visit `u_{j,h} = z_{jn+h}`. -/
def uh (j : ℕ) (v : ℂ) : ℂ := (c.F v)^[j] (c.zh v)
/-- The unit `e_j = u_{j,h} - u_j` of the chart at the turn `j` in the phase 0. -/
def e (j : ℕ) (v : ℂ) : ℂ := c.uh j v - c.u j v
/-- `δ_0 = w_h - w_0`. -/
def d0 (s : ℂ) : ℂ := c.wh s - c.w0 s
/-- `δ_h = w_{2h} - w_h`. -/
def dh (s : ℂ) : ℂ := c.w2h s - c.wh s
/-- The chart at the turn `j` in the phase 0. -/
def ch (j : ℕ) (v x : ℂ) : ℂ := c.u j v + c.e j v * x
/-- The displacement of the return map in the chart at the turn `j`. -/
noncomputable def D (j : ℕ) (v x : ℂ) : ℂ := (c.F v (c.ch j v x) - c.ch j v x) / c.e j v
/-- `V_0(x) = (R_0(x) - x)/(μ - 1)`, the first variation in the directed coordinate at `w_0`. -/
noncomputable def V0 (s x : ℂ) : ℂ :=
  (c.F (exp s) (c.w0 s + c.d0 s * x) - (c.w0 s + c.d0 s * x)) / (c.d0 s * (exp (exp s) - 1))

end Comp

/-- **Hypotheses of the passage estimates**, for a family `S` of components (in the paper: all
satellite
components in chains). All `o(1)` terms are cutoffs. Every field is a numbered statement of
[Jas26b], or
notation of its Sections 14 to 16, and all of them are NEW (Jaswal). None is proved here for the
actual
quadratic family. The estimates for `w_0(s)` are assumed for every logarithm `s` of `v`; another
logarithm renames `w_0` to some `w_{mh}`, so this uses that Propositions 15.5 and 15.6 are uniform
in `i`:
* `analytic`: `F`, `z_0`, `z_h` are polynomials in `z` and `c = ψ_H(e^v)`, and `ψ_H` extends to a
  disk of
  absolute radius about `μ = 1` (Lemma 4.1).
* `fixed`, `mult`, `d0_ne`: `w_0` is a fixed point of `F` with multiplier `μ = e^v`, and `w_h ≠ w_0`
  (Section 15.1; the definition of `W`).
* `lemma_16_4`: the points `z_0, …, z_{(J+1)n}` are distinct for `|Jv| ≤ 2π - ε`; only `e_J ≠ 0`
  is used.
* `prop_15_5b`: `δ_{i+h}/δ_i → 1`, at `i = 0`.
* `prop_15_6a`: `V_i → V` uniformly on `|x| ≤ A`, at `i = 0`.
* `prop_16_3`: formula (16.1) in the phases `0` and `h`. A compact subset of `𝒜` is a compact `K ⊆
  cover`,
  and the point `a = Jv` of `𝒜` is `s + log J`.
PROVED where used (`Visits.passageHyp`); the labels give the origin. -/
structure PassageHyp {ι : Type*} (S : ι → Comp) (r : ℝ) : Prop where
  r_pos : 0 < r
  analytic : ∀ i, AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (S i).F p.1 p.2) (ball 0 r ×ˢ univ)
  analytic_z0 : ∀ i, AnalyticOnNhd ℂ (S i).z0 (ball 0 r)
  analytic_zh : ∀ i, AnalyticOnNhd ℂ (S i).zh (ball 0 r)
  fixed : ∀ i s, ‖exp s‖ < r → (S i).F (exp s) ((S i).w0 s) = (S i).w0 s
  mult : ∀ i s, ‖exp s‖ < r → deriv ((S i).F (exp s)) ((S i).w0 s) = exp (exp s)
  d0_ne : ∀ i s, ‖exp s‖ < r → (S i).d0 s ≠ 0
  lemma_16_4 : ∀ ε : ℝ, 0 < ε → ε < 2 * π → ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J →
    ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → (S i).e J v ≠ 0
  prop_15_5b : ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
    ‖(S i).dh s / (S i).d0 s - 1‖ ≤ δ
  prop_15_6a : ∀ A δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
    ∀ x, ‖x‖ ≤ A → ‖(S i).V0 s x - V x‖ ≤ δ
  prop_16_3 : ∀ K : Set ℂ, IsCompact K → K ⊆ cover → ∀ r' : ℝ, 0 < r' → r' ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, s + Real.log J ∈ K →
      ∀ j : ℕ, r' * J ≤ j → j ≤ J →
        ‖((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s - X (s + Real.log j)‖ ≤ δ ∧
        ‖((S i).uh j (exp s) - (S i).wh s) / (S i).dh s - X (s + Real.log j)‖ ≤ δ

/-! ## Uniformity over compact sets -/

lemma unif {P Y : Type*} [PseudoMetricSpace P] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {f : P × Y → ℂ} {p₀ : P} (hf : ∀ y ∈ K, ContinuousAt f (p₀, y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ p, dist p p₀ < δ' → ∀ y ∈ K, ‖f (p, y) - f (p₀, y)‖ < δ := by
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p y => ‖f (p, y) - f (p₀, y)‖ < δ) (fun y hy => by
      have h1 : ContinuousAt (fun z : P × Y => f (p₀, z.2)) (p₀, y) :=
        ContinuousAt.comp (f := fun z : P × Y => (p₀, z.2)) (hf y hy) (by fun_prop)
      have h2 : ContinuousAt (fun z : P × Y => ‖f z - f (p₀, z.2)‖) (p₀, y) := ((hf y hy).sub
          h1).norm
      exact h2.eventually_lt continuousAt_const (by simpa using hδ))
  obtain ⟨δ', h1, h2⟩ := Metric.eventually_nhds_iff.1 this
  exact ⟨δ', h1, fun p hp => h2 hp⟩

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma iter_analytic (i : ι) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r)) (j : ℕ) :
    AnalyticOnNhd ℂ (fun v => ((S i).F v)^[j] (f v)) (ball 0 r) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    intro v hv
    simp only [Function.iterate_succ_apply']
    exact (H.analytic i (v, _) ⟨hv, mem_univ _⟩).comp (f := fun v => (v, ((S i).F v)^[j] (f v)))
      (analyticAt_id.prod (ih v hv))

lemma u_an (i : ι) (j : ℕ) : AnalyticOnNhd ℂ ((S i).u j) (ball 0 r) :=
  iter_analytic H i (H.analytic_z0 i) j

lemma e_an (i : ι) (j : ℕ) : AnalyticOnNhd ℂ ((S i).e j) (ball 0 r) :=
  (iter_analytic H i (H.analytic_zh i) j).sub (u_an H i j)

lemma F_diff (i : ι) {v : ℂ} (hv : ‖v‖ < r) : Differentiable ℂ ((S i).F v) := fun z =>
  ((H.analytic i (v, z) ⟨by simpa using hv, mem_univ _⟩).comp (f := fun z => (v, z))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

lemma D_diffAt (i : ι) (j : ℕ) (x : ℂ) {v : ℂ} (hv : ‖v‖ < r) (he : (S i).e j v ≠ 0) :
    DifferentiableAt ℂ (fun v => (S i).D j v x) v := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  have h1 : AnalyticAt ℂ (fun v => (S i).ch j v x) v :=
    (u_an H i j v hv').add ((e_an H i j v hv').mul analyticAt_const)
  have h2 : AnalyticAt ℂ (fun v => (S i).F v ((S i).ch j v x)) v :=
    (H.analytic i (v, _) ⟨hv', mem_univ _⟩).comp (f := fun v => (v, (S i).ch j v x))
      (analyticAt_id.prod h1)
  exact ((h2.sub h1).div (e_an H i j v hv') he).differentiableAt

end

lemma log_natMul {J : ℕ} (hJ : 0 < J) {v : ℂ} (hv : v ≠ 0) :
    Complex.log v + Real.log J = Complex.log (J * v) := by
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := Complex.log_ofReal_mul this hv
  rw [← Complex.ofReal_natCast, h, Complex.ofReal_log this.le]
  push_cast; ring

/-- `|J (e^v - 1) - J v| ≤ |J v|² / J`. -/
lemma mul_exp_sub {J : ℕ} (hJ : 0 < J) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖J * (exp v - 1) - J * v‖ ≤ ‖J * v‖ ^ 2 / J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := Complex.norm_exp_sub_one_sub_id_le hv
  have e : J * (exp v - 1) - J * v = J * (exp v - 1 - v) := by ring
  rw [e, norm_mul, norm_mul, Complex.norm_natCast, le_div_iff₀ hJ']
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ J * J)]

/-- The return map in the chart, times `J`, as a function of the errors. -/
noncomputable def errMap (p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  p.1.2.1⁻¹ * (exp p.2.1 + p.1.2.2.1) * (V (X p.2.1 + p.1.1 + p.1.2.1 * p.2.2) + p.1.2.2.2)
lemma errMap_cont {y : ℂ × ℂ} (hy : y.1 ∈ cover) : ContinuousAt errMap ((0, 1, 0, 0), y) := by
  have h2 : ContinuousAt X y.1 := X_contOn.continuousAt (isOpen_cover.mem_nhds hy)
  have h3 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => X p.2.1) ((0, 1, 0, 0), y) :=
    ContinuousAt.comp (g := X) (x := (((0, 1, 0, 0), y) : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)))
      (f := fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.2.1) h2
      (continuous_fst.comp continuous_snd).continuousAt
  have c1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.1) := by fun_prop
  have c2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.1) := by fun_prop
  have c3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.2.1) := by fun_prop
  have c4 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.2.2) := by fun_prop
  have c5 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.2.2) := by fun_prop
  have c6 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => exp p.2.1) := by fun_prop
  have h5 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      X p.2.1 + p.1.1 + p.1.2.1 * p.2.2) ((0, 1, 0, 0), y) :=
    (h3.add c1.continuousAt).add (c2.mul c5).continuousAt
  have h4 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      V (X p.2.1 + p.1.1 + p.1.2.1 * p.2.2)) ((0, 1, 0, 0), y) :=
    ContinuousAt.comp (g := V) V_cont.continuousAt h5
  have h6 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.1⁻¹) ((0, 1, 0, 0), y) :=
    ContinuousAt.inv₀ c2.continuousAt (by simp)
  have h7 := (h6.mul (c6.add c3).continuousAt).mul (h4.add c4.continuousAt)
  unfold errMap
  exact h7

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- `e_J/δ_0 → 1` and the position of the chart at the turn `J` in the directed coordinate at
`w_0`, for
`Jv` in a compact subset of `𝒜` and all turns `r'J ≤ j ≤ J`. This is the first part of the proof of
Proposition 16.5(a). -/
lemma e_div_d0 {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) {r' : ℝ} (hr' : 0 < r')
    (hr1 : r' ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ,
      s + Real.log J ∈ K → ∀ j : ℕ, r' * J ≤ j → j ≤ J →
        ‖(S i).e j (exp s) / (S i).d0 s - 1‖ ≤ δ ∧
        ‖((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s - X (s + Real.log j)‖ ≤ δ := by
  -- the points `s + log j` stay in a compact set
  set K' : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc (Real.log r') 0) with hK'
  have hK'c : IsCompact K' := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK's : K' ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨hσ, ht⟩, rfl⟩
    have := hKc hσ
    simp only [cover, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at this ⊢
    linarith [ht.2]
  obtain ⟨M, hM⟩ := (hK'c.image_of_continuousOn (X_contOn.mono hK's)).isBounded.exists_norm_le
  have hM' : ∀ σ ∈ K', ‖X σ‖ ≤ M := fun σ hσ => hM _ (mem_image_of_mem X hσ)
  set M' := |M| + 2 with hM'def
  have hM'pos : 0 < M' := by positivity
  set δ₁ := min (δ / 4) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  obtain ⟨k₁, J₁, h1⟩ := H.prop_16_3 K hK hKc r' hr' hr1 δ₁ hδ₁0
  obtain ⟨k₂, η, hη, h2⟩ := H.prop_15_5b (min (δ / (4 * M')) (1 / 2)) (by positivity)
  -- `exp s = e^σ / J` is small
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * π / min η (r / 2))
  have hηr : 0 < min η (r / 2) := lt_min hη (by linarith [H.r_pos])
  refine ⟨max k₁ k₂, max J₁ (max J₂ 1), fun i hi J hJ s hs j hj1 hj2 => ?_⟩
  have hJ1 : J₁ ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : J₂ ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have hJ3 : 1 ≤ J := ((le_max_right _ _).trans (le_max_right _ _)).trans hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ3
  have hjpos : (0 : ℝ) < j := (by positivity : (0 : ℝ) < r' * J).trans_le hj1
  have hes : ‖exp s‖ < min η (r / 2) := by
    have h3 := norm_exp_lt (hKc hs)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hJpos, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hJpos.le] at h3
    have h4 : 2 * π / min η (r / 2) < J := hJ₂.trans_le (by exact_mod_cast hJ2)
    rw [div_lt_iff₀ hηr] at h4
    by_contra h5
    push Not at h5
    nlinarith
  have hesr : ‖exp s‖ < r := hes.trans_le ((min_le_right _ _).trans (by linarith [H.r_pos]))
  have hd0 := H.d0_ne i s hesr
  obtain ⟨h3, h4⟩ := h1 i ((le_max_left _ _).trans hi) J hJ1 s hs j hj1 hj2
  have h5 := h2 i ((le_max_right _ _).trans hi) s (hes.le.trans (min_le_left _ _))
  have hmem : s + Real.log j ∈ K' := by
    refine ⟨(s + Real.log J, Real.log j - Real.log J), ⟨hs, ?_, ?_⟩, ?_⟩
    · rw [← Real.log_div hjpos.ne' hJpos.ne']
      exact Real.log_le_log hr' ((le_div_iff₀ hJpos).2 hj1)
    · have : Real.log j ≤ Real.log J := Real.log_le_log hjpos (by exact_mod_cast hj2)
      simp only []; linarith
    · push_cast; ring
  have h6 := hM' _ hmem
  set y₀ := ((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s with hy0
  set yh := ((S i).uh j (exp s) - (S i).wh s) / (S i).dh s with hyh
  set q := (S i).dh s / (S i).d0 s with hq
  set x := X (s + Real.log j) with hx
  have hδδ : δ₁ ≤ δ / 4 := min_le_left _ _
  refine ⟨?_, h3.trans (by linarith)⟩
  have hdh : (S i).dh s ≠ 0 := by
    intro h0
    have h7 : q = 0 := by rw [hq, h0, zero_div]
    have h8 : (1 : ℝ) ≤ min (δ / (4 * M')) (1 / 2) := by simpa [h7] using h5
    linarith [min_le_right (δ / (4 * M')) (1 / 2)]
  have e1 : (S i).e j (exp s) / (S i).d0 s - 1 = (q - 1) * yh + (yh - x) - (y₀ - x) := by
    have h7 : (S i).uh j (exp s) = (S i).wh s + (S i).dh s * yh := by
      rw [hyh, mul_div_cancel₀ _ hdh]; ring
    have h8 : (S i).u j (exp s) = (S i).w0 s + (S i).d0 s * y₀ := by
      rw [hy0, mul_div_cancel₀ _ hd0]; ring
    have h9 : (S i).wh s - (S i).w0 s = (S i).d0 s := rfl
    unfold Comp.e
    rw [h7, h8, hq]
    field_simp
    linear_combination h9
  have h7 : ‖yh‖ ≤ M' := by
    calc ‖yh‖ = ‖(yh - x) + x‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + |M| := add_le_add (h4.trans (min_le_right _ _)) (h6.trans (le_abs_self M))
      _ ≤ _ := by rw [hM'def]; linarith
  rw [e1]
  have h8 : ‖(q - 1) * yh‖ ≤ δ / 4 := by
    rw [norm_mul]
    calc _ ≤ δ / (4 * M') * M' :=
          mul_le_mul (h5.trans (min_le_left _ _)) h7 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ‖(q - 1) * yh‖ + ‖yh - x‖ + ‖y₀ - x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith
/-- **Proposition 16.5(a)** of [Jas26b] in the phase 0, for the notion of closeness used in the
paper
("as `k, J → ∞`, uniformly for `|a| ≤ 2π - ε` and `x` in compact sets"). -/
theorem prop_16_5a {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε →
      ‖v‖ < r ∧ (S i).e J v ≠ 0 ∧ ∀ x : ℂ, ‖x‖ ≤ R → ‖J * (S i).D J v x - g (J * v) x‖ ≤ δ := by
  obtain ⟨k₁, J₁, h1⟩ := H.lemma_16_4 (ε / 2) (by positivity) (by linarith)
  set A : ℝ := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  -- the circle `|a| = 2π - ε`, lifted to the covering
  set K : Set ℂ := (fun t : ℝ => (Real.log A : ℂ) + t * I) '' Icc (-π) π with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKs : K ⊆ cover := by
    rintro _ ⟨t, _, rfl⟩
    have : Real.log A < Real.log (2 * π) := Real.log_lt_log hA0 (by linarith)
    simpa [cover] using this
  -- the return map in the chart, as a function of the errors
  have hfc : ∀ y ∈ K ×ˢ closedBall (0 : ℂ) (max R 0), ContinuousAt errMap ((0, 1, 0, 0), y) :=
    fun y hy => errMap_cont (hKs hy.1)
  obtain ⟨δ', hδ', h2⟩ := unif (hKc.prod (isCompact_closedBall (0 : ℂ) (max R 0))) hfc hδ
  obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn (X_contOn.mono hKs)).isBounded.exists_norm_le
  have hM' : ∀ σ ∈ K, ‖X σ‖ ≤ M := fun σ hσ => hM _ (mem_image_of_mem X hσ)
  set δ₁ := min (δ' / 2) (1 / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁' : δ₁ < δ' := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k₂, J₂, h3⟩ := e_div_d0 H hKc hKs (r' := 1) one_pos le_rfl hδ₁0
  obtain ⟨k₃, η, hη, h4⟩ := H.prop_15_6a (|M| + 1 + 2 * max R 0) δ₁ hδ₁0
  obtain ⟨J₃, hJ₃⟩ := exists_nat_gt (2 * π / min η (min 1 r))
  obtain ⟨J₄, hJ₄⟩ := exists_nat_gt (A ^ 2 / δ₁)
  have hηr : 0 < min η (min 1 r) := lt_min hη (lt_min one_pos H.r_pos)
  refine ⟨max k₁ (max k₂ k₃), max J₁ (max J₂ (max J₃ (max J₄ 1))), by simp, fun i hi J hJ => ?_⟩
  simp only [max_le_iff] at hi hJ
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hJ1, hJ2, hJ3, hJ4, hJ5⟩ := hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ5
  have hJne : (J : ℂ) ≠ 0 := by exact_mod_cast hJpos.ne'
  have hsmall : ∀ v : ℂ, ‖(J : ℂ) * v‖ ≤ 2 * π → ‖v‖ < min η (min 1 r) := by
    intro v hv
    rw [norm_mul, Complex.norm_natCast] at hv
    have h5 : 2 * π / min η (min 1 r) < J := hJ₃.trans_le (by exact_mod_cast hJ3)
    rw [div_lt_iff₀ hηr] at h5
    by_contra h6
    push Not at h6
    nlinarith
  have hrr : min η (min 1 r) ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hgood : ∀ v : ℂ, ‖(J : ℂ) * v‖ < 2 * π - ε / 2 → ‖v‖ < r ∧ (S i).e J v ≠ 0 := fun v hv =>
    ⟨(hsmall v (by linarith)).trans_le hrr, h1 i hi1 J hJ1 v hv.le⟩
  -- the estimate on the circle
  have hcirc : ∀ v : ℂ, ‖(J : ℂ) * v‖ = A → ∀ x : ℂ, ‖x‖ ≤ R →
      ‖J * (S i).D J v x - g (J * v) x‖ ≤ δ := by
    intro v hv x hx
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; linarith
    obtain ⟨hvr, he⟩ := hgood v (by rw [hv]; linarith)
    have hvs := hsmall v (by rw [hv]; linarith)
    set s := Complex.log v with hs
    have hes : exp s = v := Complex.exp_log hv0
    set σ := s + Real.log J with hσ
    have hσv : σ = Complex.log (J * v) := log_natMul hJ5 hv0
    have hσK : σ ∈ K := by
      refine ⟨(J * v).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      rw [hσv, Complex.log, hv]
    have heσ : exp σ = J * v := by
      rw [hσv, Complex.exp_log (mul_ne_zero hJne hv0)]
    obtain ⟨h5, h6⟩ := h3 i hi2 J hJ2 s hσK J (by simp) le_rfl
    rw [hes] at h5 h6
    have hd0 := H.d0_ne i s (by rw [hes]; exact hvr)
    set ρ := (S i).e J v / (S i).d0 s with hρ
    set y₀ := ((S i).u J v - (S i).w0 s) / (S i).d0 s with hy0
    set t := (J : ℂ) * (exp v - 1) - J * v with ht
    set y := y₀ + ρ * x with hy
    set w := (S i).V0 s y - V y with hw
    have hρ0 : ρ ≠ 0 := div_ne_zero he hd0
    have hρ2 : ‖ρ‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' ρ 1
      rw [norm_one] at this
      linarith [min_le_right (δ' / 2) (1 / 2 : ℝ)]
    have hx' : ‖x‖ ≤ max R 0 := hx.trans (le_max_left _ _)
    have hyn : ‖y‖ ≤ |M| + 1 + 2 * max R 0 := by
      calc ‖y‖ = ‖(y₀ - X σ) + X σ + ρ * x‖ := by rw [hy]; ring_nf
        _ ≤ _ := norm_add₃_le
        _ ≤ δ₁ + M + 2 * max R 0 := by
            rw [norm_mul]
            exact add_le_add (add_le_add h6 (hM' σ hσK))
              (mul_le_mul hρ2 hx' (norm_nonneg _) zero_le_two)
        _ ≤ _ := by linarith [min_le_right (δ' / 2) (1 / 2 : ℝ), le_abs_self M]
    have hw' : ‖w‖ ≤ δ₁ := h4 i hi3 s (by rw [hes]; exact hvs.le.trans (min_le_left _ _)) y hyn
    have ht' : ‖t‖ ≤ δ₁ := by
      have h7 := mul_exp_sub hJ5 (hvs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [hv] at h7
      refine h7.trans ?_
      have h8 : A ^ 2 / δ₁ < J := hJ₄.trans_le (by exact_mod_cast hJ4)
      rw [div_lt_iff₀ hδ₁0] at h8
      rw [div_le_iff₀ hJpos]; linarith
    have key := h2 (y₀ - X σ, ρ, t, w) (by
      simp only [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨h6.trans_lt hδ₁', by rw [dist_eq_norm]; exact h5.trans_lt hδ₁', ht'.trans_lt hδ₁',
        hw'.trans_lt hδ₁'⟩) (σ, x) ⟨hσK, by simpa using hx'⟩
    have e1 : errMap ((y₀ - X σ, ρ, t, w), (σ, x)) = J * (S i).D J v x := by
      have hμ : exp v - 1 ≠ 0 := by
        intro h0
        have h8 : (J : ℂ) * v * hq (J * v) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero hJne hv0) (hq_ne (by rw [hv]; linarith))
        rw [hq_mul, Complex.exp_nat_mul, sub_eq_zero.1 h0, one_pow, sub_self] at h8
        exact h8 rfl
      have h7 : (S i).ch J v x = (S i).w0 s + (S i).d0 s * y := by
        have h8 : (S i).u J v = (S i).w0 s + (S i).d0 s * y₀ := by
          rw [hy0, mul_div_cancel₀ _ hd0]; ring
        have h9 : (S i).e J v = (S i).d0 s * ρ := by rw [hρ, mul_div_cancel₀ _ hd0]
        rw [Comp.ch, h8, h9, hy]; ring
      have h8 : (S i).e J v = (S i).d0 s * ρ := by rw [hρ, mul_div_cancel₀ _ hd0]
      have h9 : V (X σ + (y₀ - X σ) + ρ * x) + w = (S i).V0 s y := by
        rw [hw, hy]; ring_nf
      simp only [errMap]
      rw [h9, heσ, Comp.D, h7, h8, Comp.V0, hes, ht]
      field_simp; ring
    have e2 : errMap ((0, 1, 0, 0), (σ, x)) = g (J * v) x := by
      simp only [errMap]
      rw [← heσ, ← V_X (hKs hσK)]; simp
    rw [e1, e2] at key
    exact key.le
  intro v hv
  obtain ⟨hvr, he⟩ := hgood v (by linarith)
  refine ⟨hvr, he, fun x hx => ?_⟩
  -- the maximum principle in `a`
  set G : ℂ → ℂ := fun a => J * (S i).D J (a / J) x - g a x with hG
  have hJa : ∀ a : ℂ, (J : ℂ) * (a / J) = a := fun a => by field_simp
  have hGd : DifferentiableOn ℂ G (ball 0 (2 * π - ε / 2)) := by
    intro a ha
    have ha' : ‖a‖ < 2 * π - ε / 2 := by simpa using ha
    obtain ⟨h5, h6⟩ := hgood (a / J) (by rw [hJa]; exact ha')
    have h7 : DifferentiableAt ℂ (fun a : ℂ => (S i).D J (a / J) x) a :=
      (D_diffAt H i J x h5 h6).comp a (f := fun a : ℂ => a / J) (by fun_prop)
    have h8 : DifferentiableAt ℂ kap a :=
      kap_diffOn.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
    have h9 : DifferentiableAt ℂ (fun a => g a x) a := by
      unfold g; exact ((h8.mul_const _).sub differentiableAt_id).div_const _
    exact ((h7.const_mul _).sub h9).differentiableWithinAt
  have hcl : closedBall (0 : ℂ) A ⊆ ball 0 (2 * π - ε / 2) := closedBall_subset_ball (by linarith)
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := G) (U := ball 0 A) (C := δ)
    isBounded_ball (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ hA0.ne']; exact hGd.mono hcl))
    (fun a ha => by
      rw [frontier_ball _ hA0.ne', mem_sphere_zero_iff_norm] at ha
      have h5 := hcirc (a / J) (by rw [hJa]; exact ha) x hx
      rwa [hJa] at h5) (z := J * v) (by
        rw [closure_ball _ hA0.ne', mem_closedBall_zero_iff]; exact hv)
  simp only [hG] at this
  rwa [mul_div_cancel_left₀ _ hJne] at this

end

/-! ## The sets `𝒩` and `𝒩'` -/

/-- The open `1/8`-neighborhood `𝒩` of the segment `[-1/2, 0]`. -/
noncomputable def Nn : Set ℂ := thickening (1 / 8) (segment ℝ (-1 / 2 : ℂ) 0)

/-- The closed `1/4`-neighborhood `𝒩'` of the segment `[-1/2, 0]`. -/
noncomputable def Nn' : Set ℂ := cthickening (1 / 4) (segment ℝ (-1 / 2 : ℂ) 0)

lemma Nn_convex : Convex ℝ Nn := (convex_segment _ _).thickening _
lemma Nn_open : IsOpen Nn := isOpen_thickening

lemma seg_sub {x : ℂ} (hx : x ∈ segment ℝ (-1 / 2 : ℂ) 0) : ‖x‖ ≤ 1 / 2 ∧ x.im = 0 := by
  constructor
  · have : segment ℝ (-1 / 2 : ℂ) 0 ⊆ closedBall 0 (1 / 2) :=
      (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset (by simp) (by simp)
    simpa using this hx
  · obtain ⟨a, b, _, _, _, rfl⟩ := hx
    simp

lemma Nn'_sub {x : ℂ} (hx : x ∈ Nn') : ‖x‖ ≤ 3 / 4 ∧ |x.im| ≤ 1 / 4 := by
  have hc : IsCompact (segment ℝ (-1 / 2 : ℂ) 0) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  rw [Nn', hc.cthickening_eq_biUnion_closedBall (by norm_num)] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  obtain ⟨h1, h2⟩ := seg_sub hz
  rw [mem_closedBall, dist_eq_norm] at hxz
  constructor
  · have := norm_le_norm_add_norm_sub' x z
    linarith
  · have := (Complex.abs_im_le_norm (x - z)).trans hxz
    simpa [h2] using this

lemma Nn_ball {x : ℂ} (hx : x ∈ Nn) : closedBall x (1 / 8) ⊆ Nn' := by
  intro y hy
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  refine mem_cthickening_of_dist_le y z _ _ hz ?_
  rw [mem_closedBall] at hy
  linarith [dist_triangle y x z]

lemma Nn_sub : Nn ⊆ Nn' := fun _ hx => Nn_ball hx (mem_closedBall_self (by norm_num))

lemma ball_zero_sub : ball (0 : ℂ) (1 / 8) ⊆ Nn := fun _ hx =>
  mem_thickening_iff.2 ⟨0, right_mem_segment _ _ _, hx⟩

lemma ball_half_sub : ball (-1 / 2 : ℂ) (1 / 8) ⊆ Nn := fun _ hx =>
  mem_thickening_iff.2 ⟨-1 / 2, left_mem_segment _ _ _, hx⟩

lemma zero_mem_Nn : (0 : ℂ) ∈ Nn := ball_zero_sub (mem_ball_self (by norm_num))

lemma Nn_norm {x : ℂ} (hx : x ∈ Nn) : ‖x‖ ≤ 1 := by linarith [(Nn'_sub (Nn_sub hx)).1]

/-! ## The absolute constant `c_ω` -/

/-- A lower bound of `|g_0|` on `𝒩'`. -/
noncomputable def m0 : ℝ := Real.exp (-(π / 2)) / (2 * π)

lemma m0_pos : 0 < m0 := by unfold m0; positivity

lemma m0_le : m0 ≤ 1 := by
  unfold m0
  rw [div_le_one (by positivity)]
  have h1 : Real.exp (-(π / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [Real.pi_pos])
  linarith [Real.pi_gt_three]

lemma g_zero (x : ℂ) : g 0 x = -exp (2 * π * I * x) / (2 * π * I) := by
  simp [g, kap, hq_zero]

lemma norm_tpi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
  simp [abs_of_pos Real.pi_pos]

lemma norm_exp_tpi (x : ℂ) : ‖exp (2 * π * I * x)‖ = Real.exp (-(2 * π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma norm_g_zero {x : ℂ} (hx : x ∈ Nn') : m0 ≤ ‖g 0 x‖ := by
  rw [g_zero, norm_div, norm_neg, norm_tpi, norm_exp_tpi, m0]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have := (abs_le.1 (Nn'_sub hx).2).2
  nlinarith [Real.pi_pos]

lemma norm_exp_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖exp (2 * π * I * x)‖ ≤ Real.exp (2 * π) := by
  rw [norm_exp_tpi]
  refine Real.exp_le_exp.2 ?_
  have := (abs_le.1 ((Complex.abs_im_le_norm x).trans hx)).1
  nlinarith [Real.pi_pos]

lemma exists_cw : ∃ c C₁ : ℝ, 0 < c ∧ c < 1 / 8 ∧ 0 < C₁ ∧
    (∀ a : ℂ, ‖a‖ ≤ 2 * c → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖g a x - g 0 x‖ ≤ C₁ * ‖a‖) ∧
    2 * c * C₁ ≤ m0 / 4 ∧ 2 * c * (2 * C₁ / m0 ^ 2) ≤ 1 / 400 := by
  have hk : DifferentiableAt ℂ kap 0 :=
    kap_diffOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  obtain ⟨K, hK0, hK⟩ := hk.isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hK.bound
  have hm := m0_pos
  set C₁ := K * Real.exp (2 * π) + 1 with hC₁
  have hC0 : 0 < C₁ := by positivity
  set c := min (min (ρ / 4) (1 / 16)) (min (m0 / (8 * C₁)) (m0 ^ 2 / (1600 * C₁))) with hc
  have hcpos : 0 < c := by positivity
  have h1 : c ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : c ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : c ≤ m0 / (8 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : c ≤ m0 ^ 2 / (1600 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, C₁, hcpos, by linarith, hC0, fun a ha x hx => ?_, ?_, ?_⟩
  · have h5 : ‖kap a - kap 0‖ ≤ K * ‖a‖ := by
      simpa using hρ' (y := a) (by rw [dist_zero_right]; linarith)
    have e : g a x - g 0 x = ((kap a - kap 0) * exp (2 * π * I * x) - a) / (2 * π * I) := by
      unfold g; ring
    rw [e, norm_div, norm_tpi, div_le_iff₀ (by positivity)]
    have h6 : ‖(kap a - kap 0) * exp (2 * π * I * x)‖ ≤ K * ‖a‖ * Real.exp (2 * π) := by
      rw [norm_mul]; exact mul_le_mul h5 (norm_exp_le hx) (norm_nonneg _) (by positivity)
    have h7 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    calc _ ≤ K * ‖a‖ * Real.exp (2 * π) + ‖a‖ := (norm_sub_le _ _).trans (add_le_add_left h6 _)
      _ = C₁ * ‖a‖ * 1 := by rw [hC₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  · rw [le_div_iff₀ (by positivity)] at h3; linarith
  · rw [le_div_iff₀ (by positivity)] at h4
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

/-- The absolute constant `c_ω` of Lemma 16.7. It depends on `g_a` only, not on the family. -/
noncomputable def cw : ℝ := Classical.choose exists_cw
/-- The bound on the chart in the passage estimate supplied by `exists_cw`. -/
noncomputable def C1 : ℝ := Classical.choose (Classical.choose_spec exists_cw)
lemma cw_spec : 0 < cw ∧ cw < 1 / 8 ∧ 0 < C1 ∧
    (∀ a : ℂ, ‖a‖ ≤ 2 * cw → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖g a x - g 0 x‖ ≤ C1 * ‖a‖) ∧
    2 * cw * C1 ≤ m0 / 4 ∧ 2 * cw * (2 * C1 / m0 ^ 2) ≤ 1 / 400 :=
  Classical.choose_spec (Classical.choose_spec exists_cw)
lemma cw_pos : 0 < cw := cw_spec.1

/-- The constant in Lemma 16.7(a). -/
noncomputable def C2 : ℝ := 2 * C1 / m0 ^ 2
/-- The displacement at the turn `j` is at most `C0/j`. -/
noncomputable def C0 : ℝ := Real.exp (2 * π) + 2
lemma C0_pos : 0 < C0 := by unfold C0; positivity
lemma C2_pos : 0 < C2 := by unfold C2; have := cw_spec.2.2.1; have := m0_pos; positivity

/-! ## Incoming and outgoing coordinates -/

namespace Comp
variable (c : Comp)

/-- `A_j(P)`, the integral of `ω` from `u_j` to `P` along the segment, which lies in the convex set
`u_j + e_j 𝒩` when `P` does. By `Est.segInt_eq` the integral does not depend on the path there. -/
noncomputable def A (j : ℕ) (v P : ℂ) : ℂ := segInt (om (c.F v)) (c.u j v) P
/-- `b_j(P) = -A_j(P) - 2j`. -/
noncomputable def b (j : ℕ) (v P : ℂ) : ℂ := -c.A j v P - 2 * j
/-- `A_j(x) = A_j(u_j + e_j x)`. -/
noncomputable def Ax (j : ℕ) (v x : ℂ) : ℂ := c.A j v (c.ch j v x)
/-- `b_j(x) = b_j(u_j + e_j x)`. -/
noncomputable def bx (j : ℕ) (v x : ℂ) : ℂ := c.b j v (c.ch j v x)

lemma ch_deriv (j : ℕ) (v x : ℂ) : HasDerivAt (c.ch j v) (c.e j v) x := by
  have := ((hasDerivAt_id x).const_mul (c.e j v)).const_add (c.u j v)
  rw [mul_one] at this
  exact this

end Comp

lemma E_deriv (x : ℂ) : HasDerivAt E (2 * π * I * exp (-(2 * π * I * x))) x := by
  unfold E
  have := (((hasDerivAt_id x).const_mul (2 * π * I : ℂ)).neg.cexp).const_sub 1
  refine this.congr_deriv ?_
  simp; ring

/-- The basic estimates at one turn, for one component and one parameter. -/
structure Est (c : Comp) (j : ℕ) (v : ℂ) (δ : ℝ) : Prop where
  diff : Differentiable ℂ (c.F v)
  he : c.e j v ≠ 0
  hD : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖c.D j v x‖ ≤ C0 / j
  hD0 : ∀ x ∈ Nn', c.D j v x ≠ 0
  hom : ∀ x ∈ Nn, ‖-(c.e j v * om (c.F v) (c.ch j v x)) / j - 2 * π * I * exp (-(2 * π * I * x))‖
    ≤ C2 * ‖j * v‖ + δ

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma exists_est {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, J₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v δ := by
  obtain ⟨hc0, hc1, hC1, hg, hc2, -⟩ := cw_spec
  have hm := m0_pos
  have hm1 := m0_le
  set δ' := min (m0 / 4) (m0 ^ 2 * δ / 4) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨k₀, J₁, hJ₁, h1⟩ := prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 1 hδ'0
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (16 * C0 / (m0 * δ))
  refine ⟨k₀, max J₁ J₂, hJ₁.trans (le_max_left _ _), fun i hi j hj v hv => ?_⟩
  obtain ⟨hvr, he, h2⟩ := h1 i hi j ((le_max_left _ _).trans hj) v
    (by linarith [Real.pi_gt_three])
  refine ⟨hvr, ?_⟩
  have hdF := F_diff H i hvr
  have hjpos : (0 : ℝ) < j := by
    have : 1 ≤ j := hJ₁.trans ((le_max_left _ _).trans hj)
    exact_mod_cast this
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hjpos.ne'
  set a := (j : ℂ) * v with ha
  have hCa : C1 * ‖a‖ ≤ m0 / 4 := by nlinarith [norm_nonneg a]
  have h3 : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖j * (S i).D j v x - g 0 x‖ ≤ C1 * ‖a‖ + δ' := by
    intro x hx
    calc _ = ‖(j * (S i).D j v x - g a x) + (g a x - g 0 x)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [h2 x hx, hg a hv x hx]
  have hDle : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖(S i).D j v x‖ ≤ C0 / j := by
    intro x hx
    rw [le_div_iff₀ hjpos]
    have h4 := norm_le_norm_add_norm_sub' (j * (S i).D j v x) (g 0 x)
    rw [norm_mul, Complex.norm_natCast] at h4
    have h5 : ‖g 0 x‖ ≤ Real.exp (2 * π) := by
      rw [g_zero, norm_div, norm_neg, norm_tpi]
      exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans (norm_exp_le hx)
    have h6 := h3 x hx
    have h7 : δ' ≤ m0 / 4 := min_le_left _ _
    unfold C0; linarith
  have hlow : ∀ x ∈ Nn', m0 / 2 ≤ ‖j * (S i).D j v x‖ := by
    intro x hx
    have h4 := norm_g_zero hx
    have h5 := h3 x (by linarith [(Nn'_sub hx).1])
    have h6 := norm_le_norm_add_norm_sub (j * (S i).D j v x) (g 0 x)
    have h7 : δ' ≤ m0 / 4 := min_le_left _ _
    linarith
  have hD0 : ∀ x ∈ Nn', (S i).D j v x ≠ 0 := by
    intro x hx h0
    have := hlow x hx
    rw [h0, mul_zero, norm_zero] at this
    linarith
  refine ⟨hdF, he, hDle, hD0, fun x hx => ?_⟩
  -- the derivative of the displacement
  have hdD : ∀ x : ℂ, HasDerivAt ((S i).D j v) (deriv ((S i).F v) ((S i).ch j v x) - 1) x := by
    intro x
    have hc := (S i).ch_deriv j v x
    have := (((hdF _).hasDerivAt.comp x hc).sub hc).div_const ((S i).e j v)
    refine this.congr_deriv ?_
    field_simp
  have hx1 := hx
  have hxN' := Nn_sub hx
  set d := deriv ((S i).F v) ((S i).ch j v x) - 1 with hd
  have hdb : ‖d‖ ≤ 8 * C0 / j := by
    have h4 := cauchy isOpen_univ (f := (S i).D j v) (z := x) (r := 1 / 8) (M := C0 / j)
      (fun y _ => (hdD y).differentiableAt.differentiableWithinAt) (by norm_num) (subset_univ _)
      (fun w hw => hDle w (by linarith [(Nn'_sub (Nn_ball hx hw)).1]))
    rw [(hdD x).deriv] at h4
    refine h4.trans (le_of_eq ?_); ring
  have hDx := hD0 x hxN'
  set Dx := (S i).D j v x with hDxdef
  have hg0 : g 0 x ≠ 0 := norm_pos_iff.1 (hm.trans_le (norm_g_zero hxN'))
  have e1 : (S i).e j v * om ((S i).F v) ((S i).ch j v x) = (1 + d / 2) / Dx := by
    have h4 : (S i).F v ((S i).ch j v x) - (S i).ch j v x = (S i).e j v * Dx := by
      rw [hDxdef, Comp.D, mul_div_cancel₀ _ he]
    rw [om, h4, hd]; field_simp; ring
  have e2 : (2 * π * I * exp (-(2 * π * I * x)) : ℂ) = -(1 / g 0 x) := by
    rw [g_zero, Complex.exp_neg]
    have := Complex.exp_ne_zero (2 * π * I * x)
    have := tpi_ne
    field_simp
  have hjD : j * Dx ≠ 0 := mul_ne_zero hjne hDx
  have e3 : -((S i).e j v * om ((S i).F v) ((S i).ch j v x)) / j
      - 2 * π * I * exp (-(2 * π * I * x))
      = (j * Dx - g 0 x) / (j * Dx * g 0 x) - d / (2 * (j * Dx)) := by
    rw [e1, e2]; field_simp; ring
  rw [e3]
  have h4 := hlow x hxN'
  have h5 := norm_g_zero hxN'
  have h6 : ‖(j * Dx - g 0 x) / (j * Dx * g 0 x)‖ ≤ (C1 * ‖a‖ + δ') / (m0 ^ 2 / 2) := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) (h3 x (Nn_norm hx)) (by positivity) ?_
    rw [norm_mul]
    calc m0 ^ 2 / 2 = m0 / 2 * m0 := by ring
      _ ≤ _ := mul_le_mul h4 h5 hm.le (norm_nonneg _)
  have h7 : ‖d / (2 * (j * Dx))‖ ≤ 8 * C0 / j / m0 := by
    rw [norm_div]
    refine div_le_div₀ (by have := C0_pos; positivity) hdb hm ?_
    rw [norm_mul]; norm_num; norm_num at h4; linarith
  have h8 : 8 * C0 / j / m0 ≤ δ / 2 := by
    have h9 : 16 * C0 / (m0 * δ) < j := hJ₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hj)
    rw [div_lt_iff₀ (by positivity)] at h9
    rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have h9 : (C1 * ‖a‖ + δ') / (m0 ^ 2 / 2) ≤ C2 * ‖a‖ + δ / 2 := by
    have h10 : δ' ≤ m0 ^ 2 * δ / 4 := min_le_right _ _
    rw [div_le_iff₀ (by positivity), C2]
    have : (2 * C1 / m0 ^ 2 * ‖a‖ + δ / 2) * (m0 ^ 2 / 2) = C1 * ‖a‖ + m0 ^ 2 * δ / 4 := by
      field_simp; ring
    rw [this]; linarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

end

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ : ℝ} (h : Est c j v δ)
include h

lemma ch_ne {x : ℂ} (hx : x ∈ Nn') : c.F v (c.ch j v x) ≠ c.ch j v x := by
  intro h0
  have := h.hD0 x hx
  rw [Comp.D, h0, sub_self, zero_div] at this
  exact this rfl

omit h in
/-- The convex set `u_j + e_j 𝒩`. -/
lemma image_convex : Convex ℝ (c.ch j v '' Nn) := by
  have h1 := (Nn_convex.linear_image (LinearMap.mulLeft ℝ (c.e j v))).translate (c.u j v)
  convert h1 using 1
  rw [image_image]; rfl

lemma pos_ch (x : ℂ) : (c.ch j v x - c.u j v) / c.e j v = x := by
  have := h.he
  rw [Comp.ch]; field_simp; ring

lemma ch_pos (z : ℂ) : c.ch j v ((z - c.u j v) / c.e j v) = z := by
  have := h.he
  rw [Comp.ch]; field_simp; ring

lemma image_open : IsOpen (c.ch j v '' Nn) := by
  have : c.ch j v '' Nn = (fun z => (z - c.u j v) / c.e j v) ⁻¹' Nn := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [h.pos_ch] using hx
    · intro hz; exact ⟨_, hz, h.ch_pos z⟩
  rw [this]; exact Nn_open.preimage (by fun_prop)

lemma om_diff : DifferentiableOn ℂ (om (c.F v)) (c.ch j v '' Nn) :=
  om_diffOn h.image_open h.diff.differentiableOn (by
    rintro _ ⟨x, hx, rfl⟩; exact h.ch_ne (Nn_sub hx))

lemma exists_prim : ∃ Φ : ℂ → ℂ, (∀ z ∈ c.ch j v '' Nn, HasDerivAt Φ (om (c.F v) z) z) ∧
    ∀ z ∈ c.ch j v '' Nn, ∀ w ∈ c.ch j v '' Nn, segInt (om (c.F v)) z w = Φ w - Φ z := by
  obtain ⟨Φ, hΦ⟩ := exists_primitive image_convex h.image_open h.om_diff
  exact ⟨Φ, hΦ, fun z hz w hw => segInt_eq image_convex h.om_diff.continuousOn hΦ hz hw⟩

omit h in
lemma ch_zero : c.ch j v 0 = c.u j v := by simp [Comp.ch]

omit h in
lemma u_mem : c.u j v ∈ c.ch j v '' Nn := ⟨0, zero_mem_Nn, ch_zero⟩

lemma Ax_deriv {x : ℂ} (hx : x ∈ Nn) :
    HasDerivAt (c.Ax j v) (c.e j v * om (c.F v) (c.ch j v x)) x := by
  obtain ⟨Φ, h1, h2⟩ := h.exists_prim
  have hc := c.ch_deriv j v x
  have h3 := ((h1 _ (mem_image_of_mem _ hx)).comp x hc).sub_const (Φ (c.u j v))
  refine (h3.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Nn_open.mem_nhds hx] with y hy
  exact h2 _ u_mem _ (mem_image_of_mem _ hy)

omit h in
lemma Ax_zero : c.Ax j v 0 = 0 := by
  rw [Comp.Ax, ch_zero, Comp.A, segInt]; simp

/-- Lemma 16.7(a) at one turn, for `A_j`. -/
lemma Ax_est {x : ℂ} (hx : x ∈ Nn) :
    ‖-c.Ax j v x / j - E x‖ ≤ C2 * ‖j * v‖ + δ := by
  have h1 : ∀ y ∈ Nn, HasDerivWithinAt (fun y => -c.Ax j v y / j - E y)
      (-(c.e j v * om (c.F v) (c.ch j v y)) / j - 2 * π * I * exp (-(2 * π * I * y))) Nn y :=
    fun y hy => (((h.Ax_deriv hy).fun_neg.div_const _).fun_sub (E_deriv y)).hasDerivWithinAt
  have h2 := Nn_convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h.hom zero_mem_Nn hx
  have h3 : E 0 = 0 := by simp [E]
  have h4 : 0 ≤ C2 * ‖j * v‖ + δ := (norm_nonneg _).trans (h.hom 0 zero_mem_Nn)
  simp only [Ax_zero, h3, neg_zero, zero_div, sub_zero] at h2
  exact h2.trans (mul_le_of_le_one_right h4 (Nn_norm hx))

end Est

/-! ## Lemma 16.7 -/

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- **Lemma 16.7(a)** of [Jas26b]: `F` has no fixed point in `u_j + e_j 𝒩'`, and on `𝒩`
`-A_j(x)/j = E(x) + O(j|v|) + o(1)`, with the derivative. The constant `C` and `c_ω` are absolute,
and
the `o(1)` is a cutoff. -/
theorem lemma_16_7a : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k →
    ∀ j : ℕ, j₀ ≤ j → ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw →
      (∀ x ∈ Nn', (S i).F v ((S i).ch j v x) ≠ (S i).ch j v x) ∧
      ∀ x ∈ Nn, ‖-(S i).Ax j v x / j - E x‖ ≤ C * (j * ‖v‖) + δ ∧
        DifferentiableAt ℂ ((S i).Ax j v) x ∧
        ‖-deriv ((S i).Ax j v) x / j - deriv E x‖ ≤ C * (j * ‖v‖) + δ := by
  refine ⟨C2, C2_pos, fun δ hδ => ?_⟩
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H hδ
  refine ⟨k₀, j₀, fun i hi j hj v hv => ?_⟩
  obtain ⟨-, h2⟩ := h1 i hi j hj v hv
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have e : (j : ℝ) * ‖v‖ = ‖j * v‖ := by rw [norm_mul, Complex.norm_natCast]
  rw [e]
  refine ⟨fun x hx => h2.ch_ne hx, fun x hx => ⟨h2.Ax_est hx,
    (h2.Ax_deriv hx).differentiableAt, ?_⟩⟩
  rw [(h2.Ax_deriv hx).deriv, (E_deriv x).deriv]
  exact h2.hom x hx

end

lemma exp_small {w : ℂ} (hw : ‖w‖ ≤ 1 / 50) : ‖exp (-(2 * π * I * w)) - 1‖ ≤ 1 / 5 := by
  have h1 : ‖-(2 * π * I * w)‖ ≤ 2 * 3.15 * (1 / 50) := by
    rw [norm_neg, norm_mul, norm_tpi]
    exact mul_le_mul (by linarith [Real.pi_lt_d2]) hw (norm_nonneg _) (by norm_num)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -(2 * π * I * w)) (h1.trans (by norm_num))
  have h3 := norm_le_norm_add_norm_sub' (exp (-(2 * π * I * w)) - 1) (-(2 * π * I * w))
  nlinarith [norm_nonneg (-(2 * π * I * w))]

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} (h : Est c j v (1 / 400))
include h

lemma bx_deriv {x : ℂ} (hx : x ∈ Nn) :
    HasDerivAt (c.bx j v) (-(c.e j v * om (c.F v) (c.ch j v x))) x :=
  (h.Ax_deriv hx).fun_neg.sub_const _

omit h in
lemma small (hv : ‖j * v‖ ≤ 2 * cw) : C2 * ‖j * v‖ + 1 / 400 ≤ 1 / 200 := by
  have h1 := cw_spec.2.2.2.2.2
  have h2 := C2_pos
  have : C2 * ‖j * v‖ ≤ C2 * (2 * cw) := mul_le_mul_of_nonneg_left hv h2.le
  have h3 : C2 * (2 * cw) = 2 * cw * (2 * C1 / m0 ^ 2) := by rw [C2]; ring
  linarith

/-- `A_j` is close to `x ↦ -2πi j x` on `D(0, 1/50)`. -/
lemma Ax_incr (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hy : y ∈ ball (0 : ℂ) (1 / 50)) :
    ‖c.Ax j v x - c.Ax j v y - (-(2 * π * I * j)) * (x - y)‖ ≤ ‖(-(2 * π * I * j)
        : ℂ)‖ / 2 * ‖x - y‖ := by
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ Nn := (ball_subset_ball (by norm_num)).trans ball_zero_sub
  refine incr (convex_ball _ _) (fun z hz => h.Ax_deriv (hsub hz)) (fun z hz => ?_) hx hy
  have h1 := (h.hom z (hsub hz)).trans (small hv)
  have h2 := exp_small (w := z) (by rw [mem_ball_zero_iff] at hz; exact hz.le)
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  set a := c.e j v * om (c.F v) (c.ch j v z)
  have e : a - -(2 * π * I * j) = -(j * ((-a / j - 2 * π * I * exp (-(2 * π * I * z)))
      + 2 * π * I * (exp (-(2 * π * I * z)) - 1))) := by field_simp; ring
  have h3 : ‖(-a / j - 2 * π * I * exp (-(2 * π * I * z))) + 2 * π * I * (exp (-(2 * π * I * z))
      - 1)‖
      ≤ 1 / 200 + 2 * π * (1 / 5) := by
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_tpi]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [e, norm_neg, norm_neg, norm_mul, norm_mul, norm_tpi, Complex.norm_natCast]
  nlinarith [Real.pi_gt_three]

/-- `b_j` is close to `x ↦ -2πi j x + const` on `D(-1/2, 1/50)`. -/
lemma bx_incr (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (-1 / 2 : ℂ)
    (1 / 50))
    (hy : y ∈ ball (-1 / 2 : ℂ) (1 / 50)) :
    ‖c.bx j v x - c.bx j v y - (-(2 * π * I * j)) * (x - y)‖ ≤ ‖(-(2 * π * I * j)
        : ℂ)‖ / 2 * ‖x - y‖ := by
  have hsub : ball (-1 / 2 : ℂ) (1 / 50) ⊆ Nn := (ball_subset_ball (by norm_num)).trans
      ball_half_sub
  refine incr (convex_ball _ _) (fun z hz => h.bx_deriv (hsub hz)) (fun z hz => ?_) hx hy
  have h1 := (h.hom z (hsub hz)).trans (small hv)
  have h2 := exp_small (w := z - (-1 / 2)) (by rw [mem_ball, dist_eq_norm] at hz; exact hz.le)
  have e0 : exp (-(2 * π * I * z)) = -exp (-(2 * π * I * (z - (-1 / 2)))) := by
    have : -(2 * π * I * (z - (-1 / 2)) : ℂ) = -(2 * π * I * z) - π * I := by ring
    rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [e0] at h1
  set a := c.e j v * om (c.F v) (c.ch j v z)
  set q := exp (-(2 * π * I * (z - (-1 / 2))))
  have e : -a - -(2 * π * I * j) = j * ((-a / j - 2 * π * I * -q) - 2 * π * I * (q - 1)) := by
    field_simp; ring
  have h3 : ‖(-a / j - 2 * π * I * -q) - 2 * π * I * (q - 1)‖ ≤ 1 / 200 + 2 * π * (1 / 5) := by
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_tpi]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [e, norm_neg, norm_mul, norm_mul, norm_tpi, Complex.norm_natCast]
  nlinarith [Real.pi_gt_three]

lemma bx_half (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : ‖c.bx j v (-1 / 2)‖ ≤ j / 200 := by
  have h1 := (h.Ax_est (ball_half_sub (mem_ball_self (by norm_num)))).trans (small hv)
  have h2 : E (-1 / 2) = 2 := by
    have : -(2 * π * I * (-1 / 2) : ℂ) = π * I := by ring
    rw [E, this, Complex.exp_pi_mul_I]; norm_num
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have e : c.bx j v (-1 / 2) = j * (-c.Ax j v (-1 / 2) / j - E (-1 / 2)) := by
    rw [h2, Comp.bx, Comp.b, Comp.Ax]; field_simp
  rw [e, norm_mul, Complex.norm_natCast]
  calc _ ≤ (j : ℝ) * (1 / 200) := mul_le_mul_of_nonneg_left h1 hj.le
    _ = _ := by ring

omit h in
lemma norm_m : ‖(-(2 * π * I * j) : ℂ)‖ = 2 * π * j := by
  rw [norm_neg, norm_mul, norm_tpi, Complex.norm_natCast]

lemma exists_in (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    ∃ x ∈ ball (0 : ℂ) (1 / 200), c.Ax j v x = β := by
  have hsub : closedBall (0 : ℂ) (1 / 300) ⊆ ball 0 (1 / 50) := closedBall_subset_ball (by norm_num)
  obtain ⟨x, hx, hxβ⟩ := solve (f := c.Ax j v) (c := 0) (m := -(2 * π * I * j)) (β := β)
    (r := 1 / 300) (by norm_num) (by rw [← norm_pos_iff, norm_m]; positivity)
    (fun x hx y hy => h.Ax_incr hj hv (hsub hx) (hsub hy)) (by
      rw [Ax_zero, zero_sub, norm_neg, norm_m]; nlinarith [Real.pi_gt_d2])
  exact ⟨x, closedBall_subset_ball (by norm_num) hx, hxβ⟩

lemma exists_out (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), c.bx j v x = β := by
  have hsub : closedBall (-1 / 2 : ℂ) (49 / 10000) ⊆ ball (-1 / 2) (1 / 50) :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨x, hx, hxβ⟩ := solve (f := c.bx j v) (c := -1 / 2) (m := -(2 * π * I * j)) (β := β)
    (r := 49 / 10000) (by norm_num) (by rw [← norm_pos_iff, norm_m]; positivity)
    (fun x hx y hy => h.bx_incr hj hv (hsub hx) (hsub hy)) (by
      have h1 := norm_sub_le (c.bx j v (-1 / 2)) β
      have h2 := h.bx_half hj hv
      rw [norm_m]; nlinarith [Real.pi_gt_d2])
  exact ⟨x, closedBall_subset_ball (by norm_num) hx, hxβ⟩

lemma Ax_lips (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hy : y ∈ ball (0 : ℂ) (1 / 50)) : π * j * ‖x - y‖ ≤ ‖c.Ax j v x - c.Ax j v y‖ ∧
      ‖c.Ax j v x - c.Ax j v y‖ ≤ 3 * π * j * ‖x - y‖ := by
  have := lips (h.Ax_incr hj hv hx hy)
  rw [norm_m] at this
  constructor
  · calc _ = _ := by ring
      _ ≤ _ := this.1
  · calc _ ≤ _ := this.2
      _ = _ := by ring

lemma bx_lips (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (-1 / 2 : ℂ)
    (1 / 50))
    (hy : y ∈ ball (-1 / 2 : ℂ) (1 / 50)) : π * j * ‖x - y‖ ≤ ‖c.bx j v x - c.bx j v y‖ ∧
      ‖c.bx j v x - c.bx j v y‖ ≤ 3 * π * j * ‖x - y‖ := by
  have := lips (h.bx_incr hj hv hx hy)
  rw [norm_m] at this
  constructor
  · calc _ = _ := by ring
      _ ≤ _ := this.1
  · calc _ ≤ _ := this.2
      _ = _ := by ring

lemma Ax_inj (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : InjOn (c.Ax j v) (ball 0 (1 / 50)) := by
  intro x hx y hy hxy
  have := (h.Ax_lips hj hv hx hy).1
  rw [hxy, sub_self, norm_zero] at this
  have h1 : 0 < π * j := by positivity
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

lemma bx_inj (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : InjOn (c.bx j v) (ball (-1 / 2)
    (1 / 50)) := by
  intro x hx y hy hxy
  have := (h.bx_lips hj hv hx hy).1
  rw [hxy, sub_self, norm_zero] at this
  have h1 : 0 < π * j := by positivity
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

end Est

/-- **Lemma 16.7(b), (c)** of [Jas26b], with `c'_ω = 1/100`. -/
theorem lemma_16_7bc {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) :
    ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j → ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw →
      (InjOn ((S i).Ax j v) (ball 0 (1 / 50)) ∧ InjOn ((S i).bx j v) (ball (-1 / 2) (1 / 50)) ∧
      (∀ x ∈ ball (0 : ℂ) (1 / 50), ∀ y ∈ ball (0 : ℂ) (1 / 50),
        π * j * ‖x - y‖ ≤ ‖(S i).Ax j v x - (S i).Ax j v y‖ ∧
          ‖(S i).Ax j v x - (S i).Ax j v y‖ ≤ 3 * π * j * ‖x - y‖) ∧
      (∀ x ∈ ball (-1 / 2 : ℂ) (1 / 50), ∀ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
        π * j * ‖x - y‖ ≤ ‖(S i).bx j v x - (S i).bx j v y‖ ∧
          ‖(S i).bx j v x - (S i).bx j v y‖ ≤ 3 * π * j * ‖x - y‖)) ∧
      (∀ β : ℂ, ‖β‖ < 1 / 100 * j → ∃! x, x ∈ ball (0 : ℂ) (1 / 200) ∧ (S i).Ax j v x = β) ∧
      (∀ b : ℂ, ‖b‖ < 1 / 100 * j → ∃! x, x ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧ (S i).bx j v x = b) :=
          by
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  refine ⟨k₀, j₀, fun i hi j hj v hv => ?_⟩
  obtain ⟨-, h2⟩ := h1 i hi j hj v hv
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have s1 : ball (0 : ℂ) (1 / 200) ⊆ ball 0 (1 / 50) := ball_subset_ball (by norm_num)
  have s2 : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) := ball_subset_ball (by norm_num)
  refine ⟨⟨h2.Ax_inj hjpos hv, h2.bx_inj hjpos hv, fun x hx y hy => h2.Ax_lips hjpos hv hx hy,
    fun x hx y hy => h2.bx_lips hjpos hv hx hy⟩, fun β hβ => ?_, fun β hβ => ?_⟩
  · obtain ⟨x, hx, hxβ⟩ := h2.exists_in hjpos hv (β := β) (by linarith)
    exact ⟨x, ⟨hx, hxβ⟩, fun y hy => h2.Ax_inj hjpos hv (s1 hy.1) (s1 hx) (hy.2.trans hxβ.symm)⟩
  · obtain ⟨x, hx, hxβ⟩ := h2.exists_out hjpos hv (β := β) (by linarith)
    exact ⟨x, ⟨hx, hxβ⟩, fun y hy => h2.bx_inj hjpos hv (s2 hy.1) (s2 hx) (hy.2.trans hxβ.symm)⟩

/-! ## Holomorphic dependence -/

lemma param_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {G : P × ℂ → ℂ} {p₀ : P}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G (p₀, (t : ℂ))) :
    DifferentiableAt ℂ (fun p => ∫ t in (0 : ℝ)..1, G (p, (t : ℂ))) p₀ := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p t => AnalyticAt ℂ G (p, (t : ℂ))) (fun t ht => by
      have hc : ContinuousAt (fun z : P × ℝ => (z.1, (z.2 : ℂ))) (p₀, t) := by fun_prop
      exact hc.eventually (hG t ht).eventually_analyticAt)
  have hpair : ∀ (p : P) (t : ℝ), HasFDerivAt (fun p : P => (p, (t : ℂ)))
      (ContinuousLinearMap.inl ℂ P ℂ) p := fun p t => hasFDerivAt_prodMk_left p (t : ℂ)
  have hfd : ∀ (p : P) (t : ℝ), AnalyticAt ℂ G (p, (t : ℂ)) →
      HasFDerivAt (fun p => G (p, (t : ℂ))) ((fderiv ℂ G (p, (t : ℂ))).comp
        (ContinuousLinearMap.inl ℂ P ℂ)) p := fun p t h =>
    h.differentiableAt.hasFDerivAt.comp p (hpair p t)
  have hemb : Continuous (fun z : P × ℝ => (z.1, (z.2 : ℂ))) := by fun_prop
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (f := fun p (t : ℝ) => G (p, (t : ℂ))) h1 ?_ ?_ ?_).differentiableAt
  · rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    have h2 : ContinuousAt G (p, (t : ℂ)) := (hp t ht).continuousAt
    exact (ContinuousAt.comp (f := fun z : P × ℝ => (z.1, (z.2 : ℂ))) (x := (p, t)) h2
      hemb.continuousAt).continuousWithinAt
  · intro t ht p hp
    rw [uIcc_of_le zero_le_one] at ht
    exact (hfd p t (hp t ht)).differentiableAt.differentiableWithinAt
  · have h3 : ContinuousOn (fun z : P × ℝ => (fderiv ℂ G (z.1, (z.2 : ℂ))).comp
        (ContinuousLinearMap.inl ℂ P ℂ)) ({p | ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G (p, (t : ℂ))}
          ×ˢ uIcc (0 : ℝ) 1) := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      rw [uIcc_of_le zero_le_one] at ht
      have h2 : ContinuousAt (fderiv ℂ G) (p, (t : ℂ)) := (hp t ht).fderiv.continuousAt
      have h4 := ContinuousAt.comp (f := fun z : P × ℝ => (z.1, (z.2 : ℂ))) (x := (p, t)) h2
        hemb.continuousAt
      exact (h4.clm_comp continuousAt_const).continuousWithinAt
    refine h3.congr ?_
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact (hfd p t (hp t ht)).fderiv

/-- A function with a lower Lipschitz bound has nonzero derivative. -/
lemma deriv_ne_of_low {f : ℂ → ℂ} {b x₀ : ℂ} {m : ℝ} (hm : 0 < m) (hf : HasDerivAt f b x₀)
    (hlow : ∀ᶠ y in 𝓝 x₀, m * ‖y - x₀‖ ≤ ‖f y - f x₀‖) : b ≠ 0 := by
  rintro rfl
  have h1 := (hasDerivAt_iff_isLittleO.1 hf).def (half_pos hm)
  have h2 : ∀ᶠ y in 𝓝 x₀, y = x₀ := by
    filter_upwards [h1, hlow] with y h3 h4
    simp only [smul_zero, sub_zero] at h3
    have : ‖y - x₀‖ ≤ 0 := by
      have h5 : m * ‖y - x₀‖ ≤ m / 2 * ‖y - x₀‖ := h4.trans h3
      nlinarith [norm_nonneg (y - x₀)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have h3 : ∀ᶠ y in 𝓝[≠] x₀, False := by
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h4 h5
    exact h5 h4
  exact (h3.exists).elim fun _ h => h

/-- The implicit function theorem in the form used here: a solution `x(p)` of `G(p, x(p)) = const`
is differentiable, when `G` is differentiable at the point and has a lower Lipschitz bound in `x`.
-/
lemma implicit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {G : P × ℂ → ℂ} {x : P → ℂ}
    {p₀ : P} {m : ℝ} (hm : 0 < m) (hG : DifferentiableAt ℂ G (p₀, x p₀))
    (hc : ∀ᶠ p in 𝓝 p₀, G (p, x p) = G (p₀, x p₀))
    (hlow : ∀ᶠ p in 𝓝 p₀, m * ‖x p - x p₀‖ ≤ ‖G (p, x p) - G (p, x p₀)‖)
    (hlow' : ∀ᶠ y in 𝓝 (x p₀), m * ‖y - x p₀‖ ≤ ‖G (p₀, y) - G (p₀, x p₀)‖) :
    DifferentiableAt ℂ x p₀ := by
  set L := fderiv ℂ G (p₀, x p₀) with hL
  have hL' : HasFDerivAt G L (p₀, x p₀) := hG.hasFDerivAt
  have hy : HasDerivAt (fun y => G (p₀, y)) (L (0, 1)) (x p₀) := by
    have := hL'.comp (x p₀) (hasFDerivAt_prodMk_right p₀ (x p₀))
    exact this.hasDerivAt.congr_deriv (by simp)
  have hb := deriv_ne_of_low hm hy hlow'
  set b := L (0, 1) with hbdef
  have hp : HasFDerivAt (fun p => G (p, x p₀)) (L.comp (ContinuousLinearMap.inl ℂ P ℂ)) p₀ :=
    hL'.comp p₀ (hasFDerivAt_prodMk_left p₀ (x p₀))
  -- `x` is Lipschitz at `p₀`
  have hO : (fun p => x p - x p₀) =O[𝓝 p₀] fun p => p - p₀ := by
    have h1 : (fun p => x p - x p₀) =O[𝓝 p₀] fun p => G (p, x p₀) - G (p₀, x p₀) := by
      refine Asymptotics.IsBigO.of_bound m⁻¹ ?_
      filter_upwards [hc, hlow] with p h2 h3
      rw [h2, norm_sub_rev (G (p₀, x p₀))] at h3
      rw [inv_mul_eq_div, le_div_iff₀ hm]; linarith
    exact h1.trans hp.isBigO_sub
  have hcont : Tendsto x (𝓝 p₀) (𝓝 (x p₀)) := by
    have h1 : Tendsto (fun p => p - p₀) (𝓝 p₀) (𝓝 0) := by
      have : ContinuousAt (fun p => p - p₀) p₀ := by fun_prop
      simpa [ContinuousAt] using this
    have h2 := (hO.trans_tendsto h1).add_const (x p₀)
    simpa using h2
  have ho : (fun p => L (p - p₀, x p - x p₀)) =o[𝓝 p₀] fun p => p - p₀ := by
    have h1 := (hasFDerivAt_iff_isLittleO.1 hL').comp_tendsto
      ((tendsto_id (α := P)).prodMk_nhds hcont)
    have h2 : (fun p => ((p, x p) : P × ℂ) - (p₀, x p₀)) =O[𝓝 p₀] fun p => p - p₀ :=
      Asymptotics.IsBigO.prod_left (Asymptotics.isBigO_refl _ _) hO
    have h3 := (h1.trans_isBigO h2).neg_left
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hc] with p h4
    simp only [Function.comp, id, h4, sub_self, zero_sub, neg_neg, Prod.mk_sub_mk]
  refine (?_ : HasFDerivAt x (-(b⁻¹ • L.comp (ContinuousLinearMap.inl ℂ P ℂ))) p₀).differentiableAt
  rw [hasFDerivAt_iff_isLittleO]
  refine (ho.const_mul_left b⁻¹).congr_left fun p => ?_
  have h1 : L (p - p₀, x p - x p₀) = L (p - p₀, 0) + (x p - x p₀) * b := by
    have : ((p - p₀, x p - x p₀) : P × ℂ) = (p - p₀, 0) + (x p - x p₀) • (0, 1) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  rw [h1]
  simp only [_root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  field_simp; ring

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- `A_j(P)` is holomorphic in `(v, P)`. -/
lemma A_joint (i : ι) {j : ℕ} {v z : ℂ} {δ : ℝ} (hv : ‖v‖ < r) (h : Est (S i) j v δ)
    (hz : z ∈ (S i).ch j v '' Nn) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).A j p.1 p.2) (v, z) := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  set Fu : ℂ × ℂ → ℂ := fun p => (S i).F p.1 p.2 with hFu
  set G : (ℂ × ℂ) × ℂ → ℂ := fun q =>
    (fderiv ℂ Fu (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)) (0, 1) + 1) /
      (2 * (Fu (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1))
        - ((S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))) * (q.1.2 - (S i).u j q.1.1) with hG
  have key : DifferentiableAt ℂ (fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, G (p, (t : ℂ))) (v, z) := by
    refine param_int fun t ht => ?_
    have hu : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (S i).u j q.1.1) ((v, z), (t : ℂ)) :=
      AnalyticAt.comp (g := (S i).u j) (f := fun q : (ℂ × ℂ) × ℂ => q.1.1) (u_an H i j v hv')
        (analyticAt_fst.comp analyticAt_fst)
    have hz1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) ((v, z), (t : ℂ)) :=
      analyticAt_snd.comp analyticAt_fst
    have hv1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((v, z), (t : ℂ)) :=
      analyticAt_fst.comp analyticAt_fst
    have hd := hz1.sub hu
    have hpt := hu.add (analyticAt_snd.mul hd)
    have hpair := hv1.prod hpt
    have hmem : (S i).u j v + t * (z - (S i).u j v) ∈ (S i).ch j v '' Nn :=
      seg_mem Est.image_convex Est.u_mem hz ht
    obtain ⟨x, hx, hxe⟩ := hmem
    have hne := h.ch_ne (Nn_sub hx)
    rw [hxe] at hne
    have h1 : AnalyticAt ℂ Fu (v, (S i).u j v + t * (z - (S i).u j v)) :=
      H.analytic i (v, _) ⟨hv', mem_univ _⟩
    have h2 : AnalyticAt ℂ (fun p => fderiv ℂ Fu p (0, 1))
        (v, (S i).u j v + t * (z - (S i).u j v)) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp h1.fderiv
    have h3 := AnalyticAt.comp (g := Fu)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))
      h1 hpair
    have h4 := AnalyticAt.comp (g := fun p => fderiv ℂ Fu p (0, 1))
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))
      h2 hpair
    exact ((h4.add analyticAt_const).div (analyticAt_const.mul (h3.sub hpt))
      (mul_ne_zero two_ne_zero (sub_ne_zero.2 hne))).mul hd
  refine key.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, z), ‖p.1‖ < r :=
    (continuous_fst.norm.continuousAt (x := (v, z))).eventually_lt continuousAt_const hv
  filter_upwards [hev] with p hp
  rw [Comp.A, segInt]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 : ∀ w : ℂ, deriv ((S i).F p.1) w = fderiv ℂ Fu (p.1, w) (0, 1) := by
    intro w
    have h2 : DifferentiableAt ℂ Fu (p.1, w) :=
      (H.analytic i (p.1, w) ⟨by simpa using hp, mem_univ _⟩).differentiableAt
    have h3 : HasDerivAt ((S i).F p.1) (fderiv ℂ Fu (p.1, w) (0, 1)) w :=
      (h2.hasFDerivAt.comp w (hasFDerivAt_prodMk_right p.1 w)).hasDerivAt.congr_deriv (by simp)
    exact h3.deriv
  simp only [hG, om, h2, hFu]

end

/-! ## The points given by Lemma 16.7(c) -/

namespace Comp
variable (c : Comp)

/-- The point of the chart at the turn `j` near the position 0 with `A_j = β` (Lemma 16.7(c)). -/
noncomputable def xin (j : ℕ) (β v : ℂ) : ℂ := Function.invFunOn (c.Ax j v) (ball 0 (1 / 200)) β
/-- The point of the chart at the turn `j` near the position `-1/2` with `b_j = b` (Lemma
16.7(c)). -/
noncomputable def xout (j : ℕ) (b v : ℂ) : ℂ :=
  Function.invFunOn (c.bx j v) (ball (-1 / 2) (1 / 200)) b
/-- `χ_j^+(β, v) = A_{j+1}(F(P)) - β`. -/
noncomputable def chiP (j : ℕ) (β v : ℂ) : ℂ :=
  c.A (j + 1) v (c.F v (c.ch j v (c.xin j β v))) - β
/-- `χ_j^-(b, v) = b_{j-1}(F(P)) - b`. -/
noncomputable def chiM (j : ℕ) (b v : ℂ) : ℂ :=
  c.b (j - 1) v (c.F v (c.ch j v (c.xout j b v))) - b

end Comp

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} (h : Est c j v (1 / 400))
include h

lemma xin_spec (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    c.xin j β v ∈ ball (0 : ℂ) (1 / 200) ∧ c.Ax j v (c.xin j β v) = β := by
  have := h.exists_in hj hv hβ
  exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩

lemma xout_spec (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    c.xout j β v ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧ c.bx j v (c.xout j β v) = β := by
  have := h.exists_out hj hv hβ
  exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩

lemma eq_xin (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hβ : ‖c.Ax j v x‖ < j / 100) : x = c.xin j (c.Ax j v x) v := by
  obtain ⟨h1, h2⟩ := h.xin_spec hj hv hβ
  exact h.Ax_inj hj hv hx (ball_subset_ball (by norm_num) h1) h2.symm

lemma eq_xout (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 50)) (hβ : ‖c.bx j v x‖ < j / 100) :
    x = c.xout j (c.bx j v x) v := by
  obtain ⟨h1, h2⟩ := h.xout_spec hj hv hβ
  exact h.bx_inj hj hv hx (ball_subset_ball (by norm_num) h1) h2.symm

end Est

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma ch_joint (i : ι) (j : ℕ) {v x : ℂ} (hv : ‖v‖ < r) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch j p.1 p.2) (v, x) := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).u j p.1) (v, x) :=
    DifferentiableAt.comp (g := (S i).u j) (v, x) (u_an H i j v hv').differentiableAt
      differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).e j p.1) (v, x) :=
    DifferentiableAt.comp (g := (S i).e j) (v, x) (e_an H i j v hv').differentiableAt
      differentiableAt_fst
  exact h1.add (h2.mul differentiableAt_snd)

lemma Ax_joint (i : ι) {j : ℕ} {v x : ℂ} {δ : ℝ} (hv : ‖v‖ < r) (h : Est (S i) j v δ)
    (hx : x ∈ Nn) : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).Ax j p.1 p.2) (v, x) := by
  have h1 := A_joint H i hv h (mem_image_of_mem _ hx)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1, (S i).ch j p.1 p.2)) (v, x) :=
    differentiableAt_fst.prodMk (ch_joint H i j hv)
  exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A j p.1 p.2)
    (f := fun p : ℂ × ℂ => (p.1, (S i).ch j p.1 p.2)) (v, x) h1 h2

omit H in
/-- The parameters and the coordinates near a given one stay in the range. -/
lemma ev_range {j : ℕ} {β v : ℂ} (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (β, v), ‖j * p.2‖ < 2 * cw ∧ ‖p.1‖ < j / 100 := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖j * p.2‖) (β, v) := by fun_prop
  have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖) (β, v) := by fun_prop
  exact (h1.eventually_lt continuousAt_const hv).and (h2.eventually_lt continuousAt_const hβ)

lemma xin_diff (i : ι) {j : ℕ} (hj : (0 : ℝ) < j)
    (hE : ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) {β v : ℂ}
    (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (β, v) := by
  obtain ⟨hvr, h⟩ := hE v hv.le
  obtain ⟨h1, h2⟩ := h.xin_spec hj hv.le hβ
  have hs : ball (0 : ℂ) (1 / 200) ⊆ ball 0 (1 / 50) := ball_subset_ball (by norm_num)
  have hN : (S i).xin j β v ∈ Nn := ball_zero_sub (ball_subset_ball (by norm_num) h1)
  have hev := ev_range hv hβ
  refine implicit (m := π * j) (G := fun q : (ℂ × ℂ) × ℂ => (S i).Ax j q.1.2 q.2 - q.1.1)
    (by positivity) ?_ ?_ ?_ ?_
  · have h3 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xin j β v)
      := by
      fun_prop
    have h4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xin j β v) (Ax_joint H i hvr h hN)
          h3
    exact h4.sub (by fun_prop)
  · filter_upwards [hev] with p hp
    rw [((hE p.2 hp.1.le).2.xin_spec hj hp.1.le hp.2).2, h2]; simp
  · filter_upwards [hev] with p hp
    have h3 := (hE p.2 hp.1.le).2
    have := (h3.Ax_lips hj hp.1.le (hs (h3.xin_spec hj hp.1.le hp.2).1) (hs h1)).1
    simpa using this
  · filter_upwards [isOpen_ball.mem_nhds (hs h1)] with y hy
    simpa using (h.Ax_lips hj hv.le hy (hs h1)).1

lemma xout_diff (i : ι) {j : ℕ} (hj : (0 : ℝ) < j)
    (hE : ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) {β v : ℂ}
    (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).xout j p.1 p.2) (β, v) := by
  obtain ⟨hvr, h⟩ := hE v hv.le
  obtain ⟨h1, h2⟩ := h.xout_spec hj hv.le hβ
  have hs : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) := ball_subset_ball (by norm_num)
  have hN : (S i).xout j β v ∈ Nn := ball_half_sub (ball_subset_ball (by norm_num) h1)
  have hev := ev_range hv hβ
  refine implicit (m := π * j) (G := fun q : (ℂ × ℂ) × ℂ => (S i).bx j q.1.2 q.2 - q.1.1)
    (by positivity) ?_ ?_ ?_ ?_
  · have h3 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xout j β v)
      := by
      fun_prop
    have h4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xout j β v) (Ax_joint H i hvr h
          hN) h3
    exact (h4.neg.sub (differentiableAt_const (2 * (j : ℂ)))).sub (by fun_prop)
  · filter_upwards [hev] with p hp
    rw [((hE p.2 hp.1.le).2.xout_spec hj hp.1.le hp.2).2, h2]; simp
  · filter_upwards [hev] with p hp
    have h3 := (hE p.2 hp.1.le).2
    have := (h3.bx_lips hj hp.1.le (hs (h3.xout_spec hj hp.1.le hp.2).1) (hs h1)).1
    simpa using this
  · filter_upwards [isOpen_ball.mem_nhds (hs h1)] with y hy
    simpa using (h.bx_lips hj hv.le hy (hs h1)).1

omit H in
/-- `v' ` within `c_ω/(2j)` of `v` with `|jv| ≤ c_ω` satisfies `|jv'| ≤ 3c_ω/2`. -/
lemma near_v {j : ℕ} (hj : (0 : ℝ) < j) {v w : ℂ} (hv : ‖j * v‖ ≤ cw)
    (hw : w ∈ closedBall v (cw / (2 * j))) : ‖j * w‖ ≤ 3 / 2 * cw := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 : ‖j * (w - v)‖ ≤ cw / 2 := by
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ (j : ℝ) * (cw / (2 * j)) := mul_le_mul_of_nonneg_left hw hj.le
      _ = _ := by field_simp
  calc ‖j * w‖ = ‖j * (w - v) + j * v‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **Lemma 16.7(d)** of [Jas26b]. -/
theorem lemma_16_7d : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ cw →
      (∀ x ∈ Nn, DifferentiableAt ℂ (fun v => (S i).Ax j v x) v ∧
        ‖deriv (fun v => (S i).Ax j v x) v‖ ≤ C * j ^ 2 ∧
        DifferentiableAt ℂ (fun v => (S i).bx j v x) v ∧
        ‖deriv (fun v => (S i).bx j v x) v‖ ≤ C * j ^ 2) ∧
      ∀ β : ℂ, ‖β‖ < 1 / 100 * j →
        DifferentiableAt ℂ (fun v => (S i).xin j β v) v ∧
        ‖deriv (fun v => (S i).xin j β v) v‖ ≤ C * j ∧
        DifferentiableAt ℂ (fun v => (S i).xout j β v) v ∧
        ‖deriv (fun v => (S i).xout j β v) v‖ ≤ C * j := by
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  have hc := cw_pos
  set B := Real.exp (2 * π) + 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 * B / cw, by positivity, k₀, j₀, fun i hi j hj v hv => ?_⟩
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have hE := h1 i hi j hj
  have hR : 0 < cw / (2 * j) := by positivity
  set U : Set ℂ := {w | ‖j * w‖ < 2 * cw} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUs : closedBall v (cw / (2 * j)) ⊆ U := fun w hw => by
    have h2 := near_v hjpos hv hw
    have h3 : ‖j * w‖ < 2 * cw := by linarith
    exact h3
  have hvU : v ∈ U := hUs (mem_closedBall_self hR.le)
  have hEb : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖E x‖ ≤ Real.exp (2 * π) + 1 := by
    intro x hx
    have h2 := norm_exp_le (x := -x) (by rwa [norm_neg])
    have e : (2 * π * I * -x : ℂ) = -(2 * π * I * x) := by ring
    rw [e] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  constructor
  · intro x hx
    have hd : DifferentiableOn ℂ (fun v => (S i).Ax j v x) U := fun w hw => by
      obtain ⟨h2, h3⟩ := hE w (le_of_lt hw)
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, x)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2) (f := fun w => (w,
          x)) w
        (Ax_joint H i h2 h3 hx) h4).differentiableWithinAt
    have hb : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).Ax j w x‖ ≤ B * j := by
      intro w hw
      have h2 := hE w (le_of_lt (hUs hw))
      have h3 := (h2.2.Ax_est hx).trans (Est.small (le_of_lt (hUs hw)))
      have h4 := norm_le_norm_add_norm_sub' (-(S i).Ax j w x / j) (E x)
      have h5 := hEb x (Nn_norm hx)
      rw [norm_div, norm_neg, Complex.norm_natCast] at h4
      rw [← div_le_iff₀ hjpos]
      linarith
    have h2 := cauchy hUo hd hR hUs hb
    have h3 : B * j / (cw / (2 * j)) = 2 * B / cw * j ^ 2 := by field_simp
    have h4 := hd.differentiableAt (hUo.mem_nhds hvU)
    have h5 : HasDerivAt (fun v => (S i).bx j v x) (-deriv (fun v => (S i).Ax j v x) v) v :=
      h4.hasDerivAt.neg.sub_const _
    refine ⟨h4, h2.trans h3.le, h5.differentiableAt, ?_⟩
    rw [h5.deriv, norm_neg]; exact h2.trans h3.le
  · intro β hβ
    have hβ' : ‖β‖ < j / 100 := by linarith
    have hpair : ∀ w : ℂ, DifferentiableAt ℂ (fun w : ℂ => (β, w)) w := fun w => by fun_prop
    have hd1 : DifferentiableOn ℂ (fun v => (S i).xin j β v) U := fun w hw =>
      (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (f := fun w => (β, w)) w
        (xin_diff H i hjpos hE hw hβ') (hpair w)).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ (fun v => (S i).xout j β v) U := fun w hw =>
      (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xout j p.1 p.2) (f := fun w => (β, w)) w
        (xout_diff H i hjpos hE hw hβ') (hpair w)).differentiableWithinAt
    have hb1 : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).xin j β w‖ ≤ B := by
      intro w hw
      have := ((hE w (le_of_lt (hUs hw))).2.xin_spec hjpos (le_of_lt (hUs hw)) hβ').1
      rw [mem_ball_zero_iff] at this
      linarith [Real.exp_pos (2 * π)]
    have hb2 : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).xout j β w‖ ≤ B := by
      intro w hw
      have := ((hE w (le_of_lt (hUs hw))).2.xout_spec hjpos (le_of_lt (hUs hw)) hβ').1
      have := (Nn'_sub (Nn_sub (ball_half_sub (ball_subset_ball (by norm_num) this)))).1
      linarith [Real.exp_pos (2 * π)]
    have h3 : B / (cw / (2 * j)) = 2 * B / cw * j := by field_simp
    exact ⟨hd1.differentiableAt (hUo.mem_nhds hvU), (cauchy hUo hd1 hR hUs hb1).trans h3.le,
      hd2.differentiableAt (hUo.mem_nhds hvU), (cauchy hUo hd2 hR hUs hb2).trans h3.le⟩

end

/-! ## Lemma 16.8 -/

/-- The bounds of Lemma 16.8 for a transition `χ` at the turn `j` and the parameter `v`, for the
coordinates `|β| < R`: `|χ| ≤ C/j²`, `|∂_β χ| ≤ C/j³`, `|∂_v χ| ≤ C/j`. -/
def ChiBds (χ : ℂ → ℂ → ℂ) (j : ℕ) (v : ℂ) (C R : ℝ) : Prop :=
  ∀ β : ℂ, ‖β‖ < R → ‖χ β v‖ ≤ C / j ^ 2 ∧
    DifferentiableAt ℂ (fun β => χ β v) β ∧ ‖deriv (fun β => χ β v) β‖ ≤ C / j ^ 3 ∧
    DifferentiableAt ℂ (fun v => χ β v) v ∧ ‖deriv (fun v => χ β v) v‖ ≤ C / j

/-- `χTilde`, defined by: `β + χTilde(β, v)` is the solution `β'` of `β' + χ(β', v) = β` in `|β'|
< c'_ω j/2`. -/
noncomputable def chit (χ : ℂ → ℂ → ℂ) (j : ℕ) (β v : ℂ) : ℂ :=
  Function.invFunOn (fun β' => β' + χ β' v) (ball 0 (j / 200)) β - β

/-- Cauchy's estimates for a function of `(β, v)`. -/
lemma cauchy_two {χ : ℂ → ℂ → ℂ} {j : ℕ} {C R ϱ : ℝ} (hj : (0 : ℝ) < j) (hC : 0 < C) (hϱ : 0 < ϱ)
    (h1 : ∀ β v : ℂ, ‖β‖ < R → ‖j * v‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => χ p.1 p.2) (β, v))
    (h2 : ∀ β v : ℂ, ‖β‖ < R → ‖j * v‖ < 7 / 4 * cw → ‖χ β v‖ ≤ C / j ^ 2) {β v : ℂ}
    (hβ : ‖β‖ + ϱ < R) :
    (‖j * v‖ < 7 / 4 * cw → DifferentiableAt ℂ (fun β => χ β v) β ∧
      ‖deriv (fun β => χ β v) β‖ ≤ C / j ^ 2 / ϱ) ∧
    (‖j * v‖ ≤ cw → DifferentiableAt ℂ (fun v => χ β v) v ∧
      ‖deriv (fun v => χ β v) v‖ ≤ 2 * C / cw / j) := by
  have hc := cw_pos
  constructor
  · intro hv
    have hd : DifferentiableOn ℂ (fun β => χ β v) (ball 0 R) := fun w hw => by
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, v)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2) (f := fun w => (w, v)) w
        (h1 w v (by simpa using hw) hv) h4).differentiableWithinAt
    have hs : closedBall β ϱ ⊆ ball 0 R :=
      closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    exact ⟨hd.differentiableAt (isOpen_ball.mem_nhds (hs (mem_closedBall_self hϱ.le))),
      cauchy isOpen_ball hd hϱ hs fun w hw => h2 w v (by simpa using hs hw) hv⟩
  · intro hv
    have hβR : ‖β‖ < R := by linarith
    set U : Set ℂ := {w | ‖j * w‖ < 7 / 4 * cw} with hU
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hR : 0 < cw / (2 * j) := by positivity
    have hUs : closedBall v (cw / (2 * j)) ⊆ U := fun w hw => by
      have h3 := near_v hj hv hw
      have h4 : ‖j * w‖ < 7 / 4 * cw := by linarith
      exact h4
    have hd : DifferentiableOn ℂ (fun v => χ β v) U := fun w hw => by
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (β, w)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2) (f := fun w => (β, w)) w
        (h1 β w hβR hw) h4).differentiableWithinAt
    refine ⟨hd.differentiableAt (hUo.mem_nhds (hUs (mem_closedBall_self hR.le))), ?_⟩
    refine (cauchy hUo hd hR hUs fun w hw => h2 β w hβR (hUs hw)).trans (le_of_eq ?_)
    field_simp
/-- The part of Lemma 16.8 that follows from the bound of `χ` by Cauchy's estimates, including
(c). -/
lemma chi_bounds {χ : ℂ → ℂ → ℂ} {j : ℕ} {C : ℝ} (hC : 0 < C) (hj1 : 1 ≤ j) (hjC : 1600 * C ≤ j)
    (h1 : ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => χ p.1 p.2) (β, v))
    (h2 : ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw → ‖χ β v‖ ≤ C / j ^ 2) {v : ℂ}
    (hv : ‖j * v‖ ≤ cw) :
    ChiBds χ j v (C * (1600 + 2 / cw)) (j / 200) ∧
    InjOn (fun β => β + χ β v) (ball 0 (j / 200)) ∧
    ball 0 (j / 400) ⊆ (fun β => β + χ β v) '' ball 0 (j / 200) ∧
    (∀ β : ℂ, ‖β‖ < j / 400 → β + chit χ j β v ∈ ball (0 : ℂ) (j / 200) ∧
      (β + chit χ j β v) + χ (β + chit χ j β v) v = β) ∧
    ChiBds (chit χ j) j v (C * (1600 + 2 / cw)) (j / 400) := by
  have hc := cw_pos
  have hj : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2 : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ hj1'
  have hsm : C / j ^ 2 ≤ j / 1600 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsm2 : C / j ^ 2 ≤ 1 / (1600 * j) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hv' : ‖j * v‖ < 7 / 4 * cw := by linarith
  -- constants
  have k0 : C / j ^ 2 ≤ C * (1600 + 2 / cw) / j ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hC.le (by
      have : 0 < 2 / cw := by positivity
      linarith)) (by positivity)
  have k1 : ∀ K : ℝ, 0 < K → K ≤ 1600 → C / j ^ 2 / (j / K) ≤ C * (1600 + 2 / cw) / j ^ 3 := by
    intro K hK hK'
    have : C / j ^ 2 / (j / K) = C * K / j ^ 3 := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
    have : 0 < 2 / cw := by positivity
    linarith
  have k2 : 2 * C / cw / j ≤ C * (1600 + 2 / cw) / j := by
    refine div_le_div_of_nonneg_right ?_ hj.le
    have : 2 * C / cw = C * (2 / cw) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hinc : ∀ w : ℂ, ‖j * w‖ < 7 / 4 * cw → ∀ a ∈ ball (0 : ℂ) (j / 200),
      ∀ b ∈ ball (0 : ℂ) (j / 200),
        ‖(a + χ a w) - (b + χ b w) - 1 * (a - b)‖ ≤ ‖(1 : ℂ)‖ / 2 * ‖a - b‖ := by
    intro w hw a ha b hb
    have h3 : ∀ β ∈ ball (0 : ℂ) (j / 200), DifferentiableAt ℂ (fun β => χ β w) β ∧
        ‖deriv (fun β => χ β w) β‖ ≤ 1 / 2 := by
      intro β hβ
      rw [mem_ball_zero_iff] at hβ
      have h4 := (cauchy_two (ϱ := j / 200) hj hC (by positivity) h1 h2 (β := β) (v := w)
        (by linarith)).1 hw
      refine ⟨h4.1, h4.2.trans ?_⟩
      rw [div_le_iff₀ (by positivity)]
      refine hsm2.trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := incr (f := fun β => β + χ β w) (f' := fun β => 1 + deriv (fun β => χ β w) β) (m := 1)
      (κ := 1 / 2) (convex_ball (0 : ℂ) (j / 200))
      (fun β hβ => (hasDerivAt_id β).add (h3 β hβ).1.hasDerivAt)
      (fun β hβ => by simpa using (h3 β hβ).2) ha hb
    simpa using this
  have hinj : ∀ w : ℂ, ‖j * w‖ < 7 / 4 * cw → InjOn (fun β => β + χ β w) (ball 0 (j / 200)) := by
    intro w hw a ha b hb hab
    have h3 := (lips (hinc w hw a ha b hb)).1
    simp only at hab
    rw [hab, sub_self, norm_zero, norm_one] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hsol : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw →
      β + chit χ j β w ∈ ball (0 : ℂ) (j / 200) ∧
      (β + chit χ j β w) + χ (β + chit χ j β w) w = β := by
    intro β w hβ hw
    have hsub : closedBall β (2 * (C / j ^ 2)) ⊆ ball 0 (j / 200) :=
      closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    obtain ⟨y, hy, hy'⟩ := solve (f := fun β => β + χ β w) (c := β) (m := 1) (β := β)
      (r := 2 * (C / j ^ 2)) (by positivity) one_ne_zero
      (fun a ha b hb => hinc w hw a (hsub ha) b (hsub hb)) (by
        have := h2 β w (by linarith) hw
        simpa using this)
    have hex : ∃ a ∈ ball (0 : ℂ) (j / 200), (fun β => β + χ β w) a = β := ⟨y, hsub hy, hy'⟩
    have e : β + chit χ j β w = Function.invFunOn (fun β' => β' + χ β' w) (ball 0 (j / 200)) β := by
      rw [chit]; ring
    rw [e]
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hb2 : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw → ‖chit χ j β w‖ ≤ C / j ^ 2 := by
    intro β w hβ hw
    obtain ⟨h3, h4⟩ := hsol β w hβ hw
    rw [mem_ball_zero_iff] at h3
    have h5 := h2 _ w (by linarith : ‖β + chit χ j β w‖ < j / 100) hw
    have e : chit χ j β w = -χ (β + chit χ j β w) w := by linear_combination h4
    rw [e, norm_neg]; exact h5
  have hd2 : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => chit χ j p.1 p.2) (β, w) := by
    intro β w hβ hw
    obtain ⟨h3, h4⟩ := hsol β w hβ hw
    have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (β, w), ‖j * p.2‖ < 7 / 4 * cw ∧ ‖p.1‖ < 3 * j / 800 := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖j * p.2‖) (β, w) := by fun_prop
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖) (β, w) := by fun_prop
      exact (h1.eventually_lt continuousAt_const hw).and (h2.eventually_lt continuousAt_const hβ)
    have key : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 + chit χ j p.1 p.2) (β, w) := by
      refine implicit (m := 1 / 2) (G := fun q : (ℂ × ℂ) × ℂ => q.2 + χ q.2 q.1.2 - q.1.1)
        (by norm_num) ?_ ?_ ?_ ?_
      · rw [mem_ball_zero_iff] at h3
        have h5 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))
            ((β, w), β + chit χ j β w) := by fun_prop
        have h6 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2)
          (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) ((β, w), β + chit χ j β w)
          (h1 _ w (by linarith) hw) h5
        exact (differentiableAt_snd.add h6).sub (by fun_prop)
      · filter_upwards [hev] with p hp
        have h5 := (hsol p.1 p.2 hp.2 hp.1).2
        linear_combination h5 - h4
      · filter_upwards [hev] with p hp
        have := (lips (hinc p.2 hp.1 _ (hsol p.1 p.2 hp.2 hp.1).1 _ h3)).1
        rw [norm_one] at this
        simpa using this
      · filter_upwards [isOpen_ball.mem_nhds h3] with y hy
        have := (lips (hinc w hw y hy _ h3)).1
        rw [norm_one] at this
        simpa using this
    have h5 := key.sub (differentiableAt_fst (𝕜 := ℂ))
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp
  refine ⟨fun β hβ => ?_, hinj v hv', fun β hβ => ?_, fun β hβ => hsol β v (by linarith) hv',
    fun β hβ => ?_⟩
  · have h3 := cauchy_two (ϱ := j / 200) hj hC (by positivity) h1 h2 (β := β) (v := v) (by linarith)
    exact ⟨(h2 β v (by linarith) hv').trans k0, (h3.1 hv').1,
      (h3.1 hv').2.trans (k1 200 (by norm_num) (by norm_num)), (h3.2 hv).1, (h3.2 hv).2.trans k2⟩
  · rw [mem_ball_zero_iff] at hβ
    obtain ⟨h3, h4⟩ := hsol β v (by linarith) hv'
    exact ⟨_, h3, h4⟩
  · have h3 := cauchy_two (ϱ := j / 1600) hj hC (by positivity) hd2 hb2 (β := β) (v := v)
      (by linarith)
    exact ⟨(hb2 β v (by linarith) hv').trans k0, (h3.1 hv').1,
      (h3.1 hv').2.trans (k1 1600 (by norm_num) le_rfl), (h3.2 hv).1, (h3.2 hv).2.trans k2⟩

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ : ℝ} (h : Est c j v δ)
include h

lemma F_ch (x : ℂ) : c.F v (c.ch j v x) = c.ch j v (x + c.D j v x) := by
  have : c.e j v * c.D j v x = c.F v (c.ch j v x) - c.ch j v x := by
    rw [Comp.D, mul_div_cancel₀ _ h.he]
  have e : c.ch j v (x + c.D j v x) = c.ch j v x + c.e j v * c.D j v x := by
    simp only [Comp.ch]; ring
  rw [e, this]; ring

lemma u_succ : c.u (j + 1) v = c.ch j v (c.D j v 0) := by
  have := h.F_ch 0
  rw [ch_zero, zero_add] at this
  rw [← this, Comp.u, Function.iterate_succ_apply']; rfl

lemma e_succ : c.e (j + 1) v = c.e j v * (1 + c.D j v 1 - c.D j v 0) := by
  have h1 := h.F_ch 1
  have h2 : c.ch j v 1 = c.uh j v := by simp [Comp.ch, Comp.e]
  have h3 : c.uh (j + 1) v = c.F v (c.uh j v) := by
    rw [Comp.uh, Function.iterate_succ_apply']; rfl
  rw [Comp.e, h3, ← h2, h1, h.u_succ]
  simp only [Comp.ch]; ring

/-- The chart at the turn `j + 1` differs from the chart at the turn `j` by the translation `D(0)`
and
the factor `1 + D(1) - D(0)` (Proposition 16.5(c)). -/
lemma ch_succ (y : ℂ) : c.ch (j + 1) v y
    = c.ch j v (c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * y) := by
  rw [Comp.ch, h.u_succ, h.e_succ]; simp only [Comp.ch]; ring

/-- One step of `F` contributes `1 + O(j⁻²)` to the integral of `ω`. -/
lemma step_int {C : ℝ} (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 64 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ Nn) :
    ‖segInt (om (c.F v)) (c.ch j v x) (c.F v (c.ch j v x)) - 1‖ ≤ 64 * C * C0 ^ 2 / j ^ 2 := by
  have he : 0 < ‖c.e j v‖ := norm_pos_iff.2 h.he
  have := h6 (c.F v) (c.ch j v x) (‖c.e j v‖ / 8) (8 * C0 / j) (by positivity)
    (by rw [div_le_iff₀ hj]; linarith) h.diff.differentiableOn (fun z hz => ?_) (h.ch_ne (Nn_sub
        hx))
  · refine this.trans (le_of_eq ?_); field_simp; ring
  · set y := (z - c.u j v) / c.e j v with hy
    have hz' : c.ch j v y = z := h.ch_pos z
    have h1 : y ∈ closedBall x (1 / 8) := by
      rw [mem_ball, dist_eq_norm, ← hz'] at hz
      have e : c.ch j v y - c.ch j v x = c.e j v * (y - x) := by simp only [Comp.ch]; ring
      rw [e, norm_mul] at hz
      rw [mem_closedBall, dist_eq_norm]
      by_contra h2
      push Not at h2
      nlinarith
    have h2 := h.hD y (by linarith [(Nn'_sub (Nn_ball hx h1)).1])
    have h3 : c.F v z - z = c.e j v * c.D j v y := by
      rw [Comp.D, hz', mul_div_cancel₀ _ h.he]
    rw [h3, norm_mul]
    calc _ ≤ ‖c.e j v‖ * (C0 / j) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by field_simp

/-- The four points of the incoming transition. -/
lemma small_D (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖c.D j v x‖ ≤ 1 / 2000 := by
  refine (h.hD x hx).trans ?_
  rw [div_le_iff₀ hj]; linarith

end Est

lemma mem_zero {x : ℂ} (hx : ‖x‖ < 1 / 8) : x ∈ Nn := ball_zero_sub (by simpa using hx)
lemma mem_half {x : ℂ} (hx : ‖x - (-1 / 2)‖ < 1 / 8) : x ∈ Nn :=
  ball_half_sub (by simpa [dist_eq_norm] using hx)

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ δ' : ℝ}

/-- The incoming transition at one parameter: `F(P)` is in the chart at the turn `j + 1`, within
`1/50` of
the position 0, and `A_{j+1}(F(P)) = A_j(P) + O(j⁻²)`. -/
lemma step_in (h : Est c j v δ) (h' : Est c (j + 1) v δ') {C : ℝ}
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) (1 / 200)) :
    (∃ y ∈ ball (0 : ℂ) (1 / 50), c.F v (c.ch j v x) = c.ch (j + 1) v y) ∧
    ‖c.A (j + 1) v (c.F v (c.ch j v x)) - c.Ax j v x‖ ≤ 128 * C * C0 ^ 2 / j ^ 2 := by
  have hx' : ‖x‖ < 1 / 200 := by simpa using hx
  have d0 := h.small_D hj hjC (x := 0) (by simp)
  have d1 := h.small_D hj hjC (x := 1) (by simp)
  have dx := h.small_D hj hjC (x := x) (by linarith)
  have hC64 : 64 * C0 ≤ j := by linarith [C0_pos]
  constructor
  · set y := (c.F v (c.ch j v x) - c.u (j + 1) v) / c.e (j + 1) v with hy
    have hy1 : c.ch (j + 1) v y = c.F v (c.ch j v x) := h'.ch_pos _
    refine ⟨y, ?_, hy1.symm⟩
    rw [h.ch_succ, h.F_ch] at hy1
    have h1 : c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * y = x + c.D j v x := by
      have := congrArg (fun z => (z - c.u j v) / c.e j v) hy1
      simpa only [h.pos_ch] using this
    have h2 : y = x + c.D j v x - c.D j v 0 - (c.D j v 1 - c.D j v 0) * y := by
      linear_combination h1
    have h3 : ‖y‖ ≤ 1 / 200 + 1 / 2000 + 1 / 2000 + (1 / 2000 + 1 / 2000) * ‖y‖ := by
      calc ‖y‖ = _ := congrArg norm h2
        _ ≤ ‖x + c.D j v x - c.D j v 0‖ + ‖(c.D j v 1 - c.D j v 0) * y‖ := norm_sub_le _ _
        _ ≤ _ := by
          refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add hx'.le dx)) d0)) ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add d1 d0))
              (norm_nonneg _)
    rw [mem_ball_zero_iff]; linarith
  · obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have m1 : c.ch j v x ∈ c.ch j v '' Nn := mem_image_of_mem _ (mem_zero (by linarith))
    have m2 : c.F v (c.ch j v x) ∈ c.ch j v '' Nn := by
      rw [h.F_ch]; exact mem_image_of_mem _ (mem_zero ((norm_add_le _ _).trans_lt (by linarith)))
    have m3 : c.u (j + 1) v ∈ c.ch j v '' Nn := by
      rw [h.u_succ]; exact mem_image_of_mem _ (mem_zero (by linarith))
    have i1 := h.step_int h6 hj hC64 (x := x) (mem_zero (by linarith))
    have i2 := h.step_int h6 hj hC64 zero_mem_Nn
    have hFu : c.F v (c.ch j v 0) = c.u (j + 1) v := by
      rw [ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, ch_zero, hΦ _ u_mem _ m3] at i2
    rw [hΦ _ m1 _ m2] at i1
    rw [Comp.A, Comp.Ax, Comp.A, hΦ _ m3 _ m2, hΦ _ u_mem _ m1]
    have e : Φ (c.F v (c.ch j v x)) - Φ (c.u (j + 1) v) - (Φ (c.ch j v x) - Φ (c.u j v))
        = (Φ (c.F v (c.ch j v x)) - Φ (c.ch j v x) - 1) - (Φ (c.u (j + 1) v) - Φ (c.u j v) - 1) :=
            by
      ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add i1 i2
      _ = _ := by ring

/-- The outgoing transition at one parameter, from the turn `j + 1` to the turn `j`. -/
lemma step_out (h : Est c j v δ) {C : ℝ}
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 200)) :
    (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50), c.F v (c.ch (j + 1) v x) = c.ch j v y) ∧
    ‖c.b j v (c.F v (c.ch (j + 1) v x)) - c.bx (j + 1) v x‖ ≤ 128 * C * C0 ^ 2 / j ^ 2 := by
  have hx' : ‖x - (-1 / 2)‖ < 1 / 200 := by simpa [dist_eq_norm] using hx
  have hx1 : ‖x‖ ≤ 1 := by
    have h1 := norm_le_norm_add_norm_sub' x (-1 / 2)
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  have d0 := h.small_D hj hjC (x := 0) (by simp)
  have d1 := h.small_D hj hjC (x := 1) (by simp)
  have hC64 : 64 * C0 ≤ j := by linarith [C0_pos]
  set x' := c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * x with hx'def
  have hP : c.ch (j + 1) v x = c.ch j v x' := h.ch_succ x
  have hxx : ‖x' - (-1 / 2)‖ < 1 / 200 + 3 / 2000 := by
    have e : x' - (-1 / 2) = (x - (-1 / 2)) + (c.D j v 0 + (c.D j v 1 - c.D j v 0) * x) := by
      rw [hx'def]; ring
    rw [e]
    have h1 : ‖(c.D j v 1 - c.D j v 0) * x‖ ≤ (1 / 2000 + 1 / 2000) * 1 := by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add d1 d0)) hx1 (norm_nonneg _)
          (by norm_num)
    have h2 := norm_add_le (c.D j v 0) ((c.D j v 1 - c.D j v 0) * x)
    refine (norm_add_le _ _).trans_lt ?_
    linarith
  have hx'1 : ‖x'‖ ≤ 1 := by
    have h1 := norm_le_norm_add_norm_sub' x' (-1 / 2)
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  have dx := h.small_D hj hjC hx'1
  have hy : ‖x' + c.D j v x' - (-1 / 2)‖ < 1 / 50 := by
    have e : x' + c.D j v x' - (-1 / 2) = (x' - (-1 / 2)) + c.D j v x' := by ring
    rw [e]; refine (norm_add_le _ _).trans_lt ?_; linarith
  constructor
  · refine ⟨x' + c.D j v x', by simpa [dist_eq_norm] using hy, ?_⟩
    rw [hP, h.F_ch]
  · obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have m1 : c.ch j v x' ∈ c.ch j v '' Nn := mem_image_of_mem _ (mem_half (by linarith))
    have m2 : c.F v (c.ch j v x') ∈ c.ch j v '' Nn := by
      rw [h.F_ch]; exact mem_image_of_mem _ (mem_half (by linarith))
    have m3 : c.u (j + 1) v ∈ c.ch j v '' Nn := by
      rw [h.u_succ]; exact mem_image_of_mem _ (mem_zero (by linarith))
    have i1 := h.step_int h6 hj hC64 (x := x') (mem_half (by linarith))
    have i2 := h.step_int h6 hj hC64 zero_mem_Nn
    have hFu : c.F v (c.ch j v 0) = c.u (j + 1) v := by
      rw [ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, ch_zero, hΦ _ u_mem _ m3] at i2
    rw [hΦ _ m1 _ m2] at i1
    rw [Comp.b, Comp.bx, Comp.b, Comp.A, Comp.A, hP, hΦ _ u_mem _ m2, hΦ _ m3 _ m1]
    have e : -(Φ (c.F v (c.ch j v x')) - Φ (c.u j v)) - 2 * (j : ℂ)
        - (-(Φ (c.ch j v x') - Φ (c.u (j + 1) v)) - 2 * ((j + 1 : ℕ) : ℂ))
        = -(Φ (c.F v (c.ch j v x')) - Φ (c.ch j v x') - 1)
          - (Φ (c.u (j + 1) v) - Φ (c.u j v) - 1) := by
      push_cast; ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ = ‖Φ (c.F v (c.ch j v x')) - Φ (c.ch j v x') - 1‖ + ‖Φ (c.u (j + 1) v) - Φ (c.u j v)
          - 1‖ := by
          rw [norm_neg]
      _ ≤ _ := add_le_add i1 i2
      _ = _ := by ring

end Est

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- The two transitions: absolute constant, cutoffs, holomorphic dependence and the `O(j⁻²)` bound
on
the larger range `|β| < c'_ω j`, `|jv| < 7c_ω/4`. -/
lemma transitions : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    (∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) ∧
    ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw →
      (‖((j + 1 : ℕ) : ℂ) * v‖ < 2 * cw ∧ ‖((j - 1 : ℕ) : ℂ) * v‖ < 2 * cw) ∧
      ((∃ y ∈ ball (0 : ℂ) (1 / 50),
          (S i).F v ((S i).ch j v ((S i).xin j β v)) = (S i).ch (j + 1) v y) ∧
        ‖(S i).chiP j β v‖ ≤ C / j ^ 2 ∧
        DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).chiP j p.1 p.2) (β, v)) ∧
      ((∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
          (S i).F v ((S i).ch j v ((S i).xout j β v)) = (S i).ch (j - 1) v y) ∧
        ‖(S i).chiM j β v‖ ≤ C / j ^ 2 ∧
        DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).chiM j p.1 p.2) (β, v)) := by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt (2000 * C0)
  have hC0 := C0_pos
  have hc := cw_pos
  refine ⟨512 * C * C0 ^ 2, by positivity, k₀, max (j₀ + 1) (max (j₁ + 1) 8), by simp,
    fun i hi j hj => ?_⟩
  simp only [max_le_iff] at hj
  obtain ⟨hj2, hj3, hj4⟩ := hj
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have hl0 : j₀ ≤ l := by omega
  have hl1 : j₁ ≤ l := by omega
  have hl7 : (7 : ℝ) ≤ l := by exact_mod_cast (by omega : 7 ≤ l)
  have hlpos : (0 : ℝ) < l := by linarith
  have hlC : 2000 * C0 ≤ l := hj₁.le.trans (by exact_mod_cast hl1)
  have hjcast : ((l + 1 : ℕ) : ℝ) = l + 1 := by push_cast; ring
  have hjpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  refine ⟨h1 i hi (l + 1) (by omega), fun β v hβ hv => ?_⟩
  have hvn : ∀ m : ℕ, ‖(m : ℂ) * v‖ = m * ‖v‖ := fun m => by rw [norm_mul, Complex.norm_natCast]
  have hn := norm_nonneg v
  have hr : ‖((l + 1 + 1 : ℕ) : ℂ) * v‖ < 2 * cw ∧ ‖((l + 1 - 1 : ℕ) : ℂ) * v‖ < 2 * cw := by
    rw [hvn] at hv ⊢
    rw [hvn]
    have e1 : ((l + 1 + 1 : ℕ) : ℝ) = l + 2 := by push_cast; ring
    have e2 : ((l + 1 - 1 : ℕ) : ℝ) = l := by simp
    rw [hjcast] at hv
    rw [e1, e2]
    constructor <;> nlinarith
  refine ⟨hr, ?_⟩
  have hv2 : ‖((l + 1 : ℕ) : ℂ) * v‖ < 2 * cw := by linarith
  have hE := h1 i hi (l + 1) (by omega)
  obtain ⟨hvr, E1⟩ := hE v hv2.le
  obtain ⟨-, E2⟩ := h1 i hi (l + 1 + 1) (by omega) v hr.1.le
  obtain ⟨-, E0⟩ := h1 i hi l hl0 v (by simpa using hr.2.le)
  have hFj : ∀ z : ℂ, DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).F p.1 p.2) (v, z) := fun z =>
    (H.analytic i (v, z) ⟨by simpa using hvr, mem_univ _⟩).differentiableAt
  have hsnd : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) (β, v) := differentiableAt_snd
  have hbound : 128 * C * C0 ^ 2 / (l : ℝ) ^ 2 ≤ 512 * C * C0 ^ 2 / ((l + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hjcast]
    have : ((l : ℝ) + 1) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have hp : 0 < C * C0 ^ 2 := by positivity
    nlinarith
  constructor
  · obtain ⟨hx, hxβ⟩ := E1.xin_spec hjpos hv2.le hβ
    obtain ⟨⟨y, hy, hFy⟩, h2⟩ := E1.step_in E2 h6 hjpos (hlC.trans (by rw [hjcast]; linarith)) hx
    refine ⟨⟨y, hy, hFy⟩, ?_, ?_⟩
    · rw [hxβ] at h2
      refine h2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hp : 0 < C * C0 ^ 2 := by positivity
      nlinarith
    · have d1 := xin_diff H i hjpos hE hv2 hβ
      have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch (l + 1) p.2 ((S i).xin (l + 1)
          p.1 p.2))
          (β, v) := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).ch (l + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).xin (l + 1) p.1 p.2)) (β, v) (ch_joint H i _ hvr)
        (hsnd.prodMk d1)
      have d3 : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
          (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))) (β, v) :=
        DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).F p.1 p.2)
          (f := fun p : ℂ × ℂ => (p.2, (S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))) (β, v)
          (hFj _) (hsnd.prodMk d2)
      have hmem : (S i).F v ((S i).ch (l + 1) v ((S i).xin (l + 1) β v)) ∈
          (S i).ch (l + 1 + 1) v '' Nn := by
        rw [hFy]; exact mem_image_of_mem _ (ball_zero_sub (ball_subset_ball (by norm_num) hy))
      have d4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A (l + 1 + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xin (l + 1)
            p.1 p.2))))
        (β, v) (A_joint H i hvr E2 hmem) (hsnd.prodMk d3)
      exact d4.sub differentiableAt_fst
  · obtain ⟨hx, hxβ⟩ := E1.xout_spec hjpos hv2.le hβ
    obtain ⟨⟨y, hy, hFy⟩, h2⟩ := E0.step_out h6 hlpos hlC hx
    refine ⟨⟨y, hy, hFy⟩, ?_, ?_⟩
    · rw [hxβ] at h2
      exact h2.trans hbound
    · have d1 := xout_diff H i hjpos hE hv2 hβ
      have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch (l + 1) p.2 ((S i).xout (l + 1)
          p.1 p.2))
          (β, v) := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).ch (l + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).xout (l + 1) p.1 p.2)) (β, v) (ch_joint H i _ hvr)
        (hsnd.prodMk d1)
      have d3 : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
          (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))) (β, v) :=
        DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).F p.1 p.2)
          (f := fun p : ℂ × ℂ => (p.2, (S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))) (β, v)
          (hFj _) (hsnd.prodMk d2)
      have hmem : (S i).F v ((S i).ch (l + 1) v ((S i).xout (l + 1) β v)) ∈ (S i).ch l v '' Nn := by
        rw [hFy]; exact mem_image_of_mem _ (ball_half_sub (ball_subset_ball (by norm_num) hy))
      have d4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A l p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xout (l + 1)
            p.1 p.2))))
        (β, v) (A_joint H i hvr E0 hmem) (hsnd.prodMk d3)
      exact (d4.neg.sub (differentiableAt_const (2 * (l : ℂ)))).sub differentiableAt_fst

/-- **Lemma 16.8** of [Jas26b], with `c'_ω = 1/100`. In (a) and (b) the last two lines say that
`F(P)` is
the point given by Lemma 16.7(c) in the next chart, for the value `β + χ`. In (c) the inverse is
`β ↦ β + χTilde` with `χTilde = chit χ j`. -/
theorem lemma_16_8 : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ cw →
      -- (a)
      (ChiBds ((S i).chiP j) j v C (1 / 100 * j / 2) ∧ ∀ β : ℂ, ‖β‖ < 1 / 100 * j / 2 →
        (S i).A (j + 1) v ((S i).F v ((S i).ch j v ((S i).xin j β v))) = β + (S i).chiP j β v ∧
        ‖β + (S i).chiP j β v‖ < 1 / 100 * (j + 1 : ℕ) ∧
        (S i).F v ((S i).ch j v ((S i).xin j β v))
          = (S i).ch (j + 1) v ((S i).xin (j + 1) (β + (S i).chiP j β v) v)) ∧
      -- (b)
      (ChiBds ((S i).chiM j) j v C (1 / 100 * j / 2) ∧ ∀ b : ℂ, ‖b‖ < 1 / 100 * j / 2 →
        (S i).b (j - 1) v ((S i).F v ((S i).ch j v ((S i).xout j b v))) = b + (S i).chiM j b v ∧
        ‖b + (S i).chiM j b v‖ < 1 / 100 * (j - 1 : ℕ) ∧
        (S i).F v ((S i).ch j v ((S i).xout j b v))
          = (S i).ch (j - 1) v ((S i).xout (j - 1) (b + (S i).chiM j b v) v)) ∧
      -- (c)
      (∀ χ : ℂ → ℂ → ℂ, χ = (S i).chiP j ∨ χ = (S i).chiM j →
        InjOn (fun β => β + χ β v) (ball 0 (1 / 100 * j / 2)) ∧
        ball 0 (1 / 100 * j / 4) ⊆ (fun β => β + χ β v) '' ball 0 (1 / 100 * j / 2) ∧
        (∀ β : ℂ, ‖β‖ < 1 / 100 * j / 4 → β + chit χ j β v ∈ ball (0 : ℂ) (1 / 100 * j / 2) ∧
          (β + chit χ j β v) + χ (β + chit χ j β v) v = β) ∧
        ChiBds (chit χ j) j v C (1 / 100 * j / 4)) := by
  obtain ⟨C, hC, k₀, j₀, hj₀, h1⟩ := transitions H
  obtain ⟨k₁, j₁, hj₁, h2⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨j₂, hj₂⟩ := exists_nat_gt (1600 * C)
  have hc := cw_pos
  refine ⟨C * (1600 + 2 / cw), by positivity, max k₀ k₁, max j₀ (max (j₁ + 1) (max j₂ 8)),
    hj₀.trans (le_max_left _ _), fun i hi j hj v hv => ?_⟩
  simp only [max_le_iff] at hi hj
  obtain ⟨hi0, hi1⟩ := hi
  obtain ⟨hj0, hj1, hj2, hj8⟩ := hj
  have hjC : 1600 * C ≤ j := hj₂.le.trans (by exact_mod_cast hj2)
  have h8 : (8 : ℝ) ≤ j := by exact_mod_cast hj8
  have hj : (0 : ℝ) < j := by linarith
  have hj1' : 1 ≤ j := by omega
  have e2 : (1 / 100 * j / 2 : ℝ) = j / 200 := by ring
  have e4 : (1 / 100 * j / 4 : ℝ) = j / 400 := by ring
  have hv' : ‖j * v‖ < 7 / 4 * cw := by linarith
  obtain ⟨hE, hT⟩ := h1 i hi0 j hj0
  have bP := chi_bounds hC hj1' hjC (fun β v hβ hv => (hT β v hβ hv).2.1.2.2)
    (fun β v hβ hv => (hT β v hβ hv).2.1.2.1) hv
  have bM := chi_bounds hC hj1' hjC (fun β v hβ hv => (hT β v hβ hv).2.2.2.2)
    (fun β v hβ hv => (hT β v hβ hv).2.2.2.1) hv
  have hsm : C / j ^ 2 ≤ j / 1600 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have cM : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj1']; simp
  have hjm : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by rw [cM]; linarith
  have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [e2, e4]
  refine ⟨⟨bP.1, fun β hβ => ?_⟩, ⟨bM.1, fun β hβ => ?_⟩, ?_⟩
  · obtain ⟨⟨hr, -⟩, ⟨⟨y, hy, hFy⟩, hb, -⟩, -⟩ := hT β v (by linarith) hv'
    have e : (S i).A (j + 1) v ((S i).F v ((S i).ch j v ((S i).xin j β v)))
        = β + (S i).chiP j β v := by rw [Comp.chiP]; ring
    have hn : ‖β + (S i).chiP j β v‖ < ((j + 1 : ℕ) : ℝ) / 100 := by
      refine (norm_add_le _ _).trans_lt ?_
      push_cast; linarith
    refine ⟨e, by linarith, ?_⟩
    have E := (h2 i hi1 (j + 1) (by omega) v hr.le).2
    have e' : (S i).Ax (j + 1) v y = β + (S i).chiP j β v := by rw [← e, hFy]; rfl
    rw [hFy]; congr 1
    rw [← e']
    exact E.eq_xin hjp hr.le hy (by rw [e']; exact hn)
  · obtain ⟨⟨-, hr⟩, -, ⟨⟨y, hy, hFy⟩, hb, -⟩⟩ := hT β v (by linarith) hv'
    have e : (S i).b (j - 1) v ((S i).F v ((S i).ch j v ((S i).xout j β v)))
        = β + (S i).chiM j β v := by rw [Comp.chiM]; ring
    have hn : ‖β + (S i).chiM j β v‖ < ((j - 1 : ℕ) : ℝ) / 100 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [cM]; linarith
    refine ⟨e, by linarith, ?_⟩
    have E := (h2 i hi1 (j - 1) (by omega) v hr.le).2
    have e' : (S i).bx (j - 1) v y = β + (S i).chiM j β v := by rw [← e, hFy]; rfl
    rw [hFy]; congr 1
    rw [← e']
    exact E.eq_xout hjm hr.le hy (by rw [e']; exact hn)
  · rintro χ (rfl | rfl)
    · exact bP.2
    · exact bM.2

end

/-! ## The residue computation in the directed coordinate -/

lemma segInt_affine (φ : ℂ → ℂ) (w d x y : ℂ) :
    segInt φ (w + d * x) (w + d * y) = segInt (fun x => d * φ (w + d * x)) x y := by
  unfold segInt
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : w + d * x + t * (w + d * y - (w + d * x)) = w + d * (x + t * (y - x)) := by ring
  simp only [e]; ring

/-- `log(x/i)`: a branch of the logarithm off the negative imaginary axis. -/
noncomputable def Lup (x : ℂ) : ℂ := Complex.log (-I * x)
/-- `log(ix)`: a branch of the logarithm off the positive imaginary axis. -/
noncomputable def Llo (x : ℂ) : ℂ := Complex.log (I * x)

lemma Lup_deriv {x : ℂ} (hx : 0 < x.im ∨ x.re ≠ 0) : HasDerivAt Lup x⁻¹ x := by
  have h1 : -I * x ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa using hx
  have h2 : HasDerivAt (fun x : ℂ => -I * x) (-I) x := by
    simpa using (hasDerivAt_id x).const_mul (-I)
  have h3 : x ≠ 0 := by rintro rfl; simp at hx
  refine (h2.clog h1).congr_deriv ?_
  field_simp

lemma Llo_deriv {x : ℂ} (hx : x.im < 0 ∨ x.re ≠ 0) : HasDerivAt Llo x⁻¹ x := by
  have h1 : I * x ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa using hx
  have h2 : HasDerivAt (fun x : ℂ => I * x) I x := by simpa using (hasDerivAt_id x).const_mul I
  have h3 : x ≠ 0 := by rintro rfl; simp at hx
  refine (h2.clog h1).congr_deriv ?_
  field_simp

/-- The two branches differ by `πi` on the left and by `-πi` on the right. -/
lemma Lup_sub_Llo {x : ℂ} :
    (0 < x.re → Lup x - Llo x = -(π * I)) ∧ (x.re < 0 → Lup x - Llo x = π * I) := by
  have e : -I * x = -(I * x) := by ring
  have him : (I * x).im = x.re := by simp
  constructor
  · intro h
    rw [Lup, Llo, e, Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [him]; exact h)]
    push_cast; ring
  · intro h
    rw [Lup, Llo, e, Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [him]; exact h)]
    push_cast; ring

/-- **The residue theorem of Step 1** of the proof of Proposition 16.9, for a closed polygon with
vertices
`P_0, …, P_n` that goes once around `w_0`. "Once around" is expressed by the hypotheses: the sides
`[P_s, P_{s+1}]` avoid the negative imaginary axis of the directed coordinate, and the closing
chord lies
in the lower half-plane and goes from left to right. -/
lemma residue {c : Comp} {s : ℂ} (hF : Differentiable ℂ (c.F (exp s)))
    (hfix : c.F (exp s) (c.w0 s) = c.w0 s) (hmult : deriv (c.F (exp s)) (c.w0 s) = exp (exp s))
    (hd : c.d0 s ≠ 0) (hμ : exp (exp s) - 1 ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (h0U : (0 : ℂ) ∈ U) (hV : ∀ x ∈ U, x ≠ 0 → c.V0 s x ≠ 0) (x : ℕ → ℂ) (n : ℕ)
    (hside : ∀ k < n, ∃ T : Set ℂ, Convex ℝ T ∧ T ⊆ U ∧ (∀ y ∈ T, 0 < y.im ∨ y.re ≠ 0) ∧
      x k ∈ T ∧ x (k + 1) ∈ T)
    (h0 : x 0 ∈ U ∧ (x 0).im < 0 ∧ 0 < (x 0).re) (hn : x n ∈ U ∧ (x n).im < 0 ∧ (x n).re < 0) :
    ∑ k ∈ Finset.range n, segInt (om (c.F (exp s))) (c.w0 s + c.d0 s * x k)
        (c.w0 s + c.d0 s * x (k + 1))
      + segInt (om (c.F (exp s))) (c.w0 s + c.d0 s * x n) (c.w0 s + c.d0 s * x 0)
      = 2 * π * I * ((exp (exp s) + 1) / (2 * (exp (exp s) - 1))) := by
  set F := c.F (exp s) with hFdef
  set w := c.w0 s
  set d := c.d0 s
  set μ := exp (exp s) with hμdef
  set W : ℂ → ℂ := c.V0 s with hW
  have hWv : ∀ x, d * (μ - 1) * W x = F (w + d * x) - (w + d * x) := by
    intro x
    simp only [hW, Comp.V0]
    rw [mul_div_cancel₀]; exact mul_ne_zero hd hμ
  have hWd : ∀ x, HasDerivAt W ((deriv F (w + d * x) - 1) / (μ - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℂ => w + d * x) d x := by
      simpa using ((hasDerivAt_id x).const_mul d).const_add w
    have h2 := (((hF _).hasDerivAt.comp x h1).sub h1).div_const (d * (μ - 1))
    refine h2.congr_deriv ?_
    field_simp
  have hWdiff : Differentiable ℂ W := fun x => (hWd x).differentiableAt
  have hW0 : W 0 = 0 := by
    have := hWv 0
    rw [mul_zero, add_zero, hfix, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hd hμ)
  have hW'0 : deriv W 0 = 1 := by
    rw [(hWd 0).deriv, mul_zero, add_zero, hmult, div_self hμ]
  set Q : ℂ → ℂ := dslope W 0 with hQ
  have hQmul : ∀ x, W x = x * Q x := by
    intro x
    have := sub_smul_dslope W 0 x
    simp only [sub_zero, hW0, smul_eq_mul] at this
    exact this.symm
  have hQd : DifferentiableOn ℂ Q U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hWdiff.differentiableOn
  have hQne : ∀ x ∈ U, Q x ≠ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hQ, dslope_same, hW'0]; exact one_ne_zero
    · intro h; exact hV x hx hx0 (by rw [hQmul, h, mul_zero])
  -- the density in the directed coordinate is `N(x)/x`
  set N : ℂ → ℂ := fun x => (deriv F (w + d * x) + 1) / (2 * (μ - 1) * Q x) with hN
  have hdF : Differentiable ℂ (fun x => deriv F (w + d * x)) := by
    have h1 : Differentiable ℂ (deriv F) := fun z =>
      (hF.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
    exact h1.comp (by fun_prop)
  have hNd : DifferentiableOn ℂ N U :=
    ((hdF.add_const 1).differentiableOn).div (hQd.const_mul _)
      (fun x hx => mul_ne_zero (mul_ne_zero two_ne_zero hμ) (hQne x hx))
  have hN0 : N 0 = (μ + 1) / (2 * (μ - 1)) := by
    simp only [hN, mul_zero, add_zero, hmult, hQ, dslope_same, hW'0, mul_one]
  set R := (μ + 1) / (2 * (μ - 1)) with hR
  have hφ : ∀ x ∈ U, x ≠ 0 → d * om F (w + d * x) = dslope N 0 x + R * x⁻¹ := by
    intro x hx hx0
    have h1 : dslope N 0 x = x⁻¹ * (N x - R) := by
      rw [dslope_of_ne _ hx0, slope_def_field, hN0]; field_simp; ring
    have h2 := hQne x hx
    rw [h1, om, ← hWv, hQmul]
    simp only [hN]
    field_simp; ring
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hU
    ((Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hNd)
  -- integral along a segment in a convex set on which `L` is a logarithm
  have hseg : ∀ (L : ℂ → ℂ) (T : Set ℂ), Convex ℝ T → T ⊆ U →
      (∀ y ∈ T, y ≠ 0 ∧ HasDerivAt L y⁻¹ y) → ∀ a ∈ T, ∀ b ∈ T,
      segInt (om F) (w + d * a) (w + d * b) = (Φ b + R * L b) - (Φ a + R * L a) := by
    intro L T hT hTU hL a ha b hb
    rw [segInt_affine]
    refine segInt_eq (Φ := fun y => Φ y + R * L y) hT ?_ (fun y hy => ?_) ha hb
    · have h1 : ContinuousOn (fun y => dslope N 0 y + R * y⁻¹) T := by
        have h2 := ((Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hNd).continuousOn.mono hTU
        exact h2.add (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy => (hL y hy).1))
      exact h1.congr fun y hy => hφ y (hTU hy) (hL y hy).1
    · rw [hφ y (hTU hy) (hL y hy).1]
      exact (hΦ y (hTU hy)).add ((hL y hy).2.const_mul R)
  have hsum : ∀ k ≤ n, ∑ k ∈ Finset.range k, segInt (om F) (w + d * x k) (w + d * x (k + 1))
      = (Φ (x k) + R * Lup (x k)) - (Φ (x 0) + R * Lup (x 0)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨T, hT, hTU, hTup, ha, hb⟩ := hside k (by omega)
      rw [Finset.sum_range_succ, ih (by omega), hseg Lup T hT hTU (fun y hy =>
        ⟨by rintro rfl; have := hTup 0 hy; simp at this, Lup_deriv (hTup y hy)⟩) _ ha _ hb]
      ring
  have hchord := hseg Llo (U ∩ {y | y.im < 0})
    (hUc.inter ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm)) inter_subset_left
    (fun y hy => ⟨by rintro rfl; have := hy.2; simp at this, Llo_deriv (Or.inl hy.2)⟩)
    (x n) ⟨hn.1, hn.2.1⟩ (x 0) ⟨h0.1, h0.2.1⟩
  rw [hsum n le_rfl, hchord]
  have h1 := Lup_sub_Llo.1 h0.2.2
  have h2 := Lup_sub_Llo.2 hn.2.2
  linear_combination R * h2 - R * h1

/-- `2πi (μ + 1)/(2(μ - 1)) = 2πi/v + O(|v|)`, `μ = e^v`. -/
lemma res_asymp : ∀ v : ℂ, v ≠ 0 → ‖v‖ ≤ 1 / 4 →
    exp v - 1 ≠ 0 ∧ ‖2 * π * I * ((exp v + 1) / (2 * (exp v - 1))) - 2 * π * I / v‖ ≤ 20 * ‖v‖ := by
  intro v hv0 hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set ρ := exp v - 1 - v - v ^ 2 / 2 with hρ
  have h1 : ‖ρ‖ ≤ ‖v‖ ^ 3 := by
    have := Complex.exp_bound (x := v) (by linarith) (n := 3) (by norm_num)
    have e : exp v - ∑ m ∈ Finset.range 3, v ^ m / (m.factorial : ℂ) = ρ := by
      simp [Finset.sum_range_succ, hρ, Nat.factorial]; ring
    rw [e] at this
    refine this.trans ?_
    have : (((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial : ℝ) * (3 : ℕ))⁻¹) ≤ 1 := by
      norm_num [Nat.factorial]
    exact mul_le_of_le_one_right (by positivity) this
  have h2 : ‖v‖ / 2 ≤ ‖exp v - 1‖ := by
    have h3 := Complex.norm_exp_sub_one_sub_id_le (x := v) (by linarith)
    have h4 := norm_le_norm_add_norm_sub (exp v - 1) v
    nlinarith
  have h3 : exp v - 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨h3, ?_⟩
  have e : 2 * π * I * ((exp v + 1) / (2 * (exp v - 1))) - 2 * π * I / v
      = 2 * π * I * ((v ^ 3 / 2 + v * ρ - 2 * ρ) / (2 * v * (exp v - 1))) := by
    have h4 : v ^ 3 / 2 + v * ρ - 2 * ρ = v * (exp v + 1) - 2 * (exp v - 1) := by rw [hρ]; ring
    rw [h4]; field_simp
  rw [e, norm_mul, norm_tpi, norm_div, norm_mul, norm_mul]
  have h4 : ‖v ^ 3 / 2 + v * ρ - 2 * ρ‖ ≤ 11 / 4 * ‖v‖ ^ 3 := by
    calc _ ≤ ‖v ^ 3 / 2‖ + ‖v * ρ‖ + ‖2 * ρ‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖v‖ ^ 3 / 2 + 1 / 4 * ‖v‖ ^ 3 + 2 * ‖v‖ ^ 3 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [norm_div, norm_pow]; norm_num
          · rw [norm_mul]; exact mul_le_mul hv h1 (norm_nonneg _) (by norm_num)
          · rw [norm_mul]; norm_num; exact h1
      _ = _ := by ring
  have h5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h5]
  have h6 : ‖v ^ 3 / 2 + v * ρ - 2 * ρ‖ / (2 * ‖v‖ * ‖exp v - 1‖) ≤ 11 / 4 * ‖v‖ := by
    rw [div_le_iff₀ (by positivity)]
    refine h4.trans ?_
    have : 11 / 4 * ‖v‖ * (2 * ‖v‖ * ‖exp v - 1‖) ≥ 11 / 4 * ‖v‖ * (2 * ‖v‖ * (‖v‖ / 2)) := by
      gcongr
    refine le_trans (le_of_eq ?_) this
    ring
  calc _ ≤ 2 * π * (11 / 4 * ‖v‖) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ _ := by nlinarith [Real.pi_lt_d2]

/-! ## The curve `Γ` -/

/-- `X(2πiξ) = (1 - 2ξ)/4 + (i/2π) log(2 sin πξ)`. -/
noncomputable def gam (ξ : ℝ) : ℂ :=
  (((1 - 2 * ξ) / 4 : ℝ) : ℂ) + ((Real.log (2 * Real.sin (π * ξ)) / (2 * π) : ℝ) : ℂ) * I

lemma X_gam {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : X (Complex.log (2 * π * I * ξ)) = gam ξ := by
  have hlt : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖(2 * π * I * s : ℂ)‖ < 2 * π := by
    intro s hs0 hs
    rw [norm_mul, norm_tpi, Complex.norm_real, Real.norm_of_nonneg hs0]
    nlinarith [Real.pi_pos]
  have hsin : ∀ s : ℝ, exp (2 * π * I * s) - 1 = 2 * I * Real.sin (π * s) * exp (π * I * s) := by
    intro s
    have e1 : (2 * π * I * s : ℂ) = (π * s) * I + (π * s) * I := by ring
    have e2 : (π * I * s : ℂ) = (π * s) * I := by ring
    rw [e1, e2, Complex.exp_add]
    push_cast
    rw [Complex.sin]
    have : exp (-(π * s : ℂ) * I) * exp ((π * s : ℂ) * I) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) (1 : ℂ) * this
  set p : ℝ → ℂ := fun s => hq (2 * π * I * s) * exp (-(π * I * s)) with hp
  have hpv : ∀ s : ℝ, s ≠ 0 → p s = ((Real.sin (π * s) / (π * s) : ℝ) : ℂ) := by
    intro s hs
    have h2 := hq_mul (2 * π * I * s)
    rw [hsin] at h2
    have h3 : exp (π * I * s) * exp (-(π * I * s)) = 1 := by rw [← Complex.exp_add]; simp
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [hp]
    push_cast
    rw [eq_div_iff (mul_ne_zero hpi hs')]
    have hI : (2 * I : ℂ) ≠ 0 := by simp
    apply mul_left_cancel₀ hI
    push_cast at h2
    linear_combination exp (-(π * I * s)) * h2 + 2 * I * Complex.sin (π * s) * h3
  have hpre : ∀ s : ℝ, p s = ((p s).re : ℂ) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hp, hq_zero]
    · rw [hpv s hs, Complex.ofReal_re]
  have hppos : ∀ s : ℝ, 0 ≤ s → s < 1 → 0 < (p s).re := by
    intro s hs0 hs1
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp [hp, hq_zero]
    · rw [hpv s hs.ne', Complex.ofReal_re]
      have := Real.sin_pos_of_pos_of_lt_pi (x := π * s) (by positivity) (by nlinarith [Real.pi_pos])
      positivity
  have hpc : Continuous p := by
    have := hq_diff.continuous
    simp only [hp]; fun_prop
  have key := const_of_exp (U := Ico (0 : ℝ) 1)
    (f := fun s : ℝ => ell (2 * π * I * s) - π * I * s - (Real.log (p s).re : ℂ)) isPreconnected_Ico
    ?_ ?_ (s := ξ) (t := 0) ⟨h0.le, h1⟩ ⟨le_rfl, one_pos⟩
  · have hp0 : p 0 = 1 := by simp [hp, hq_zero]
    simp only [Complex.ofReal_zero, mul_zero, ell_zero, hp0, Complex.one_re, Real.log_one,
      sub_zero] at key
    have hne : (2 * π * I * ξ : ℂ) ≠ 0 := mul_ne_zero tpi_ne (by exact_mod_cast h0.ne')
    have hsp := Real.sin_pos_of_pos_of_lt_pi (x := π * ξ) (by positivity) (by nlinarith
        [Real.pi_pos])
    have e1 : Complex.log (2 * π * I * ξ) = (Real.log (2 * π * ξ) : ℂ) + π / 2 * I := by
      have e2 : (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e2, Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]
    have e3 : Real.log (p ξ).re = Real.log (2 * Real.sin (π * ξ)) - Real.log (2 * π * ξ) := by
      rw [hpv ξ h0.ne', Complex.ofReal_re, ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    unfold X gam
    rw [Complex.exp_log hne, e1]
    have e4 : ell (2 * π * I * ξ) = π * I * ξ + (Real.log (p ξ).re : ℂ) := by linear_combination key
    rw [e4, e3]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · refine ContinuousOn.sub (ContinuousOn.sub ?_ (by fun_prop)) ?_
    · refine ell_diff.continuousOn.comp (by fun_prop) (fun s hs => ?_)
      rw [mem_ball_zero_iff]; exact hlt s hs.1 hs.2
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun s hs =>
        (hppos s hs.1 hs.2).ne')
      exact (Complex.continuous_re.comp hpc).continuousOn
  · intro s hs
    rw [Complex.exp_sub, Complex.exp_sub, exp_ell (hlt s hs.1 hs.2), ← Complex.ofReal_exp,
      Real.exp_log (hppos s hs.1 hs.2), ← hpre]
    simp only [hp, Complex.exp_neg]
    have h2 := hq_ne (hlt s hs.1 hs.2)
    have h3 := Complex.exp_ne_zero (π * I * s)
    field_simp

lemma gam_contOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn gam (Icc ε (1 - ε)) := by
  unfold gam
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul ?_ continuousOn_const)
  refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div_const ?_ _)
  refine ContinuousOn.log (by fun_prop) fun s hs => ?_
  have := Real.sin_pos_of_pos_of_lt_pi (x := π * s) (mul_pos Real.pi_pos (hε.trans_le hs.1))
    (by nlinarith [Real.pi_pos, hs.2])
  positivity

lemma gam_re (ξ : ℝ) : (gam ξ).re = (1 - 2 * ξ) / 4 := by
  simp only [gam, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
lemma gam_im (ξ : ℝ) : (gam ξ).im = Real.log (2 * Real.sin (π * ξ)) / (2 * π) := by
  simp only [gam, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

/-- The curve avoids the negative imaginary axis. -/
lemma gam_up {ξ : ℝ} : 0 < (gam ξ).im ∨ (gam ξ).re ≠ 0 := by
  by_cases h : ξ = 1 / 2
  · left
    rw [gam_im, h]
    have : π * (1 / 2) = π / 2 := by ring
    rw [this, Real.sin_pi_div_two]
    have := Real.log_pos (x := 2 * 1) (by norm_num)
    exact div_pos this (by positivity)
  · right
    rw [gam_re]
    intro h2
    apply h; linarith

lemma gam_symm (ξ : ℝ) : gam (1 - ξ) = gam ξ + (-1 / 2 + ξ) := by
  have : Real.sin (π * (1 - ξ)) = Real.sin (π * ξ) := by
    rw [show π * (1 - ξ) = π - π * ξ by ring, Real.sin_pi_sub]
  unfold gam
  rw [this]; push_cast; ring

/-- Near the ends the curve is below the real axis. -/
lemma gam_low {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1 / 500) : (gam ξ).im < -(1 / 7) := by
  rw [gam_im, div_lt_iff₀ (by positivity)]
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := π * ξ) (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : 2 * Real.sin (π * ξ) < Real.exp (-1) := by
    have h3 := Real.sin_le (x := π * ξ) (by positivity)
    have h4 : (0.36 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    nlinarith [Real.pi_lt_d2]
  have h3 := (Real.log_lt_iff_lt_exp (by positivity)).2 h2
  nlinarith [Real.pi_lt_d2]

lemma V_ne {x : ℂ} (hx : |x.re| < 1) (h0 : x ≠ 0) : V x ≠ 0 := by
  intro h
  rw [V, div_eq_zero_iff] at h
  have h1 := h.resolve_right tpi_ne
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h1)
  have h2 : x = n := by
    have h3 : 2 * π * I * x = 2 * π * I * n := by rw [hn]; ring
    exact mul_left_cancel₀ tpi_ne h3
  rw [h2] at hx h0
  simp only [Complex.intCast_re] at hx
  have h3 : |n| < 1 := by exact_mod_cast hx
  exact h0 (by rw [Int.abs_lt_one_iff.1 h3]; simp)

lemma V_diff : Differentiable ℂ V := by unfold V; fun_prop

lemma V_zero : V 0 = 0 := by simp [V]

lemma V_deriv_zero : deriv V 0 = 1 := by
  have h : HasDerivAt V ((exp (2 * π * I * 0) * (2 * π * I * 1)) / (2 * π * I)) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I : ℂ)).cexp).sub_const 1).div_const _
  rw [h.deriv]; field_simp [tpi_ne]; simp

/-- The region of the directed coordinate in which the middle of the passage takes place. -/
lemma geo {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ (U : Set ℂ) (A d m₁ : ℝ), IsOpen U ∧ Convex ℝ U ∧
    (0 : ℂ) ∈ U ∧ 0 < A ∧ U ⊆ ball 0 A ∧ 0 < d ∧ d ≤ 1 / 10000 ∧ 0 < m₁ ∧
    (∀ ξ ∈ Icc (ε / 2) (1 - ε / 2), ball (gam ξ) (2 * d) ⊆ U ∧
      ∀ y ∈ ball (gam ξ) (2 * d), 0 < y.im ∨ y.re ≠ 0) ∧
    ∀ x ∈ U, m₁ * ‖x‖ ≤ ‖V x‖ := by
  have hG : IsCompact (gam '' Icc (ε / 2) (1 - ε / 2)) :=
    isCompact_Icc.image_of_continuousOn (gam_contOn (by positivity))
  obtain ⟨M, hM⟩ := hG.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (mem_image_of_mem gam (x := 1 / 2) ⟨by linarith, by linarith⟩))
  set B := M + 1 with hB
  set U : Set ℂ := Ioo (-(3 / 4) : ℝ) (3 / 4) ×ℂ Ioo (-B) B with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUc : Convex ℝ U := ((convex_Ioo (-(3 / 4) : ℝ) (3 / 4)).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-B) B).linear_preimage Complex.imLm)
  have hup : IsOpen {y : ℂ | 0 < y.im ∨ y.re ≠ 0} :=
    (isOpen_lt continuous_const continuous_im : IsOpen {y : ℂ | 0 < y.im}).union
      (isOpen_ne_fun continuous_re continuous_const : IsOpen {y : ℂ | y.re ≠ 0})
  have hsub : gam '' Icc (ε / 2) (1 - ε / 2) ⊆ U ∩ {y : ℂ | 0 < y.im ∨ y.re ≠ 0} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨?_, gam_up⟩
    have h1 := (Complex.abs_im_le_norm _).trans (hM _ (mem_image_of_mem gam hξ))
    have h2 := abs_le.1 h1
    rw [hU, Complex.mem_reProdIm, gam_re]
    exact ⟨⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨d₀, hd₀, hd₀'⟩ := hG.exists_thickening_subset_open (hUo.inter hup) hsub
  -- lower bound of `V(x)/x`
  set R : Set ℂ := Icc (-(3 / 4) : ℝ) (3 / 4) ×ℂ Icc (-B) B with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hQc : Continuous (dslope V 0) := by
    have : DifferentiableOn ℂ (dslope V 0) univ :=
      (Complex.differentiableOn_dslope univ_mem).2 V_diff.differentiableOn
    exact continuousOn_univ.1 this.continuousOn
  have h0R : (0 : ℂ) ∈ R := by
    rw [hR, Complex.mem_reProdIm]; simp; constructor <;> linarith
  obtain ⟨x₀, hx₀, hmin⟩ := hRc.exists_isMinOn ⟨0, h0R⟩ hQc.norm.continuousOn
  have hQne : dslope V 0 x₀ ≠ 0 := by
    rcases eq_or_ne x₀ 0 with h | h
    · rw [h, dslope_same, V_deriv_zero]; exact one_ne_zero
    · intro h1
      have h2 := sub_smul_dslope V 0 x₀
      rw [h1, V_zero, smul_zero, sub_zero] at h2
      have h3 := hx₀.1
      exact V_ne (abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) h h2.symm
  obtain ⟨A, hA⟩ := hRc.isBounded.subset_ball 0
  have hUR : U ⊆ R := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  refine ⟨U, A, min (d₀ / 2) (1 / 10000), ‖dslope V 0 x₀‖, hUo, hUc, ?_, ?_, hUR.trans hA,
    by positivity, min_le_right _ _, norm_pos_iff.2 hQne, fun ξ hξ => ?_, fun x hx => ?_⟩
  · rw [hU, Complex.mem_reProdIm]; simp; linarith
  · have := hA h0R
    rw [mem_ball_zero_iff, norm_zero] at this
    exact this
  · have h1 : ball (gam ξ) (2 * min (d₀ / 2) (1 / 10000)) ⊆ U ∩ {y : ℂ | 0 < y.im ∨ y.re ≠ 0} := by
      refine fun y hy => hd₀' (mem_thickening_iff.2 ⟨gam ξ, mem_image_of_mem _ hξ, ?_⟩)
      rw [mem_ball] at hy
      linarith [min_le_left (d₀ / 2) (1 / 10000)]
    exact ⟨fun y hy => (h1 hy).1, fun y hy => (h1 hy).2⟩
  · have h2 := sub_smul_dslope V 0 x
    rw [V_zero, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [← h2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin (hUR hx)) (norm_nonneg _)

lemma log_cont {t : ℂ} {ξ : ℝ} (h1 : 1 + t ≠ 0) (h2 : 2 * π * I * ξ / (1 + t) ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) (t, ξ) := by
  have c1 : Continuous (fun p : ℂ × ℝ => (2 * π * I * p.2 : ℂ)) := by fun_prop
  have c2 : Continuous (fun p : ℂ × ℝ => 1 + p.1) := by fun_prop
  have h1' : (fun p : ℂ × ℝ => 1 + p.1) (t, ξ) ≠ 0 := h1
  have c3 := ContinuousAt.div c1.continuousAt c2.continuousAt h1'
  exact ContinuousAt.clog c3 h2

lemma X_unif {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ cover ∧ ∃ δt : ℝ, 0 < δt ∧ ∀ t : ℂ, ‖t‖ < δt →
      ∀ ξ ∈ Icc (ε / 2) (1 - ε / 2), Complex.log (2 * π * I * ξ / (1 + t)) ∈ K ∧
        ‖X (Complex.log (2 * π * I * ξ / (1 + t))) - gam ξ‖ < δ := by
  set Y := Icc (ε / 2) (1 - ε / 2) with hY
  have hfac : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → 1 - ε / 4 ≤ ‖1 + t‖ ∧ 0 < (1 + t).re := by
    intro t ht
    constructor
    · have := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
    · have := (abs_le.1 ((Complex.abs_re_le_norm t).trans ht)).1
      simp; linarith
  have hslit : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, 2 * π * I * ξ / (1 + t) ∈ slitPlane := by
    intro t ht ξ hξ
    have h1 := (hfac t ht).2
    have hξ0 : 0 < ξ := by have := hξ.1; linarith
    rw [Complex.mem_slitPlane_iff]
    right
    have e : 2 * π * I * ξ / (1 + t) = ((2 * π * ξ : ℝ) : ℂ) * (I * (1 + t)⁻¹) := by
      push_cast; rw [div_eq_mul_inv]; ring
    have h2 : 0 < ((1 + t)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos h1 (Complex.normSq_pos.2 (by rintro h; rw [h] at h1; simp at h1))
    rw [e, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    positivity
  have hcov : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, Complex.log (2 * π * I * ξ / (1 + t)) ∈ cover := by
    intro t ht ξ hξ
    have h1 := (hfac t ht).1
    have hξ0 : 0 < ξ := by have := hξ.1; linarith
    rw [cover, Set.mem_ofPred_eq, Complex.log_re]
    refine Real.log_lt_log (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit t ht ξ hξ))) ?_
    rw [norm_div, norm_mul, norm_tpi, Complex.norm_real, Real.norm_of_nonneg hξ0.le,
      div_lt_iff₀ (by linarith)]
    have := hξ.2
    nlinarith [Real.pi_pos]
  have hca : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, ContinuousAt
      (fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) (t, ξ) := by
    intro t ht ξ hξ
    have h1 : (1 + t) ≠ 0 := by
      intro h; have := (hfac t ht).2; rw [h] at this; simp at this
    exact log_cont h1 (hslit t ht ξ hξ)
  refine ⟨(fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) '' (closedBall 0 (ε / 4)
      ×ˢ Y),
    ?_, ?_, ?_⟩
  · refine ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn ?_
    rintro ⟨t, ξ⟩ ⟨ht, hξ⟩
    exact (hca t (by simpa using ht) ξ hξ).continuousWithinAt
  · rintro _ ⟨⟨t, ξ⟩, ⟨ht, hξ⟩, rfl⟩
    exact hcov t (by simpa using ht) ξ hξ
  · have h0 : ‖(0 : ℂ)‖ ≤ ε / 4 := by rw [norm_zero]; positivity
    obtain ⟨δ', hδ', h1⟩ := unif (K := Y) isCompact_Icc
      (f := fun p : ℂ × ℝ => X (Complex.log (2 * π * I * p.2 / (1 + p.1)))) (p₀ := 0) (fun ξ hξ =>
        ContinuousAt.comp (g := X) (X_contOn.continuousAt (isOpen_cover.mem_nhds (hcov 0 h0 ξ hξ)))
          (hca 0 h0 ξ hξ)) hδ
    refine ⟨min δ' (ε / 4), by positivity, fun t ht ξ hξ => ⟨⟨(t, ξ), ⟨?_, hξ⟩, rfl⟩, ?_⟩⟩
    · rw [mem_closedBall_zero_iff]; exact (ht.trans_le (min_le_right _ _)).le
    · have h2 := h1 t (by rw [dist_zero_right]; exact ht.trans_le (min_le_left _ _)) ξ hξ
      have hξ0 : 0 < ξ := by have := hξ.1; linarith
      have hξ1 : ξ < 1 := by have := hξ.2; linarith
      simp only [add_zero, div_one] at h2
      rwa [X_gam hξ0 hξ1] at h2

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- The first variation: `V_0` near `V`, its bounds and its zeros, in a region as in `geo`. -/
lemma V0_facts {U : Set ℂ} {A m₁ : ℝ} (hUc : Convex ℝ U) (hA : 0 < A) (hUA : U ⊆ ball 0 A)
    (hm₁ : 0 < m₁) (hV : ∀ x ∈ U, m₁ * ‖x‖ ≤ ‖V x‖) :
    ∃ L : ℝ, 0 < L ∧ ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
      ‖exp s‖ < r ∧ exp (exp s) - 1 ≠ 0 ∧ (∀ x ∈ U, ‖(S i).V0 s x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖(S i).V0 s x - (S i).V0 s y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ U, x ≠ 0 → (S i).V0 s x ≠ 0) ∧
      ∀ x, (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x)
        = (S i).w0 s + (S i).d0 s * (x + (exp (exp s) - 1) * (S i).V0 s x) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (A + 1)).image V_cont).isBounded.exists_norm_le
  have hM' : ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖V x‖ ≤ M := fun x hx =>
    hM _ (mem_image_of_mem V (by simpa using hx))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by rw [norm_zero]; linarith))
  set δ := min 1 (m₁ * A / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k₀, η, hη, h1⟩ := H.prop_15_6a (A + 1) δ hδ0
  have hr := H.r_pos
  refine ⟨M + 1, by linarith, k₀, min η (min (r / 2) (1 / 4)), by positivity, fun i hi s hs => ?_⟩
  have hs1 : ‖exp s‖ ≤ η := hs.trans (min_le_left _ _)
  have hs2 : ‖exp s‖ < r := by
    have := hs.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hs3 : ‖exp s‖ ≤ 1 / 4 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ := (res_asymp (exp s) (Complex.exp_ne_zero s) hs3).1
  have hd := H.d0_ne i s hs2
  have hF := F_diff H i hs2
  have hne : (S i).d0 s * (exp (exp s) - 1) ≠ 0 := mul_ne_zero hd hμ
  have hW : ∀ x, (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x)
      = (S i).w0 s + (S i).d0 s * (x + (exp (exp s) - 1) * (S i).V0 s x) := by
    intro x
    have : (S i).d0 s * (exp (exp s) - 1) * (S i).V0 s x
        = (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x) - ((S i).w0 s + (S i).d0 s * x) := by
      rw [Comp.V0, mul_div_cancel₀ _ hne]
    linear_combination -this
  have hdiff : Differentiable ℂ ((S i).V0 s) := by
    unfold Comp.V0
    exact ((hF.comp (by fun_prop)).sub (by fun_prop)).div_const _
  have hV0 : (S i).V0 s 0 = 0 := by
    rw [Comp.V0, mul_zero, add_zero, H.fixed i s hs2, sub_self, zero_div]
  have hclose := h1 i hi s hs1
  have hbd : ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖(S i).V0 s x‖ ≤ M + 1 := by
    intro x hx
    have h2 := norm_le_norm_add_norm_sub' ((S i).V0 s x) (V x)
    linarith [hclose x hx, hM' x hx, min_le_left 1 (m₁ * A / 2)]
  have hUn : ∀ x ∈ U, ‖x‖ < A := fun x hx => by simpa using hUA hx
  refine ⟨hs2, hμ, fun x hx => hbd x (by linarith [hUn x hx]), fun x hx y hy => ?_,
      fun x hx hx0 => ?_,
    hW⟩
  · refine hUc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv ((S i).V0 s))
      (fun z _ => (hdiff z).hasDerivAt.hasDerivWithinAt) (fun z hz => ?_) hy hx
    have := cauchy isOpen_univ hdiff.differentiableOn (z := z) (r := 1) (M := M + 1) one_pos
      (subset_univ _) (fun w hw => hbd w (by
        have h2 := norm_le_norm_add_norm_sub' w z
        rw [mem_closedBall, dist_eq_norm] at hw
        linarith [hUn z hz]))
    simpa using this
  · intro h0
    have hdf : DifferentiableOn ℂ (fun x => (S i).V0 s x - V x) (ball 0 A) :=
      (hdiff.sub V_diff).differentiableOn
    have h2 := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := δ) hdf (fun y hy => by
      rw [mem_closedBall, dist_eq_norm, hV0, V_zero, sub_zero, sub_zero]
      exact hclose y (by rw [mem_ball_zero_iff] at hy; linarith)) (hUA hx)
    rw [dslope_of_ne _ hx0, slope_def_field, hV0, V_zero, h0, sub_zero, sub_zero, sub_zero,
        zero_sub,
      norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hx0)] at h2
    have h3 := hV x hx
    have h4 : δ / A ≤ m₁ / 2 := by
      rw [div_le_iff₀ hA]; linarith [min_le_right 1 (m₁ * A / 2)]
    have h5 := norm_pos_iff.2 hx0
    nlinarith

end

private lemma passage_parameter_bounds {κ : ℝ} {q : ℕ} {τ v : ℂ}
    (hκ : κ ≤ 1 / 2) (hq : (100 : ℝ) ≤ q) (hτ : ‖τ‖ ≤ κ * q)
    (hv : v = 2 * π * I / (q + τ)) :
    ‖τ / q‖ ≤ κ ∧ v ≠ 0 ∧ ‖v‖ ≤ 4 * π / q ∧ ‖v‖ ≤ 1 / 4 := by
  have hqpos : (0 : ℝ) < q := by linarith only [hq]
  have hsmall : ‖τ / q‖ ≤ κ := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hqpos]
    exact hτ
  have ht : ‖τ‖ ≤ (q : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right hκ hqpos.le
    linarith only [hτ, this]
  have hadd : (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ := by
    have h := norm_sub_norm_le (q : ℂ) (-τ)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h
    linarith only [h, ht]
  have hnorm := (half_pos hqpos).trans_le hadd
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact div_ne_zero tpi_ne (norm_pos_iff.1 hnorm)
  have hbound : ‖v‖ ≤ 4 * π / q := by
    rw [hv, norm_div, norm_tpi, div_le_div_iff₀ hnorm hqpos]
    have := mul_le_mul_of_nonneg_left hadd (show 0 ≤ 4 * π by positivity)
    linarith only [this]
  refine ⟨hsmall, hv0, hbound, hbound.trans ?_⟩
  rw [div_le_iff₀ hqpos]
  linarith only [hq, Real.pi_lt_d2]

private lemma turn_fraction_mem {m q j : ℕ} {ε : ℝ}
    (hq : (0 : ℝ) < q) (hm : ε * q / 2 ≤ m) (hmq : 2 * m ≤ q)
    (hlo : m ≤ j) (hhi : j ≤ q - m) : (j : ℝ) / q ∈ Icc (ε / 2) (1 - ε / 2) := by
  have hmj : (m : ℝ) ≤ j := by exact_mod_cast hlo
  have hjq : (j : ℝ) + m ≤ q := by exact_mod_cast (show j + m ≤ q by omega)
  constructor
  · rw [le_div_iff₀ hq]
    linarith only [hm, hmj]
  · rw [div_le_iff₀ hq]
    linarith only [hm, hjq]

private lemma passage_turn_positions {c : Comp} {m q : ℕ} {ε d : ℝ} {s v : ℂ}
    (hq : (0 : ℝ) < q) (hm : ε * q / 2 ≤ m) (hmq : 2 * m ≤ q)
    (hfloor : (ε / 2) * ((q - m : ℕ) : ℝ) ≤ m)
    (happrox : ∀ j : ℕ, (ε / 2) * ((q - m : ℕ) : ℝ) ≤ j → j ≤ q - m →
      ‖c.e j v / c.d0 s - 1‖ ≤ d / 4 ∧
        ‖(c.u j v - c.w0 s) / c.d0 s - X (s + Real.log j)‖ ≤ d / 4)
    (hclose : ∀ j : ℕ, m ≤ j → j ≤ q - m →
      ‖X (s + Real.log j) - gam ((j : ℝ) / q)‖ ≤ d / 4) :
    ∀ j : ℕ, m ≤ j → j ≤ q - m → ((j : ℝ) / q) ∈ Icc (ε / 2) (1 - ε / 2) ∧
      ‖c.e j v / c.d0 s - 1‖ ≤ d / 4 ∧
        ‖(c.u j v - c.w0 s) / c.d0 s - gam ((j : ℝ) / q)‖ ≤ d / 2 := by
  intro j hlo hhi
  have hmj : (m : ℝ) ≤ j := by exact_mod_cast hlo
  obtain ⟨he, hu⟩ := happrox j (hfloor.trans hmj) hhi
  refine ⟨turn_fraction_mem hq hm hmq hlo hhi, he, ?_⟩
  have ht := dist_triangle ((c.u j v - c.w0 s) / c.d0 s)
    (X (s + Real.log j)) (gam ((j : ℝ) / q))
  simp only [dist_eq_norm] at ht
  exact ht.trans (by linarith only [hu, hclose j hlo hhi])

private lemma turn_growth_bound {q L κ d : ℝ} {k : ℕ}
    (hq : 0 < q) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hk : (k : ℝ) ≤ q)
    (hdiam : κ * (8 * Real.exp (8 * π * L)) ≤ d) :
    (1 + 8 * π * L / q) ^ k * (2 * κ) ≤ d / 4 := by
  have hpow : (1 + 8 * π * L / q) ^ k ≤ Real.exp (8 * π * L) := by
    calc
      (1 + 8 * π * L / q) ^ k ≤ (Real.exp (8 * π * L / q)) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by linarith only [Real.add_one_le_exp (8 * π * L / q)]) _
      _ = Real.exp (k * (8 * π * L / q)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (8 * π * L) := by
        apply Real.exp_le_exp.2
        calc
          (k : ℝ) * (8 * π * L / q) ≤ q * (8 * π * L / q) :=
            mul_le_mul_of_nonneg_right hk (by positivity)
          _ = _ := by field_simp
  calc
    _ ≤ Real.exp (8 * π * L) * (2 * κ) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ _ := by linarith only [hdiam]

private lemma orbit_distance_bound {n : ℕ} {d a L initial : ℝ} {step : ℂ}
    {x u γ : ℕ → ℂ} {V : ℂ → ℂ} {U : Set ℂ}
    (hd : 0 < d) (ha : 0 ≤ a) (hL : 0 ≤ L) (hstep : ‖step‖ ≤ a)
    (hgrowth : ∀ k ≤ n, (1 + a * L) ^ k * initial ≤ d / 4)
    (hinit : ‖x 0 - u 0‖ ≤ initial)
    (hx : ∀ k, x (k + 1) = x k + step * V (x k))
    (hu : ∀ k, u (k + 1) = u k + step * V (u k))
    (hnear : ∀ k ≤ n, ‖u k - γ k‖ ≤ d / 2)
    (htube : ∀ k ≤ n, ball (γ k) (2 * d) ⊆ U)
    (hLip : ∀ y ∈ U, ∀ z ∈ U, ‖V y - V z‖ ≤ L * ‖y - z‖) :
    ∀ k ≤ n, ‖x k - u k‖ ≤ (1 + a * L) ^ k * initial ∧ ‖x k - u k‖ ≤ d / 4 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero, one_mul] using hinit
    · exact hinit.trans (by simpa only [pow_zero, one_mul] using hgrowth 0 hk)
  | succ k ih =>
    intro hk
    have hkn := Nat.le_of_succ_le hk
    obtain ⟨hpow, hsmall⟩ := ih hkn
    have hcenter := hnear k hkn
    have hxu := htube k hkn
    have huMem : u k ∈ U := hxu (by rw [mem_ball, dist_eq_norm]; linarith only [hcenter, hd])
    have hxMem : x k ∈ U := hxu (by
      rw [mem_ball]
      have ht := dist_triangle (x k) (u k) (γ k)
      simp only [dist_eq_norm] at ht ⊢
      linarith only [ht, hsmall, hcenter, hd])
    have hnext : ‖x (k + 1) - u (k + 1)‖ ≤ (1 + a * L) ^ (k + 1) * initial := by
      rw [hx, hu]
      have he : x k + step * V (x k) - (u k + step * V (u k))
          = (x k - u k) + step * (V (x k) - V (u k)) := by ring
      rw [he]
      calc
        _ ≤ ‖x k - u k‖ + a * (L * ‖x k - u k‖) := by
          refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
          rw [norm_mul]
          exact mul_le_mul hstep (hLip _ hxMem _ huMem) (norm_nonneg _) ha
        _ = (1 + a * L) * ‖x k - u k‖ := by ring
        _ ≤ (1 + a * L) * ((1 + a * L) ^ k * initial) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    exact ⟨hnext, hnext.trans (hgrowth _ hk)⟩

private lemma passage_end_signs {z₀ z₁ : ℂ} {t d : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 500) (hd : d ≤ 1 / 10000)
    (h₀ : ‖z₀ - gam t‖ ≤ 3 * d / 4) (h₁ : ‖z₁ - gam (1 - t)‖ ≤ 3 * d / 4) :
    z₀.im < 0 ∧ 0 < z₀.re ∧ z₁.im < 0 ∧ z₁.re < 0 := by
  have hlow := gam_low ht ht'
  have him₀ := (abs_le.1 ((Complex.abs_im_le_norm _).trans h₀)).2
  rw [Complex.sub_im] at him₀
  have hre₀ := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₀)).1
  rw [Complex.sub_re, gam_re] at hre₀
  have him₁ := (abs_le.1 ((Complex.abs_im_le_norm _).trans h₁)).2
  rw [Complex.sub_im, gam_symm] at him₁
  simp only [Complex.add_im, Complex.ofReal_im] at him₁
  have hz : (-1 / 2 : ℂ).im = 0 := by norm_num
  rw [hz] at him₁
  have hre₁ := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₁)).2
  rw [Complex.sub_re, gam_re] at hre₁
  exact ⟨by linarith only [him₀, hlow, hd], by linarith only [hre₀, ht', hd],
    by linarith only [him₁, hlow, hd], by linarith only [hre₁, ht', hd]⟩

private lemma mem_ball_of_affine_coordinate {D w u γ z : ℂ} {d : ℝ}
    (hD : D ≠ 0) (hd : 0 < d)
    (hz : z ∈ ball (w + D * u) (‖D‖ * d)) (hu : ‖u - γ‖ ≤ 3 * d / 4) :
    (z - w) / D ∈ ball γ (2 * d) := by
  let x := (z - w) / D
  have hz' : z = w + D * x := by dsimp [x]; field_simp; ring
  rw [mem_ball, dist_eq_norm, hz'] at hz
  have he : w + D * x - (w + D * u) = D * (x - u) := by ring
  rw [he, norm_mul] at hz
  have hdist : ‖x - u‖ < d := lt_of_mul_lt_mul_left hz (norm_nonneg _)
  have ht := dist_triangle x u γ
  simp only [dist_eq_norm] at ht
  rw [mem_ball, dist_eq_norm]
  change ‖x - γ‖ < 2 * d
  linarith only [ht, hdist, hu, hd]

private lemma passage_endpoint_near_half {ρ y E : ℂ} {t d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 10000) (ht : 0 ≤ t) (ht' : t ≤ 1 / 500)
    (hρ : ‖ρ - 1‖ ≤ d / 4) (hE : ‖E‖ ≤ 5 * d / 4)
    (hy : ρ * y = (-1 / 2 : ℂ) + t + E) : ‖y - (-1 / 2)‖ < 1 / 200 := by
  have hy' : y = (-1 / 2 : ℂ) + t + E - (ρ - 1) * y := by linear_combination hy
  have htNorm : ‖(t : ℂ)‖ ≤ 1 / 500 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht]
    exact ht'
  have hρy : ‖(ρ - 1) * y‖ ≤ d / 4 * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  have hyNorm : ‖y‖ ≤ 1 := by
    have hbound : ‖y‖ ≤ 1 / 2 + 1 / 500 + 5 * d / 4 + d / 4 * ‖y‖ := by
      calc
        ‖y‖ = ‖(-1 / 2 : ℂ) + t + E - (ρ - 1) * y‖ := congrArg norm hy'
        _ ≤ ‖(-1 / 2 : ℂ)‖ + ‖(t : ℂ)‖ + ‖E‖ + ‖(ρ - 1) * y‖ :=
          (norm_sub_le _ _).trans (add_le_add_left norm_add₃_le _)
        _ ≤ _ := by
          have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
          rw [hhalf]
          linarith only [htNorm, hE, hρy]
    have hscale : d / 4 * ‖y‖ ≤ 1 / 40000 * ‖y‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hd']) (norm_nonneg _)
    linarith only [hbound, hscale, hd']
  have hprod : d / 4 * ‖y‖ ≤ d / 4 * 1 := mul_le_mul_of_nonneg_left hyNorm (by positivity)
  have he : y - (-1 / 2 : ℂ) = (t : ℂ) + E - (ρ - 1) * y := by linear_combination hy'
  rw [he]
  calc
    _ ≤ ‖(t : ℂ)‖ + ‖E‖ + ‖(ρ - 1) * y‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < _ := by linarith only [htNorm, hE, hρy, hprod, hd']

private theorem passage_segment_error :
    ∃ C : ℝ, 0 < C ∧
      ∀ {c : Comp} {s v u γ : ℂ} {U : Set ℂ} {q L d : ℝ},
        0 < q → 0 < L → 0 < d → 64 * π * L ≤ q * d → c.d0 s ≠ 0 →
        exp v - 1 ≠ 0 → ‖exp v - 1‖ ≤ 8 * π / q → Differentiable ℂ (c.F v) →
        (∀ x, c.F v (c.w0 s + c.d0 s * x)
          = c.w0 s + c.d0 s * (x + (exp v - 1) * c.V0 s x)) →
        (∀ x ∈ U, ‖c.V0 s x‖ ≤ L) → (∀ x ∈ U, x ≠ 0 → c.V0 s x ≠ 0) →
        ball γ (2 * d) ⊆ U → ‖u - γ‖ ≤ 3 * d / 4 → u ≠ 0 →
        ‖segInt (om (c.F v)) (c.w0 s + c.d0 s * u) (c.F v (c.w0 s + c.d0 s * u)) - 1‖
          ≤ C * (8 * π * L / d) ^ 2 / q ^ 2 := by
  obtain ⟨C, hC, hSegment⟩ := lemma_16_6
  refine ⟨C, hC, ?_⟩
  intro c s v u γ U q L d hq hL hd hlarge hD hμ hμbound hF hdynamics hV hVne hTube hu hune
  let w := c.w0 s
  let D := c.d0 s
  have hDpos : 0 < ‖D‖ := norm_pos_iff.2 hD
  have hdisp (x : ℂ) :
      c.F v (w + D * x) - (w + D * x) = D * ((exp v - 1) * c.V0 s x) := by
    rw [hdynamics]
    ring
  have huU : u ∈ U := hTube (by rw [mem_ball, dist_eq_norm]; linarith only [hu, hd])
  have hne : c.F v (w + D * u) ≠ w + D * u := by
    rw [← sub_ne_zero, hdisp]
    exact mul_ne_zero hD (mul_ne_zero hμ (hVne _ huU hune))
  have hη : 8 * π * L / (q * d) ≤ 1 / 8 := by
    rw [div_le_iff₀ (mul_pos hq hd)]
    linarith only [hlarge]
  refine (hSegment (c.F v) (w + D * u) (‖D‖ * d) (8 * π * L / (q * d))
    (mul_pos hDpos hd) hη hF.differentiableOn ?_ hne).trans ?_
  · intro z hz
    let x := (z - w) / D
    have hzx : z = w + D * x := by
      have hD' : D ≠ 0 := hD
      dsimp [x]
      field_simp [hD']; ring
    have hxU : x ∈ U := hTube (mem_ball_of_affine_coordinate hD hd hz hu)
    rw [hzx, hdisp, norm_mul, norm_mul]
    calc
      _ ≤ ‖D‖ * (8 * π / q * L) := mul_le_mul_of_nonneg_left
        (mul_le_mul hμbound (hV x hxU) (norm_nonneg _) (by positivity)) hDpos.le
      _ = _ := by field_simp
  · apply le_of_eq
    field_simp

private lemma floor_turn_bounds {ε : ℝ} {q m : ℕ} (hε : ε ≤ 1 / 2)
    (hmin : 2 ≤ ε * q) (hm : m = ⌊ε * q⌋₊) :
    ε * q / 2 ≤ m ∧ (m : ℝ) ≤ ε * q ∧ 2 * m ≤ q := by
  have hfloor := Nat.lt_floor_add_one (ε * q)
  rw [← hm] at hfloor
  have hbound : (m : ℝ) ≤ ε * q := by
    rw [hm]
    exact Nat.floor_le (by linarith only [hmin])
  have hscaled := mul_le_mul_of_nonneg_right hε (show 0 ≤ (q : ℝ) from Nat.cast_nonneg q)
  have hsum : (2 : ℝ) * m ≤ q := by linarith only [hbound, hscaled]
  exact ⟨by linarith only [hmin, hfloor], hbound, by exact_mod_cast hsum⟩

private lemma affine_coordinate_recurrence {F V : ℂ → ℂ} {w D a : ℂ} {u : ℕ → ℂ}
    (hD : D ≠ 0) (hF : ∀ x, F (w + D * x) = w + D * (x + a * V x))
    (hu : ∀ k, u (k + 1) = F (u k)) :
    ∀ k, (u (k + 1) - w) / D = (u k - w) / D + a * V ((u k - w) / D) := by
  intro k
  set x := (u k - w) / D
  have he : u k = w + D * x := by dsimp [x]; field_simp; ring
  change (u (k + 1) - w) / D = x + a * V x
  rw [hu, he, hF]
  field_simp
  ring

private lemma sum_near_turn_count {n : ℕ} {z : ℕ → ℂ} {A : ℝ}
    (hA : ∀ k ∈ Finset.range n, ‖z k - 1‖ ≤ A) :
    ‖(∑ k ∈ Finset.range n, z k) - n‖ ≤ (n : ℝ) * A := by
  have he : (∑ k ∈ Finset.range n, z k) - n = ∑ k ∈ Finset.range n, (z k - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [he]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using norm_sum_le_of_le _ hA

private lemma passage_chord_bound {c : Comp} {m n q : ℕ} {v τ x y R S : ℂ}
    {δ boundResidue boundSum : ℝ} (hE : Est c m v δ) (hx : x ∈ Nn) (hy : y ∈ Nn)
    (hres : S + segInt (om (c.F v)) (c.ch m v y) (c.ch m v x) = R)
    (hn : (n : ℂ) = q - 2 * m) (hR : ‖R - (q + τ)‖ ≤ boundResidue)
    (hS : ‖S - n‖ ≤ boundSum) :
    ‖c.bx m v y - (τ - c.Ax m v x)‖ ≤ boundResidue + boundSum := by
  obtain ⟨Φ, -, hΦ⟩ := hE.exists_prim
  have hxMem : c.ch m v x ∈ c.ch m v '' Nn := mem_image_of_mem _ hx
  have hyMem : c.ch m v y ∈ c.ch m v '' Nn := mem_image_of_mem _ hy
  rw [hΦ _ hyMem _ hxMem] at hres
  have hAx : c.Ax m v x = Φ (c.ch m v x) - Φ (c.u m v) := by
    rw [Comp.Ax, Comp.A]
    exact hΦ _ Est.u_mem _ hxMem
  have hbx : c.bx m v y = -(Φ (c.ch m v y) - Φ (c.u m v)) - 2 * m := by
    rw [Comp.bx, Comp.b, Comp.A, hΦ _ Est.u_mem _ hyMem]
  have he : c.bx m v y - (τ - c.Ax m v x) = (R - (q + τ)) - (S - n) := by
    rw [← hres, hAx, hbx, hn]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hR hS)

private lemma passage_threshold {ε η d L : ℝ} (hε : 0 < ε) (hη : 0 < η) (hd : 0 < d)
    (j : ℕ) : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (100 : ℝ) ≤ q ∧ 2 ≤ ε * q ∧
      2 * (j : ℝ) ≤ ε * q ∧ 4 * π / q ≤ η ∧ 64 * π * L ≤ q * d := by
  obtain ⟨q₁, hq₁⟩ := exists_nat_gt (2 / ε)
  obtain ⟨q₂, hq₂⟩ := exists_nat_gt (2 * (j : ℝ) / ε)
  obtain ⟨q₃, hq₃⟩ := exists_nat_gt (4 * π / η)
  obtain ⟨q₄, hq₄⟩ := exists_nat_gt (64 * π * L / d)
  refine ⟨max q₁ (max q₂ (max q₃ (max q₄ 100))), fun q hq => ?_⟩
  simp only [max_le_iff] at hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have hq100 : (100 : ℝ) ≤ q := by exact_mod_cast h5
  have hqpos : (0 : ℝ) < q := by linarith only [hq100]
  refine ⟨hq100, ?_, ?_, ?_, ?_⟩
  · have hq' : (q₁ : ℝ) ≤ q := by exact_mod_cast h1
    have h := (div_lt_iff₀ hε).mp (hq₁.trans_le hq')
    linarith only [h]
  · have hq' : (q₂ : ℝ) ≤ q := by exact_mod_cast h2
    have h := (div_lt_iff₀ hε).mp (hq₂.trans_le hq')
    linarith only [h]
  · have hq' : (q₃ : ℝ) ≤ q := by exact_mod_cast h3
    have h := (div_lt_iff₀ hη).mp (hq₃.trans_le hq')
    rw [div_le_iff₀ hqpos]
    linarith only [h]
  · exact ((div_lt_iff₀ hd).mp (hq₄.trans_le (by exact_mod_cast h4))).le

private lemma passage_radius {δ d L : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hL : 0 < L) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ δ / 2 ∧ κ * (8 * Real.exp (8 * π * L)) ≤ d ∧
      κ ≤ d := by
  let G := Real.exp (8 * π * L)
  let κ := min (min (1 / 2) (δ / 2)) (d / (8 * G))
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hκG : κ ≤ d / (8 * G) := min_le_right _ _
  refine ⟨κ, by dsimp [κ, G]; positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (le_div_iff₀ (by positivity)).mp hκG, ?_⟩
  exact hκG.trans (div_le_self hd.le (by linarith only [hG1]))

private lemma norm_exp_sub_one_le_twice {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖exp v - 1‖ ≤ 2 * ‖v‖ := by
  have h := Complex.norm_exp_sub_one_sub_id_le hv
  have h' := norm_le_norm_add_norm_sub' (exp v - 1) v
  nlinarith only [h, h', mul_le_mul_of_nonneg_left hv (norm_nonneg v)]

private lemma passage_norm_turn {ε : ℝ} {m q : ℕ} {v : ℂ} (hq : (0 : ℝ) < q)
    (hm : (m : ℝ) ≤ ε * q) (hv : ‖v‖ ≤ 4 * π / q) : ‖m * v‖ ≤ 4 * π * ε := by
  rw [norm_mul, Complex.norm_natCast]
  calc (m : ℝ) * ‖v‖ ≤ ε * q * (4 * π / q) :=
      mul_le_mul hm hv (norm_nonneg _) ((Nat.cast_nonneg m).trans hm)
    _ = _ := by field_simp

private lemma passage_floor_comparison {ε : ℝ} {m q : ℕ} (hε : 0 ≤ ε)
    (hm : ε * q / 2 ≤ m) : (ε / 2) * ((q - m : ℕ) : ℝ) ≤ m := by
  have hqsub : ((q - m : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q m
  exact (mul_le_mul_of_nonneg_left hqsub (by positivity)).trans (by linarith only [hm])

private lemma passage_log_turn {q j : ℕ} {τ v : ℂ} (hq : (q : ℂ) ≠ 0)
    (hv : v = 2 * π * I / (q + τ)) (hv0 : v ≠ 0) (hj : 0 < j) :
    Complex.log v + Real.log j =
      Complex.log (2 * π * I * ((j : ℝ) / q : ℝ) / (1 + τ / q)) := by
  rw [log_natMul hj hv0]
  congr 1
  have he : 1 + τ / q = (q + τ) / q := by field_simp
  rw [he, hv]
  push_cast
  field_simp

private lemma mem_double_ball_of_step {x y z : ℂ} {d : ℝ}
    (hx : x ∈ ball z d) (hxy : ‖y - x‖ < d) : y ∈ ball z (2 * d) := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < _ := by linarith only [hx, hxy]

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H
/-- **The middle of the passage** (Step 1 and the second half of Step 2 of the proof of Proposition
16.9). An orbit that starts at the turn `m = ⌊εq⌋` near the position 0 arrives after `q - 2m`
turns near
the position `-1/2` in the same chart, with `b_m = τ - A_m + O_ε(1/q)`. The paper first takes the
orbit
`u_m, …, u_{q-m}` and then compares it with a displaced one by the integrals `H_s`. Here the
polygon of the
displaced orbit is used directly. For `x₀ = 0` this is (16.6). -/
lemma middle {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 500) (hεc : 4 * π * ε ≤ cw) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ k₀ q₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ q : ℕ, q₀ ≤ q → ∀ τ : ℂ,
      ‖τ‖ ≤ κ * q → ∀ v : ℂ, v = 2 * π * I / (q + τ) → ∀ m : ℕ, m = ⌊ε * q⌋₊ →
      ε * q / 2 ≤ m ∧ 2 * m ≤ q ∧ ‖m * v‖ ≤ cw ∧ ∀ x₀ : ℂ, ‖x₀‖ ≤ κ →
        ∃ y : ℂ, y ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
          ((S i).F v)^[q - 2 * m] ((S i).ch m v x₀) = (S i).ch m v y ∧
          ‖(S i).bx m v y - (τ - (S i).Ax m v x₀)‖ ≤ C / q := by
  have hε1' : ε < 1 := by linarith
  have hπ := Real.pi_pos
  obtain ⟨C6, hC6, h6⟩ := passage_segment_error
  obtain ⟨U, A, d, m₁, hUo, hUc, h0U, hA, hUA, hd, hd1, hm₁, hball, hVlow⟩ := geo hε hε1'
  obtain ⟨L, hL, k₁, η, hη, hV0⟩ := V0_facts H hUc hA hUA hm₁ hVlow
  obtain ⟨K, hKc, hKs, δt, hδt, hK⟩ := X_unif hε hε1' (δ := d / 4) (by positivity)
  obtain ⟨k₂, J₂, hJ₂⟩ := e_div_d0 H hKc hKs (r' := ε / 2) (by positivity) (by linarith)
    (δ := d / 4) (by positivity)
  obtain ⟨k₃, j₃, hj₃, hest⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3, hκd⟩ := passage_radius hδt hd hL
  obtain ⟨Q, hQ⟩ := passage_threshold (L := L) hε hη hd j₃
  refine ⟨80 * π + C6 * (8 * π * L / d) ^ 2, κ, by positivity, hκ0, max k₁ (max k₂ k₃),
    max (2 * J₂) Q, fun i hi q hq τ hτ v hv m hm => ?_⟩
  simp only [max_le_iff] at hi hq
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hqJ, hqQ⟩ := hq
  obtain ⟨hq100, b1, b2, b3, b4⟩ := hQ q hqQ
  have hqpos : (0 : ℝ) < q := by linarith only [hq100]
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  obtain ⟨m1, m2, m3⟩ := floor_turn_bounds (by linarith only [hε1]) b1 hm
  have hmpos : (0 : ℝ) < m := by linarith only [b1, m1]
  obtain ⟨t1, hv0, v1, v2⟩ := passage_parameter_bounds hκ1 hq100 hτ hv
  have hsmallτ : ‖τ / q‖ < δt :=
    (t1.trans hκ2).trans_lt (by linarith only [hδt])
  have hmv := (passage_norm_turn hqpos m2 v1).trans hεc
  refine ⟨m1, m3, hmv, fun x₀ hx₀ => ?_⟩
  set c := S i with hc
  set s := Complex.log v with hs
  have hes : exp s = v := Complex.exp_log hv0
  obtain ⟨hvr, hμ, hVL, hVLip, hVne, hW⟩ := hV0 i hi1 s (by rw [hes]; exact v1.trans b3)
  rw [hes] at hvr hμ hW
  obtain ⟨-, hE⟩ := hest i hi3 m (by
    have : (j₃ : ℝ) ≤ m := by linarith
    exact_mod_cast this) v (by linarith [cw_pos])
  have hd0 := H.d0_ne i s (by rw [hes]; exact hvr)
  set w := c.w0 s
  set D := c.d0 s
  set μ := exp v with hμdef
  have hμ1 : ‖μ - 1‖ ≤ 8 * π / q := by
    calc _ ≤ 2 * ‖v‖ := norm_exp_sub_one_le_twice (v2.trans (by norm_num))
      _ ≤ 2 * (4 * π / q) := mul_le_mul_of_nonneg_left v1 (by norm_num)
      _ = _ := by ring
  have hmem (j : ℕ) (hlo : m ≤ j) (hhi : j ≤ q - m) :=
    turn_fraction_mem hqpos m1 m3 hlo hhi
  have hlog (j : ℕ) (hj : 0 < j) := passage_log_turn hqne hv hv0 hj
  have hmposNat : 0 < m := by exact_mod_cast hmpos
  have hJm : m ≤ q - m := by omega
  have hJpos : 0 < q - m := hmposNat.trans_le hJm
  have hJspace : s + Real.log (q - m : ℕ) ∈ K := by
    rw [hlog _ hJpos]
    exact (hK (τ / q) hsmallτ _ (hmem _ hJm le_rfl)).1
  have hJapprox := hJ₂ i hi2 (q - m) (by omega) s hJspace
  rw [hes] at hJapprox
  have hfloor := passage_floor_comparison hε.le m1
  have hclose (j : ℕ) (hlo : m ≤ j) (hhi : j ≤ q - m) :
      ‖X (s + Real.log j) - gam ((j : ℝ) / q)‖ ≤ d / 4 := by
    rw [hlog j (hmposNat.trans_le hlo)]
    exact (hK (τ / q) hsmallτ _ (hmem j hlo hhi)).2.le
  have hpos := passage_turn_positions hqpos m1 m3 hfloor hJapprox hclose
  -- the two orbits in the directed coordinate
  set P : ℕ → ℂ := fun k => (c.F v)^[k] (c.ch m v x₀) with hP
  set xP : ℕ → ℂ := fun k => (P k - w) / D with hxP
  set xu : ℕ → ℂ := fun k => (c.u (m + k) v - w) / D with hxu
  have hPx : ∀ k, P k = w + D * xP k := fun k => by simp only [hxP]; field_simp; ring
  have hux : ∀ k, c.u (m + k) v = w + D * xu k := fun k => by simp only [hxu]; field_simp; ring
  have hPs : ∀ k, xP (k + 1) = xP k + (μ - 1) * c.V0 s (xP k) :=
    affine_coordinate_recurrence (u := P) hd0 hW (fun k => by
      simp only [hP, Function.iterate_succ_apply', hc])
  have hus : ∀ k, xu (k + 1) = xu k + (μ - 1) * c.V0 s (xu k) :=
    affine_coordinate_recurrence (u := fun k => c.u (m + k) v) hd0 hW (fun k => by
      rw [← add_assoc, Comp.u, Comp.u, Function.iterate_succ_apply'])
  set n := q - 2 * m with hn
  have hnq : (n : ℝ) = q - 2 * m := by rw [hn, Nat.cast_sub m3]; push_cast; ring
  set ξ : ℕ → ℝ := fun k => ((m + k : ℕ) : ℝ) / q with hξ
  have hξm : ∀ k ≤ n, ξ k ∈ Icc (ε / 2) (1 - ε / 2) := fun k hk =>
    (hpos (m + k) (by omega) (by omega)).1
  have hug : ∀ k ≤ n, ‖xu k - gam (ξ k)‖ ≤ d / 2 := fun k hk =>
    (hpos (m + k) (by omega) (by omega)).2.2
  have hρ := (hpos m le_rfl (by omega)).2.1
  set ρ := c.e m v / D with hρdef
  have hstart : ‖xP 0 - xu 0‖ ≤ 2 * κ := by
    have he : xP 0 - xu 0 = ρ * x₀ := by
      simp only [hxP, hxu, hP, hρdef, Function.iterate_zero, id, add_zero, Comp.ch]
      ring
    have hρnorm : ‖ρ‖ ≤ 2 := by
      have ht := norm_le_norm_add_norm_sub' ρ 1
      rw [norm_one] at ht
      linarith only [ht, hρ, hd1]
    rw [he, norm_mul]
    exact mul_le_mul hρnorm hx₀ (norm_nonneg _) zero_le_two
  have hgrowth (k : ℕ) (hk : k ≤ n) : (1 + 8 * π / q * L) ^ k * (2 * κ) ≤ d / 4 := by
    simpa only [div_mul_eq_mul_div] using
      (turn_growth_bound hqpos hL.le hκ0.le (by exact_mod_cast (show k ≤ q by omega)) hκ3)
  have hdist := orbit_distance_bound hd (by positivity) hL.le hμ1 hgrowth hstart
    hPs hus hug (fun k hk => (hball (ξ k) (hξm k hk)).1) hVLip
  have hPg : ∀ k ≤ n, ‖xP k - gam (ξ k)‖ ≤ 3 * d / 4 := by
    intro k hk
    calc _ = ‖(xP k - xu k) + (xu k - gam (ξ k))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith only [(hdist k hk).2, hug k hk]
  have hPT : ∀ k ≤ n, xP k ∈ ball (gam (ξ k)) d := fun k hk => by
    rw [mem_ball, dist_eq_norm]
    linarith only [hPg k hk, hd]
  have hTU : ∀ k ≤ n, ball (gam (ξ k)) d ⊆ ball (gam (ξ k)) (2 * d) := fun k _ =>
    ball_subset_ball (by linarith)
  have hPU : ∀ k ≤ n, xP k ∈ U := fun k hk => (hball _ (hξm k hk)).1 (hTU k hk (hPT k hk))
  have hstep : ∀ k ≤ n, ‖xP (k + 1) - xP k‖ < d := by
    intro k hk
    rw [hPs, add_sub_cancel_left, norm_mul]
    calc _ ≤ 8 * π / q * L := mul_le_mul hμ1 (hVL _ (hPU k hk)) (norm_nonneg _) (by positivity)
      _ < d := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hqpos]
        have hπL : 0 < π * L := by positivity
        nlinarith only [b4, hπL]
  -- the two ends
  have hξ0 : ξ 0 = (m : ℝ) / q := by simp [hξ]
  have hξ0' : 0 < ξ 0 ∧ ξ 0 ≤ 1 / 500 := by
    rw [hξ0]; refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hqpos]
    exact m2.trans (mul_le_mul_of_nonneg_right hε1.le hqpos.le)
  have hξn : ξ n = 1 - ξ 0 := by
    have : ((m + n : ℕ) : ℝ) = q - m := by push_cast; rw [hnq]; ring
    simp only [hξ, add_zero, this]; field_simp
  have hgn : gam (ξ n) = gam (ξ 0) + (-1 / 2 + ξ 0) := by rw [hξn, gam_symm]
  have en := hPg n le_rfl
  have en' : ‖xP n - gam (1 - ξ 0)‖ ≤ 3 * d / 4 := by simpa only [hξn] using en
  obtain ⟨him0, hre0, himn, hren⟩ :=
    passage_end_signs hξ0'.1 hξ0'.2 hd1 (hPg 0 (Nat.zero_le _)) en'
  have h0end : xP 0 ∈ U ∧ (xP 0).im < 0 ∧ 0 < (xP 0).re :=
    ⟨hPU 0 (Nat.zero_le _), him0, hre0⟩
  have hnend : xP n ∈ U ∧ (xP n).im < 0 ∧ (xP n).re < 0 :=
    ⟨hPU n le_rfl, himn, hren⟩
  -- the residue theorem
  have hres := residue (c := c) (s := s) (by rw [hes]; exact hE.diff)
    (H.fixed i s (by rw [hes]; exact hvr)) (H.mult i s (by rw [hes]; exact hvr)) hd0
    (by rw [hes]; exact hμ) hUo hUc h0U hVne xP n (fun k hk =>
      ⟨ball (gam (ξ k)) (2 * d), convex_ball _ _, (hball _ (hξm k hk.le)).1,
        (hball _ (hξm k hk.le)).2, hTU k hk.le (hPT k hk.le),
        mem_double_ball_of_step (hPT k hk.le) (hstep k hk.le)⟩) h0end hnend
  rw [hes] at hres
  change ∑ k ∈ Finset.range n, segInt (om (c.F v)) (w + D * xP k) (w + D * xP (k + 1))
      + segInt (om (c.F v)) (w + D * xP n) (w + D * xP 0) = _ at hres
  simp only [← hPx] at hres
  -- every side contributes `1 + O(1/q²)`
  have hside : ∀ k ∈ Finset.range n, ‖segInt (om (c.F v)) (P k) (P (k + 1)) - 1‖
      ≤ C6 * (8 * π * L / d) ^ 2 / q ^ 2 := by
    intro k hk
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    have h1 : P (k + 1) = c.F v (P k) := by simp only [hP, Function.iterate_succ_apply']
    have hTk := hball (ξ k) (hξm k hk')
    have hx0 : xP k ≠ 0 := by
      intro h0
      have hsafe := hTk.2 _ (hTU k hk' (hPT k hk'))
      rw [h0] at hsafe
      simp at hsafe
    rw [h1, hPx k]
    exact h6 hqpos hL hd b4 hd0 hμ hμ1 hE.diff hW hVL hVne hTk.1 (hPg k hk') hx0
  have hsum : ‖∑ k ∈ Finset.range n, segInt (om (c.F v)) (P k) (P (k + 1)) - n‖
      ≤ C6 * (8 * π * L / d) ^ 2 / q := by
    refine (sum_near_turn_count hside).trans ?_
    have hnq' : (n : ℝ) ≤ q := by rw [hnq]; linarith
    calc _ ≤ (q : ℝ) * (C6 * (8 * π * L / d) ^ 2 / q ^ 2) :=
          mul_le_mul_of_nonneg_right hnq' (by positivity)
      _ = _ := by field_simp
  -- the position of the end point
  set y := (P n - c.u m v) / c.e m v with hy
  have hyP : c.ch m v y = P n := hE.ch_pos _
  have hρy : ρ * y = xP n - xu 0 := by
    have he : c.e m v ≠ 0 := hE.he
    simp only [hy, hρdef, hxP, hxu, add_zero]; field_simp; ring
  let endpointError := xP n - xu 0 - (-1 / 2 + ξ 0)
  have herror : ‖endpointError‖ ≤ 5 * d / 4 := by
    have he : endpointError = (xP n - gam (ξ n)) - (xu 0 - gam (ξ 0)) := by
      dsimp [endpointError]
      rw [hgn]
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    linarith only [en, hug 0 (Nat.zero_le _)]
  have hyEq : ρ * y = (-1 / 2 : ℂ) + ξ 0 + endpointError := by
    rw [hρy]
    dsimp [endpointError]
    ring
  have hyy := passage_endpoint_near_half hd.le hd1 hξ0'.1.le hξ0'.2 hρ herror hyEq
  refine ⟨y, by rw [mem_ball, dist_eq_norm]; exact hyy, hyP.symm, ?_⟩
  have hxN : x₀ ∈ Nn := by
    apply mem_zero
    linarith only [hx₀, hκd, hd1]
  have hyN : y ∈ Nn := mem_half (hyy.trans (by norm_num))
  have hP0 : P 0 = c.ch m v x₀ := rfl
  rw [hP0, ← hyP] at hres
  obtain ⟨-, hasy⟩ := res_asymp v hv0 v2
  have hT : 2 * π * I / v = q + τ := by rw [hv]; field_simp [tpi_ne]
  rw [hT] at hasy
  have hnC : (n : ℂ) = q - 2 * m := by
    have he : ((n : ℝ) : ℂ) = ((q - 2 * m : ℝ) : ℂ) := by rw [hnq]
    push_cast at he
    exact he
  calc
    _ ≤ 20 * (4 * π / q) + C6 * (8 * π * L / d) ^ 2 / q :=
      passage_chord_bound hE hxN hyN hres hnC
        (hasy.trans (mul_le_mul_of_nonneg_left v1 (by norm_num))) hsum
    _ = _ := by ring

end

/-! ## Proposition 16.9 -/

/-- `1/n² ≤ 1/(n-1) - 1/n`. -/
lemma tele {C x : ℝ} (hC : 0 < C) (hx : 1 < x) : C / x ^ 2 ≤ C * (1 / (x - 1) - 1 / x) := by
  have h1 : 0 < x - 1 := by linarith
  have e : C * (1 / (x - 1) - 1 / x) = C / ((x - 1) * x) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

omit H in
/-- The iterated incoming transitions, from the turn `j` to the turn `m` (first half of Step 2). -/
lemma incoming {C : ℝ} (hC : 0 < C) {i : ι} {j₀ : ℕ} {v : ℂ}
    (hT : ∀ j : ℕ, j₀ ≤ j → ‖j * v‖ ≤ cw → ∀ β : ℂ, ‖β‖ < j / 200 →
      ‖(S i).chiP j β v‖ ≤ C / j ^ 2 ∧ (S i).F v ((S i).ch j v ((S i).xin j β v))
        = (S i).ch (j + 1) v ((S i).xin (j + 1) (β + (S i).chiP j β v) v))
    {j m : ℕ} (hj : j₀ ≤ j) (hj2 : 2 ≤ j) (hjC : 1600 * C ≤ j) (hmv : ‖m * v‖ ≤ cw) {β : ℂ}
    (hβ : ‖β‖ ≤ j / 400) : ∀ k : ℕ, j + k ≤ m → ∃ β' : ℂ,
      ‖β' - β‖ ≤ C * (1 / ((j : ℝ) - 1) - 1 / ((j + k : ℕ) - 1 : ℝ)) ∧
      ((S i).F v)^[k] ((S i).ch j v ((S i).xin j β v))
        = (S i).ch (j + k) v ((S i).xin (j + k) β' v) := by
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hsm : C * (1 / ((j : ℝ) - 1)) ≤ j / 800 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
  intro k
  induction k with
  | zero => intro _; exact ⟨β, by simp, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨β', h1, h2⟩ := ih (by omega)
    have hkj : (j : ℝ) ≤ ((j + k : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : 0 < 1 / (((j + k : ℕ) : ℝ) - 1) := by
      have : (0 : ℝ) < ((j + k : ℕ) : ℝ) - 1 := by linarith
      positivity
    have h4 : ‖β'‖ < ((j + k : ℕ) : ℝ) / 200 := by
      have h5 := norm_le_norm_add_norm_sub' β' β
      have h6 : C * (1 / ((j : ℝ) - 1) - 1 / (((j + k : ℕ) : ℝ) - 1)) ≤ j / 800 := by
        rw [mul_sub]
        have : 0 < C * (1 / (((j + k : ℕ) : ℝ) - 1)) := by positivity
        linarith
      linarith
    have h7 : ‖((j + k : ℕ) : ℂ) * v‖ ≤ cw := by
      refine le_trans ?_ hmv
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + k ≤ m)) (norm_nonneg _)
    obtain ⟨h8, h9⟩ := hT (j + k) (by omega) h7 β' h4
    refine ⟨β' + (S i).chiP (j + k) β' v, ?_, ?_⟩
    · have h10 := tele hC (x := ((j + k : ℕ) : ℝ)) (by linarith)
      have e : β' + (S i).chiP (j + k) β' v - β = (β' - β) + (S i).chiP (j + k) β' v := by ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add h1 (h8.trans h10)).trans (le_of_eq ?_))
      push_cast; ring
    · rw [Function.iterate_succ_apply', h2, h9]; rfl

omit H in
/-- The iterated outgoing transitions, from the turn `m` down to the turn `l` (Step 3). -/
lemma outgoing {C : ℝ} (hC : 0 < C) {i : ι} {j₀ : ℕ} {v : ℂ}
    (hT : ∀ j : ℕ, j₀ ≤ j → ‖j * v‖ ≤ cw → ∀ β : ℂ, ‖β‖ < j / 200 →
      ‖(S i).chiM j β v‖ ≤ C / j ^ 2 ∧ (S i).F v ((S i).ch j v ((S i).xout j β v))
        = (S i).ch (j - 1) v ((S i).xout (j - 1) (β + (S i).chiM j β v) v))
    {l m : ℕ} (hl : j₀ ≤ l) (hl2 : 2 ≤ l) (hlC : 1600 * C ≤ l) (hmv : ‖m * v‖ ≤ cw) {b : ℂ}
    (hb : ‖b‖ ≤ l / 400) : ∀ k : ℕ, l + k ≤ m → ∃ b' : ℂ,
      ‖b' - b‖ ≤ C * (1 / ((m - k : ℕ) : ℝ) - 1 / m) ∧
      ((S i).F v)^[k] ((S i).ch m v ((S i).xout m b v))
        = (S i).ch (m - k) v ((S i).xout (m - k) b' v) := by
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  intro k
  induction k with
  | zero => intro _; exact ⟨b, by simp, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨b', h1, h2⟩ := ih (by omega)
    have hkl : (l : ℝ) + 1 ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ m - k)
    have hmpos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    have h4 : ‖b'‖ < ((m - k : ℕ) : ℝ) / 200 := by
      have h5 := norm_le_norm_add_norm_sub' b' b
      have h6 : C * (1 / ((m - k : ℕ) : ℝ) - 1 / m) ≤ l / 800 := by
        rw [mul_sub]
        have h7 : 0 < C * (1 / (m : ℝ)) := by positivity
        have h8 : C * (1 / ((m - k : ℕ) : ℝ)) ≤ l / 800 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      linarith
    have h7 : ‖((m - k : ℕ) : ℂ) * v‖ ≤ cw := by
      refine le_trans ?_ hmv
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k) (norm_nonneg _)
    obtain ⟨h8, h9⟩ := hT (m - k) (by omega) h7 b' h4
    have e1 : m - (k + 1) = m - k - 1 := by omega
    have e2 : ((m - (k + 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - 1 := by
      rw [e1, Nat.cast_sub (by omega)]; simp
    refine ⟨b' + (S i).chiM (m - k) b' v, ?_, ?_⟩
    · have h10 := tele hC (x := ((m - k : ℕ) : ℝ)) (by linarith)
      have e : b' + (S i).chiM (m - k) b' v - b = (b' - b) + (S i).chiM (m - k) b' v := by ring
      rw [e, e2]
      refine (norm_add_le _ _).trans ((add_le_add h1 (h8.trans h10)).trans (le_of_eq ?_))
      ring
    · rw [Function.iterate_succ_apply', h2, h9, e1]
omit H in
private lemma incoming_mark_bounds {β βm : ℂ} {C κ c : ℝ} {j l m : ℕ}
    (hκ : 0 < κ) (hc : c ≤ κ) (hc' : c ≤ 1 / 800)
    (hl : (2 : ℝ) ≤ l) (hlj : (l : ℝ) ≤ j) (hjm : (j : ℝ) ≤ m)
    (hcost : 2 * C ≤ κ * l) (hscale : 1600 * C ≤ l)
    (hβ : ‖β‖ ≤ c * j) (hβm : ‖βm - β‖ ≤ 2 * C / j) :
    ‖βm‖ ≤ 2 * κ * m ∧ ‖βm‖ < m / 100 := by
  have hj : (0 : ℝ) < j := by linarith only [hl, hlj]
  have hj1 : (1 : ℝ) ≤ j := by linarith only [hl, hlj]
  have hm : (0 : ℝ) < m := hj.trans_le hjm
  have hlm : (l : ℝ) ≤ m := hlj.trans hjm
  have htriangle := norm_le_norm_add_norm_sub' βm β
  have h1 : c * j ≤ κ * m := mul_le_mul hc hjm hj.le hκ.le
  have h2 : 2 * C / j ≤ κ * m := by
    apply (div_le_iff₀ hj).2
    exact (hcost.trans (mul_le_mul_of_nonneg_left hlm hκ.le)).trans
      (le_mul_of_one_le_right (by positivity) hj1)
  have h3 : 2 * C / j ≤ m / 800 := by
    apply (div_le_iff₀ hj).2
    have hcost' : 2 * C ≤ (m : ℝ) / 800 := by linarith only [hscale, hlm]
    exact hcost'.trans (le_mul_of_one_le_right (by positivity) hj1)
  have h4 : c * j ≤ 1 / 800 * m := mul_le_mul hc' hjm hj.le (by norm_num)
  exact ⟨by linarith only [htriangle, hβ, hβm, h1, h2],
    by linarith only [htriangle, hβ, hβm, h3, h4, hm]⟩

/-- **Proposition 16.9(a)**, with the constants in the form used for (b). -/
lemma passage_a : ∃ c₂ C : ℝ, ∃ l₀ k₀ : ℕ, 0 < c₂ ∧ c₂ ≤ 1 / 100 / 4 ∧ 0 < C ∧
    ∀ i, k₀ ≤ (S i).k → ∀ q j l : ℕ, l₀ ≤ l → l ≤ j → (j : ℝ) ≤ c₂ * q → ∀ v τ : ℂ,
      2 * π * I / v = q + τ → ‖τ‖ ≤ c₂ * j →
      1 ≤ l ∧ (∀ n : ℕ, n = j ∨ n = l → ‖n * v‖ ≤ cw ∧
        ∀ w : ℂ, ‖n * w‖ ≤ 2 * cw → ‖w‖ < r ∧ Est (S i) n w (1 / 400)) ∧
      ∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖τ - β‖ ≤ c₂ * l →
        ∃ y ∈ ball (-1 / 2 : ℂ) (1 / 200),
          ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v)) = (S i).ch l v y ∧
          ‖(S i).bx l v y - (τ - β)‖ ≤ C / l := by
  have hcw := cw_pos
  have hπ := Real.pi_pos
  set ε := min (1 / 1000) (cw / (8 * π)) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 1000 := min_le_left _ _
  have hεc : 4 * π * ε ≤ cw := by
    have : ε ≤ cw / (8 * π) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨C₉, κ, hC₉, hκ, k₁, q₀, hmid⟩ := middle H hε (by linarith) hεc
  obtain ⟨C₈, hC₈, k₂, j₂, hj₂, h8⟩ := lemma_16_8 H
  obtain ⟨k₃, j₃, hj₃, hest⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  set c₂ := min (1 / 800) (min (ε / 2) κ) with hc₂
  have hc0 : 0 < c₂ := by positivity
  have hc1 : c₂ ≤ 1 / 800 := min_le_left _ _
  have hc2 : c₂ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₂ ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * C₈ / κ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1600 * (C₉ + 3 * C₈))
  refine ⟨c₂, C₉ + 3 * C₈, max (max j₂ j₃) (max (max n₁ n₂) (max q₀ 2)), max k₁ (max k₂ k₃), hc0,
    by linarith, by positivity, fun i hi q j l hl hlj hjq v τ hv hτ => ?_⟩
  simp only [max_le_iff] at hi hl
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl4⟩, hl5, hl6⟩ := hl
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl6
  have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
  have hlpos : (0 : ℝ) < l := by linarith
  have hjpos : (0 : ℝ) < j := by linarith
  have hjq' : (j : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hlC : 1600 * (C₉ + 3 * C₈) ≤ l := hn₂.le.trans (by exact_mod_cast hl4)
  have hlκ : 2 * C₈ ≤ κ * l := by
    have h1 : 2 * C₈ / κ < l := hn₁.trans_le (by exact_mod_cast hl3)
    rw [div_lt_iff₀ hκ] at h1; linarith
  have hv' : v = 2 * π * I / (q + τ) := by
    rw [← hv]; field_simp [tpi_ne]
  have hτq : ‖τ‖ ≤ κ * q := by
    calc ‖τ‖ ≤ c₂ * j := hτ
      _ ≤ κ * q := mul_le_mul hc3 hjq' hjpos.le hκ.le
  set m := ⌊ε * q⌋₊ with hm
  obtain ⟨m1, m2, m3, hmid'⟩ := hmid i hi1 q (by
    have : j ≤ q := by exact_mod_cast hjq'
    omega) τ hτq v hv' m hm
  have hjm' : (j : ℝ) ≤ m := by nlinarith
  have hjm : j ≤ m := by exact_mod_cast hjm'
  have hmpos : (0 : ℝ) < m := by linarith
  have hsmall : ∀ n : ℕ, n ≤ m → ‖(n : ℂ) * v‖ ≤ cw := by
    intro n hn
    refine le_trans ?_ m3
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (norm_nonneg _)
  refine ⟨by omega, ?_, fun β hβ hβτ => ?_⟩
  · rintro n (rfl | rfl)
    · exact ⟨hsmall _ hjm, hest i hi3 _ (by omega)⟩
    · exact ⟨hsmall _ (hlj.trans hjm), hest i hi3 _ (by omega)⟩
  have hTP := fun (n : ℕ) (hn : j₂ ≤ n) (hnv : ‖(n : ℂ) * v‖ ≤ cw) (β : ℂ) (hβ : ‖β‖ < n / 200) =>
    (⟨((h8 i hi2 n hn v hnv).1.1 β (by linarith)).1,
      ((h8 i hi2 n hn v hnv).1.2 β (by linarith)).2.2⟩ :
      ‖(S i).chiP n β v‖ ≤ C₈ / n ^ 2 ∧ (S i).F v ((S i).ch n v ((S i).xin n β v))
        = (S i).ch (n + 1) v ((S i).xin (n + 1) (β + (S i).chiP n β v) v))
  have hTM := fun (n : ℕ) (hn : j₂ ≤ n) (hnv : ‖(n : ℂ) * v‖ ≤ cw) (β : ℂ) (hβ : ‖β‖ < n / 200) =>
    (⟨((h8 i hi2 n hn v hnv).2.1.1 β (by linarith)).1,
      ((h8 i hi2 n hn v hnv).2.1.2 β (by linarith)).2.2⟩ :
      ‖(S i).chiM n β v‖ ≤ C₈ / n ^ 2 ∧ (S i).F v ((S i).ch n v ((S i).xout n β v))
        = (S i).ch (n - 1) v ((S i).xout (n - 1) (β + (S i).chiM n β v) v))
  -- Step 2, incoming
  obtain ⟨βm, hβm, hPm⟩ := incoming hC₈ hTP (j := j) (m := m) (by omega) (by omega)
    (by linarith) m3 (β := β) (by nlinarith) (m - j) (by omega)
  have hjm2 : j + (m - j) = m := by omega
  rw [hjm2] at hβm hPm
  have hβm' : ‖βm - β‖ ≤ 2 * C₈ / j := by
    refine hβm.trans ?_
    have h1 : 1 / ((j : ℝ) - 1) ≤ 2 / j := by
      rw [div_le_div_iff₀ (by linarith) hjpos]; linarith
    have h2 : 0 ≤ 1 / ((m : ℝ) - 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
    calc _ ≤ C₈ * (2 / j) := mul_le_mul_of_nonneg_left (by linarith) hC₈.le
      _ = _ := by ring
  have hEm := (hest i hi3 m (by omega) v (by linarith)).2
  have hinv : ∀ {a : ℝ}, 0 < a → ∀ {x : ℝ}, (l : ℝ) ≤ x → a / x ≤ a / l := fun ha x hx =>
    div_le_div_of_nonneg_left ha.le hlpos hx
  have hscale : 1600 * C₈ ≤ l := by linarith only [hlC, hC₈, hC₉]
  obtain ⟨hβmn, hβm100⟩ := incoming_mark_bounds hκ hc3 hc1 hl2' hlj' hjm' hlκ hscale hβ hβm'
  obtain ⟨hx1, hx2⟩ := hEm.xin_spec hmpos (by linarith) hβm100
  set x₀ := (S i).xin m βm v with hx₀
  have hx₀n : ‖x₀‖ ≤ κ := by
    have h1 := (hEm.Ax_lips hmpos (by linarith) (ball_subset_ball (by norm_num) hx1)
      (mem_ball_self (by norm_num) : (0 : ℂ) ∈ ball 0 (1 / 50))).1
    rw [hx2, Est.Ax_zero, sub_zero, sub_zero] at h1
    have h2 : π * m * ‖x₀‖ ≤ π * m * κ := by
      refine (h1.trans hβmn).trans ?_
      have hπ₂ : (2 : ℝ) ≤ π := by linarith only [Real.pi_gt_three]
      calc
        2 * κ * m = 2 * (m * κ) := by ring
        _ ≤ π * (m * κ) := mul_le_mul_of_nonneg_right hπ₂ (mul_nonneg hmpos.le hκ.le)
        _ = π * m * κ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- the middle
  obtain ⟨y, hy, hFy, hby⟩ := hmid' x₀ hx₀n
  rw [hx2] at hby
  set b := (S i).bx m v y with hb
  have hql : C₉ / q ≤ C₉ / l := hinv hC₉ (hlj'.trans hjq')
  have hjl : 2 * C₈ / j ≤ 2 * C₈ / l := hinv (by positivity) hlj'
  have hbτ : ‖b - (τ - β)‖ ≤ (C₉ + 2 * C₈) / l := by
    have e : b - (τ - β) = (b - (τ - βm)) - (βm - β) := by ring
    rw [e]
    calc _ ≤ C₉ / l + 2 * C₈ / l := (norm_sub_le _ _).trans (add_le_add (hby.trans hql)
        (hβm'.trans hjl))
      _ = _ := by ring
  have hCl : (C₉ + 3 * C₈) / l ≤ l / 1600 := by
    apply (div_le_iff₀ hlpos).2
    have hL : (1 : ℝ) ≤ l := by linarith only [hl2']
    have hC : C₉ + 3 * C₈ ≤ (l : ℝ) / 1600 := by linarith only [hlC]
    exact hC.trans (le_mul_of_one_le_right (by positivity) hL)
  have hCl' : (C₉ + 2 * C₈) / l ≤ l / 1600 :=
    (div_le_div_of_nonneg_right (by linarith) hlpos.le).trans hCl
  have hbn : ‖b‖ ≤ l / 400 := by
    have h1 := norm_le_norm_add_norm_sub' b (τ - β)
    have h2 : c₂ * l ≤ 1 / 800 * l := mul_le_mul_of_nonneg_right hc1 hlpos.le
    linarith only [h1, h2, hbτ, hCl', hβτ]
  have hyb : y = (S i).xout m b v := hEm.eq_xout hmpos (by linarith)
    (ball_subset_ball (by norm_num) hy) (by rw [← hb]; linarith)
  -- Step 3, outgoing
  obtain ⟨b', hb', hPl⟩ := outgoing hC₈ hTM (l := l) (m := m) (by omega) hl6 (by linarith) m3
    hbn (m - l) (by omega)
  have hml : m - (m - l) = l := by omega
  rw [hml, ← hyb] at hPl
  rw [hml] at hb'
  have hb'τ : ‖b' - (τ - β)‖ ≤ (C₉ + 3 * C₈) / l := by
    have h1 : C₈ * (1 / (l : ℝ) - 1 / m) ≤ C₈ / l := by
      have : 0 < C₈ * (1 / (m : ℝ)) := by positivity
      rw [mul_sub, mul_one_div]; linarith
    have e : b' - (τ - β) = (b' - b) + (b - (τ - β)) := by ring
    rw [e]
    calc _ ≤ C₈ / l + (C₉ + 2 * C₈) / l := (norm_add_le _ _).trans (add_le_add (hb'.trans h1) hbτ)
      _ = _ := by ring
  have hEl := (hest i hi3 l (by omega) v ((hsmall l (by omega)).trans (by linarith))).2
  have hb'n : ‖b'‖ < l / 100 := by
    have h1 := norm_le_norm_add_norm_sub' b' (τ - β)
    have h2 : c₂ * l ≤ 1 / 800 * l := mul_le_mul_of_nonneg_right hc1 hlpos.le
    linarith
  obtain ⟨hz1, hz2⟩ := hEl.xout_spec hlpos ((hsmall l (by omega)).trans (by linarith)) hb'n
  refine ⟨_, hz1, ?_, by rw [hz2]; exact hb'τ⟩
  have e : q - j - l = (m - l) + ((q - 2 * m) + (m - j)) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, hPm, hFy, hPl]

/-- **Proposition 16.9** of [Jas26b] (a passage), with `c'_ω = 1/100`.

There are constants `c₂ ∈ (0, c'_ω/4]`, `C`, `l₀`, `k₀` such that, for `k ≥ k₀`, integers
`l₀ ≤ l ≤ j ≤ c₂ q` and `T = 2πi/v = q + τ` with `|τ| ≤ c₂ j`:
* (a) if `|β| ≤ c₂ j` and `|τ - β| ≤ c₂ l`, and `P = u_j + e_j x` is the point with `A_j(P) = β`
  given by
  Lemma 16.7(c), then `F^{q-j-l}(P)` lies within `1/200` of the position `-1/2` in the chart at
  the turn
  `l`, and `b_l(F^{q-j-l}(P)) = τ - β + O(1/l)`.
* (b) if `|τ| ≤ c₂ j/4` and `|b| ≤ c₂ l/4`, the equation `b_l(F^{q-j-l}(P)) = b` has exactly one
  solution
  `β` with `|β - τ| ≤ c₂ l/2`, and `β = τ - b + O(1/l)`.

The constants depend on the family `S` of components only, that is, they are absolute when `S` is
the
family of all components. The rate `O(1/l)` is a true rate: the `o(1)` terms of the hypotheses
enter only
through cutoffs. -/
theorem prop_16_9 : ∃ c₂ C : ℝ, ∃ l₀ k₀ : ℕ, 0 < c₂ ∧ c₂ ≤ 1 / 100 / 4 ∧ 0 < C ∧
    ∀ i, k₀ ≤ (S i).k → ∀ q j l : ℕ, l₀ ≤ l → l ≤ j → (j : ℝ) ≤ c₂ * q → ∀ v τ : ℂ,
      2 * π * I / v = q + τ → ‖τ‖ ≤ c₂ * j →
      -- (a)
      (∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖τ - β‖ ≤ c₂ * l →
        ∃! x, (x ∈ ball (0 : ℂ) (1 / 200) ∧ (S i).A j v ((S i).ch j v x) = β) ∧
          (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 200),
            ((S i).F v)^[q - j - l] ((S i).ch j v x) = (S i).ch l v y) ∧
          ‖(S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v x)) - (τ - β)‖ ≤ C / l) ∧
      -- (b)
      (‖τ‖ ≤ c₂ * j / 4 → ∀ b : ℂ, ‖b‖ ≤ c₂ * l / 4 →
        (∃! β, ‖β - τ‖ ≤ c₂ * l / 2 ∧
          (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) = b) ∧
        ∀ β : ℂ, ‖β - τ‖ ≤ c₂ * l / 2 →
          (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) = b →
          ‖β - (τ - b)‖ ≤ C / l) := by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h⟩ := passage_a H
  have hcw := cw_pos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (16 * C / c₂)
  refine ⟨c₂, C, max l₀ n₁, k₀, hc0, hc1, hC, fun i hi q j l hl hlj hjq v τ hv hτ => ?_⟩
  simp only [max_le_iff] at hl
  obtain ⟨hl1, hE, ha⟩ := h i hi q j l hl.1 hlj hjq v τ hv hτ
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlpos : (0 : ℝ) < l := by linarith
  have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
  have hjpos : (0 : ℝ) < j := by linarith
  have hlC : 16 * C ≤ c₂ * l := by
    have h1 : 16 * C / c₂ < l := hn₁.trans_le (by exact_mod_cast hl.2)
    rw [div_lt_iff₀ hc0] at h1; linarith
  obtain ⟨hjv, hEj⟩ := hE j (Or.inl rfl)
  obtain ⟨hlv, hEl⟩ := hE l (Or.inr rfl)
  obtain ⟨hvr, Ej⟩ := hEj v (by linarith)
  have El := (hEl v (by linarith)).2
  have hβj : ∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖β‖ < j / 100 := fun β hβ => by nlinarith
  constructor
  · intro β hβ hβτ
    obtain ⟨hx1, hx2⟩ := Ej.xin_spec hjpos (by linarith) (hβj β hβ)
    obtain ⟨y, hy, hy1, hy2⟩ := ha β hβ hβτ
    refine ⟨(S i).xin j β v, ⟨⟨hx1, hx2⟩, ⟨y, hy, hy1⟩, by rw [hy1]; exact hy2⟩, ?_⟩
    rintro x ⟨⟨h1, h2⟩, -⟩
    exact Ej.Ax_inj hjpos (by linarith) (ball_subset_ball (by norm_num) h1)
      (ball_subset_ball (by norm_num) hx1) (h2.trans hx2.symm)
  · intro hτ4 b hb
    set f : ℂ → ℂ := fun β =>
      (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) with hf
    have hcl : 0 < c₂ * l := by positivity
    have hclj : c₂ * l ≤ c₂ * j := mul_le_mul_of_nonneg_left hlj' hc0.le
    have hrange : ∀ β : ℂ, ‖β - τ‖ < 3 * (c₂ * l) / 4 → ‖β‖ ≤ c₂ * j ∧ ‖τ - β‖ ≤ c₂ * l := by
      intro β hβ
      have h1 := norm_le_norm_add_norm_sub' β τ
      exact ⟨by linarith, by rw [norm_sub_rev]; linarith⟩
    -- the error term
    set Ψ : ℂ → ℂ := fun β => f β - (τ - β) with hΨ
    have hΨb : ∀ β ∈ ball τ (3 * (c₂ * l) / 4), ‖Ψ β‖ ≤ C / l := by
      intro β hβ
      rw [mem_ball, dist_eq_norm] at hβ
      obtain ⟨h1, h2⟩ := hrange β hβ
      obtain ⟨y, hy, hy1, hy2⟩ := ha β h1 h2
      simp only [hΨ, hf]
      rw [hy1]; exact hy2
    have hΨd : DifferentiableOn ℂ Ψ (ball τ (3 * (c₂ * l) / 4)) := by
      intro β hβ
      rw [mem_ball, dist_eq_norm] at hβ
      obtain ⟨h1, h2⟩ := hrange β hβ
      obtain ⟨y, hy, hy1, hy2⟩ := ha β h1 h2
      have d1 : DifferentiableAt ℂ (fun β => (S i).xin j β v) β := by
        have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, v)) β := by fun_prop
        exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (f := fun w => (w,
            v)) β
          (xin_diff H i hjpos hEj (by linarith) (hβj β h1)) h4
      have d2 : DifferentiableAt ℂ (fun β => (S i).ch j v ((S i).xin j β v)) β :=
        DifferentiableAt.comp (g := (S i).ch j v) β ((S i).ch_deriv j v _).differentiableAt d1
      have d3 : DifferentiableAt ℂ
          (fun β => ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) β :=
        DifferentiableAt.comp (g := ((S i).F v)^[q - j - l]) β
          ((F_diff H i hvr).iterate (q - j - l) _) d2
      have hmem : ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v)) ∈ (S i).ch l v '' Nn :=
          by
        rw [hy1]; exact mem_image_of_mem _ (ball_half_sub (ball_subset_ball (by norm_num) hy))
      obtain ⟨Φ, hΦ, hΦ'⟩ := El.exists_prim
      have d4 : DifferentiableAt ℂ ((S i).b l v)
          (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) := by
        have h5 : DifferentiableAt ℂ (fun z => -(Φ z - Φ ((S i).u l v)) - 2 * (l : ℂ))
            (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) :=
          (((hΦ _ hmem).differentiableAt.sub_const _).neg).sub_const _
        refine h5.congr_of_eventuallyEq ?_
        filter_upwards [El.image_open.mem_nhds hmem] with z hz
        rw [Comp.b, Comp.A, hΦ' _ Est.u_mem _ hz]
      have d5 : DifferentiableAt ℂ f β := DifferentiableAt.comp (g := (S i).b l v) β d4 d3
      exact (d5.sub (by fun_prop)).differentiableWithinAt
    -- `f` is close to `β ↦ -β`
    have hinc : ∀ a ∈ closedBall τ (c₂ * l / 2), ∀ a' ∈ closedBall τ (c₂ * l / 2),
        ‖f a - f a' - (-1) * (a - a')‖ ≤ ‖(-1 : ℂ)‖ / 2 * ‖a - a'‖ := by
      intro a ha a' ha'
      have hsub : ∀ z ∈ closedBall τ (c₂ * l / 2),
          closedBall z (c₂ * l / 8) ⊆ ball τ (3 * (c₂ * l) / 4) := fun z hz =>
        closedBall_subset_ball' (by rw [mem_closedBall] at hz; linarith)
      have h1 := incr (f := Ψ) (f' := deriv Ψ) (m := 0) (κ := 1 / 2)
        (convex_closedBall τ (c₂ * l / 2)) (fun z hz => (hΨd.differentiableAt (isOpen_ball.mem_nhds
          (hsub z hz (mem_closedBall_self (by positivity))))).hasDerivAt) (fun z hz => by
          rw [sub_zero]
          refine (cauchy isOpen_ball hΨd (by positivity) (hsub z hz)
            (fun w hw => hΨb w (hsub z hz hw))).trans ?_
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith) ha ha'
      have e : f a - f a' - (-1) * (a - a') = Ψ a - Ψ a' - 0 * (a - a') := by
        simp only [hΨ]; ring
      rw [e, norm_neg, norm_one]; exact h1
    have hCl : C / l ≤ c₂ * l / 16 := by
      rw [div_le_iff₀ hlpos]; nlinarith
    have hsub : closedBall (τ - b) (2 * (C / l)) ⊆ closedBall τ (c₂ * l / 2) :=
      closedBall_subset_closedBall' (by
        rw [dist_eq_norm, show τ - b - τ = -b by ring, norm_neg]; linarith)
    have hin : ∀ β : ℂ, ‖β - τ‖ ≤ c₂ * l / 2 → β ∈ ball τ (3 * (c₂ * l) / 4) := fun β hβ => by
      rw [mem_ball, dist_eq_norm]; linarith
    obtain ⟨β, hβ, hfβ⟩ := solve (f := f) (c := τ - b) (m := -1) (β := b) (r := 2 * (C / l))
      (by positivity) (by norm_num) (fun x hx y hy => hinc x (hsub hx) y (hsub hy)) (by
        have h1 := hΨb (τ - b) (hin _ (by rw [show τ - b - τ = -b by ring, norm_neg]; linarith))
        have e : f (τ - b) - b = Ψ (τ - b) := by simp only [hΨ]; ring
        rw [e, norm_neg, norm_one]; linarith)
    refine ⟨⟨β, ⟨by simpa [dist_eq_norm] using hsub hβ, hfβ⟩, ?_⟩, ?_⟩
    · rintro β' ⟨h1, h2⟩
      have h3 := (lips (hinc β' (by simpa [dist_eq_norm] using h1) β (hsub hβ))).1
      change f β' = b at h2
      rw [h2, hfβ, sub_self, norm_zero, norm_neg, norm_one] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    · intro β' h1 h2
      change f β' = b at h2
      have h3 := hΨb β' (hin β' h1)
      have e : β' - (τ - b) = Ψ β' := by simp only [hΨ]; rw [h2]; ring
      rw [e]; exact h3

end

/-! ## The hypotheses are satisfiable

The family `F_v(z) = z - (e^{2πiz} + e^v - 1)/(2πi)` with critical point `0`, `z_h = 1` and fixed
points
`w_0 = -X(v)`, `w_h = w_0 + 1` has `V_0 = V` exactly, and all the fields of `PassageHyp` hold for
it,
including (16.1). So the theorems above are not vacuous. -/

end MLC.Passage

/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import LeanPool.MandelbrotLocalConnectivity.Chains
public import LeanPool.MandelbrotLocalConnectivity.Passage
public import LeanPool.MandelbrotLocalConnectivity.SiblingAngles
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Sections 19 and 20 of [Jas26b]: angles and passages along the sibling ray

Everything is stated for a family `S : ι → Rec` of records along a filter `L` ("`p → ∞`",
structure `Lg`; for
`q = ⌊p^{θ/2}⌋` it holds along `p → ∞`, `Lg.of_theta`), under the structure `Fam` (hypotheses from
Sections 14, 16,
17, each labelled there) and `Bot` (ACCEPTED: the Böttcher coordinate, with an `example`). `o(1)`
statements are
"for every `κ > 0`, eventually along `L`"; constants obtained by compactness come from ultrafilter
arguments
(`by_ultra`, `by_ultraN`) and depend only on the family and the filter, not on `q`, `m`, the
parameter or the depth.

Proved here (with the hypotheses stated in each docstring):
* (19.1) `Rec.F_y`, (19.6) `Rec.F_ze`, `Rec.F_iter_ze`, (20.1) `Rec.z_eq_ze`;
* Lemma 19.4: `lemma_19_4`, from hypothesis `h193` (the position of `ζ_j(s)`, which the paper
  derives from Lemma 19.3);
* Lemma 20.3: `lemma_20_3`; Lemma 20.4: `lemma_20_4`;
* Lemma 20.5: `direction`, `one_interval`, `lemma_20_5` (hypotheses `h194` = Lemma 19.4,
  discharged by `lemma_19_4`,
  and `hcrit`, the critical points of `F^l` that the paper takes from Lemmas 18.4, 18.5 and
  20.1(b));
  `lemma_20_5_ray` is the form of the field `Chains.Ray.lem205`;
* Lemma 20.6: `lemma_20_6_first` (first range, one parameter), `range2_key`, `lemma_20_6` (both
  ranges, along a
  continuous path of parameters on the ray, by the closed-open argument of the paper); the form of
  `Chains.Ray.lem206`;
* `ray_passage`: the field `Chains.Ray.passage` (Proposition 16.9(a) with `j = l`, `β = 0`).

Not formalized: Lemmas 19.1, 19.2, 19.3 (collars of Section 17 and normality), Lemma 20.1(b),(c)
(holomorphic motions)
and Lemma 20.2 (Section 18), hence the field `Chains.Ray.lem202`.
-/

@[expose] public section

/-! ### part A -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP

/-! ## The Böttcher coordinate -/

/--
The coordinate `2^{-d} + 2πiϑ`, in the logarithm of the Böttcher coordinate, of the point of depth
`d` on the
external ray of angle `ϑ`. -/
noncomputable def dp (ϑ d : ℝ) : ℂ :=
  (((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * I * ϑ

/--
**PROVED where used** (`Sib19.bot_sib`; Böttcher; [Milnor, Dynamics in one complex variable, §9
and §18], [Douady-Hubbard]). `B` is the inverse
of the logarithm of the Böttcher coordinate of `f_c` at infinity, on the half-plane `Re ζ >
G_c(0)`, and `G` is the
Green function. The point of depth `d` on the external ray of angle `ϑ` is `B (dp ϑ d)`; it is
defined if
`G_c(0) < 2^{-d}`. -/
structure Bot (c : ℂ) (B : ℂ → ℂ) (G : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ B {ζ | G 0 < ζ.re}
  sq : ∀ ζ : ℂ, G 0 < ζ.re → f c (B ζ) = B (2 * ζ)
  per : ∀ ζ : ℂ, G 0 < ζ.re → B (ζ + 2 * π * I) = B ζ
  inj :
    ∀ ζ ζ' : ℂ, G 0 < ζ.re → G 0 < ζ'.re → B ζ = B ζ' → ∃ m : ℤ, ζ' = ζ + m * (2 * π * I)
  green : ∀ ζ : ℂ, G 0 < ζ.re → G (B ζ) = ζ.re
  G_f : ∀ z, G (f c z) = 2 * G z
  G_nonneg : ∀ z, 0 ≤ G z

lemma dp_re (ϑ d : ℝ) : (dp ϑ d).re = (2 : ℝ) ^ (-d) := by simp [dp]

lemma dp_mul (ϑ d : ℝ) (N : ℕ) : (2 : ℂ) ^ N * dp ϑ d = dp (2 ^ N * ϑ) (d - N) := by
  have h : (2 : ℝ) ^ (-(d - N)) = 2 ^ N * 2 ^ (-d) := by
    rw [show -(d - N) = (N : ℝ) + -d by ring, Real.rpow_add two_pos, Real.rpow_natCast]
  rw [dp, dp, h]; push_cast; ring

lemma dp_add_int (ϑ d : ℝ) (m : ℤ) : dp (ϑ + m) d = dp ϑ d + m * (2 * π * I) := by
  rw [dp, dp]; push_cast; ring

lemma dp_cont (ϑ : ℝ) : Continuous (dp ϑ) := by
  unfold dp
  have : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) :=
    continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero
  fun_prop

namespace Bot
variable {c : ℂ} {B : ℂ → ℂ} {G : ℂ → ℝ} (T : Bot c B G)
include T

lemma dom_mul {ζ : ℂ} (h : G 0 < ζ.re) (N : ℕ) : G 0 < ((2 : ℂ) ^ N * ζ).re := by
  have h1 : ((2 : ℂ) ^ N * ζ).re = 2 ^ N * ζ.re := by
    rw [show ((2 : ℂ) ^ N) = (((2 : ℝ) ^ N : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have h2 := T.G_nonneg 0
  have h3 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  rw [h1]; nlinarith

lemma iter {ζ : ℂ} (h : G 0 < ζ.re) (N : ℕ) : (f c)^[N] (B ζ) = B ((2 : ℂ) ^ N * ζ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', ih, T.sq _ (T.dom_mul h N)]; congr 1; ring

lemma per_nat {ζ : ℂ} (h : G 0 < ζ.re) (m : ℕ) : B (ζ + m * (2 * π * I)) = B ζ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, ← T.per (ζ + m * (2 * π * I)) (by simpa using h)]; congr 1; push_cast; ring

lemma per_int {ζ : ℂ} (h : G 0 < ζ.re) (m : ℤ) : B (ζ + m * (2 * π * I)) = B ζ := by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using T.per_nat h m
  · have := T.per_nat (ζ := ζ + ((-(m : ℤ) : ℤ) : ℂ) * (2 * π * I)) (by simpa using h) m
    rw [← this]; congr 1; push_cast; ring

/-- `f_c` is even and the Böttcher coordinate is odd. -/
lemma odd {ζ : ℂ} (h : G 0 < ζ.re) : B (ζ + π * I) = -B ζ := by
  have h' : G 0 < (ζ + π * I).re := by simpa using h
  have h1 := T.sq _ h'
  rw [show 2 * (ζ + π * I) = 2 * ζ + 2 * π * I by ring,
    T.per _ (by simpa using T.dom_mul h 1), ← T.sq _ h, f, f] at h1
  have h2 : (B (ζ + π * I) - B ζ) * (B (ζ + π * I) + B ζ) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · obtain ⟨m, hm⟩ := T.inj _ _ h h' (sub_eq_zero.1 h3).symm
    have h4 : ((2 * m - 1 : ℤ) : ℂ) * (π * I) = 0 := by push_cast; linear_combination -hm
    have h5 : (π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h6 : (2 * m - 1 : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.1 h4).resolve_right h5
    omega
  · exact eq_neg_of_add_eq_zero_left h3

lemma G_iter (z : ℂ) (N : ℕ) : G ((f c)^[N] z) = 2 ^ N * G z := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', T.G_f, ih]; ring

/--
**Koebe's theorems for the inverse Böttcher coordinate.** A disk of radius half the height about
the coordinate `ω`
of a point omits every point `P` of at most half the height, so `B` moves points near `ω` by a
small multiple of the
distance to `P`. -/
lemma koebe_pt {ω ζ P : ℂ} (hω : 0 < ω.re) (hω2 : ω.re ≤ 2) (hG : G 0 ≤ ω.re / 2)
    (hP : G P ≤ ω.re / 2) (hζ : ‖ζ - ω‖ ≤ ω.re / 4) :
    ‖B ζ - B ω‖ ≤ 32 * ‖B ω - P‖ * (‖ζ - ω‖ / ω.re) :=
  by
  set R := ω.re / 2 with hR
  have hR0 : 0 < R := by positivity
  have hdom : ∀ z ∈ ball ω R, R < z.re := fun z hz =>
    by
    have h1 := (Complex.abs_re_le_norm (z - ω)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re] at h1
    linarith [(abs_lt.1 h1).1]
  have hd : DifferentiableOn ℂ B (ball ω R) :=
    T.diff.mono fun z hz => hG.trans_lt (hdom z hz)
  have hi : InjOn B (ball ω R) := by
    intro z hz z' hz' h
    obtain ⟨m, hm⟩ := T.inj _ _ (hG.trans_lt (hdom z hz)) (hG.trans_lt (hdom z' hz')) h
    have h1 : ‖z' - z‖ < 2 := by
      have := dist_triangle_right z' z ω
      rw [dist_eq_norm] at this
      have h2 := mem_ball.1 hz; have h3 := mem_ball.1 hz'
      linarith
    have h2 : z' - z = m * (2 * π * I) := by rw [hm]; ring
    rw [h2, norm_mul, Passage.norm_tpi, Complex.norm_intCast] at h1
    have h3 : |(m : ℝ)| < 1 := by by_contra h4; push Not at h4; nlinarith [Real.pi_gt_three]
    have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hm, h4]; simp
  have hq := koebe.quarter hR0 hd hi
  have h1 : R * ‖deriv B ω‖ / 4 ≤ ‖B ω - P‖ :=
    by
    by_contra h2
    push Not at h2
    obtain ⟨z, hz, hz'⟩ :=
      hq
        (show P ∈ ball (B ω) (R * ‖deriv B ω‖ / 4) by
          rwa [mem_ball, dist_comm, dist_eq_norm])
    have := T.green z (hG.trans_lt (hdom z hz))
    rw [hz'] at this
    linarith [hdom z hz]
  set x : ℂ := (ζ - ω) / R with hx
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hxn : ‖x‖ = ‖ζ - ω‖ / R := by
    rw [hx, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hx2 : ‖x‖ ≤ 1 / 2 := by rw [hxn, div_le_iff₀ hR0]; linarith
  have h2 := (koebe _ (Chart.scale_diff hR0 hd) (Chart.scale_inj hR0 hi) x (by linarith)).1
  rw [Chart.scale_deriv hR0 hd (mem_ball_self one_pos)] at h2
  have e1 : ω + R * x = ζ := by rw [hx]; field_simp; ring
  simp only [mul_zero, add_zero, e1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hR0.le] at h2
  have h3 : (1 : ℝ) / 4 ≤ (1 - ‖x‖) ^ 2 := by nlinarith
  have h4 : R * ‖deriv B ω‖ * ‖x‖ / (1 - ‖x‖) ^ 2 ≤ 4 * (R * ‖deriv B ω‖ * ‖x‖) :=
    by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ R * ‖deriv B ω‖ * ‖x‖ := by positivity
    nlinarith
  have h5 : 4 * (R * ‖deriv B ω‖ * ‖x‖) ≤ 16 * ‖B ω - P‖ * ‖x‖ := by
    have := norm_nonneg x; nlinarith
  have h6 : ‖x‖ = 2 * (‖ζ - ω‖ / ω.re) := by rw [hxn, hR]; field_simp
  calc
    _ ≤ _ := h2
    _ ≤ _ := h4
    _ ≤ _ := h5
    _ = _ := by rw [h6]; ring

end Bot

end MLC.SibP

/-! ### part B -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp ell g kap hq cover X tpi_ne)
open MLC.Chains (UU ll JJ)

/-! ## The setting of Section 14 -/

/-- A record of (1.2) with the component `H` of period `n`, attached with the denominator `k`, the
period `p` of the
record, the denominator `q` of the sibling `S`, and the binary words `A < B` of the angles `ϑ₀`,
`ϑ₁` of `H`.
`c v = ψ_H(e^v)`; `w0, wh, w2h` are as in `Passage.Comp`; `Bo v` and `G v` are the inverse
Böttcher coordinate and the
Green function at the parameter `c v`. -/
structure Rec where
  /-- The number of arms of the satellite component. -/
  k : ℕ
  /-- The exponent of the quadratic return map. -/
  n : ℕ
  /-- The iteration index of the marked critical orbit point. -/
  h : ℕ
  /-- The period parameter used in the component estimates. -/
  p : ℕ
  /-- The satellite denominator used in the recurrence for the ray angles. -/
  q : ℕ
  /-- The numerator of the first angle of the component. -/
  A : ℕ
  /-- The numerator used with `A` in the recurrence for the sibling angle. -/
  B : ℕ
  /-- The parameter chart in logarithmic coordinates. -/
  c : ℂ → ℂ
  /-- The first marked point in the component. -/
  w0 : ℂ → ℂ
  /-- The marked point at step `h`. -/
  wh : ℂ → ℂ
  /-- The marked point at step `2 * h`. -/
  w2h : ℂ → ℂ
  /-- The inverse logarithmic Böttcher coordinate for each chart parameter. -/
  Bo : ℂ → ℂ → ℂ
  /-- The dynamical Green function for each chart parameter. -/
  G : ℂ → ℂ → ℝ

namespace Rec
variable (R : Rec)

/-- the return map `F = f_c^n` at `c = ψ_H(e^v)` -/
def F (v : ℂ) : ℂ → ℂ := (f (R.c v))^[R.n]
/-- the critical orbit `z_l = f_c^l(0)` -/
def z (v : ℂ) (l : ℕ) : ℂ := (f (R.c v))^[l] 0
/-- `H` as a component of Section 16 -/
def comp : Comp where
  k := R.k
  F := R.F
  z0 := fun _ => 0
  zh := fun v => R.z v R.h
  w0 := R.w0
  wh := R.wh
  w2h := R.w2h

/-- the angle `ϑ₀` -/
noncomputable def th0 : ℝ := R.A / ((2 : ℝ) ^ R.n - 1)
/-- the angle `γ_d`, with `γ = γ_q` (Proposition 14.1(c)) -/
noncomputable def ga (d : ℕ) : ℝ := Sib.gam R.n R.A R.B R.q d
/-- the point `y_d(s)` of depth `n(d+s) - 1` on the external ray of angle `γ_d` (Section 19) -/
noncomputable def y (v : ℂ) (d : ℕ) (s : ℝ) : ℂ := R.Bo v (dp (R.ga d) (R.n * (d + s) - 1))
/--
the point `ζ_j(s)` of depth `n(j+s)` on the external ray of angle `2^{(q-j)n-1} γ` (Section 19.3)
-/
noncomputable def ze (v : ℂ) (j : ℕ) (s : ℝ) : ℂ :=
  R.Bo v (dp (2 ^ (R.n * (R.q - j) - 1) * R.ga R.q) (R.n * (j + s)))
/--
the point `w(s) = w⁺(s)` of depth `ns` on the external ray of angle `2^{n-1} ϑ₀` (Section 20.3)
-/
noncomputable def w (v : ℂ) (s : ℝ) : ℂ :=
  R.Bo v (dp (2 ^ (R.n - 1) * R.th0) (R.n * s))
/--
the parameter `c v` is the point of depth `nd` on the parameter ray of angle `γ`: then `G_c(0) =
2^{-nd}`, and the
critical value `c` has the external angle `γ` and the height `2^{1-nd}` [Mil00b, Appendix A]
(Section 20.1)
-/
def OnRay (v : ℂ) (d : ℝ) : Prop :=
  R.G v 0 = (2 : ℝ) ^ (-(R.n * d)) ∧ R.c v = R.Bo v (dp (R.ga R.q) (R.n * d - 1))

lemma comp_u (j : ℕ) (v : ℂ) : R.comp.u j v = R.z v (R.n * j) := by
  rw [Comp.u, z, Function.iterate_mul]; rfl
lemma comp_F (v : ℂ) : R.comp.F v = (f (R.c v))^[R.n] := rfl
lemma comp_uh (j : ℕ) (v : ℂ) : R.comp.uh j v = R.z v (R.n * j + R.h) := by
  rw [Comp.uh, z, Function.iterate_add_apply, Function.iterate_mul]; rfl
end Rec

/--
The right side of (17.2) for `w⁺`: `-1/2 - (1/(2πi)) log((e^{-σa} - 1)/(1 - e^a))` with the
logarithm real at
`a = 0` (`exp_posW`). -/
noncomputable def posW (σ : ℝ) (a : ℂ) : ℂ :=
  -(1 / 2) - 1 / (2 * π * I) * (Real.log σ + ell (-σ * a) - ell a)

lemma posW_zero {σ : ℝ} : posW σ 0 = -(1 / 2) - 1 / (2 * π * I) * Real.log σ := by
  simp [posW, Passage.ell_zero]

/-- **Hypotheses from Sections 14, 16 and 17**, for a family `S` of records. All `o(1)` terms are
cutoffs.
* `pass`: NEW, the hypotheses of `MLC.Passage` (Section 16).
* `kn` : `n = k n₋` (Section 14.1); `hAB`, `hB`, `odd`: Proposition 14.1(a); `kq`: `k ≥ q²`
  (Section 14.1).
* `bot`: ACCEPTED, the Böttcher coordinate, at the parameters `|v| < r`.
* `h164`: NEW, [Jas26b, Lemma 16.4].
* `h165`: NEW, [Jas26b, Proposition 16.5(a)] in every phase `i₀`; `Passage.prop_16_5a` proves the
  phase `0`.
* `h1710`: NEW, [Jas26b, Proposition 17.10, (17.2)] for `w⁺`, which is the portrait ray of angle
  `2^{n-1} ϑ₀` by
  [Jas26b, Proposition 17.12]. "`k → ∞`, `J/U → ∞`" is the cutoff `k ≥ k₀`, `J ≥ C U`.
PROVED where used (`Sib19.fam`); the labels give the origin. -/
structure Fam {ι : Type*} (S : ι → Rec) (r : ℝ) : Prop where
  pass : PassageHyp (fun i => (S i).comp) r
  kn : ∀ i, (S i).k ≤ (S i).n
  hn : ∀ i, 1 ≤ (S i).n
  hAB : ∀ i, (S i).A < (S i).B
  hB : ∀ i, (S i).B < 2 ^ (S i).n - 1
  odd : ∀ i, Odd (((S i).B : ℤ) - (S i).A)
  q2 : ∀ i, 2 ≤ (S i).q
  kq : ∀ i, (S i).q ^ 2 ≤ (S i).k
  bot : ∀ i v, ‖v‖ < r → Bot ((S i).c v) ((S i).Bo v) ((S i).G v)
  h164 : ∀ ε : ℝ, 0 < ε → ε < 2 * π → ∃ k₀ J₀ : ℕ, ∃ C : ℝ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J →
    ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε →
      (∀ a ≤ J * (S i).n, ∀ b ≤ J * (S i).n, (S i).z v a = (S i).z v b → a = b) ∧
      (S i).G v 0 ≤ C * (2 : ℝ) ^ (-((J : ℝ) * (S i).n))
  h165 : ∀ ε : ℝ, 0 < ε → ε < 2 * π → ∀ R δ : ℝ, 0 < δ → ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ,
      J₀ ≤ J →
    ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → ∀ i₀ < (S i).n,
      let u := (S i).z v (J * (S i).n + i₀)
      let e := (S i).z v (J * (S i).n + (i₀ + (S i).h) % (S i).n) - u
      e ≠ 0 ∧ ∀ x : ℂ, ‖x‖ ≤ R → ‖J * (((S i).F v (u + e * x) - (u + e * x)) / e) - g (J * v) x‖ ≤ δ
  h1710 : ∀ K : Set (ℝ × ℂ), IsCompact K → K ⊆ {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π}
      → ∀ δ : ℝ, 0 < δ →
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, C * UU (S i).p ≤ J → ∀ (s : ℝ) (v : ℂ),
      (s / J, (J : ℂ) * v) ∈ K → (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * s)) ∧
        ‖((S i).w v s - (S i).comp.u J v) / (S i).comp.e J v - posW (s / J) (J * v)‖ ≤ δ

/-- `l_* = ⌊q^{1/25}⌋` -/
noncomputable def ls (q : ℕ) : ℕ := ⌊(q : ℝ) ^ (1 / 25 : ℝ)⌋₊
/-- `l₁ = ⌈q^{3/50}⌉` -/
noncomputable def l1 (q : ℕ) : ℕ := ⌈(q : ℝ) ^ (3 / 50 : ℝ)⌉₊

/--
"`p → ∞`" along the filter `L`: `q → ∞` and `U = o(q^a)` for every `a > 0` (Section 14.1). For the
records with a
fixed `θ` and `q = ⌊p^{θ/2}⌋` this holds for the filter `comap p atTop` (`Lg.of_theta`). -/
structure Lg {ι : Type*} (S : ι → Rec) (L : Filter ι) : Prop where
  q_top : Tendsto (fun i => (S i).q) L atTop
  U_small : ∀ a : ℝ, 0 < a → Tendsto (fun i => UU (S i).p / ((S i).q : ℝ) ^ a) L (𝓝 0)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ}

lemma Fam.comp' (H : Fam S r) {κ : Type*} (g : κ → ι) : Fam (S ∘ g) r
    where
  pass :=
    { r_pos := H.pass.r_pos
      analytic := fun i => H.pass.analytic (g i)
      analytic_z0 := fun i => H.pass.analytic_z0 (g i)
      analytic_zh := fun i => H.pass.analytic_zh (g i)
      fixed := fun i => H.pass.fixed (g i)
      mult := fun i => H.pass.mult (g i)
      d0_ne := fun i => H.pass.d0_ne (g i)
      lemma_16_4 := fun ε h h' => by
        obtain ⟨a, b, h1⟩ := H.pass.lemma_16_4 ε h h'
        exact ⟨a, b, fun i => h1 (g i)⟩
      prop_15_5b := fun δ h => by
        obtain ⟨a, b, h0, h1⟩ := H.pass.prop_15_5b δ h
        exact ⟨a, b, h0, fun i => h1 (g i)⟩
      prop_15_6a := fun A δ h => by
        obtain ⟨a, b, h0, h1⟩ := H.pass.prop_15_6a A δ h
        exact ⟨a, b, h0, fun i => h1 (g i)⟩
      prop_16_3 := fun K h h' r' h2 h3 δ h4 => by
        obtain ⟨a, b, h1⟩ := H.pass.prop_16_3 K h h' r' h2 h3 δ h4;
        exact ⟨a, b, fun i => h1 (g i)⟩ }
  kn := fun i => H.kn (g i)
  hn := fun i => H.hn (g i)
  hAB := fun i => H.hAB (g i)
  hB := fun i => H.hB (g i)
  odd := fun i => H.odd (g i)
  q2 := fun i => H.q2 (g i)
  kq := fun i => H.kq (g i)
  bot := fun i => H.bot (g i)
  h164 := fun ε h h' => by
    obtain ⟨a, b, C, h1⟩ := H.h164 ε h h'
    exact ⟨a, b, C, fun i => h1 (g i)⟩
  h165 := fun ε h h' R δ h2 => by
    obtain ⟨a, b, h1⟩ := H.h165 ε h h' R δ h2
    exact ⟨a, b, fun i => h1 (g i)⟩
  h1710 := fun K h h' δ h2 => by
    obtain ⟨a, b, h1⟩ := H.h1710 K h h' δ h2
    exact ⟨a, b, fun i => h1 (g i)⟩

lemma Lg.comp' {L : Filter ι} (hL : Lg S L) {κ : Type*} {g : κ → ι} {M : Filter κ}
    (hg : Tendsto g M L) : Lg (S ∘ g) M :=
  ⟨hL.q_top.comp hg, fun a ha => (hL.U_small a ha).comp hg⟩

lemma Lg.mono {L M : Filter ι} (hL : Lg S L) (h : M ≤ L) : Lg S M := hL.comp' (g := id) h

/-- a statement uniform in `x` is a statement about all selections `x i` -/
lemma ev_all {X : Type*} [Nonempty X] {L : Filter ι} {P : ι → X → Prop}
    (h : ∀ x : ι → X, ∀ᶠ i in L, P i (x i)) : ∀ᶠ i in L, ∀ x, P i x := by
  classical
  have h1 : ∀ i, ∃ x, P i x → ∀ x, P i x := fun i => by
    by_cases h : ∀ x, P i x
    · exact ⟨Classical.arbitrary X, fun _ => h⟩
    · push Not at h; obtain ⟨x, hx⟩ := h; exact ⟨x, fun h => absurd h hx⟩
  choose x hx using h1
  exact (h x).mono fun i hi => hx i hi

end

/-! ## The points at the angles -/

namespace Rec
variable {R : Rec} {v : ℂ}

lemma two_pow_pos' (hn : 1 ≤ R.n) : (0 : ℝ) < 2 ^ R.n - 1 := by
  have : (2 : ℝ) ^ 1 ≤ 2 ^ R.n := pow_le_pow_right₀ (by norm_num) hn
  linarith

lemma dom_iff {x d : ℝ} : R.G v 0 < (dp x d).re ↔ R.G v 0 < (2 : ℝ) ^ (-d) := by rw [dp_re]

/-- points of the same depth at angles that differ by an integer are equal -/
lemma Bo_congr (T : Bot (R.c v) (R.Bo v) (R.G v)) {x x' d d' : ℝ} (hd : d = d')
    (hG : R.G v 0 < (2 : ℝ) ^ (-d)) (h : ∃ m : ℤ, x = x' + m) :
    R.Bo v (dp x d) = R.Bo v (dp x' d') :=
  by
  subst hd
  obtain ⟨m, rfl⟩ := h
  rw [dp_add_int, T.per_int (dom_iff.2 hG)]

lemma f_iter_Bo (T : Bot (R.c v) (R.Bo v) (R.G v)) {x d : ℝ} (hG : R.G v 0 < (2 : ℝ) ^ (-d))
    (N : ℕ) : (f (R.c v))^[N] (R.Bo v (dp x d)) = R.Bo v (dp (2 ^ N * x) (d - N)) := by
  rw [T.iter (dom_iff.2 hG), dp_mul]

lemma lower (_T : Bot (R.c v) (R.Bo v) (R.G v)) {d : ℝ} (hG : R.G v 0 < (2 : ℝ) ^ (-d))
    {d' : ℝ} (h : d' ≤ d) : R.G v 0 < (2 : ℝ) ^ (-d') :=
  hG.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- `F(w(s)) = w(s-1)` -/
lemma F_w (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {s : ℝ}
    (hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * s))) : R.F v (R.w v s) = R.w v (s - 1) :=
  by
  rw [F, w, f_iter_Bo T hG, w]
  refine Bo_congr T (by ring) (lower T hG (by simp)) ⟨2 ^ (R.n - 1) * R.A, ?_⟩
  have h := (two_pow_pos' hn).ne'
  rw [th0]; push_cast; field_simp; ring

/-- `F^m(w(s)) = w(s-m)` -/
lemma F_iter_w (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {s : ℝ}
    (hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * s))) (m : ℕ) : (R.F v)^[m] (R.w v s) = R.w v (s - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, F_w T hn]
    · congr 1; push_cast; ring
    · refine lower T hG ?_
      have : (0 : ℝ) ≤ R.n * m := by positivity
      nlinarith

/-- (19.6), first identity: `ζ_j(s) = f^{n-1}(y_{j+1}(s))` -/
lemma ze_eq_y (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {j : ℕ} (hj : j < R.q) {s : ℝ}
    (hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * ((j + 1 : ℕ) + s) - 1))) :
    R.ze v j s = (f (R.c v))^[R.n - 1] (R.y v (j + 1) s) := by
  have hc : ((R.n - 1 : ℕ) : ℝ) = R.n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [y, f_iter_Bo T hG, ze]
  obtain ⟨m, hm⟩ := Sib.gam_double (A := R.A) (B := R.B) hn (show j + 1 ≤ R.q by omega)
  refine Bo_congr T (by rw [hc]; push_cast; ring) (lower T hG ?_) ⟨2 ^ (R.n - 1) * m, ?_⟩
  · push_cast
    have : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
    linarith
  · have e1 : (2 : ℝ) ^ (R.n * (R.q - j) - 1) = 2 ^ (R.n - 1) * 2 ^ (R.n * (R.q - (j + 1))) := by
      rw [← pow_add]; congr 1
      rw [show R.q - j = R.q - (j + 1) + 1 by omega, mul_add, mul_one]; omega
    rw [ga, e1, mul_assoc, hm, ga]; push_cast; ring

/-- (19.6), second identity -/
lemma F_ze (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {j : ℕ} (hj : j + 1 < R.q)
    {s : ℝ} (hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * ((j + 1 : ℕ) + s)))) :
    R.F v (R.ze v (j + 1) s) = R.ze v j s :=
  by
  rw [F, ze, f_iter_Bo T hG, ze]
  refine Bo_congr T (by push_cast; ring) (lower T hG (by simp)) ⟨0, ?_⟩
  have e1 : (2 : ℝ) ^ (R.n * (R.q - j) - 1) = 2 ^ R.n * 2 ^ (R.n * (R.q - (j + 1)) - 1) :=
    by
    rw [← pow_add]; congr 1
    have : 1 ≤ R.n * (R.q - (j + 1)) := Nat.mul_pos hn (by omega)
    rw [show R.q - j = R.q - (j + 1) + 1 by omega, mul_add, mul_one]; omega
  rw [e1]; push_cast; ring

lemma F_iter_ze (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {j : ℕ} {s : ℝ} (m : ℕ)
    (hj : j + m < R.q) (hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * ((j + m : ℕ) + s)))) :
    (R.F v)^[m] (R.ze v (j + m) s) = R.ze v j s := by
  induction m with
  | zero => rfl
  | succ m
    ih =>
    rw [Function.iterate_succ_apply, show j + (m + 1) = j + m + 1 by ring,
      F_ze (j := j + m) T hn (by omega) hG]
    refine ih (by omega) (lower T hG ?_)
    have : (0 : ℝ) ≤ R.n := by positivity
    push_cast; nlinarith

/-- (20.1): `z_{(mq+j)n} = ζ_{q-j}(s)` at the point of depth `nd`, `d = (m+1)q + s`, of the
parameter ray -/
lemma z_eq_ze (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) {m j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ R.q) {s : ℝ}
    (h : R.OnRay v ((m + 1) * R.q + s)) (hq : 2 ≤ R.q) :
    R.z v (R.n * (m * R.q + j)) = R.ze v (R.q - j) s := by
  obtain ⟨hG0, hc⟩ := h
  have hN : 1 ≤ R.n * (m * R.q + j) := Nat.mul_pos hn (by omega)
  set N := R.n * (m * R.q + j) with hNdef
  have hz : R.z v N = (f (R.c v))^[N - 1] (R.c v) := by
    have h0 : f (R.c v) 0 = R.c v := by simp [f]
    have h00 : (f (R.c v))^[N - 1] (R.c v) = (f (R.c v))^[N - 1] (f (R.c v) 0) := by rw [h0]
    rw [h00, ← Function.iterate_succ_apply, z]; congr 2; omega
  have hG : R.G v 0 < (2 : ℝ) ^ (-(R.n * ((m + 1) * R.q + s) - 1)) := by
    rw [hG0]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hNc : ((N - 1 : ℕ) : ℝ) = R.n * (m * R.q + j) - 1 := by
    rw [Nat.cast_sub hN, hNdef]; push_cast; ring
  have hjc : ((R.q - j : ℕ) : ℝ) = R.q - j := by rw [Nat.cast_sub hj]
  rw [hz.trans (congrArg (fun x => (f (R.c v))^[N - 1] x) hc)]
  rw [f_iter_Bo T hG, ze]
  -- the angle
  have hq1 : 1 ≤ R.q := by omega
  have h0 := Sib.two_pow_sub_pos hn hq1
  obtain ⟨a, ha⟩ : ((2 : ℤ) ^ (R.n * R.q) - 1) ∣ 2 ^ (R.n * R.q * m) - 1 := by
    rw [pow_mul _ (R.n * R.q) m]; simpa only [one_pow] using sub_dvd_pow_sub_pow ((2 : ℤ)
        ^ (R.n * R.q)) 1 m
  have ha' : (2 : ℝ) ^ (R.n * R.q * m) - 1 = (2 ^ (R.n * R.q) - 1) * a := by exact_mod_cast ha
  -- `(2^{nq} - 1) γ` is an integer
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ((2 : ℝ) ^ (R.n * R.q) - 1) * R.ga R.q = b := by
    obtain ⟨e, he⟩ : ((2 : ℤ) ^ R.n - 1) ∣ 2 ^ (R.n * R.q) - 1 := by
      rw [pow_mul]; simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ R.n) 1 R.q
    have he' : (2 : ℝ) ^ (R.n * R.q) - 1 = (2 ^ R.n - 1) * e := by exact_mod_cast he
    refine ⟨e * R.A + (R.B - R.A), ?_⟩
    have h2 := (two_pow_pos' hn).ne'
    rw [ga, Sib.gam, Nat.sub_self, mul_zero, pow_zero, one_mul, mul_add, mul_div_cancel₀ _ h0.ne']
    nth_rewrite 1 [he']
    push_cast; field_simp
  refine Bo_congr T ?_ ?_ ⟨2 ^ (R.n * j - 1) * a * b, ?_⟩
  · rw [hNc, hjc]; ring
  · rw [hG0]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [hNc]
    have h3 : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
    have h4 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have h5 : (0 : ℝ) ≤ m * R.q := by positivity
    nlinarith
  · have hnj : 1 ≤ R.n * j := Nat.mul_pos hn h1
    have e1 : (2 : ℝ) ^ (N - 1) = 2 ^ (R.n * j - 1) * 2 ^ (R.n * R.q * m) := by
      rw [← pow_add]; congr 1
      have : N = R.n * j + R.n * R.q * m := by rw [hNdef]; ring
      omega
    rw [show R.q - (R.q - j) = j by omega, e1]
    have e2 : (2 : ℝ) ^ (R.n * R.q * m) = 1 + (2 ^ (R.n * R.q) - 1) * a := by linarith
    rw [e2]; push_cast; rw [← hb]; ring

end Rec
end MLC.SibP

/-! ### part C -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp ell g kap hq cover X tpi_ne)
open MLC.Chains (UU ll JJ)

/-! ## The estimates of Section 16 along sequences -/

/--
The right side of (16.3): `X(mv) - X(Jv) = -(1/(2πi)) log((1 - e^{mv})/(1 - e^{Jv}))`, `σ = m/J`,
`a = Jv`.
-/
noncomputable def posU (σ : ℝ) (a : ℂ) : ℂ :=
  -(1 / (2 * π * I) * (Real.log σ + ell (σ * a) - ell a))

lemma ell_cont {φ : ℝ × ℂ → ℂ} {t : ℝ × ℂ} (hφ : ContinuousAt φ t) (h : ‖φ t‖ < 2 * π) :
    ContinuousAt (fun t => ell (φ t)) t :=
  ContinuousAt.comp (g := ell) (f := φ)
    (Passage.ell_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using h))) hφ

lemma log_cont {t : ℝ × ℂ} (h0 : 0 < t.1) :
    ContinuousAt (fun t : ℝ × ℂ => (Real.log t.1 : ℂ)) t :=
  Complex.continuous_ofReal.continuousAt.comp (f := fun t : ℝ × ℂ => Real.log t.1)
    (continuousAt_fst.log h0.ne')

lemma posW_cont {t : ℝ × ℂ} (h0 : 0 < t.1) (h1 : ‖t.2‖ < 2 * π) (h2 : t.1 * ‖t.2‖ < 2 * π) :
    ContinuousAt (fun t : ℝ × ℂ => posW t.1 t.2) t := by
  have e1 : ContinuousAt (fun t : ℝ × ℂ => ell (-t.1 * t.2)) t := ell_cont (by fun_prop) (by
    rwa [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le])
  have e2 : ContinuousAt (fun t : ℝ × ℂ => ell t.2) t := ell_cont continuousAt_snd h1
  unfold posW
  exact continuousAt_const.sub (continuousAt_const.mul (((log_cont h0).add e1).sub e2))

lemma posU_cont {t : ℝ × ℂ} (h0 : 0 < t.1) (h1 : ‖t.2‖ < 2 * π) (h2 : t.1 * ‖t.2‖ < 2 * π) :
    ContinuousAt (fun t : ℝ × ℂ => posU t.1 t.2) t := by
  have e1 : ContinuousAt (fun t : ℝ × ℂ => ell (t.1 * t.2)) t := ell_cont (by fun_prop) (by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le])
  have e2 : ContinuousAt (fun t : ℝ × ℂ => ell t.2) t := ell_cont continuousAt_snd h1
  unfold posU
  exact (continuousAt_const.mul (((log_cont h0).add e1).sub e2)).neg

lemma posU_one (a : ℂ) : posU 1 a = 0 := by simp [posU]

/-- The compact set of pairs used in every application of (17.2) and (16.3). -/
def Kc (σ₀ σ₁ M : ℝ) : Set (ℝ × ℂ) := {t | t.1 ∈ Icc σ₀ σ₁ ∧ ‖t.2‖ ≤ M ∧ t.1 * ‖t.2‖ ≤ M}

lemma Kc_compact (σ₀ σ₁ M : ℝ) : IsCompact (Kc σ₀ σ₁ M) :=
  by
  refine
    ((isCompact_Icc (a := σ₀) (b := σ₁)).prod
          (isCompact_closedBall (0 : ℂ) M)).of_isClosed_subset
      ?_ ?_
  · have h1 : IsClosed {t : ℝ × ℂ | t.1 ∈ Icc σ₀ σ₁} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {t : ℝ × ℂ | ‖t.2‖ ≤ M} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {t : ℝ × ℂ | t.1 * ‖t.2‖ ≤ M} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩; exact ⟨h1, by simpa using h2⟩

lemma Kc_sub {σ₀ σ₁ M : ℝ} (h0 : 0 < σ₀) (hM : M < 2 * π) :
    Kc σ₀ σ₁ M ⊆ {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π} := by
  rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
  refine ⟨h0.trans_le h1.1, ?_⟩
  simp only at h2 h3 ⊢
  rcases le_total 1 a with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `posW` and `posU` are bounded on such a set -/
lemma pos_bdd {σ₀ σ₁ M : ℝ} (h0 : 0 < σ₀) (hM : M < 2 * π) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Kc σ₀ σ₁ M, ‖posW t.1 t.2‖ ≤ C ∧ ‖posU t.1 t.2‖ ≤ C := by
  have h1 : ∀ t ∈ Kc σ₀ σ₁ M, 0 < t.1 ∧ ‖t.2‖ < 2 * π ∧ t.1 * ‖t.2‖ < 2 * π := fun t ht =>
    ⟨h0.trans_le ht.1.1, ht.2.1.trans_lt hM, ht.2.2.trans_lt hM⟩
  obtain ⟨C, hC⟩ := (Kc_compact σ₀ σ₁ M).exists_bound_of_continuousOn (f := fun t => posW t.1 t.2)
    fun t ht => (posW_cont (h1 t ht).1 (h1 t ht).2.1 (h1 t ht).2.2).continuousWithinAt
  obtain ⟨C', hC'⟩ := (Kc_compact σ₀ σ₁ M).exists_bound_of_continuousOn (f := fun t => posU t.1 t.2)
    fun t ht => (posU_cont (h1 t ht).1 (h1 t ht).2.1 (h1 t ht).2.2).continuousWithinAt
  refine ⟨max 1 (max C C'), by positivity, fun t ht => ⟨(hC t ht).trans ?_, (hC' t ht).trans ?_⟩⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma g_bdd {M : ℝ} (hM : M < 2 * π) (R : ℝ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ a x : ℂ, ‖a‖ ≤ M → ‖x‖ ≤ R → ‖g a x‖ ≤ C ∧ ‖kap a * exp (2 * π * I * x)‖ ≤ C :=
  by
  have hk : ContinuousOn (fun t : ℂ × ℂ => kap t.1) (closedBall 0 M ×ˢ closedBall 0 R) :=
    (Passage.kap_diffOn.continuousOn.mono (closedBall_subset_ball hM)).comp continuousOn_fst
      fun t ht => ht.1
  have hK := (isCompact_closedBall (0 : ℂ) M).prod (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (f := fun t : ℂ × ℂ => g t.1 t.2)
      (by
        unfold g
        exact ((hk.mul (by fun_prop)).sub continuousOn_fst).div_const _)
  obtain ⟨C', hC'⟩ :=
    hK.exists_bound_of_continuousOn (f := fun t : ℂ × ℂ => kap t.1 * exp (2 * π * I * t.2))
      (hk.mul (by fun_prop))
  refine ⟨max 1 (max C C'), by positivity, fun a x ha hx => ⟨?_, ?_⟩⟩
  · exact
      (hC (a, x) ⟨by simpa using ha, by simpa using hx⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · exact
      (hC' (a, x) ⟨by simpa using ha, by simpa using hx⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma Lg.k_top (hL : Lg S L) (H : Fam S r) : Tendsto (fun i => (S i).k) L atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_self_pow two_ne_zero _).trans (H.kq i)) hL.q_top

variable (H : Fam S r) (hk : Tendsto (fun i => (S i).k) L atTop)
include H hk

lemma seq_e {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {J : ι → ℕ} {v : ι → ℂ} (hJ : Tendsto J L atTop)
    (hv : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - ε) :
    ∀ᶠ i in L, ‖v i‖ < r ∧ (S i).comp.e (J i) (v i) ≠ 0 := by
  obtain ⟨k₀, J₀, -, h⟩ := Passage.prop_16_5a H.pass hε hε' 0 one_pos
  filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop J₀, hv] with i h1 h2 h3
  exact ⟨(h i h1 _ h2 _ h3).1, (h i h1 _ h2 _ h3).2.1⟩

omit H hk in
lemma D_deriv {c : Comp} {j : ℕ} {v : ℂ} (hd : Differentiable ℂ (c.F v)) (he : c.e j v ≠ 0)
    (x : ℂ) : HasDerivAt (c.D j v) (deriv (c.F v) (c.ch j v x) - 1) x :=
  by
  have h1 := c.ch_deriv j v x
  have h2 := (((hd _).hasDerivAt.comp x h1).sub h1).div_const (c.e j v)
  refine h2.congr_deriv ?_
  field_simp

/-- (20.6): the derivative in (16.2), by Cauchy's estimate (Proposition 16.5(c)) -/
lemma seq_dF {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {J : ι → ℕ} {v x : ι → ℂ} {R : ℝ}
    (hJ : Tendsto J L atTop) (hv : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - ε)
    (hx : ∀ᶠ i in L, ‖x i‖ ≤ R) :
    Tendsto
      (fun i =>
        J i * (deriv ((S i).comp.F (v i)) ((S i).comp.ch (J i) (v i) (x i)) - 1) -
          kap (J i * v i) * exp (2 * π * I * x i))
      L (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨k₀, J₀, -, h⟩ := Passage.prop_16_5a H.pass hε hε' (R + 1) (half_pos hδ)
  filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop J₀, hv, hx] with i h1 h2
    h3 h4
  obtain ⟨h5, h6, h7⟩ := h i h1 _ h2 _ h3
  have hd := Passage.F_diff H.pass i h5
  have hg : ∀ y, HasDerivAt (g (J i * v i)) (kap (J i * v i) * exp (2 * π * I * y)) y :=
    fun y =>
    by
    have h8 :=
      ((((hasDerivAt_id y).const_mul (2 * π * I : ℂ)).cexp.const_mul
                (kap (J i * v i))).sub_const
            (J i * v i : ℂ)).div_const
        (2 * π * I)
    refine h8.congr_deriv ?_
    have := tpi_ne
    simp only [id, mul_one]; field_simp
  have hφ :
    ∀ y,
      HasDerivAt (fun y => J i * (S i).comp.D (J i) (v i) y - g (J i * v i) y)
        (J i * (deriv ((S i).comp.F (v i)) ((S i).comp.ch (J i) (v i) y) - 1) -
          kap (J i * v i) * exp (2 * π * I * y))
        y :=
    fun y => ((D_deriv hd h6 y).const_mul _).fun_sub (hg y)
  have hφd :
    Differentiable ℂ (fun y => J i * (S i).comp.D (J i) (v i) y - g (J i * v i) y) :=
    fun y => (hφ y).differentiableAt
  have :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := x i) (R := 1) (C := δ / 2)
      one_pos hφd.diffContOnCl
      (fun y hy =>
        h7 y
          (by
            have h8 : ‖y - x i‖ = 1 := by simpa [dist_eq_norm] using hy
            have := norm_le_norm_add_norm_sub' y (x i)
            linarith))
  rw [(hφ _).deriv, div_one] at this
  rw [dist_zero_right]; linarith

end

end MLC.SibP

/-! ### part D -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp ell g kap hq cover X tpi_ne)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ}
private lemma circle_bounds_extend_to_scaled_disk {ι : Type*} {S : ι → Comp} {r : ℝ}
    (H : PassageHyp S r) (i : ι) (m J : ℕ) {Λ A ε δ : ℝ}
    (hΛm : (m : ℝ) ≤ Λ) (hΛJ : (J : ℝ) ≤ Λ) (hΛp : 0 < Λ) (hA0 : 0 < A)
    (hε : 0 < ε) (hA : A = 2 * π - ε) (hJne : (J : ℂ) ≠ 0)
    (hgood : ∀ v : ℂ, Λ * ‖v‖ < 2 * π - ε / 2 → ‖v‖ < r ∧ (S i).e J v ≠ 0)
    (hcirc : ∀ v : ℂ, Λ * ‖v‖ = A →
      ‖(S i).e m v / (S i).e J v - 1‖ ≤ δ ∧
        ‖((S i).u m v - (S i).u J v) / (S i).e J v - posU (m / J) (J * v)‖ ≤ δ)
    {v : ℂ} (hvΛ : Λ * ‖v‖ ≤ A) :
    ‖(S i).e m v / (S i).e J v - 1‖ ≤ δ ∧
      ‖((S i).u m v - (S i).u J v) / (S i).e J v - posU (m / J) (J * v)‖ ≤ δ := by
  have hvn (j : ℕ) (w : ℂ) : ‖(j : ℂ) * w‖ = j * ‖w‖ := by
    rw [norm_mul, Complex.norm_natCast]
  set U := ball (0 : ℂ) (A / Λ) with hU
  have hAΛ : A / Λ ≠ 0 := by positivity
  have hcl : ∀ w ∈ closedBall (0 : ℂ) (A / Λ), Λ * ‖w‖ < 2 * π - ε / 2 := fun w hw =>
    by
    have h5 : ‖w‖ ≤ A / Λ := by simpa using hw
    rw [le_div_iff₀ hΛp] at h5; linarith
  have hv1 : v ∈ closure U := by
    rw [hU, closure_ball _ hAΛ, mem_closedBall_zero_iff, le_div_iff₀ hΛp]; linarith
  have hfr : ∀ w ∈ frontier U, Λ * ‖w‖ = A := fun w hw =>
    by
    rw [hU, frontier_ball _ hAΛ, mem_sphere_zero_iff_norm] at hw
    rw [hw]; field_simp
  have hd1 : DifferentiableOn ℂ (fun w => (S i).e m w / (S i).e J w - 1) (closure U) :=
    by
    rw [hU, closure_ball _ hAΛ]
    intro w hw
    obtain ⟨h5, h6⟩ := hgood w (hcl w hw)
    have hw' : w ∈ ball (0 : ℂ) r := by simpa using h5
    exact
      (((Passage.e_an H i m w hw').differentiableAt.div
              (Passage.e_an H i J w hw').differentiableAt h6).sub_const
          1).differentiableWithinAt
  have hd2 :
    DifferentiableOn ℂ
      (fun w => ((S i).u m w - (S i).u J w) / (S i).e J w - posU (m / J) (J * w))
      (closure U) :=
    by
    rw [hU, closure_ball _ hAΛ]
    intro w hw
    obtain ⟨h5, h6⟩ := hgood w (hcl w hw)
    have h7 := hcl w hw
    have hw' : w ∈ ball (0 : ℂ) r := by simpa using h5
    have hl : ∀ j : ℕ, (j : ℝ) ≤ Λ → DifferentiableAt ℂ (fun w => ell (j * w)) w :=
      fun j hj =>
      by
      have h8 : (j : ℂ) * w ∈ ball (0 : ℂ) (2 * π) := by
        rw [mem_ball_zero_iff, hvn]
        exact (mul_le_mul_of_nonneg_right hj (norm_nonneg w)).trans_lt
          (h7.trans (by linarith))
      exact
        DifferentiableAt.comp (g := ell) w
          (Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds h8)) (by fun_prop)
    have h9 :
      (fun w : ℂ => posU (m / J) (J * w)) = fun w =>
        -(1 / (2 * π * I) * (Real.log (m / J) + ell (m * w) - ell (J * w))) :=
      by
      funext w
      have h5 : ((m / J : ℝ) : ℂ) * (J * w) = m * w := by push_cast; field_simp
      rw [posU, h5]
    have h10 : DifferentiableAt ℂ (fun w : ℂ => posU (m / J) (J * w)) w :=
      by
      rw [h9]
      exact ((((differentiableAt_const _).add (hl m hΛm)).sub (hl J hΛJ)).const_mul _).neg
    exact
      ((((Passage.u_an H i m w hw').differentiableAt.sub
                  (Passage.u_an H i J w hw').differentiableAt).div
              (Passage.e_an H i J w hw').differentiableAt h6).sub
          h10).differentiableWithinAt
  exact
    ⟨Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd1.diffContOnCl
        (fun w hw => (hcirc w (hfr w hw)).1) hv1,
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd2.diffContOnCl
        (fun w hw => (hcirc w (hfr w hw)).2) hv1⟩


/--
**Proposition 16.5(d), (16.3)** of [Jas26b], with the statement `e_m/e_J → 1` that its proof
contains; proved from
(16.1) by the maximum principle. -/
theorem prop_16_5d (H : PassageHyp S r) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {r' : ℝ}
    (hr' : 0 < r') (hr1 : r' ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ,
      ∀ i,
        k₀ ≤ (S i).k →
          ∀ m J : ℕ,
            J₀ ≤ m →
              J₀ ≤ J →
                r' * J ≤ m →
                  r' * m ≤ J →
                    ∀ v : ℂ,
                      ‖(m : ℂ) * v‖ ≤ 2 * π - ε →
                        ‖(J : ℂ) * v‖ ≤ 2 * π - ε →
                          ‖(S i).e m v / (S i).e J v - 1‖ ≤ δ ∧
                            ‖((S i).u m v - (S i).u J v) / (S i).e J v -
                                  posU (m / J) (J * v)‖ ≤
                              δ :=
  by
  obtain ⟨k₁, J₁, h1⟩ := H.lemma_16_4 (ε / 2) (by positivity) (by linarith)
  set A : ℝ := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  set K : Set ℂ := (fun t : ℝ => (Real.log A : ℂ) + t * I) '' Icc (-π) π with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKs : K ⊆ cover := by
    rintro _ ⟨t, _, rfl⟩
    have : Real.log A < Real.log (2 * π) := Real.log_lt_log hA0 (by linarith)
    simpa [cover] using this
  set K' : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc (Real.log r') 0) with hK'
  have hK'c : IsCompact K' := (hKc.prod isCompact_Icc).image (by fun_prop)
  have hK's : K' ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨hσ, ht⟩, rfl⟩
    have := hKs hσ
    simp only [cover, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at this ⊢
    linarith [ht.2]
  obtain ⟨M', hM'⟩ :=
    (hK'c.image_of_continuousOn (Passage.X_contOn.mono hK's)).isBounded.exists_norm_le
  set M := max M' 0 with hMdef
  have hM : ∀ σ ∈ K', ‖X σ‖ ≤ M := fun σ hσ =>
    (hM' _ (mem_image_of_mem X hσ)).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set δ₁ := min (1 / 2) (δ / (4 * (1 + M))) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁2 : 4 * δ₁ * (1 + M) ≤ δ :=
    by
    have := min_le_right (1 / 2) (δ / (4 * (1 + M)))
    rw [← hδ₁, le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨k₂, J₂, h3⟩ := Passage.e_div_d0 H hKc hKs hr' hr1 hδ₁0
  obtain ⟨J₃, hJ₃⟩ := exists_nat_gt (2 * π / r)
  refine ⟨max k₁ k₂, max J₁ (max J₂ (max J₃ 1)), fun i hi m J hm hJ hmJ hJm => ?_⟩
  simp only [max_le_iff] at hi hm hJ
  obtain ⟨hi1, hi2⟩ := hi
  set Λ := max m J with hΛ
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm.2.2.2
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ.2.2.2
  have hΛm : (m : ℝ) ≤ Λ := by exact_mod_cast le_max_left _ _
  have hΛJ : (J : ℝ) ≤ Λ := by exact_mod_cast le_max_right _ _
  have hΛp : (0 : ℝ) < Λ := hJp.trans_le hΛJ
  have hrm : r' * Λ ≤ m :=
    by
    rcases max_choice m J with h | h <;> rw [hΛ, h]
    · nlinarith
    · exact hmJ
  have hrJ : r' * Λ ≤ J :=
    by
    rcases max_choice m J with h | h <;> rw [hΛ, h]
    · exact hJm
    · nlinarith
  have hJne : (J : ℂ) ≠ 0 := by exact_mod_cast hJp.ne'
  have hvn : ∀ (a : ℕ) (v : ℂ), ‖(a : ℂ) * v‖ = a * ‖v‖ := fun a v => by
    rw [norm_mul, Complex.norm_natCast]
  have hgood : ∀ v : ℂ, Λ * ‖v‖ < 2 * π - ε / 2 → ‖v‖ < r ∧ (S i).e J v ≠ 0 :=
    by
    intro v hv
    have h5 := norm_nonneg v
    constructor
    · have h6 : 2 * π / r < Λ := (hJ₃.trans_le (by exact_mod_cast hJ.2.2.1)).trans_le hΛJ
      rw [div_lt_iff₀ H.r_pos] at h6
      by_contra h7
      push Not at h7
      nlinarith
    · exact
        h1 i hi1 J hJ.1 v
          (by rw [hvn]; nlinarith)
            -- the circle
  have hcirc :
    ∀ v : ℂ,
      Λ * ‖v‖ = A →
        ‖(S i).e m v / (S i).e J v - 1‖ ≤ δ ∧
          ‖((S i).u m v - (S i).u J v) / (S i).e J v - posU (m / J) (J * v)‖ ≤ δ :=
    by
    intro v hv
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; linarith
    obtain ⟨hvr, he⟩ := hgood v (by rw [hv]; linarith)
    set s := Complex.log v with hs
    have hes : exp s = v := Complex.exp_log hv0
    have hσK : s + Real.log Λ ∈ K :=
      by
      have h5 : s + Real.log Λ = Complex.log (Λ * v) :=
        Passage.log_natMul (by exact_mod_cast hΛp) hv0
      refine ⟨(Λ * v).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      rw [h5, Complex.log, hvn, hv]
    have hd0 := H.d0_ne i s (by rw [hes]; exact hvr)
    have hj :
      ∀ j : ℕ,
        (0 : ℝ) < j →
          r' * Λ ≤ j → (j : ℝ) ≤ Λ → s + Real.log j ∈ K' ∧ exp (s + Real.log j) = j * v :=
      by
      intro j h0 h5 h6
      constructor
      · refine
          ⟨(s + Real.log Λ, Real.log j - Real.log Λ), ⟨hσK, ?_, ?_⟩, by push_cast; ring⟩
        · have := Real.log_le_log (by positivity) h5
          rw [Real.log_mul hr'.ne' hΛp.ne'] at this; linarith
        · have := Real.log_le_log h0 h6; linarith
      · rw [Complex.exp_add, hes, ← Complex.ofReal_exp, Real.exp_log h0]; push_cast; ring
    obtain ⟨m1, m2⟩ :=
      h3 i hi2 Λ (hJ.2.1.trans (le_max_right _ _)) s hσK m hrm (le_max_left _ _)
    obtain ⟨J1, J2⟩ :=
      h3 i hi2 Λ (hJ.2.1.trans (le_max_right _ _)) s hσK J hrJ (le_max_right _ _)
    obtain ⟨m3, m4⟩ := hj m hmp hrm hΛm
    obtain ⟨J3, J4⟩ := hj J hJp hrJ hΛJ
    rw [hes] at m1 m2 J1 J2
    set ρm := (S i).e m v / (S i).d0 s
    set ρJ := (S i).e J v / (S i).d0 s with hρJ
    set xm := ((S i).u m v - (S i).w0 s) / (S i).d0 s with hxm
    set xJ := ((S i).u J v - (S i).w0 s) / (S i).d0 s with hxJ
    have hρ0 : ρJ ≠ 0 := div_ne_zero he hd0
    have hρ1 : 1 / 2 ≤ ‖ρJ‖ :=
      by
      have := norm_le_norm_add_norm_sub' 1 ρJ
      rw [norm_one, norm_sub_rev] at this; linarith
    have hdiv : ∀ z : ℂ, ‖z / ρJ‖ ≤ 2 * ‖z‖ := fun z => by
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg z]
    constructor
    · have e : (S i).e m v / (S i).e J v - 1 = ((ρm - 1) - (ρJ - 1)) / ρJ :=
        by
        have : (S i).e m v / (S i).e J v = ρm / ρJ :=
          (div_div_div_cancel_right₀ hd0 _ _).symm
        rw [this]; field_simp; ring
      rw [e]
      refine (hdiv _).trans ?_
      have := norm_sub_le (ρm - 1) (ρJ - 1)
      nlinarith
    · have e1 : posU (m / J) (J * v) = X (s + Real.log m) - X (s + Real.log J) :=
        by
        have h5 : ((m / J : ℝ) : ℂ) * (J * v) = m * v := by push_cast; field_simp
        rw [posU, X, X, m4, J4, h5, Real.log_div hmp.ne' hJp.ne']; push_cast; ring
      have e2 :
        ((S i).u m v - (S i).u J v) / (S i).e J v - posU (m / J) (J * v) =
          (((xm - X (s + Real.log m)) - (xJ - X (s + Real.log J))) +
              (X (s + Real.log m) - X (s + Real.log J)) * -(ρJ - 1)) /
            ρJ :=
        by
        have h5 : ((S i).u m v - (S i).u J v) / (S i).e J v = (xm - xJ) / ρJ := by
          rw [hxm, hxJ, hρJ, ← sub_div, div_div_div_cancel_right₀ hd0]; congr 1; ring
        rw [h5, e1]; field_simp; ring
      rw [e2]
      refine (hdiv _).trans ?_
      have h5 := norm_sub_le (xm - X (s + Real.log m)) (xJ - X (s + Real.log J))
      have h6 := norm_sub_le (X (s + Real.log m)) (X (s + Real.log J))
      have h7 : ‖(X (s + Real.log m) - X (s + Real.log J)) * -(ρJ - 1)‖ ≤ (2 * M) * δ₁ :=
        by
        rw [norm_mul, norm_neg]
        exact
          mul_le_mul (h6.trans (by linarith [hM _ m3, hM _ J3])) J1 (norm_nonneg _)
            (by positivity)
      have h8 :=
        norm_add_le ((xm - X (s + Real.log m)) - (xJ - X (s + Real.log J)))
          ((X (s + Real.log m) - X (s + Real.log J)) * -(ρJ - 1))
      nlinarith
  intro v hv hv'
  have hvΛ : Λ * ‖v‖ ≤ A := by
    rw [hvn] at hv hv'
    rcases max_choice m J with h | h <;> rw [hΛ, h] <;>
      assumption
        -- the maximum principle
  exact circle_bounds_extend_to_scaled_disk H i m J hΛm hΛJ hΛp hA0 hε hA
    hJne hgood hcirc hvΛ

end

end MLC.SibP

/-! ### part E -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp ell g kap hq cover X tpi_ne)
open MLC.Chains (UU ll JJ)

/-- the position of `z` in the chart at the turn `j` -/
noncomputable def pos (c : Comp) (j : ℕ) (v z : ℂ) : ℂ := (z - c.u j v) / c.e j v

lemma ch_pos {c : Comp} {j : ℕ} {v : ℂ} (he : c.e j v ≠ 0) (z : ℂ) :
    c.ch j v (pos c j v z) = z := by rw [Comp.ch, pos]; field_simp; ring

lemma pos_ch {c : Comp} {j : ℕ} {v : ℂ} (he : c.e j v ≠ 0) (x : ℂ) :
    pos c j v (c.ch j v x) = x := by rw [Comp.ch, pos]; field_simp; ring

lemma pos_change {c : Comp} {m J : ℕ} {v : ℂ} (he : c.e m v ≠ 0) (z : ℂ) :
    pos c J v z = (c.u m v - c.u J v) / c.e J v + c.e m v / c.e J v * pos c m v z := by
  rcases eq_or_ne (c.e J v) 0 with h | h
  · simp [pos, h]
  · unfold pos; field_simp; ring

lemma ev_all' {ι X : Type*} [Nonempty X] {L : Filter ι} {Q P : ι → X → Prop}
    (h : ∀ x : ι → X, ∀ M ≤ L, (∀ᶠ i in M, Q i (x i)) → ∀ᶠ i in M, P i (x i)) :
    ∀ᶠ i in L, ∀ x, Q i x → P i x :=
  by
  refine ev_all fun x => ?_
  have :=
    h x (L ⊓ 𝓟 {i | Q i (x i)}) inf_le_left
      (eventually_inf_principal.2 (Eventually.of_forall fun _ h => h))
  exact eventually_inf_principal.1 this

/-! ## The logarithm on the imaginary axis -/

lemma ell_I {t : ℝ} (ht : |t| < 1) :
    ell (2 * π * I * t) = π * I * t + (Real.log (Real.sinc (π * t)) : ℝ) :=
  by
  have hn : ∀ s : ℝ, |s| < 1 → ‖(2 * π * I * s : ℂ)‖ < 2 * π := fun s hs => by
    rw [norm_mul, Passage.norm_tpi, Complex.norm_real, Real.norm_eq_abs];
    nlinarith [Real.pi_pos]
  have hs0 : ∀ s : ℝ, |s| < 1 → 0 < Real.sinc (π * s) :=
    by
    have h1 : ∀ s : ℝ, 0 < s → s < 1 → 0 < Real.sinc (π * s) := fun s h0 h1 =>
      by
      rw [Real.sinc_of_ne_zero (by positivity)]
      exact
        div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
          (by positivity)
    intro s hs
    rw [abs_lt] at hs
    rcases lt_trichotomy s 0 with h | rfl | h
    · have := h1 (-s) (by linarith) (by linarith)
      rwa [mul_neg, Real.sinc_neg] at this
    · simp
    · exact h1 s h hs.2
  have key :=
    Passage.const_of_exp (U := Ioo (-1 : ℝ) 1) (f := fun s : ℝ =>
      ell (2 * π * I * s) - π * I * s - (Real.log (Real.sinc (π * s)) : ℝ))
      isPreconnected_Ioo ?_ ?_ (s := t) (t := 0) (abs_lt.1 ht) (by simp)
  · simp only [Complex.ofReal_zero, mul_zero, Passage.ell_zero, Real.sinc_zero,
      Real.log_one, sub_zero] at key
    linear_combination key
  · refine ContinuousOn.sub (ContinuousOn.sub ?_ (by fun_prop)) ?_
    · refine Passage.ell_diff.continuousOn.comp (by fun_prop) fun s hs => ?_
      rw [mem_ball_zero_iff]; exact hn s (abs_lt.2 hs)
    · refine
        Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log ?_ fun s hs => (hs0 s (abs_lt.2 hs)).ne')
      exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
  · intro s hs
    have hs' := abs_lt.2 hs
    rw [Complex.exp_sub, Complex.exp_sub, Passage.exp_ell (hn s hs'), ← Complex.ofReal_exp,
      Real.exp_log (hs0 s hs')]
    have h1 : (Real.sinc (π * s) : ℂ) ≠ 0 := by exact_mod_cast (hs0 s hs').ne'
    have h2 := Complex.exp_ne_zero (π * I * s)
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero h2 h1)]
    rcases eq_or_ne s 0 with rfl | h0
    · simp [Passage.hq_zero]
    · have h3 : (2 * π * I * s : ℂ) ≠ 0 := mul_ne_zero tpi_ne (by exact_mod_cast h0)
      apply mul_left_cancel₀ h3
      rw [Passage.hq_mul, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0)]
      have h4 : exp (2 * π * I * s) = exp (π * I * s) * exp (π * I * s) := by
        rw [← Complex.exp_add]; ring_nf
      have h5 : exp (π * I * s) * exp (-(π * I * s)) = 1 := by rw [← Complex.exp_add]; simp
      have h6 : 2 * I * Complex.sin (π * s) = exp (π * I * s) - exp (-(π * I * s)) :=
        by
        rw [Complex.sin, show -(π * s : ℂ) * I = -(π * I * s) by ring,
          show (π * s : ℂ) * I = π * I * s by ring]
        linear_combination (exp (-(π * I * s)) - exp (π * I * s)) * Complex.I_mul_I
      push_cast
      have h7 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h8 : (s : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [h4]
      field_simp
      linear_combination h5 - exp (π * I * s) * h6

/--
The entering position in the proof of Lemma 20.3: at the time ratio `(1-ε)/ε` and `a = 2πiε` the
logarithm in (17.2)
is `-πi`, so the position is `0`. -/
lemma posW_ret {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : posW ((1 - ε) / ε) (2 * π * I * ε) = 0 :=
  by
  have h2 : 0 < 1 - ε := by linarith
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have e1 :
    (-(((1 - ε) / ε : ℝ) : ℂ)) * (2 * π * I * ε) = 2 * π * I * ((-(1 - ε) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [posW, e1, ell_I (by rw [abs_neg, abs_of_pos h2]; linarith),
    ell_I (by rwa [abs_of_pos h0]), mul_neg π, Real.sinc_neg]
  have hs : 0 < Real.sin (π * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h3 :
    Real.log ((1 - ε) / ε) + Real.log (Real.sinc (π * (1 - ε))) =
      Real.log (Real.sinc (π * ε)) :=
    by
    rw [Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity),
      show π * (1 - ε) = π - π * ε by ring, Real.sin_pi_sub, ←
      Real.log_mul (by positivity) (div_pos hs (by nlinarith [Real.pi_pos])).ne']
    congr 1
    have : π - π * ε ≠ 0 := by nlinarith [Real.pi_pos]
    rw [show π - π * ε = π * (1 - ε) by ring]
    field_simp
  have h4 :
    (Real.log ((1 - ε) / ε) : ℂ) + (Real.log (Real.sinc (π * (1 - ε))) : ℂ) =
      (Real.log (Real.sinc (π * ε)) : ℂ) :=
    by exact_mod_cast h3
  have h5 := tpi_ne
  have h6 :
    (Real.log ((1 - ε) / ε) : ℂ) +
          (π * I * ((-(1 - ε) : ℝ) : ℂ) + (Real.log (Real.sinc (π * (1 - ε))) : ℂ)) -
        (π * I * ε + (Real.log (Real.sinc (π * ε)) : ℂ)) =
      -(π * I) :=
    by push_cast; linear_combination h4
  rw [h6]; field_simp; ring

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- (16.3) along a sequence, with the ratio of the units -/
lemma seq_change (H : Fam S r) (hk : Tendsto (fun i => (S i).k) L atTop) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 2 * π) {m J : ι → ℕ} {v : ι → ℂ} (hm : Tendsto m L atTop)
    (hJ : Tendsto J L atTop) {r' : ℝ} (hr' : 0 < r') (hr1 : r' ≤ 1)
    (h1 : ∀ᶠ i in L, r' * J i ≤ m i) (h2 : ∀ᶠ i in L, r' * m i ≤ J i)
    (hv : ∀ᶠ i in L, ‖(m i : ℂ) * v i‖ ≤ 2 * π - ε)
    (hv' : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - ε) :
    Tendsto (fun i => (S i).comp.e (m i) (v i) / (S i).comp.e (J i) (v i)) L (𝓝 1) ∧
      Tendsto
        (fun i =>
          ((S i).comp.u (m i) (v i) - (S i).comp.u (J i) (v i)) / (S i).comp.e (J i) (v i) -
            posU (m i / J i) (J i * v i))
        L (𝓝 0) :=
  by
  constructor <;> rw [Metric.tendsto_nhds] <;> intro δ hδ <;>
        obtain ⟨k₀, J₀, h⟩ := prop_16_5d H.pass hε hε' hr' hr1 (half_pos hδ) <;>
      filter_upwards [hk.eventually_ge_atTop k₀, hm.eventually_ge_atTop J₀,
        hJ.eventually_ge_atTop J₀, h1, h2, hv, hv'] with i a1 a2 a3 a4 a5 a6 a7 <;>
    have := h i a1 _ _ a2 a3 a4 a5 _ a6 a7
  · rw [dist_eq_norm]; exact this.1.trans_lt (by linarith)
  · rw [dist_zero_right]; exact this.2.trans_lt (by linarith)

lemma UU_nonneg (p : ℕ) : 1 ≤ UU p := by rw [UU]; nlinarith [sq_nonneg (Real.log (2 * p))]

/-- (17.2) along a sequence -/
lemma seq_172 (H : Fam S r) (hk : Tendsto (fun i => (S i).k) L atTop) {σ₀ σ₁ M : ℝ}
    (h0 : 0 < σ₀) (hM : M < 2 * π) {J : ι → ℕ} {s : ι → ℝ} {v : ι → ℂ}
    (hJ : Tendsto (fun i => UU (S i).p / J i) L (𝓝 0)) (hJ0 : ∀ᶠ i in L, 0 < J i)
    (hK : ∀ᶠ i in L, (s i / J i, (J i : ℂ) * v i) ∈ Kc σ₀ σ₁ M) :
    (∀ᶠ i in L, (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * s i))) ∧
      Tendsto
        (fun i =>
          pos (S i).comp (J i) (v i) ((S i).w (v i) (s i)) - posW (s i / J i) (J i * v i))
        L (𝓝 0) :=
  by
  have key :
    ∀ δ : ℝ,
      0 < δ →
        ∀ᶠ i in L,
          (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * s i)) ∧
            ‖pos (S i).comp (J i) (v i) ((S i).w (v i) (s i)) -
                  posW (s i / J i) (J i * v i)‖ ≤
              δ :=
    by
    intro δ hδ
    obtain ⟨k₀, C, h⟩ := H.h1710 _ (Kc_compact σ₀ σ₁ M) (Kc_sub h0 hM) δ hδ
    have h1 : ∀ᶠ i in L, UU (S i).p / J i < 1 / (|C| + 1) :=
      hJ.eventually_lt_const (by positivity)
    filter_upwards [hk.eventually_ge_atTop k₀, h1, hJ0, hK] with i a1 a2 a3 a4
    refine h i a1 _ ?_ _ _ a4
    have a5 : (0 : ℝ) < J i := by exact_mod_cast a3
    rw [div_lt_div_iff₀ a5 (by positivity)] at a2
    have := UU_nonneg (S i).p
    nlinarith [le_abs_self C]
  refine ⟨(key 1 one_pos).mono fun i h => h.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  refine (key _ (half_pos hδ)).mono fun i h => ?_
  rw [dist_zero_right]; exact h.2.trans_lt (by linarith)

/-! ## Powers of `q` -/

lemma Lg.qr (hL : Lg S L) : Tendsto (fun i => ((S i).q : ℝ)) L atTop :=
  tendsto_natCast_atTop_atTop.comp hL.q_top

lemma Lg.rpow_top (hL : Lg S L) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => ((S i).q : ℝ) ^ a) L atTop :=
  (tendsto_rpow_atTop ha).comp hL.qr

lemma Lg.rpow_small (hL : Lg S L) {a b : ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, ((S i).q : ℝ) ^ a ≤ δ * ((S i).q : ℝ) ^ b :=
  by
  filter_upwards [(hL.rpow_top (sub_pos.2 hab)).eventually_ge_atTop (1 / δ),
    hL.qr.eventually_gt_atTop 0] with i h1 h2
  have h3 : ((S i).q : ℝ) ^ b = ((S i).q : ℝ) ^ a * ((S i).q : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add h2]; congr 1; ring
  rw [div_le_iff₀ hδ] at h1
  have h4 : 0 < ((S i).q : ℝ) ^ a := Real.rpow_pos_of_pos h2 _
  rw [h3]; nlinarith

lemma ls_le (q : ℕ) : (ls q : ℝ) ≤ (q : ℝ) ^ (1 / 25 : ℝ) := Nat.floor_le (by positivity)

lemma Lg.ls_ge (hL : Lg S L) : ∀ᶠ i in L, ((S i).q : ℝ) ^ (1 / 25 : ℝ) / 2 ≤ ls (S i).q := by
  filter_upwards [(hL.rpow_top (a := 1 / 25) (by norm_num)).eventually_ge_atTop 2] with i h
  have := Nat.lt_floor_add_one (((S i).q : ℝ) ^ (1 / 25 : ℝ))
  rw [ls]; linarith

lemma Lg.ls_top (hL : Lg S L) : Tendsto (fun i => ls (S i).q) L atTop :=
  tendsto_nat_floor_atTop.comp (hL.rpow_top (by norm_num))

/-- `U = o(j)` if `j ≥ l_*` -/
lemma Lg.U_ls (hL : Lg S L) {j : ι → ℕ} (hj : ∀ᶠ i in L, ls (S i).q ≤ j i) :
    Tendsto (fun i => UU (S i).p / j i) L (𝓝 0) :=
  by
  have h1 := (hL.U_small (1 / 25) (by norm_num)).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ h1
  · have := UU_nonneg (S i).p; positivity
  · filter_upwards [hL.ls_ge, hj,
      (hL.rpow_top (a := 1 / 25) (by norm_num)).eventually_gt_atTop 0] with i a1 a2 a3
    have a4 : (ls (S i).q : ℝ) ≤ j i := by exact_mod_cast a2
    have := UU_nonneg (S i).p
    have a5 : (0 : ℝ) < j i := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ a5 a3]
    nlinarith

/-! ## The parameter `T = 2πi/v = q + τ` -/

/-- `T = q + τ` at the parameter `v` -/
def Tq (q : ℕ) (v τ : ℂ) : Prop := 2 * π * I / v = q + τ

lemma Tq.bound {q : ℕ} {v τ : ℂ} (h : Tq q v τ) (hτ : ‖τ‖ ≤ q / 2) (hq : 0 < q) :
    v ≠ 0 ∧
      (q - ‖τ‖) * ‖v‖ ≤ 2 * π ∧
        (q : ℝ) * ‖v‖ ≤ 4 * π ∧ ‖(q : ℂ) * v - 2 * π * I‖ ≤ 4 * π * (‖τ‖ / q) :=
  by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) - ‖τ‖ ≤ ‖(q : ℂ) + τ‖ :=
    by
    have := norm_sub_le ((q : ℂ) + τ) τ
    rw [add_sub_cancel_right, Complex.norm_natCast] at this; linarith
  have hv : v ≠ 0 := by
    rintro rfl
    rw [Tq, div_zero] at h; rw [← h, norm_zero] at h1; linarith
  have h2 : (2 * π * I : ℂ) = (q + τ) * v := by rw [← h]; field_simp
  have h3 : 2 * π = ‖(q : ℂ) + τ‖ * ‖v‖ := by rw [← norm_mul, ← h2, Passage.norm_tpi]
  have hv' := norm_nonneg v
  have h4 : (q - ‖τ‖) * ‖v‖ ≤ 2 * π := by rw [h3]; gcongr
  have h5 : (q : ℝ) * ‖v‖ ≤ 4 * π := by nlinarith
  refine ⟨hv, h4, h5, ?_⟩
  rw [h2, show (q : ℂ) * v - (q + τ) * v = -(τ * v) by ring, norm_neg, norm_mul, ←
    mul_div_assoc, le_div_iff₀ hq']
  nlinarith [norm_nonneg τ]

/-- along a sequence with `|τ| = o(q)`: `qv → 2πi` -/
lemma Tq.lim {v τ : ι → ℂ} (hL : Lg S L) (h : ∀ᶠ i in L, Tq (S i).q (v i) (τ i))
    (hτ : Tendsto (fun i => ‖τ i‖ / (S i).q) L (𝓝 0)) :
    Tendsto (fun i => ((S i).q : ℂ) * v i) L (𝓝 (2 * π * I)) :=
  by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := hτ.const_mul (4 * π)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h1
  filter_upwards [h, hτ.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0] with i a1 a2 a3
  have a4 : (0 : ℝ) < (S i).q := by exact_mod_cast a3
  rw [div_lt_iff₀ a4] at a2
  exact (a1.bound (by linarith) a3).2.2.2

lemma Lg.tau_small (hL : Lg S L) {τ : ι → ℂ} {a : ℝ} (ha : a < 1)
    (h : ∀ᶠ i in L, ‖τ i‖ ≤ ((S i).q : ℝ) ^ a) : Tendsto (fun i => ‖τ i‖ / (S i).q) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hL.rpow_small ha (half_pos hδ), h, hL.qr.eventually_gt_atTop 0] with i a1 a2 a3
  rw [Real.rpow_one] at a1
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ a3]
  nlinarith

end

end MLC.SibP

/-! ### part F -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-- The step integral bound of Lemma 16.6, with its constant `C`. -/
def StepInt (C : ℝ) : Prop := ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖Passage.segInt (Passage.om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2

/-! ## Following the coordinates at one parameter -/

section one
variable {c : Comp} {v : ℂ} {C : ℝ}

/--
The outgoing coordinates along an orbit whose positions near `-1/2` are known: they change by
`O(1/a)` in all. -/
lemma follow_out (h6 : StepInt C) (hC : 0 < C) {a N : ℕ} (ha : 2 ≤ a) (haC : 2000 * C0 ≤ a)
    (hE : ∀ j, a ≤ j → j ≤ N → Est c j v (1 / 400)) {W : ℕ → ℂ}
    (hW : ∀ j, a ≤ j → j ≤ N → pos c j v (W j) ∈ ball (-1 / 2 : ℂ) (1 / 200))
    (hF : ∀ j, a ≤ j → j < N → c.F v (W (j + 1)) = W j) :
    ∀ j,
      a ≤ j →
        j ≤ N →
          ‖c.b j v (W j) - c.b a v (W a)‖ ≤
            128 * C * C0 ^ 2 * (1 / ((a : ℝ) - 1) - 1 / ((j : ℝ) - 1)) :=
  by
  have hC0 := Passage.C0_pos
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  intro j haj
  induction j, haj using Nat.le_induction with
  | base => intro _; simp
  | succ j haj ih =>
    intro hjN
    have hj' : (a : ℝ) ≤ j := by exact_mod_cast haj
    have h1 :=
      ((hE j haj (by omega)).step_out h6 (by linarith) (haC.trans hj')
          (hW (j + 1) (by omega) hjN)).2
    rw [Comp.bx, ch_pos (hE (j + 1) (by omega) hjN).he, hF j haj (by omega)] at h1
    have h2 :=
      Passage.tele (C := 128 * C * C0 ^ 2) (by positivity) (x := (j : ℝ)) (by linarith)
    have h3 := ih (by omega)
    have h4 :
      c.b (j + 1) v (W (j + 1)) - c.b a v (W a) =
        (c.b j v (W j) - c.b a v (W a)) - (c.b j v (W j) - c.b (j + 1) v (W (j + 1))) :=
      by ring
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add h3 (h1.trans h2)).trans (le_of_eq ?_))
    push_cast; ring

/-- From a bound for `A_j` to a position. -/
lemma pos_of_A {j : ℕ} (hE : Est c j v (1 / 400)) (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw)
    {P : ℂ} {K : ℝ} (hP : pos c j v P ∈ ball (0 : ℂ) (1 / 50)) (hA : ‖c.A j v P‖ ≤ K) :
    ‖pos c j v P‖ ≤ K / (π * j) :=
  by
  have h1 := (hE.Ax_lips hj hv hP (y := 0) (mem_ball_self (by norm_num))).1
  rw [Passage.Est.Ax_zero, sub_zero, sub_zero, Comp.Ax, ch_pos hE.he] at h1
  rw [le_div_iff₀ (by positivity)]; linarith

private lemma pos_le_one_over_four_hundred {j : ℕ} (hE : Est c j v (1 / 400))
    (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {P : ℂ}
    (hP : pos c j v P ∈ ball (0 : ℂ) (1 / 50))
    (hA : ‖c.A j v P‖ ≤ (j : ℝ) / 1600 + (j : ℝ) / 800) :
    ‖pos c j v P‖ ≤ 1 / 400 := by
  refine (pos_of_A hE hj hv hP hA).trans ?_
  rw [div_le_iff₀ (mul_pos Real.pi_pos hj)]
  have hπ := mul_lt_mul_of_pos_right Real.pi_gt_three hj
  linarith only [hπ, hj]

/-- The descent in the proof of Lemma 20.3. `W y r` is the point `w(q - y + r)`. -/
lemma follow_in (h6 : StepInt C) (hC : 0 < C) {a N : ℕ} (ha : 2 ≤ a) (haC : 2000 * C0 ≤ a)
    (hE : ∀ j, a ≤ j → j ≤ N → Est c j v (1 / 400))
    (hv : ∀ j, a ≤ j → j ≤ N → ‖(j : ℂ) * v‖ ≤ 2 * cw) {W : ℕ → ℝ → ℂ}
    (hWc : ∀ j, a ≤ j → j < N → ContinuousOn (W j) (Icc 0 1))
    (hW1 : ∀ j, a ≤ j → j < N → W j 0 = W (j + 1) 1)
    (hF : ∀ j, a ≤ j → j < N → ∀ r ∈ Icc (0 : ℝ) 1, c.F v (W j r) = W (j + 1) r) {τ : ℂ}
    {K : ℝ} (hN : a ≤ N)
    (h0 :
      ∀ r ∈ Icc (0 : ℝ) 1,
        pos c N v (W N r) ∈ ball (0 : ℂ) (1 / 200) ∧ ‖c.A N v (W N r) - τ‖ ≤ K)
    (hK : ‖τ‖ + K + 128 * C * C0 ^ 2 ≤ a / 200) :
    ∀ k,
      a + k ≤ N →
        ∀ r ∈ Icc (0 : ℝ) 1,
          ‖pos c (N - k) v (W (N - k) r)‖ ≤ 1 / 600 ∧
            ‖c.A (N - k) v (W (N - k) r) - τ‖ ≤
              K + 128 * C * C0 ^ 2 * (1 / (((N - k : ℕ) : ℝ) - 1) - 1 / ((N : ℝ) - 1)) :=
  by
  have hC0 := Passage.C0_pos
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  set C' := 128 * C * C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by
    positivity
      -- a coordinate within the bound gives the position
  have hp :
    ∀ j,
      a ≤ j →
        j ≤ N →
          ∀ P,
            pos c j v P ∈ ball (0 : ℂ) (1 / 200) →
              ‖c.A j v P - τ‖ ≤ K + C' → ‖pos c j v P‖ ≤ 1 / 600 :=
    by
    intro j h1 h2 P h3 h4
    have h5 : (a : ℝ) ≤ j := by exact_mod_cast h1
    have h7 : ‖c.A j v P‖ ≤ a / 200 := by
      have := norm_le_norm_add_norm_sub' (c.A j v P) τ; linarith
    refine
      (pos_of_A (hE j h1 h2) (by linarith) (hv j h1 h2) (ball_subset_ball (by norm_num) h3)
            h7).trans
        ?_
    rw [div_le_iff₀ (by have := Real.pi_pos; nlinarith)]
    nlinarith [Real.pi_gt_three]
  intro k
  induction k with
  | zero =>
    intro _ r hr
    obtain ⟨h1, h2⟩ := h0 r hr
    simp only [Nat.sub_zero, sub_self, mul_zero, add_zero]
    exact ⟨hp N hN le_rfl _ h1 (by linarith), h2⟩
  | succ k ih =>
    intro hk
    obtain ⟨y, hy, hyk⟩ : ∃ y, N - (k + 1) = y ∧ N - k = y + 1 := ⟨_, rfl, by omega⟩
    have hay : a ≤ y := by omega
    have hyN : y < N := by omega
    have hy' : (a : ℝ) ≤ y := by exact_mod_cast hay
    have ih' := ih (by omega)
    rw [hyk] at ih'
    rw [hy]
    have E0 := hE y hay hyN.le
    have E1 := hE (y + 1) (by omega) (by omega)
    have hy1 : (0 : ℝ) < y := by linarith
    have hyC : 2000 * C0 ≤ y := haC.trans hy'
    have hNr : (y : ℝ) + 1 ≤ N := by exact_mod_cast hyN
    have ht := Passage.tele hC'0 (x := (y : ℝ)) (by linarith)
    have hpN : 0 < 1 / ((N : ℝ) - 1) :=
      by
      have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      positivity
    have hpy : 1 / ((y : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hyc : ((y + 1 : ℕ) : ℝ) - 1 = y := by
      push_cast
      ring
        -- one step, at a point of known position
    have key :
      ∀ r ∈ Icc (0 : ℝ) 1,
        pos c y v (W y r) ∈ ball (0 : ℂ) (1 / 200) →
          ‖c.A y v (W y r) - τ‖ ≤ K + C' * (1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 1)) :=
      by
      intro r hr h1
      have h2 := (E0.step_in E1 h6 hy1 hyC h1).2
      rw [Comp.Ax, ch_pos E0.he, hF y hay hyN r hr] at h2
      have h3 := (ih' r hr).2
      rw [hyc] at h3
      have h4 :
        c.A y v (W y r) - τ =
          (c.A (y + 1) v (W (y + 1) r) - τ) -
            (c.A (y + 1) v (W (y + 1) r) - c.A y v (W y r)) :=
        by ring
      rw [h4]
      refine (norm_sub_le _ _).trans ((add_le_add h3 (h2.trans ht)).trans (le_of_eq ?_))
      ring
    have key2 :
      ∀ r ∈ Icc (0 : ℝ) 1,
        pos c y v (W y r) ∈ ball (0 : ℂ) (1 / 200) → ‖pos c y v (W y r)‖ ≤ 1 / 600 :=
      fun r hr h1 =>
      hp y hay hyN.le _ h1
        ((key r hr h1).trans (by nlinarith))
          -- the position at `r = 0`
    have h00 : ‖pos c y v (W y 0)‖ < 1 / 200 :=
      by
      have h1 := (ih' 1 ⟨zero_le_one, le_rfl⟩).1
      set x := pos c (y + 1) v (W (y + 1) 1) with hx
      have h2 : pos c y v (W y 0) = c.D y v 0 + (1 + c.D y v 1 - c.D y v 0) * x := by
        rw [hW1 y hay hyN, ← ch_pos E1.he (W (y + 1) 1), ← hx, E0.ch_succ, pos_ch E0.he]
      have d0 := E0.small_D hy1 hyC (x := 0) (by simp)
      have d1 := E0.small_D hy1 hyC (x := 1) (by simp)
      have h3 : ‖(1 + c.D y v 1 - c.D y v 0 : ℂ)‖ ≤ 1 + 1 / 1000 :=
        by
        have := norm_sub_le (1 + c.D y v 1) (c.D y v 0)
        have h4 := norm_add_le (1 : ℂ) (c.D y v 1)
        rw [norm_one] at h4; linarith
      rw [h2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul]
      have := mul_le_mul h3 h1 (norm_nonneg _) (by norm_num)
      linarith
    have hcont : ContinuousOn (fun r => ‖pos c y v (W y r)‖) (Icc 0 1) :=
      (((hWc y hay hyN).sub continuousOn_const).div_const _).norm
    have hall : ∀ r ∈ Icc (0 : ℝ) 1, ‖pos c y v (W y r)‖ < 1 / 200 :=
      by
      intro r hr
      by_contra h1
      push Not at h1
      have h2 : ‖pos c y v (W y 0)‖ ≤ 1 / 600 :=
        key2 0 ⟨le_rfl, zero_le_one⟩ (by simpa using h00)
      obtain ⟨r', hr', h3⟩ :=
        intermediate_value_Icc hr.1 (hcont.mono (Icc_subset_Icc le_rfl hr.2))
          (show (1 / 300 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      have h4 :=
        key2 r' ⟨hr'.1, hr'.2.trans hr.2⟩
          (by simp only at h3; rw [mem_ball_zero_iff, h3]; norm_num)
      simp only at h3
      rw [h3] at h4; norm_num at h4
    intro r hr
    have h1 : pos c y v (W y r) ∈ ball (0 : ℂ) (1 / 200) := by simpa using hall r hr
    exact ⟨key2 r hr h1, key r hr h1⟩

end one

/-! ## Lemma 20.3 -/

/--
The setting of Section 20.1 at the parameter `v`, for Lemmas 20.3 to 20.5: `T = 2πi/v = q + τ`
with `|τ| ≤ ηρ`,
`q^{3/20} ≤ ρ ≤ q^{1/4}`, and `G_c(0) = 2^{-nd}` with `d ≥ q - 4`. -/
structure On (R : Rec) (η ρ : ℝ) (v τ : ℂ) : Prop where
  T : Tq R.q v τ
  lo : (R.q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ
  hi : ρ ≤ (R.q : ℝ) ^ (1 / 4 : ℝ)
  tau : ‖τ‖ ≤ η * ρ
  G : R.G v 0 ≤ (2 : ℝ) ^ (-(R.n * ((R.q : ℝ) - 4)))

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma floor_ratio (hL : Lg S L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ((⌊ε * (S i).q⌋₊ : ℕ) : ℝ) / (S i).q) L (𝓝 ε) :=
  (tendsto_nat_floor_mul_div_atTop hε.le).comp hL.qr

/-- the position `-1/2 + o(1)` of `w(j+r)` in the chart at `j`, `l_* ≤ j ≤ ε₁ q` -/
lemma outer (H : Fam S r) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₁ > 0,
      ∀ L : Filter ι,
        Lg S L →
          ∀ᶠ i in L,
            ∀ x : ℂ × ℂ × ℕ × ℝ,
              (Tq (S i).q x.1 x.2.1 ∧
                  ‖x.2.1‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) ∧
                    ls (S i).q ≤ x.2.2.1 ∧
                      (x.2.2.1 : ℝ) ≤ ε₁ * (S i).q ∧ x.2.2.2 ∈ Icc (0 : ℝ) 1) →
                (S i).G x.1 0 < (2 : ℝ) ^ (-((S i).n * (x.2.2.1 + x.2.2.2))) ∧
                  ‖pos (S i).comp x.2.2.1 x.1 ((S i).w x.1 (x.2.2.1 + x.2.2.2)) -
                        (-1 / 2)‖ ≤
                    κ :=
  by
  have h1 :=
    posW_cont (t := ((1 : ℝ), (0 : ℂ))) one_pos (by simp [Real.pi_pos])
      (by simp [Real.pi_pos])
  have h2 : posW 1 0 = -1 / 2 := by rw [posW_zero]; simp; norm_num
  obtain ⟨ρ, hρ, h3⟩ := Metric.continuousAt_iff.1 h1 (κ / 2) (by positivity)
  simp only [h2] at h3
  refine ⟨min (1 / 100) (ρ / 20), by positivity, fun L hL => ev_all' fun x M hM hx => ?_⟩
  have hL' := hL.mono hM
  have hk := hL'.k_top H
  have hj : ∀ᶠ i in M, ls (S i).q ≤ (x i).2.2.1 := hx.mono fun i h => h.2.2.1
  have hjt : Tendsto (fun i => (x i).2.2.1) M atTop := tendsto_atTop_mono' M hj hL'.ls_top
  have hv : ∀ᶠ i in M, ((S i).q : ℝ) * ‖(x i).1‖ ≤ 4 * π :=
    by
    filter_upwards [hx,
      hL'.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
      hL'.q_top.eventually_gt_atTop 0] with i a1 a2 a3
    rw [Real.rpow_one] at a2
    exact (a1.1.bound (by linarith [a1.2.1]) a3).2.2.1
  have hjv :
    ∀ᶠ i in M, ((x i).2.2.1 : ℝ) * ‖(x i).1‖ ≤ 1 / 2 ∧ ((x i).2.2.1 : ℝ) * ‖(x i).1‖ < ρ :=
    by
    filter_upwards [hv, hx] with i a1 a2
    have a3 := norm_nonneg (x i).1
    have a4 : ((x i).2.2.1 : ℝ) * ‖(x i).1‖ ≤ min (1 / 100) (ρ / 20) * (4 * π) := by
      calc
        _ ≤ min (1 / 100) (ρ / 20) * (S i).q * ‖(x i).1‖ :=
          mul_le_mul_of_nonneg_right a2.2.2.2.1 a3
        _ = min (1 / 100) (ρ / 20) * ((S i).q * ‖(x i).1‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
    have a5 := min_le_left (1 / 100) (ρ / 20)
    have a6 := min_le_right (1 / 100) (ρ / 20)
    have a7 := Real.pi_lt_d2
    have a8 := Real.pi_pos
    constructor <;> nlinarith
  have hσ :
    ∀ᶠ i in M,
      (0 : ℝ) < (x i).2.2.1 ∧
        1 ≤ ((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1 ∧
          ((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1 ≤ 2 ∧
            |((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1 - 1| < ρ :=
    by
    filter_upwards [hx, hjt.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hjt).eventually_gt_atTop (1 / ρ)] with i a1 a2 a3
    have a4 : (1 : ℝ) ≤ (x i).2.2.1 := by exact_mod_cast a2
    obtain ⟨-, -, -, -, a5, a6⟩ := a1
    have a7 : (0 : ℝ) < (x i).2.2.1 := by linarith
    have e : ((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1 - 1 = (x i).2.2.2 / (x i).2.2.1 := by
      field_simp; ring
    refine ⟨a7, by rw [le_div_iff₀ a7]; linarith, by rw [div_le_iff₀ a7]; linarith, ?_⟩
    rw [e, abs_of_nonneg (by positivity), div_lt_iff₀ a7]
    simp only [Function.comp] at a3
    rw [div_lt_iff₀ hρ] at a3; linarith
  obtain ⟨b1, b2⟩ :=
    seq_172 H hk (σ₀ := 1) (σ₁ := 2) (M := 1) one_pos (by linarith [Real.pi_gt_three]) (J :=
      fun i => (x i).2.2.1) (s := fun i => (x i).2.2.1 + (x i).2.2.2) (v := fun i =>
      (x i).1) (hL'.U_ls hj) (hjt.eventually_gt_atTop 0)
      (by
        filter_upwards [hjv, hσ] with i a1 a2
        simp only [Kc, mem_ofPred_eq, norm_mul, Complex.norm_natCast]
        exact
          ⟨⟨a2.2.1, a2.2.2.1⟩, by linarith,
            by
            have : 0 ≤ ((x i).2.2.1 : ℝ) * ‖(x i).1‖ := by positivity
            nlinarith [a2.2.2.1]⟩)
  filter_upwards [b1, Metric.tendsto_nhds.1 b2 (κ / 2) (by positivity), hjv, hσ] with i a1
    a2 a3 a4
  refine ⟨a1, ?_⟩
  have a5 :=
    h3 (x := (((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1, ((x i).2.2.1 : ℂ) * (x i).1))
      (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right, norm_mul,
          Complex.norm_natCast]
        exact ⟨a4.2.2.2, a3.2⟩)
  rw [dist_eq_norm] at a5
  rw [dist_zero_right] at a2
  have :=
    norm_sub_le_norm_sub_add_norm_sub
      (pos (S i).comp (x i).2.2.1 (x i).1 ((S i).w (x i).1 ((x i).2.2.1 + (x i).2.2.2)))
      (posW (((x i).2.2.1 + (x i).2.2.2) / (x i).2.2.1) (((x i).2.2.1 : ℂ) * (x i).1))
      (-1 / 2)
  linarith

/-- the entering position `o(1)` of `w(q - y + r)` in the chart at `y = ⌊εq⌋` -/
lemma enter (H : Fam S r) (hL : Lg S L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∀ᶠ i in L,
      ∀ x : ℂ × ℂ × ℝ,
        (Tq (S i).q x.1 x.2.1 ∧
            ‖x.2.1‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) ∧ x.2.2 ∈ Icc (0 : ℝ) 1) →
          (S i).G x.1 0 < (2 : ℝ) ^ (-((S i).n * ((S i).q - ⌊ε * (S i).q⌋₊ + x.2.2))) ∧
            ‖pos (S i).comp ⌊ε * (S i).q⌋₊ x.1
                  ((S i).w x.1 ((S i).q - ⌊ε * (S i).q⌋₊ + x.2.2))‖ <
              κ :=
  by
  refine ev_all' fun x M hM hx => ?_
  have hL' := hL.mono hM
  have hk := hL'.k_top H
  set J : ι → ℕ := fun i => ⌊ε * (S i).q⌋₊ with hJ
  have hfr := floor_ratio hL' h0
  have hJt : Tendsto J M atTop := tendsto_nat_floor_atTop.comp (hL'.qr.const_mul_atTop h0)
  have hqp := hL'.qr.eventually_gt_atTop 0
  have hJp : ∀ᶠ i in M, (0 : ℝ) < J i :=
    (hJt.eventually_gt_atTop 0).mono fun i h => by exact_mod_cast h
  have hτ := hL'.tau_small (show (1 / 4 : ℝ) < 1 by norm_num) (hx.mono fun i h => h.2.1)
  have hqv := Tq.lim hL' (hx.mono fun i h => h.1) hτ
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have ha : Tendsto (fun i => (J i : ℂ) * (x i).1) M (𝓝 (2 * π * I * ε)) :=
    by
    have := ((Complex.continuous_ofReal.tendsto ε).comp hfr).mul hqv
    rw [mul_comm (ε : ℂ)] at this
    refine this.congr' ?_
    filter_upwards [hqp] with i a1
    have : ((S i).q : ℂ) ≠ 0 := by exact_mod_cast a1.ne'
    simp only [Function.comp, hJ]; push_cast; field_simp
  have hσ :
    Tendsto (fun i => ((S i).q - J i + (x i).2.2) / (J i : ℝ)) M (𝓝 ((1 - ε) / ε)) :=
    by
    have e1 : Tendsto (fun i => (x i).2.2 / ((S i).q : ℝ)) M (𝓝 0) :=
      by
      refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hL'.qr)
      · filter_upwards [hx, hqp] with i a1 a2; exact div_nonneg a1.2.2.1 a2.le
      · filter_upwards [hx, hqp] with i a1 a2
        rw [Function.comp, ← one_div]; exact div_le_div_of_nonneg_right a1.2.2.2 a2.le
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hfr).add e1).div hfr h0.ne'
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hqp, hJp] with i a1 a2
    have a2' : ((⌊ε * (S i).q⌋₊ : ℕ) : ℝ) ≠ 0 := a2.ne'
    simp only [hJ, Pi.div_apply]; field_simp
  have hpair :
    Tendsto (fun i => ((((S i).q - J i + (x i).2.2) / (J i : ℝ)), (J i : ℂ) * (x i).1)) M
      (𝓝 ((1 - ε) / ε, 2 * π * I * ε)) :=
    hσ.prodMk_nhds ha
  have hn : ‖(2 * π * I * ε : ℂ)‖ = 2 * π * ε := by
    rw [norm_mul, Passage.norm_tpi, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hσ0 : 0 < (1 - ε) / ε := div_pos (by linarith) h0
  have hπ := Real.pi_pos
  set m := 2 * π - π * min ε (1 - ε) with hm
  have hmin : 0 < min ε (1 - ε) := lt_min h0 (by linarith)
  have hU : Tendsto (fun i => UU (S i).p / J i) M (𝓝 0) :=
    by
    refine hL'.U_ls ?_
    filter_upwards [hL'.rpow_small (show (1 / 25 : ℝ) < 1 by norm_num)
        (show 0 < ε / 2 by positivity),
      hfr.eventually_const_lt (show ε / 2 < ε by linarith), hqp] with i a1 a2 a3
    rw [Real.rpow_one] at a1
    rw [lt_div_iff₀ a3] at a2
    have := ls_le (S i).q
    exact_mod_cast (this.trans a1).trans a2.le
  have hK :
    ∀ᶠ i in M,
      ((((S i).q - J i + (x i).2.2) / (J i : ℝ)), (J i : ℂ) * (x i).1) ∈
        Kc ((1 - ε) / ε / 2) ((1 - ε) / ε + 1) m :=
    by
    have a1 := hσ.eventually (lt_mem_nhds (show (1 - ε) / ε / 2 < (1 - ε) / ε by linarith))
    have a2 := hσ.eventually (gt_mem_nhds (show (1 - ε) / ε < (1 - ε) / ε + 1 by linarith))
    have a3 := ha.norm.eventually (gt_mem_nhds (show ‖(2 * π * I * ε : ℂ)‖ < m by
      rw [hn, hm];
            nlinarith [min_le_right ε (1 - ε)]))
    have a4 :=
      (hσ.mul ha.norm).eventually
        (gt_mem_nhds
          (show (1 - ε) / ε * ‖(2 * π * I * ε : ℂ)‖ < m
            by
            rw [hn, show (1 - ε) / ε * (2 * π * ε) = 2 * π * (1 - ε) by field_simp, hm]
            nlinarith [min_le_left ε (1 - ε)]))
    filter_upwards [a1, a2, a3, a4] with i a1 a2 a3 a4
    exact ⟨⟨a1.le, a2.le⟩, a3.le, a4.le⟩
  obtain ⟨b1, b2⟩ :=
    seq_172 H hk (by positivity) (show m < 2 * π by rw [hm]; nlinarith) (J := J) (s :=
      fun i => (S i).q - J i + (x i).2.2) (v := fun i => (x i).1) hU
      (hJt.eventually_gt_atTop 0) hK
  have hprod : (1 - ε) / ε * (2 * π * ε) = 2 * π * (1 - ε) := by field_simp
  have b3 := (posW_cont (t := ((1 - ε) / ε, 2 * π * I * ε)) hσ0 (by
    rw [hn]
    nlinarith) (by
    rw [hn, hprod]
    nlinarith)).tendsto.comp hpair
  rw [posW_ret h0 h1] at b3
  have b4 := b2.add b3
  rw [add_zero] at b4
  filter_upwards [b1, Metric.tendsto_nhds.1 b4 κ hκ] with i a1 a2
  refine ⟨a1, ?_⟩
  rw [dist_zero_right] at a2
  simpa [Function.comp] using a2

end

end MLC.SibP

/-! ### part G -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma Rec.w_cont {R : Rec} {v : ℂ} (T : Bot (R.c v) (R.Bo v) (R.G v)) :
    ContinuousOn (R.w v) {s | R.G v 0 < (2 : ℝ) ^ (-(R.n * s))} :=
  by
  refine
    T.diff.continuousOn.comp
      (((dp_cont _).comp (continuous_const.mul continuous_id)).continuousOn) fun s hs => ?_
  simpa [dp_re] using hs

/-- depths below `n(q-4)` are defined -/
lemma On.dom {R : Rec} {η ρ : ℝ} {v τ : ℂ} (h : On R η ρ v τ) (hn : 1 ≤ R.n) {s : ℝ}
    (hs : s < (R.q : ℝ) - 4) : R.G v 0 < (2 : ℝ) ^ (-(R.n * s)) :=
  by
  refine h.G.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_)
  have : (0 : ℝ) < R.n := by exact_mod_cast hn
  nlinarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- what holds at every large record for every parameter of the setting -/
lemma On.basic (H : Fam S r) (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ (η ρ : ℝ) (v τ : ℂ),
        η ≤ 1 →
          On (S i) η ρ v τ →
            0 < ρ ∧
              ‖τ‖ ≤ ρ ∧
                ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) ∧
                  v ≠ 0 ∧
                    ((S i).q : ℝ) * ‖v‖ ≤ 4 * π ∧
                      ‖v‖ < r ∧ Bot ((S i).c v) ((S i).Bo v) ((S i).G v) :=
  by
  filter_upwards [hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0, hL.qr.eventually_gt_atTop (4 * π / r)] with i a1 a2 a3 η
    ρ v τ hη h
  rw [Real.rpow_one] at a1
  have a4 : (0 : ℝ) < (S i).q := by exact_mod_cast a2
  have hρ : 0 < ρ := (Real.rpow_pos_of_pos a4 _).trans_le h.lo
  have h1 : ‖τ‖ ≤ ρ := h.tau.trans (by nlinarith)
  obtain ⟨b1, -, b3, -⟩ := h.T.bound (by linarith [h.hi]) a2
  have hv : ‖v‖ < r := by
    have := H.pass.r_pos
    rw [div_lt_iff₀ this] at a3
    by_contra h2; push Not at h2; nlinarith
  exact ⟨hρ, h1, h1.trans h.hi, b1, b3, hv, H.bot i v hv⟩
private lemma outgoing_ray_bounds {R : Rec} {v : ℂ} {t C : ℝ} {a N : ℕ}
    (h6 : StepInt C) (hC : 0 < C) (T : Bot (R.c v) (R.Bo v) (R.G v))
    (hn : 1 ≤ R.n) (ha : 2 ≤ a) (haC : 2000 * C0 ≤ a) (haN : a ≤ N)
    (hE : ∀ j, a ≤ j → j ≤ N → Est R.comp j v (1 / 400))
    (hv : ‖(a : ℂ) * v‖ ≤ 2 * cw)
    (hnear : ∀ j, a ≤ j → j ≤ N → R.G v 0 < (2 : ℝ) ^ (-(R.n * (j + t))) ∧
      ‖pos R.comp j v (R.w v (j + t)) - (-1 / 2)‖ ≤ 1 / 400) :
    ‖R.comp.b N v (R.w v (N + t)) - R.comp.b a v (R.w v (a + t))‖ ≤
      128 * C * C0 ^ 2 ∧ ‖R.comp.b a v (R.w v (a + t))‖ ≤ a := by
  have hball : ∀ j, a ≤ j → j ≤ N →
      pos R.comp j v (R.w v (j + t)) ∈ ball (-1 / 2 : ℂ) (1 / 200) := by
    intro j hj hjN
    rw [mem_ball_iff_norm]
    exact (hnear j hj hjN).2.trans_lt (by norm_num)
  have hF : ∀ j, a ≤ j → j < N →
      R.comp.F v (R.w v ((j + 1 : ℕ) + t)) = R.w v (j + t) := by
    intro j hj hjN
    have h := Rec.F_w T hn (hnear (j + 1) (by omega) (by omega)).1
    rw [show ((j + 1 : ℕ) : ℝ) + t - 1 = j + t by push_cast; ring] at h
    exact h
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hapos : (0 : ℝ) < a := by linarith only [ha₂]
  constructor
  · refine (follow_out h6 hC ha haC hE (W := fun j => R.w v (j + t)) hball hF N haN le_rfl).trans ?_
    have h₁ : 1 / ((a : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith only [ha₂]
    have h₂ : 0 ≤ 1 / ((N : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [ha₂, haN'])
    exact mul_le_of_le_one_right (by positivity) (by linarith only [h₁, h₂])
  · have E := hE a le_rfl haN
    have hoffset := E.bx_half hapos hv
    have hx := ball_subset_ball (show (1 / 200 : ℝ) ≤ 1 / 50 by norm_num) (hball a le_rfl haN)
    have hdiff := (E.bx_lips hapos hv hx (mem_ball_self (by norm_num))).2
    rw [Comp.bx, ch_pos E.he] at hdiff
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hoffset hdiff) |>.trans ?_
    have hsmall : 3 * π * a * ‖pos R.comp a v (R.w v (a + t)) - -1 / 2‖ ≤
        3 * π * a * (1 / 400) :=
      mul_le_mul_of_nonneg_left (hnear a le_rfl haN).2 (by positivity)
    have hpi := Real.pi_lt_d2
    nlinarith only [hsmall, mul_nonneg hapos.le (sub_nonneg.mpr hpi.le)]

/-- **Lemma 20.3** of [Jas26b]: `A_y(w(q-y+r)) = τ + O(l_*)` for all integers `ρ/2 ≤ y ≤ εq` and
all `r ∈ [0,1]`,
(20.3). The constants `ε` and `C` depend on the family `S` only, not on the filter `L` ("`p →
∞`"), `η` or `ρ`. The
statement also records that the point is defined and lies within `1/600` of `u_y` in the chart at
`y`, where `A_y` is
injective. -/
theorem lemma_20_3 (H : Fam S r) : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 1000 ∧ 0 < C ∧ ∀ L : Filter ι,
    Lg S L →
    ∀ η : ℝ, η ≤ 1 / 1000 → ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) η ρ v τ →
      ∀ y : ℕ, ρ / 2 ≤ y → (y : ℝ) ≤ ε * (S i).q →
        (Est (S i).comp y v (1 / 400) ∧ ‖(y : ℂ) * v‖ ≤ cw) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
          (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((S i).q - y + r))) ∧
          ‖pos (S i).comp y v ((S i).w v ((S i).q - y + r))‖ ≤ 1 / 600 ∧
          ‖(S i).comp.A y v ((S i).w v ((S i).q - y + r)) - τ‖ ≤ C * ls (S i).q := by
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  obtain ⟨c₂, Cp, l₀, k₀, hc0, hc1, hCp, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨ε₁, hε₁, hout⟩ := outer H (κ := 1 / 400) (by norm_num)
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hC0 := Passage.C0_pos
  have hcw := Passage.cw_pos
  set Ks := 128 * C6 * C0 ^ 2 with hKs
  have hKs0 : 0 < Ks := by positivity
  set ε := min ε₁ (min c₂ (min (1 / 1000) (cw / 20))) with hε
  have hε0 : 0 < ε := by positivity
  have e1 : ε ≤ ε₁ := min_le_left _ _
  have e2 : ε ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ 1 / 1000 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ cw / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, 1 + 2 * Ks + Cp, hε0, e3, by positivity, fun L hL η hη => ?_⟩
  have hNt : Tendsto (fun i => ⌊ε * (S i).q⌋₊) L atTop := tendsto_nat_floor_atTop.comp
      (hL.qr.const_mul_atTop hε0)
  have hNr : Tendsto (fun i => ((⌊ε * (S i).q⌋₊ : ℕ) : ℝ)) L atTop :=
      tendsto_natCast_atTop_atTop.comp hNt
  have hlsr : Tendsto (fun i => ((ls (S i).q : ℕ) : ℝ)) L atTop :=
      tendsto_natCast_atTop_atTop.comp hL.ls_top
  have hlo := hL.rpow_top (a := 3 / 20) (by norm_num)
  have hNq : ∀ᶠ i in L, ((S i).q : ℝ) ^ (1 / 4 : ℝ) ≤ c₂ / 2 * (⌊ε * (S i).q⌋₊ : ℕ) := by
    filter_upwards [hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show 0 < c₂ / 2 * (ε / 2)
        by positivity),
      (hL.qr.const_mul_atTop hε0).eventually_ge_atTop 2] with i a1 a2
    rw [Real.rpow_one] at a1
    have := Nat.lt_floor_add_one (ε * (S i).q)
    have h2 : ε / 2 * (S i).q ≤ (⌊ε * (S i).q⌋₊ : ℕ) := by linarith
    calc _ ≤ _ := a1
      _ = c₂ / 2 * (ε / 2 * (S i).q) := by ring
      _ ≤ _ := by gcongr
  filter_upwards [On.basic H hL, hout L hL, enter H hL hε0 (by linarith) (κ := c₂ / 20)
      (by positivity),
    (hL.k_top H).eventually_ge_atTop (max k₀ k₁), hNt.eventually_ge_atTop (max l₀ (max J₁ 2)),
    hL.ls_top.eventually_ge_atTop (max J₁ 2), hlsr.eventually_ge_atTop (2000 * C0),
    hlo.eventually_ge_atTop (2 * max (max (J₁ : ℝ) 6) (max (2000 * C0) (2000 * (2 * Ks + Cp)))),
    hL.rpow_small (show (1 / 25 : ℝ) < 3 / 20 by norm_num) (show (0 : ℝ) < 1 / 1000 by norm_num),
        hNq,
    hL.qr.eventually_gt_atTop 0]
    with i b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ρ v τ hOn y hy1 hy2
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := b1 η ρ v τ (by linarith) hOn
  simp only [max_le_iff] at b4 b5 b6
  have hn := H.hn i
  set c := (S i).comp with hc
  set q := (S i).q with hq
  set N := ⌊ε * (q : ℝ)⌋₊ with hN
  set a := ⌈ρ / 2⌉₊ with ha
  have hNε : (N : ℝ) ≤ ε * q := Nat.floor_le (by positivity)
  have haρ : ρ / 2 ≤ a := Nat.le_ceil _
  have hM : max (max (J₁ : ℝ) 6) (max (2000 * C0) (2000 * (2 * Ks + Cp))) ≤ a := by linarith
      [hOn.lo]
  simp only [max_le_iff] at hM
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hM
  have m1' : J₁ ≤ a := by exact_mod_cast m1
  have m2' : 6 ≤ a := by exact_mod_cast m2
  have hay : a ≤ y := Nat.ceil_le.2 hy1
  have hyN : y ≤ N := Nat.le_floor hy2
  have hjv : ∀ j : ℕ, j ≤ N → ‖(j : ℂ) * v‖ ≤ cw := by
    intro j hj
    have h1 : (j : ℝ) ≤ ε * q := (by exact_mod_cast hj : (j : ℝ) ≤ N).trans hNε
    rw [norm_mul, Complex.norm_natCast]
    have h2 := norm_nonneg v
    calc (j : ℝ) * ‖v‖ ≤ ε * q * ‖v‖ := by gcongr
      _ = ε * (q * ‖v‖) := by ring
      _ ≤ cw / 20 * (4 * π) := mul_le_mul e4 d5 (by positivity) (by positivity)
      _ ≤ cw := by nlinarith [Real.pi_lt_d2]
  have hjv2 : ∀ j : ℕ, j ≤ N → ‖(j : ℂ) * v‖ ≤ 2 * cw := fun j hj => (hjv j hj).trans (by linarith)
  have hE : ∀ j : ℕ, J₁ ≤ j → j ≤ N → Est c j v (1 / 400) := fun j h1 h2 => (hest i b4.2 j h1 v
      (hjv2 j h2)).2
  refine ⟨⟨hE y (by omega) hyN, hjv y hyN⟩, ?_⟩
  have hq0 : (0 : ℝ) < q := b11
  have hN2 : 2 * N ≤ q := by
    have : 2 * (N : ℝ) ≤ q := by nlinarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdom : ∀ j, a ≤ j → ∀ t ∈ Icc (0 : ℝ) 1, (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((q : ℝ)
      - j + t))) := by
    intro j hj t ht
    refine hOn.dom hn ?_
    have : (a : ℝ) ≤ j := by exact_mod_cast hj
    linarith [ht.2]
  -- the entering side at `N`
  have hent : ∀ t ∈ Icc (0 : ℝ) 1, pos c N v ((S i).w v (q - N + t)) ∈ ball (0 : ℂ) (1 / 200) ∧
      ‖c.A N v ((S i).w v (q - N + t)) - τ‖ ≤ ls q + Ks + Cp := by
    intro t ht
    obtain ⟨g1, g2⟩ := b3 (v, τ, t) ⟨hOn.T, d3, ht⟩
    have EN := hE N b5.2.1 le_rfl
    set P := (S i).w v (q - N + t) with hP
    have g3 : pos c N v P ∈ ball (0 : ℂ) (1 / 200) := by
      rw [mem_ball_zero_iff]; exact g2.trans (by linarith)
    refine ⟨g3, ?_⟩
    have g4 : pos c N v P ∈ ball (0 : ℂ) (1 / 50) := ball_subset_ball (by norm_num) g3
    set β := c.A N v P with hβ
    have g5 : ‖β‖ ≤ c₂ * N / 2 := by
      have := (EN.Ax_lips hNpos (hjv2 N le_rfl) g4 (y := 0) (mem_ball_self (by norm_num))).2
      rw [Passage.Est.Ax_zero, sub_zero, sub_zero, Comp.Ax, ch_pos EN.he] at this
      refine this.trans ?_
      have h1 : 3 * π * N * ‖pos c N v P‖ ≤ 3 * π * N * (c₂ / 20) := by gcongr
      have h2 : 0 < N * c₂ := by positivity
      nlinarith only [h1, h2, Real.pi_lt_d2, mul_nonneg h2.le (sub_nonneg.mpr Real.pi_lt_d2.le)]
    have g6 : ‖τ‖ ≤ c₂ * N / 2 := by
      have eq : c₂ / 2 * (N : ℝ) = c₂ * N / 2 := by ring
      exact d3.trans (eq ▸ b10)
    have half_le : c₂ * N / 2 ≤ c₂ * N := by
      linarith only [mul_nonneg hc0.le (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)]
    have hsolve := (h169 i b4.1 q N N b5.1 le_rfl (hNε.trans (by gcongr))
      v τ hOn.T (g6.trans half_le)).1
    obtain ⟨x, ⟨⟨x1, x2⟩, -, x3⟩, -⟩ :=
      hsolve β (g5.trans half_le) ((norm_sub_le _ _).trans (by linarith only [g5, g6]))
    have x4 : c.ch N v x = P := by
      have : x = pos c N v P := EN.Ax_inj hNpos (hjv2 N le_rfl) (ball_subset_ball (by norm_num)
          x1) g4 (by
        rw [Comp.Ax, Comp.Ax, ch_pos EN.he]; exact x2)
      rw [this, ch_pos EN.he]
    have x5 : ((S i).F v)^[q - N - N] P = (S i).w v (N + t) := by
      rw [hP, Rec.F_iter_w d7 hn g1]; congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    change ‖c.b N v (((S i).F v)^[q - N - N] (c.ch N v x)) - (τ - β)‖ ≤ Cp / N at x3
    rw [x4, x5] at x3
    -- the outgoing side
    have hoj : ∀ j, ls q ≤ j → j ≤ N → (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * (j + t))) ∧
        ‖pos c j v ((S i).w v (j + t)) - (-1 / 2)‖ ≤ 1 / 400 := fun j h1 h2 =>
      b2 (v, τ, j, t) ⟨hOn.T, d3, h1, ((by exact_mod_cast h2 : (j : ℝ) ≤ N).trans hNε).trans (by
          gcongr), ht⟩
    have hlsN : ls q ≤ N := by
      have hlsρ : (ls q : ℝ) ≤ ρ / 2 :=
        (((ls_le q).trans b9).trans (mul_le_mul_of_nonneg_left hOn.lo (by norm_num))).trans
          (by linarith only [d1])
      exact (Nat.cast_le.mp (hlsρ.trans haρ)).trans (hay.trans hyN)
    obtain ⟨hfo', hb0⟩ :=
      outgoing_ray_bounds h6 hC6 d7 hn b6.2 b7 hlsN
        (fun j h1 h2 => hE j (b6.1.trans h1) h2) (hjv2 _ hlsN) hoj
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hCN : Cp / N ≤ Cp := div_le_self hCp.le hN1
    have e5 : β - τ = (c.b N v ((S i).w v (N + t)) - (τ - β))
        - (c.b N v ((S i).w v (N + t)) - c.b (ls q) v ((S i).w v (ls q + t))) - c.b (ls q)
            v ((S i).w v (ls q + t)) := by
      ring
    rw [e5]
    have h1 := norm_sub_le ((c.b N v ((S i).w v (N + t)) - (τ - β))
        - (c.b N v ((S i).w v (N + t)) - c.b (ls q) v ((S i).w v (ls q + t)))) (c.b (ls q)
            v ((S i).w v (ls q + t)))
    have h2 := norm_sub_le (c.b N v ((S i).w v (N + t)) - (τ - β))
        (c.b N v ((S i).w v (N + t)) - c.b (ls q) v ((S i).w v (ls q + t)))
    linarith only [h1, h2, x3, hfo', hb0, hCN]
  -- the descent
  have hls1 : (2 : ℝ) ≤ ls q := by exact_mod_cast b6.2
  have hdes := follow_in h6 hC6 (a := a) (N := N) (by omega) m3 (fun j h1 h2 => hE j (m1'.trans
      h1) h2)
    (fun j _ h2 => hjv2 j h2) (W := fun j t => (S i).w v (q - j + t)) (fun j h1 _ => by
      refine (Rec.w_cont d7).comp (by fun_prop) fun t ht => hdom j h1 t ht)
    (fun j _ _ => by congr 1; push_cast; ring) (fun j h1 h2 t ht => by
      have := Rec.F_w d7 hn (hdom j h1 t ht)
      rw [show (q : ℝ) - j + t - 1 = q - (j + 1 : ℕ) + t by push_cast; ring] at this
      exact this) (τ := τ) (K := ls q + Ks + Cp) (hay.trans hyN) hent (by
      have h1 := hOn.tau
      have h2 := ls_le q
      have h3 := hOn.lo
      have h4 : η * ρ ≤ 1 / 1000 * ρ := by gcongr
      rw [← hKs]
      linarith) (N - y) (by omega)
  rw [show N - (N - y) = y by omega] at hdes
  intro t ht
  obtain ⟨g1, g2⟩ := hdes t ht
  refine ⟨hdom y hay t ht, g1, g2.trans ?_⟩
  have hy6 : (6 : ℝ) ≤ y := by exact_mod_cast m2'.trans hay
  have h1 : 1 / ((y : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 0 < 1 / ((N : ℝ) - 1) := by
    have : (y : ℝ) ≤ N := by exact_mod_cast hyN
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  have h3 : Ks * (1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 1)) ≤ Ks :=
    mul_le_of_le_one_right hKs0.le (by linarith only [h1, h2])
  have h4 : 2 * Ks + Cp ≤ (2 * Ks + Cp) * ls q :=
    le_mul_of_one_le_right (by positivity) (by linarith only [hls1])
  rw [← hKs]
  linarith only [h3, h4]

end

end MLC.SibP

/-! ### part K1 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-! ## Points on neighboring rays -/

namespace Rec
variable {R : Rec} {v : ℂ}

/--
Two points of the same depth `d` at angles `x`, `x'` whose difference is small against the height
`2^{-d}`, by
Koebe's theorems: the disk of half the height omits every point `P` of at most half the height.
-/
lemma near_pt (T : Bot (R.c v) (R.Bo v) (R.G v)) {x x' d : ℝ} (hd : -1 ≤ d) {P : ℂ}
    (h0 : R.G v 0 ≤ (2 : ℝ) ^ (-(d + 1))) (hP : R.G v P ≤ (2 : ℝ) ^ (-(d + 1)))
    (h : 2 * π * |x' - x| * (2 : ℝ) ^ d ≤ 1 / 4) :
    ‖R.Bo v (dp x' d) - R.Bo v (dp x d)‖ ≤
      32 * ‖R.Bo v (dp x d) - P‖ * (2 * π * |x' - x| * (2 : ℝ) ^ d) :=
  by
  have h1 : (2 : ℝ) ^ (-(d + 1)) = (2 : ℝ) ^ (-d) / 2 := by
    rw [show -(d + 1) = -d - 1 by ring, Real.rpow_sub_one two_ne_zero]
  have h2 : 0 < (2 : ℝ) ^ (-d) := by positivity
  have h3 : (2 : ℝ) ^ (-d) ≤ 2 := by
    calc
      (2 : ℝ) ^ (-d) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have h4 : (2 : ℝ) ^ d * (2 : ℝ) ^ (-d) = 1 := by rw [← Real.rpow_add two_pos]; simp
  have h5 : ‖dp x' d - dp x d‖ = 2 * π * |x' - x| :=
    by
    have : dp x' d - dp x d = 2 * π * I * ((x' - x : ℝ) : ℂ) := by rw [dp, dp]; push_cast; ring
    rw [this, norm_mul, Passage.norm_tpi, Complex.norm_real, Real.norm_eq_abs]
  have h6 : 2 * π * |x' - x| = 2 * π * |x' - x| * (2 : ℝ) ^ d * (2 : ℝ) ^ (-d) := by
    rw [mul_assoc _ _ ((2 : ℝ) ^ (-d)), h4, mul_one]
  have :=
    T.koebe_pt (ω := dp x d) (ζ := dp x' d) (P := P) (by rw [dp_re]; exact h2)
      (by rw [dp_re]; exact h3) (by rw [dp_re, ← h1]; exact h0)
      (by rw [dp_re, ← h1]; exact hP) (by rw [dp_re, h5, h6]; nlinarith)
  rw [h5, dp_re] at this
  convert this using 2
  rw [eq_div_iff h2.ne']; exact h6.symm

lemma G_z (T : Bot (R.c v) (R.Bo v) (R.G v)) (N : ℕ) : R.G v (R.z v N) = 2 ^ N * R.G v 0 :=
  T.G_iter 0 N

/-- (20.5): `-ζ_0(s)` lies close to `w(s)`; `P` is any point of at most half the height. -/
lemma ze_zero (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) (hAB : R.A < R.B)
    (hB : R.B < 2 ^ R.n - 1) (hodd : Odd ((R.B : ℤ) - R.A)) (hq : 2 ≤ R.q) {s : ℝ}
    (hs : 0 ≤ s) {P : ℂ} (h0 : R.G v 0 ≤ (2 : ℝ) ^ (-(R.n * s + 1)))
    (hP : R.G v P ≤ (2 : ℝ) ^ (-(R.n * s + 1))) (hsq : 4 ≤ (R.q : ℝ) - 1 - s) :
    ‖R.ze v 0 s + R.w v s‖ ≤ 32 * ‖R.w v s - P‖ * (4 * (2 : ℝ) ^ (-((R.q : ℝ) - 1 - s))) :=
  by
  have hn' : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
  set d := (R.n : ℝ) * s with hd
  have hG : R.G v 0 < (2 : ℝ) ^ (-d) :=
    h0.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
  obtain ⟨m, hm⟩ :=
    Sib.half_angle_zero (A := R.A) (B := R.B) hn (show 1 ≤ R.q by omega) hodd
  obtain ⟨g1, g2, -⟩ := Sib.gam_bounds hn hAB hB hq (show 1 ≤ R.q by omega) le_rfl
  set x := 2 ^ (R.n - 1) * R.th0 with hx
  set x' := x + (R.ga R.q - R.th0) / 2 with hx'
  have e1 : R.ze v 0 s = -R.Bo v (dp x' d) :=
    by
    rw [ze, ← T.odd (dom_iff.2 hG)]
    have h1 : dp x' d + π * I = dp (x' + 1 / 2) d := by rw [dp, dp]; push_cast; ring
    rw [h1]
    refine Bo_congr T (by simp [hd]) (by simpa [hd] using hG) ⟨m, ?_⟩
    rw [Nat.sub_zero, ga, hm, hx', hx, th0, ga]; ring
  have hγ0 : 0 < R.ga R.q - R.th0 := by rw [ga, th0]; exact g1
  have hγ1 : R.ga R.q - R.th0 ≤ (2 : ℝ) ^ (-(R.n * ((R.q : ℝ) - 1))) :=
    by
    rw [ga, th0]
    refine g2.le.trans (le_of_eq ?_)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, Nat.cast_mul,
      Nat.cast_sub (by omega)];
    simp
  have hgap : 2 * π * |x' - x| * (2 : ℝ) ^ d ≤ 4 * (2 : ℝ) ^ (-((R.q : ℝ) - 1 - s)) :=
    by
    have h1 : |x' - x| = (R.ga R.q - R.th0) / 2 := by
      rw [hx', add_sub_cancel_left, abs_of_pos (by linarith)]
    rw [h1]
    have h2 :
      (2 : ℝ) ^ (-(R.n * ((R.q : ℝ) - 1))) * (2 : ℝ) ^ d ≤
        (2 : ℝ) ^ (-((R.q : ℝ) - 1 - s)) :=
      by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hd]; nlinarith
    have h3 : 0 < (2 : ℝ) ^ d := by positivity
    calc
      2 * π * ((R.ga R.q - R.th0) / 2) * (2 : ℝ) ^ d =
          π * ((R.ga R.q - R.th0) * (2 : ℝ) ^ d) :=
        by ring
      _ ≤ 4 * ((2 : ℝ) ^ (-(R.n * ((R.q : ℝ) - 1))) * (2 : ℝ) ^ d) := by
        refine mul_le_mul Real.pi_le_four (by gcongr) (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  have h16 : 4 * (2 : ℝ) ^ (-((R.q : ℝ) - 1 - s)) ≤ 1 / 4 :=
    by
    have : (2 : ℝ) ^ (-((R.q : ℝ) - 1 - s)) ≤ (2 : ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [Real.rpow_neg two_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast];
      norm_num
    rw [h4] at this; linarith
  have :=
    near_pt T (x := x) (x' := x') (d := d)
      (by
        have : 0 ≤ d := by positivity
        linarith)
      h0 hP (hgap.trans h16)
  have hw_eq : -R.Bo v (dp x' d) + R.w v s = -(R.Bo v (dp x' d) - R.Bo v (dp x d)) := by
    rw [w]
    ring
  rw [e1, hw_eq, norm_neg]
  refine this.trans ?_
  rw [w]; gcongr

lemma F_even (hn : 1 ≤ R.n) (z : ℂ) : R.F v (-z) = R.F v z := by
  obtain ⟨m, hm⟩ : ∃ m, R.n = m + 1 := ⟨R.n - 1, by omega⟩
  rw [F, hm, Function.iterate_succ_apply, Function.iterate_succ_apply]; congr 1; simp [f]

lemma dF_odd (hn : 1 ≤ R.n) (z : ℂ) : deriv (R.F v) (-z) = -deriv (R.F v) z := by
  have h1 : (fun z => R.F v (-z)) = R.F v := funext fun z => F_even hn z
  have := deriv_comp_neg (R.F v) z
  rw [h1] at this; rw [this]; ring

lemma F_iter_z (a t : ℕ) : (R.F v)^[a] (R.z v t) = R.z v (R.n * a + t) := by
  rw [F, ← Function.iterate_mul, z, z, ← Function.iterate_add_apply]

end Rec

/-! ## Two orbits in one chart -/

/-- Cauchy's estimate for the displacement -/
lemma D_lip {c : Comp} {m : ℕ} {v : ℂ} (hd : Differentiable ℂ (c.F v)) (he : c.e m v ≠ 0)
    {K R : ℝ} (hK : ∀ x : ℂ, ‖x‖ ≤ R + 1 → ‖c.D m v x‖ ≤ K) {x y : ℂ} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) : ‖c.D m v y - c.D m v x‖ ≤ K * ‖y - x‖ :=
  by
  have hD : Differentiable ℂ (c.D m v) := fun x => (D_deriv hd he x).differentiableAt
  refine
    (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (fun z _ => hD z)
      (fun z hz => ?_) (by simpa using hx) (by simpa using hy)
  have :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := K) one_pos
      hD.diffContOnCl fun w hw =>
      hK w
        (by
          have h1 : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using hw
          have h2 : ‖z‖ ≤ R := by simpa using hz
          have := norm_le_norm_add_norm_sub' w z; linarith)
  simpa using this

/-- As long as the orbit of `Q` stays in a bounded part of the chart, an orbit that starts close
to it stays close. -/
lemma track {c : Comp} {m : ℕ} {v : ℂ} (hd : Differentiable ℂ (c.F v)) (he : c.e m v ≠ 0)
    {K R δ : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℂ, ‖x‖ ≤ R + 2 → ‖c.D m v x‖ ≤ K) {P Q : ℂ} {N : ℕ}
    (hQ : ∀ ν ≤ N, ‖pos c m v ((c.F v)^[ν] Q)‖ ≤ R) (h0 : ‖pos c m v P - pos c m v Q‖ ≤ δ)
    (hδ : Real.exp (K * N) * δ ≤ 1) :
    ∀ ν ≤ N, ‖pos c m v ((c.F v)^[ν] P) - pos c m v ((c.F v)^[ν] Q)‖ ≤ Real.exp (K * ν) * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h0
  intro ν
  induction ν with
  | zero => intro _; simpa using h0
  | succ ν ih =>
    intro hν
    have h1 := ih (by omega)
    have h2 : Real.exp (K * ν) * δ ≤ 1 := by
      refine le_trans ?_ hδ
      gcongr
      exact_mod_cast (by omega : ν ≤ N)
    set x := pos c m v ((c.F v)^[ν] Q) with hx
    set y := pos c m v ((c.F v)^[ν] P) with hy
    have hxR := hQ ν (by omega)
    have hyR : ‖y‖ ≤ R + 1 := by have := norm_le_norm_add_norm_sub' y x; linarith
    have step : ∀ z : ℂ, pos c m v (c.F v z) = pos c m v z + c.D m v (pos c m v z) := by
      intro z
      have : c.D m v (pos c m v z) = (c.F v z - z) / c.e m v := by rw [Comp.D, ch_pos he]
      rw [this, pos, pos]; field_simp; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step, ← hx, ← hy]
    have h3 := D_lip hd he (R := R + 1) (K := K) (fun z hz => hK z (by linarith)) (x := x) (y :=
        y) (by linarith) hyR
    calc ‖y + c.D m v y - (x + c.D m v x)‖ = ‖(y - x) + (c.D m v y - c.D m v x)‖ := by congr 1; ring
      _ ≤ ‖y - x‖ + K * ‖y - x‖ := (norm_add_le _ _).trans (by linarith)
      _ = (1 + K) * ‖y - x‖ := by ring
      _ ≤ Real.exp K * (Real.exp (K * ν) * δ) := by
          have := Real.add_one_le_exp K
          exact mul_le_mul (by linarith) h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- (20.6) at the origin of the chart at the turn `J` in the phase `i₀` -/
lemma phase_dF (H : Fam S r) (hk : Tendsto (fun i => (S i).k) L atTop) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 2 * π) {J i₀ : ι → ℕ} {v : ι → ℂ} (hJ : Tendsto J L atTop)
    (hi : ∀ᶠ i in L, i₀ i < (S i).n) (hvr : ∀ᶠ i in L, ‖v i‖ < r)
    (hv : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - ε) :
    Tendsto
      (fun i =>
        J i * (deriv ((S i).F (v i)) ((S i).z (v i) (J i * (S i).n + i₀ i)) - 1) -
          kap (J i * v i))
      L (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨k₀, J₀, h⟩ := H.h165 ε hε hε' 1 (δ / 2) (half_pos hδ)
  filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop J₀, hv, hi, hvr] with i
    h1 h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := h i h1 _ h2 _ h3 _ h4
  set u := (S i).z (v i) (J i * (S i).n + i₀ i)
  set e := (S i).z (v i) (J i * (S i).n + (i₀ i + (S i).h) % (S i).n) - u
  have hd : Differentiable ℂ ((S i).F (v i)) := Passage.F_diff H.pass i h5
  have hch : ∀ y : ℂ, HasDerivAt (fun y => u + e * y) e y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul e).const_add u
  have hg : ∀ y, HasDerivAt (g (J i * v i)) (kap (J i * v i) * exp (2 * π * I * y)) y :=
    fun y =>
    by
    have h8 :=
      ((((hasDerivAt_id y).const_mul (2 * π * I : ℂ)).cexp.const_mul
                (kap (J i * v i))).sub_const
            (J i * v i : ℂ)).div_const
        (2 * π * I)
    refine h8.congr_deriv ?_
    have := tpi_ne
    simp only [id, mul_one]; field_simp
  have hφ :
    ∀ y : ℂ,
      HasDerivAt
        (fun y => J i * (((S i).F (v i) (u + e * y) - (u + e * y)) / e) - g (J i * v i) y)
        (J i * (deriv ((S i).F (v i)) (u + e * y) - 1) -
          kap (J i * v i) * exp (2 * π * I * y))
        y :=
    fun y =>
    by
    refine
      (((((hd _).hasDerivAt.comp y (hch y)).sub (hch y)).div_const e).const_mul
              (J i : ℂ)).fun_sub
          (hg y) |>.congr_deriv
        ?_
    field_simp
  have hφd :
    Differentiable ℂ
      (fun y => J i * (((S i).F (v i) (u + e * y) - (u + e * y)) / e) - g (J i * v i) y) :=
    fun y => (hφ y).differentiableAt
  have :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := δ / 2)
      one_pos hφd.diffContOnCl (fun y hy => h7 y (by simpa using hy.le))
  rw [(hφ _).deriv, div_one] at this
  rw [dist_zero_right]
  simp only [mul_zero, add_zero, Complex.exp_zero, mul_one] at this
  linarith

/--
(20.5) along a sequence: `|ζ_0(s) + w(s)| = o(|e_m|)` if `w(s)` has a bounded position in the
chart at `m`.
-/
lemma opp_small (H : Fam S r) (hL : Lg S L) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {η : ℝ}
    (hη : η ≤ 1) {m : ι → ℕ} {ρ s : ι → ℝ} {v τ : ι → ℂ} (hm : Tendsto m L atTop)
    (hOn : ∀ᶠ i in L, On (S i) η (ρ i) (v i) (τ i))
    (hv : ∀ᶠ i in L, ‖(m i : ℂ) * v i‖ ≤ 2 * π - ε) {R : ℝ}
    (hR : ∀ᶠ i in L, ‖pos (S i).comp (m i) (v i) ((S i).w (v i) (s i))‖ ≤ R) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hs0 : ∀ᶠ i in L, 0 ≤ s i)
    (hs : ∀ᶠ i in L, s i + 1 ≤ (S i).q - 4 - c * m i)
    (hsρ : ∀ᶠ i in L, ρ i ≤ (S i).q - s i) :
    Tendsto
      (fun i => ‖(S i).ze (v i) 0 (s i) + (S i).w (v i) (s i)‖ / ‖(S i).comp.e (m i) (v i)‖)
      L (𝓝 0) :=
  by
  have hk := hL.k_top H
  set j : ι → ℕ := fun i => ⌊c * m i⌋₊ with hj
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hjt : Tendsto j L atTop := tendsto_nat_floor_atTop.comp (hmr.const_mul_atTop hc)
  have hjle : ∀ i, (j i : ℝ) ≤ c * m i := fun i => Nat.floor_le (by positivity)
  have hjm : ∀ i, (j i : ℝ) ≤ m i := fun i =>
    (hjle i).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (m i)])
  have hjge : ∀ᶠ i in L, c / 2 * m i ≤ j i :=
    by
    filter_upwards [(hmr.const_mul_atTop hc).eventually_ge_atTop 2] with i h
    have := Nat.lt_floor_add_one (c * m i)
    linarith
  have hvj : ∀ᶠ i in L, ‖(j i : ℂ) * v i‖ ≤ 2 * π - ε :=
    hv.mono fun i h => by
      rw [norm_mul, Complex.norm_natCast] at h ⊢
      exact (mul_le_mul_of_nonneg_right (hjm i) (norm_nonneg _)).trans h
  obtain ⟨C, hC, hCb⟩ :=
    pos_bdd (σ₀ := c / 2) (σ₁ := 1) (M := 2 * π - ε) (by positivity) (by linarith)
  have h1 :=
    (seq_change H hk hε hε' hjt hm (r' := c / 2) (by positivity) (by linarith) hjge
        (Eventually.of_forall fun i => by nlinarith [hjm i, Nat.cast_nonneg (α := ℝ) (j i)])
        hvj hv).2
  have hbd : ∀ᶠ i in L, ‖pos (S i).comp (m i) (v i) ((S i).comp.u (j i) (v i))‖ ≤ C + 1 :=
    by
    filter_upwards [Metric.tendsto_nhds.1 h1 1 one_pos, hjge, hv, hvj,
      hm.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5
    have a6 : (0 : ℝ) < m i := by exact_mod_cast a5
    have a7 : ‖posU (j i / m i) (m i * v i)‖ ≤ C :=
      (hCb (j i / m i, m i * v i)
          (by
            refine
              ⟨⟨by rw [le_div_iff₀ a6]; exact a2, by rw [div_le_one a6]; exact hjm i⟩, a3,
                ?_⟩
            simp only [norm_mul, Complex.norm_natCast] at a4 ⊢
            rw [div_mul_eq_mul_div, div_le_iff₀ a6]; nlinarith)).2
    rw [dist_zero_right] at a1
    have :=
      norm_le_norm_add_norm_sub'
        (((S i).comp.u (j i) (v i) - (S i).comp.u (m i) (v i)) / (S i).comp.e (m i) (v i))
        (posU (j i / m i) (m i * v i))
    rw [pos]; linarith
  have hρ : Tendsto ρ L atTop :=
    tendsto_atTop_mono' L (hOn.mono fun i h => h.lo) (hL.rpow_top (by norm_num))
  have hlim :
    Tendsto (fun i => 32 * (R + (C + 1)) * (4 * (2 : ℝ) ^ (-(ρ i - 1)))) L (𝓝 0) :=
    by
    have a1 : Tendsto (fun x : ℝ => (2 : ℝ) ^ (-(x - 1))) atTop (𝓝 0) :=
      by
      have a2 :=
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          (tendsto_neg_atTop_atBot.comp
            (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id))
      refine a2.congr fun x => ?_
      simp [Function.comp, sub_eq_add_neg]
    simpa using ((a1.comp hρ).const_mul 4).const_mul (32 * (R + (C + 1)))
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hlim
  filter_upwards [hbd, hR, hs0, hs, hsρ, hOn, On.basic H hL, seq_e H hk hε hε' hm hv,
    hρ.eventually_ge_atTop 6] with i a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨b1, -, -, -, -, b6, T⟩ := a7 _ _ _ _ hη a6
  have hn := H.hn i
  have hn' : (1 : ℝ) ≤ (S i).n := by exact_mod_cast hn
  have he : 0 < ‖(S i).comp.e (m i) (v i)‖ := norm_pos_iff.2 a8.2
  have c1 : (S i).G (v i) ((S i).comp.u (j i) (v i)) ≤ (2 : ℝ) ^ (-((S i).n * s i + 1)) :=
    by
    rw [Rec.comp_u, Rec.G_z T]
    refine (mul_le_mul_of_nonneg_left a6.G (by positivity)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := hjle i
    push_cast
    nlinarith
  have c0 : (S i).G (v i) 0 ≤ (2 : ℝ) ^ (-((S i).n * s i + 1)) :=
    by
    refine le_trans ?_ c1
    rw [Rec.comp_u, Rec.G_z T]
    exact le_mul_of_one_le_left (T.G_nonneg 0) (one_le_pow₀ (by norm_num))
  have key := Rec.ze_zero T hn (H.hAB i) (H.hB i) (H.odd i) (H.q2 i) a3 c0 c1 (by linarith)
  rw [div_le_iff₀ he]
  refine key.trans ?_
  have d1 :
    ‖(S i).w (v i) (s i) - (S i).comp.u (j i) (v i)‖ ≤
      (R + (C + 1)) * ‖(S i).comp.e (m i) (v i)‖ :=
    by
    have e1 :
      (S i).w (v i) (s i) - (S i).comp.u (j i) (v i) =
        (pos (S i).comp (m i) (v i) ((S i).w (v i) (s i)) -
            pos (S i).comp (m i) (v i) ((S i).comp.u (j i) (v i))) *
          (S i).comp.e (m i) (v i) :=
      by
      have := a8.2
      rw [pos, pos]; field_simp; ring
    rw [e1, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add a2 a1)) he.le
  have d2 : (2 : ℝ) ^ (-(((S i).q : ℝ) - 1 - s i)) ≤ (2 : ℝ) ^ (-(ρ i - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans a2
  calc
    _ ≤ 32 * ((R + (C + 1)) * ‖(S i).comp.e (m i) (v i)‖) * (4 * (2 : ℝ) ^ (-(ρ i - 1))) :=
      by gcongr
    _ = _ := by ring

end

end MLC.SibP

/-! ### part K2 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma to_one {J : ι → ℕ} {d k : ι → ℂ} {C : ℝ} (hJ : Tendsto J L atTop)
    (h : Tendsto (fun i => J i * (d i - 1) - k i) L (𝓝 0)) (hk : ∀ᶠ i in L, ‖k i‖ ≤ C) :
    Tendsto d L (𝓝 1) :=
  by
  have hJr : Tendsto (fun i => ((J i : ℕ) : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp hJ
  have h1 : Tendsto (fun i => (1 + C) / (J i : ℝ)) L (𝓝 0) := hJr.const_div_atTop _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h1
  filter_upwards [Metric.tendsto_nhds.1 h 1 one_pos, hk, hJ.eventually_gt_atTop 0] with i a1
    a2 a3
  have a4 : (0 : ℝ) < J i := by exact_mod_cast a3
  rw [dist_zero_right] at a1
  have a5 := norm_le_norm_add_norm_sub' (J i * (d i - 1)) (k i)
  rw [norm_mul, Complex.norm_natCast] at a5
  rw [le_div_iff₀ a4]; linarith

lemma ultra_bdd (U : Ultrafilter ι) (J : ι → ℕ) :
    Tendsto J U atTop ∨ ∃ B : ℕ, ∀ᶠ i in U, J i ≤ B :=
  by
  by_cases h : ∃ B : ℕ, ∀ᶠ i in U, J i ≤ B
  · exact Or.inr h
  · push Not at h
    refine Or.inl (tendsto_atTop.2 fun B => ?_)
    exact (h B).mono fun i hi => hi.le

lemma kap_tendsto {a : ℂ} (ha : ‖a‖ < 2 * π) {x : ι → ℂ} (hx : Tendsto x L (𝓝 a)) :
    Tendsto (fun i => kap (x i)) L (𝓝 (kap a)) :=
  ((Passage.kap_diffOn.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (by simpa using ha))).tendsto).comp
    hx
/-- The comparison in the proof of Lemma 20.4. `Q` is a point whose orbit stays in a bounded part
of the chart at the
turn `m` for `Λ + 1` turns, `Λ/m → λ`, and `P` is a point `z_t`, `t ≤ ln`, of the critical orbit
with
`|P + Q| = o(|e_m|)`. Then the scaled derivatives of `F` at the two orbits agree in the limit. -/
lemma cv_core (H : Fam S r) (U : Ultrafilter ι) (hL : Lg S U) {m Λ t : ι → ℕ} {v P Q : ι → ℂ}
    {a : ℂ} {lam R : ℝ}
    (hm : Tendsto m U atTop) (ha : Tendsto (fun i => (m i : ℂ) * v i) U (𝓝 a)) (ha2 : ‖a‖ < 2 * π)
        (hlam : 0 < lam)
    (hlam2 : lam * ‖a‖ < 2 * π) (hΛ : Tendsto (fun i => (Λ i : ℝ) / m i) U (𝓝 lam))
        (hvr : ∀ᶠ i in U, ‖v i‖ < r)
    (hlv : Tendsto (fun i => (ll (S i).q : ℝ) * ‖v i‖) U (𝓝 0))
    (hP : ∀ᶠ i in U, P i = (S i).z (v i) (t i) ∧ t i ≤ ll (S i).q * (S i).n)
    (hQ : ∀ᶠ i in U, ∀ ν ≤ Λ i + 1, ‖pos (S i).comp (m i) (v i) (((S i).F (v i))^[ν] (Q i))‖ ≤ R)
    (hPQ : Tendsto (fun i => ‖P i + Q i‖ / ‖(S i).comp.e (m i) (v i)‖) U (𝓝 0)) :
    Tendsto (fun i => (m i : ℂ) * (deriv ((S i).F (v i)) (((S i).F (v i))^[Λ i + 1] (Q i)) - 1)) U
      (𝓝 (kap (lam * a) / lam)) := by
  have hk := hL.k_top H
  set ε := (2 * π - max ‖a‖ (lam * ‖a‖)) / 2 with hε
  have hmax : max ‖a‖ (lam * ‖a‖) < 2 * π := max_lt ha2 hlam2
  have hmax0 : 0 ≤ max ‖a‖ (lam * ‖a‖) := (norm_nonneg _).trans (le_max_left _ _)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε2 : ε < 2 * π := by rw [hε]; linarith [Real.pi_pos]
  have hv : ∀ᶠ i in U, ‖(m i : ℂ) * v i‖ ≤ 2 * π - ε :=
    (ha.norm.eventually (gt_mem_nhds (show ‖a‖ < 2 * π - ε by
      have := le_max_left ‖a‖ (lam * ‖a‖); rw [hε]; linarith))).mono fun i h => h.le
  have he := seq_e H hk hε0 hε2 hm hv
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hm
  -- the starting distance
  have hst : ∀ᶠ i in U, ‖pos (S i).comp (m i) (v i) (-P i) - pos (S i).comp (m i) (v i) (Q i)‖
      = ‖P i + Q i‖ / ‖(S i).comp.e (m i) (v i)‖ := by
    filter_upwards with i
    rw [pos, pos, ← sub_div, norm_div]; congr 1
    rw [← norm_neg]; congr 1; ring
  -- the displacement bound
  obtain ⟨Cg, hCg, hgb⟩ := g_bdd (M := 2 * π - ε) (by linarith) (R + 2)
  obtain ⟨k₀, J₀, -, h165⟩ := Passage.prop_16_5a H.pass hε0 hε2 (R + 2) one_pos
  have hD : ∀ᶠ i in U, ∀ x : ℂ, ‖x‖ ≤ R + 2 → ‖(S i).comp.D (m i) (v i) x‖ ≤ (Cg + 1) / m i := by
    filter_upwards [hk.eventually_ge_atTop k₀, hm.eventually_ge_atTop J₀, hm.eventually_gt_atTop
        0, hv]
      with i a1 a2 a3 a4 x hx
    have a5 : (0 : ℝ) < m i := by exact_mod_cast a3
    have a6 := (h165 i a1 _ a2 _ a4).2.2 x hx
    have a7 := (hgb _ x a4 hx).1
    have a8 := norm_le_norm_add_norm_sub' (m i * (S i).comp.D (m i) (v i) x) (g (m i * v i) x)
    rw [norm_mul, Complex.norm_natCast] at a8
    rw [le_div_iff₀ a5]; linarith
  set B := (Cg + 1) * (lam + 1) with hB
  have hKB : ∀ᶠ i in U, (Cg + 1) / m i * ((Λ i + 1 : ℕ) : ℝ) ≤ B := by
    have h1 : Tendsto (fun i => (Λ i : ℝ) / m i + 1 / m i) U (𝓝 (lam + 0)) := hΛ.add
        (hmr.const_div_atTop 1)
    filter_upwards [h1.eventually (gt_mem_nhds (show lam + 0 < lam + 1 by linarith))] with i a1
    have : (Cg + 1) / m i * ((Λ i + 1 : ℕ) : ℝ) = (Cg + 1) * ((Λ i : ℝ) / m i + 1 / m i) :=
        by push_cast; ring
    rw [this, hB]; gcongr
  have hBl : Tendsto (fun i => Real.exp B * (‖P i + Q i‖ / ‖(S i).comp.e (m i) (v i)‖)) U (𝓝 0) :=
      by
    simpa using hPQ.const_mul (Real.exp B)
  -- the two orbits after `Λ + 1` turns
  set X' : ι → ℂ := fun i => pos (S i).comp (m i) (v i) (((S i).F (v i))^[Λ i + 1] (Q i)) with hX'
  set Y' : ι → ℂ := fun i => pos (S i).comp (m i) (v i) (((S i).F (v i))^[Λ i + 1] (-P i)) with hY'
  have hXY : Tendsto (fun i => Y' i - X' i) U (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hBl
    filter_upwards [hvr, he, hD, hQ, hst, hKB, hBl.eventually (gt_mem_nhds zero_lt_one)]
        with i a1 a2 a3 a4 a5 a6 a7
    have hd := Passage.F_diff H.pass i a1
    have a8 := track hd a2.2 (K := (Cg + 1) / m i) (R := R) (by positivity) a3 (P := -P i) (Q :=
        Q i)
      (N := Λ i + 1) a4 a5.le (by
        refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 a6) (by positivity)) a7.le)
            (Λ i + 1) le_rfl
    exact a8.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 a6) (by positivity))
  have hXb : ∀ᶠ i in U, ‖X' i‖ ≤ R := hQ.mono fun i h => h _ le_rfl
  have hYb : ∀ᶠ i in U, ‖Y' i‖ ≤ R + 1 := by
    filter_upwards [hXb, Metric.tendsto_nhds.1 hXY 1 one_pos] with i a1 a2
    rw [dist_zero_right] at a2
    have := norm_le_norm_add_norm_sub' (Y' i) (X' i); linarith
  have dX := seq_dF H hk hε0 hε2 hm hv hXb
  have dY := seq_dF H hk hε0 hε2 hm hv hYb
  have hexp : Tendsto (fun i => kap (m i * v i) * exp (2 * π * I * Y' i) - kap (m i * v i)
      * exp (2 * π * I * X' i))
      U (𝓝 0) := by
    have h1 : Tendsto (fun i => exp (2 * π * I * (Y' i - X' i)) - 1) U (𝓝 0) := by
      have h2 : Continuous fun z : ℂ => exp (2 * π * I * z) - 1 := by fun_prop
      have := (h2.tendsto 0).comp hXY
      simp only [mul_zero, Complex.exp_zero, sub_self] at this
      exact this
    refine squeeze_zero_norm' (a := fun i => Cg * ‖exp (2 * π * I * (Y' i - X' i)) - 1‖)
        ?_ (by simpa using h1.norm.const_mul Cg)
    filter_upwards [hv, hXb] with i a1 a2
    have a3 := (hgb _ (X' i) a1 (by linarith)).2
    have e : kap (m i * v i) * exp (2 * π * I * Y' i) - kap (m i * v i) * exp (2 * π * I * X' i)
        = kap (m i * v i) * exp (2 * π * I * X' i) * (exp (2 * π * I * (Y' i - X' i)) - 1) := by
      rw [mul_sub, mul_assoc (kap _), ← Complex.exp_add, mul_one]; congr 3; ring_nf
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right a3 (norm_nonneg _)
  -- the turn of `P` is bounded
  set J₁ : ι → ℕ := fun i => t i / (S i).n with hJ₁
  set i₀ : ι → ℕ := fun i => t i % (S i).n with hi₀
  have hi : ∀ᶠ i in U, i₀ i < (S i).n := Eventually.of_forall fun i => Nat.mod_lt _ (H.hn i)
  have ht : ∀ i, t i = J₁ i * (S i).n + i₀ i := fun i => by
    simp only [hJ₁, hi₀]; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hJv : Tendsto (fun i => (J₁ i : ℂ) * v i) U (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlv
    filter_upwards [hP] with i a1
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact_mod_cast Nat.div_le_of_le_mul (by rw [mul_comm]; exact a1.2)
  have hJ1b : ∃ B₁ : ℕ, ∀ᶠ i in U, J₁ i ≤ B₁ := by
    refine (ultra_bdd U J₁).resolve_left fun h => ?_
    have hv1 : ∀ᶠ i in U, ‖(J₁ i : ℂ) * v i‖ ≤ 2 * π - ε := by
      have := hJv.norm; rw [norm_zero] at this
      exact (this.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * π - ε by linarith))).mono fun i h =>
          h.le
    have c1 := phase_dF H hk hε0 hε2 h hi hvr hv1
    have c2 : Tendsto (fun i => deriv ((S i).F (v i)) (P i)) U (𝓝 1) := by
      refine (to_one h c1 (C := Cg) ?_).congr' ?_
      · filter_upwards [hv1, hXb] with i a1 a2
        have := (hgb _ 0 a1 (by rw [norm_zero]; linarith [norm_nonneg (X' i)])).2
        simpa using this
      · filter_upwards [hP] with i a1; rw [a1.1, ← ht]
    have hy0 : ∀ᶠ i in U, ‖pos (S i).comp (m i) (v i) (-P i)‖ ≤ R + 1 := by
      filter_upwards [hQ, hst, hPQ.eventually (gt_mem_nhds zero_lt_one)] with i a1 a2 a3
      have := norm_le_norm_add_norm_sub' (pos (S i).comp (m i) (v i) (-P i)) (pos (S i).comp (m i)
          (v i) (Q i))
      have a4 := a1 0 (by omega)
      rw [a2] at this
      simp only [Function.iterate_zero, id] at a4
      linarith
    have c3 := to_one hm (seq_dF H hk hε0 hε2 hm hv hy0) (C := Cg) (by
      filter_upwards [hv, hy0] with i a1 a2 using (hgb _ _ a1 (by linarith)).2)
    have c4 : Tendsto (fun i => -deriv ((S i).F (v i)) (P i)) U (𝓝 1) := by
      refine c3.congr' ?_
      filter_upwards [he] with i a1
      rw [ch_pos a1.2, ← Rec.dF_odd (H.hn i), Rec.comp_F, Rec.F]
    have c5 := tendsto_nhds_unique c2.neg c4
    norm_num at c5
  obtain ⟨B₁, hB₁⟩ := hJ1b
  -- the critical orbit at the turn `J₂ = J₁ + 1 + Λ`
  set J₂ : ι → ℕ := fun i => J₁ i + (Λ i + 1) with hJ₂
  have hrat : Tendsto (fun i => (J₂ i : ℝ) / m i) U (𝓝 lam) := by
    have h1 : Tendsto (fun i => (J₁ i : ℝ) / m i) U (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ (hmr.const_div_atTop
          (B₁ : ℝ))
      filter_upwards [hB₁] with i a1
      have : (J₁ i : ℝ) ≤ B₁ := by exact_mod_cast a1
      gcongr
    have := h1.add (hΛ.add (hmr.const_div_atTop 1))
    rw [zero_add, add_zero] at this
    refine this.congr fun i => ?_
    simp only [hJ₂]; push_cast; ring
  have hmne : ∀ᶠ i in U, (m i : ℂ) ≠ 0 := (hm.eventually_gt_atTop 0).mono fun i h => by
      exact_mod_cast h.ne'
  have hJ2v : Tendsto (fun i => (J₂ i : ℂ) * v i) U (𝓝 (lam * a)) := by
    have := ((Complex.continuous_ofReal.tendsto lam).comp hrat).mul ha
    refine this.congr' ?_
    filter_upwards [hmne] with i a1
    simp only [Function.comp]; push_cast; field_simp
  have hJ2t : Tendsto J₂ U atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have := hrat.pos_mul_atTop hlam hmr
    refine this.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with i a1
    have : (m i : ℝ) ≠ 0 := by exact_mod_cast a1.ne'
    field_simp
  have hla : ‖(lam * a : ℂ)‖ < 2 * π := by rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      hlam.le]
  have hv2 : ∀ᶠ i in U, ‖(J₂ i : ℂ) * v i‖ ≤ 2 * π - ε := by
    refine (hJ2v.norm.eventually (gt_mem_nhds (show ‖(lam * a : ℂ)‖ < 2 * π - ε by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, hε]
      have := le_max_right ‖a‖ (lam * ‖a‖); linarith))).mono fun i h => h.le
  have c1 := phase_dF H hk hε0 hε2 hJ2t hi hvr hv2
  have c2 := c1.add (kap_tendsto hla hJ2v)
  rw [zero_add] at c2
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have c3 := c2.div ((Complex.continuous_ofReal.tendsto lam).comp hrat) hlamC
  -- compare
  have c4 := ((c3.add (dX.sub dY)).sub hexp)
  rw [sub_self, sub_zero, add_zero] at c4
  refine c4.congr' ?_
  filter_upwards [hmne, he, hP, hJ2t.eventually_gt_atTop 0] with i a1 a2 a3 a4
  have a5 : (J₂ i : ℂ) ≠ 0 := by exact_mod_cast a4.ne'
  have e1 : ((S i).F (v i))^[Λ i + 1] (-P i) = (S i).z (v i) (J₂ i * (S i).n + i₀ i) := by
    rw [Function.iterate_succ_apply, Rec.F_even (H.hn i), ← Function.iterate_succ_apply, a3.1,
        Rec.F_iter_z]
    have h1 := ht i
    congr 1; simp only [hJ₂]; linarith
  have e2 : (S i).comp.F (v i) = (S i).F (v i) := rfl
  simp only [Function.comp, hX', hY', Pi.div_apply]
  rw [ch_pos a2.2, ch_pos a2.2, e2, e1]
  push_cast
  field_simp
  ring

end

end MLC.SibP

/-! ### part K3 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma On.mono {R : Rec} {η η' ρ : ℝ} {v τ : ℂ} (h : On R η ρ v τ) (hη : η ≤ η')
    (hρ : 0 ≤ ρ) : On R η' ρ v τ :=
  ⟨h.T, h.lo, h.hi, h.tau.trans (by gcongr), h.G⟩

/-- The conclusion of Lemma 20.3 at one record. -/
def C203 (R : Rec) (ε C : ℝ) : Prop := ∀ (ρ : ℝ) (v τ : ℂ), On R (1 / 1000) ρ v τ →
  ∀ y : ℕ, ρ / 2 ≤ y → (y : ℝ) ≤ ε * R.q →
    (Est R.comp y v (1 / 400) ∧ ‖(y : ℂ) * v‖ ≤ cw) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      R.G v 0 < (2 : ℝ) ^ (-(R.n * (R.q - y + r))) ∧
      ‖pos R.comp y v (R.w v (R.q - y + r))‖ ≤ 1 / 600 ∧
      ‖R.comp.A y v (R.w v (R.q - y + r)) - τ‖ ≤ C * ls R.q

/-! ## The limits of the scaled derivatives -/

lemma kap_exp {σ : ℝ} {a : ℂ} (hσ : 0 < σ) (h1 : ‖a‖ < 2 * π) (h2 : σ * ‖a‖ < 2 * π) :
    kap a * exp (2 * π * I * posW σ a) = (σ * hq (-σ * a))⁻¹ :=
  by
  have h3 : ‖-σ * a‖ < 2 * π := by
    rwa [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have h4 := Passage.hq_ne h1
  have h5 := Passage.hq_ne h3
  have h6 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have e1 : 2 * π * I * posW σ a = -(π * I) + -(Real.log σ + ell (-σ * a) - ell a) := by
    rw [posW]; have := tpi_ne; field_simp; ring
  have e2 : exp (Real.log σ + ell (-σ * a) - ell a) = σ * hq (-σ * a) / hq a := by
    rw [Complex.exp_sub, Complex.exp_add, Passage.exp_ell h3, Passage.exp_ell h1, ←
      Complex.ofReal_exp, Real.exp_log hσ]
  rw [e1, Complex.exp_add, Complex.exp_neg (Real.log σ + ell (-σ * a) - ell a), e2,
    Complex.exp_neg, Complex.exp_pi_mul_I, kap]
  field_simp

/-- The two limits at `w(s-1-Λ)` and on the critical orbit differ, `s ≤ s_*`. -/
lemma lim_ne_A {a : ℂ} (h1 : ‖a‖ < 2 * π) :
    (((3 / 4 : ℝ) : ℂ) * hq (-((3 / 4 : ℝ) : ℂ) * a))⁻¹ ≠ kap ((1 / 4 : ℝ) * a) / (1 / 4 : ℝ) := by
  intro h
  have hn := norm_nonneg a
  have h2 : hq (-((3 / 4 : ℝ) : ℂ) * a) ≠ 0 := Passage.hq_ne (by
    rw [norm_mul, norm_neg, Complex.norm_real]; norm_num; linarith)
  have h3 : hq (((1 / 4 : ℝ) : ℂ) * a) ≠ 0 := Passage.hq_ne (by
    rw [norm_mul, Complex.norm_real]; norm_num; linarith)
  rw [kap] at h
  have h4 : hq (((1 / 4 : ℝ) : ℂ) * a) = -3 * hq (-((3 / 4 : ℝ) : ℂ) * a) := by
    revert h h2 h3
    generalize hq (-((3 / 4 : ℝ) : ℂ) * a) = x
    generalize hq (((1 / 4 : ℝ) : ℂ) * a) = y
    intro h h2 h3
    push_cast at h
    field_simp at h
    linear_combination h
  have h5 := Passage.hq_mul (((1 / 4 : ℝ) : ℂ) * a)
  have h6 := Passage.hq_mul (-((3 / 4 : ℝ) : ℂ) * a)
  have h7 : exp (((1 / 4 : ℝ) : ℂ) * a) = exp (-((3 / 4 : ℝ) : ℂ) * a) := by
    rw [h4] at h5
    push_cast at h5 h6 ⊢
    linear_combination -h5 + h6
  have h8 : exp a = 1 := by
    have : a = ((1 / 4 : ℝ) : ℂ) * a - -((3 / 4 : ℝ) : ℂ) * a := by push_cast; ring
    rw [this, Complex.exp_sub, h7, div_self (Complex.exp_ne_zero _)]
  have h9 := Passage.hq_mul a
  rw [h8, sub_self] at h9
  have h10 := (mul_eq_zero.1 h9).resolve_right (Passage.hq_ne h1)
  rw [h10] at h4
  simp only [mul_zero, Passage.hq_zero] at h4
  norm_num at h4

/-- The two limits differ, `s > s_*`. -/
lemma lim_ne_B {a : ℂ} (h1 : ‖a‖ ≤ 1) :
    kap ((3 / 2 : ℝ) * a) ≠ (3 / 2 : ℝ) * (kap ((1 / 2 : ℝ) * a) / (1 / 2 : ℝ)) := by
  intro h
  have hπ := Real.pi_gt_three
  have h2 : hq (((3 / 2 : ℝ) : ℂ) * a) ≠ 0 := Passage.hq_ne (by
    rw [norm_mul, Complex.norm_real]; norm_num; linarith)
  have h3 : hq (((1 / 2 : ℝ) : ℂ) * a) ≠ 0 := Passage.hq_ne (by
    rw [norm_mul, Complex.norm_real]; norm_num; linarith)
  rw [kap, kap] at h
  have h4 : hq (((1 / 2 : ℝ) : ℂ) * a) = 3 * hq (((3 / 2 : ℝ) : ℂ) * a) := by
    revert h h2 h3
    generalize hq (((3 / 2 : ℝ) : ℂ) * a) = x
    generalize hq (((1 / 2 : ℝ) : ℂ) * a) = y
    intro h h2 h3
    push_cast at h
    field_simp at h
    linear_combination -h
  have h5 := Passage.hq_mul (((1 / 2 : ℝ) : ℂ) * a)
  have h6 := Passage.hq_mul (((3 / 2 : ℝ) : ℂ) * a)
  have h7 : exp (((3 / 2 : ℝ) : ℂ) * a) = exp (((1 / 2 : ℝ) : ℂ) * a) := by
    rw [h4] at h5
    push_cast at h5 h6 ⊢
    linear_combination h5 - h6
  have h8 : exp a = 1 := by
    have : a = ((3 / 2 : ℝ) : ℂ) * a - ((1 / 2 : ℝ) : ℂ) * a := by push_cast; ring
    rw [this, Complex.exp_sub, h7, div_self (Complex.exp_ne_zero _)]
  have h9 := Passage.hq_mul a
  rw [h8, sub_self] at h9
  have h10 := (mul_eq_zero.1 h9).resolve_right (Passage.hq_ne (by linarith))
  rw [h10] at h4
  simp only [mul_zero, Passage.hq_zero] at h4
  norm_num at h4

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- `s|v| ≤ π(1+β)` for `s ≤ βq` -/
lemma On.sv (H : Fam S r) (hL : Lg S L) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∀ᶠ i in L,
      ∀ (η ρ : ℝ) (v τ : ℂ),
        η ≤ 1 → On (S i) η ρ v τ → ∀ s : ℝ, s ≤ β * (S i).q → s * ‖v‖ ≤ π * (1 + β) :=
  by
  filter_upwards [On.basic H hL,
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show 0 < (1 - β) / 2 by linarith),
    hL.q_top.eventually_gt_atTop 0] with i a1 a2 a3 η ρ v τ hη hOn s hs
  obtain ⟨-, -, b3, -⟩ := a1 η ρ v τ hη hOn
  rw [Real.rpow_one] at a2
  have a4 : (0 : ℝ) < (S i).q := by exact_mod_cast a3
  have b4 := (hOn.T.bound (by nlinarith) a3).2.1
  have hv := norm_nonneg v
  have b5 : (1 + β) / 2 * (S i).q * ‖v‖ ≤ 2 * π := le_trans (by gcongr; linarith) b4
  have b6 : (S i).q * ‖v‖ * (1 + β) ≤ 4 * π := by linarith
  have b7 : s * ‖v‖ ≤ β * ((S i).q * ‖v‖) := by
    calc
      _ ≤ β * (S i).q * ‖v‖ := by gcongr
      _ = _ := by ring
  have b8 : 0 ≤ (S i).q * ‖v‖ := by positivity
  by_contra h
  push Not at h
  nlinarith [Real.pi_pos, sq_nonneg (1 - β), mul_nonneg h0.le b8]

lemma On.lv (H : Fam S r) (hL : Lg S L) {η ρ : ι → ℝ} {v τ : ι → ℂ}
    (hη : ∀ᶠ i in L, η i ≤ 1) (h : ∀ᶠ i in L, On (S i) (η i) (ρ i) (v i) (τ i)) :
    Tendsto (fun i => (ll (S i).q : ℝ) * ‖v i‖) L (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [On.basic H hL, h, hη,
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num)
      (show 0 < δ / (8 * π) by have := Real.pi_pos; positivity),
    hL.qr.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5
  obtain ⟨-, -, -, -, b5, -⟩ := a1 _ _ _ _ a3 a2
  rw [Real.rpow_one] at a4
  have h1 : (ll (S i).q : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  have hπ := Real.pi_pos
  calc
    _ ≤ δ / (8 * π) * (S i).q * ‖v i‖ :=
      mul_le_mul_of_nonneg_right (h1.trans a4) (norm_nonneg _)
    _ = δ / (8 * π) * ((S i).q * ‖v i‖) := by ring
    _ ≤ δ / (8 * π) * (4 * π) := by gcongr
    _ = δ / 2 := by field_simp; ring
    _ < δ := by linarith

/--
The positions in the chart at `m = ⌊s'⌋`, for `l_* ≤ s' ≤ (1 - ε/2) q`: (17.2) applies at the
scale `m` to all
`w(t)` with `s'/2 ≤ t ≤ 2s'`, `t ≤ (1 - ε/4) q`. -/
lemma pkgA (H : Fam S r) (hL : Lg S L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {η ρ s' : ι → ℝ}
    {v τ : ι → ℂ} (hη : ∀ᶠ i in L, η i ≤ 1)
    (hOn : ∀ᶠ i in L, On (S i) (η i) (ρ i) (v i) (τ i))
    (hs : ∀ᶠ i in L, (ls (S i).q : ℝ) ≤ s' i ∧ s' i ≤ (1 - ε / 2) * (S i).q) :
    Tendsto (fun i => ⌊s' i⌋₊) L atTop ∧
      (∀ᶠ i in L, ‖((⌊s' i⌋₊ : ℕ) : ℂ) * v i‖ ≤ π * (2 - ε / 4)) ∧
        ∀ t : ι → ℝ,
          (∀ᶠ i in L, s' i / 2 ≤ t i ∧ t i ≤ 2 * s' i ∧ t i ≤ (1 - ε / 4) * (S i).q) →
            (∀ᶠ i in L,
                (t i / (⌊s' i⌋₊ : ℕ), ((⌊s' i⌋₊ : ℕ) : ℂ) * v i) ∈
                  Kc (1 / 2) 3 (π * (2 - ε / 4))) ∧
              (∀ᶠ i in L, (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * t i))) ∧
                Tendsto
                  (fun i =>
                    pos (S i).comp ⌊s' i⌋₊ (v i) ((S i).w (v i) (t i)) -
                      posW (t i / (⌊s' i⌋₊ : ℕ)) ((⌊s' i⌋₊ : ℕ) * v i))
                  L (𝓝 0) :=
  by
  have hls : ∀ᶠ i in L, ls (S i).q ≤ ⌊s' i⌋₊ := hs.mono fun i h => Nat.le_floor h.1
  have hmt : Tendsto (fun i => ⌊s' i⌋₊) L atTop := tendsto_atTop_mono' L hls hL.ls_top
  have hsv := On.sv H hL (β := 1 - ε / 4) (by linarith) (by linarith)
  have e1 : 1 + (1 - ε / 4) = 2 - ε / 4 := by ring
  have hmle : ∀ᶠ i in L, ((⌊s' i⌋₊ : ℕ) : ℝ) ≤ s' i :=
    hs.mono fun i h => Nat.floor_le ((Nat.cast_nonneg _).trans h.1)
  have hmv : ∀ᶠ i in L, ‖((⌊s' i⌋₊ : ℕ) : ℂ) * v i‖ ≤ π * (2 - ε / 4) :=
    by
    filter_upwards [hsv, hOn, hs, hη, hmle, hL.qr.eventually_gt_atTop 0] with i a1 a2 a3 a4
      a5 a6
    rw [norm_mul, Complex.norm_natCast, ← e1]
    exact a1 _ _ _ _ a4 a2 _ (a5.trans (a3.2.trans (by nlinarith)))
  refine ⟨hmt, hmv, fun t ht => ?_⟩
  have hK :
    ∀ᶠ i in L,
      (t i / (⌊s' i⌋₊ : ℕ), ((⌊s' i⌋₊ : ℕ) : ℂ) * v i) ∈ Kc (1 / 2) 3 (π * (2 - ε / 4)) :=
    by
    filter_upwards [hsv, hOn, hη, hmle, ht, hmv, hmt.eventually_ge_atTop 2] with i a1 a2 a3
      a4 a5 a6 a7
    have b1 : (2 : ℝ) ≤ (⌊s' i⌋₊ : ℕ) := by exact_mod_cast a7
    have b2 := Nat.lt_floor_add_one (s' i)
    have b3 : (0 : ℝ) < (⌊s' i⌋₊ : ℕ) := by linarith
    refine ⟨⟨by rw [le_div_iff₀ b3]; linarith, by rw [div_le_iff₀ b3]; linarith⟩, a6, ?_⟩
    have := a1 _ _ _ _ a3 a2 _ a5.2.2
    simp only [norm_mul, Complex.norm_natCast]
    rw [e1] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  obtain ⟨b1, b2⟩ :=
    seq_172 H (hL.k_top H) (by norm_num)
      (show π * (2 - ε / 4) < 2 * π by nlinarith [Real.pi_pos]) (J := fun i => ⌊s' i⌋₊)
      (hL.U_ls hls) (hmt.eventually_gt_atTop 0) hK
  exact ⟨hK, b1, b2⟩

/--
The positions in the chart at `m = ⌈q - s'⌉`, for `(1 - ε/2) q < s' ≤ q - ρ`: (20.3) applies to
all points
`w(q - y + r)` with `m/2 ≤ y ≤ 2m`. -/
lemma pkgB (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) {η ρ s' : ι → ℝ} {v τ : ι → ℂ}
    (hη : ∀ᶠ i in L, η i ≤ 1 / 1000) (hOn : ∀ᶠ i in L, On (S i) (η i) (ρ i) (v i) (τ i))
    (hs : ∀ᶠ i in L, (1 - ε / 2) * (S i).q < s' i ∧ s' i ≤ (S i).q - ρ i) :
    Tendsto (fun i => ⌈(S i).q - s' i⌉₊) L atTop ∧
      (∀ᶠ i in L, ‖((⌈(S i).q - s' i⌉₊ : ℕ) : ℂ) * v i‖ ≤ 1 / 100) ∧
        ∀ y : ι → ℕ,
          ∀ x : ι → ℝ,
            (∀ᶠ i in L,
                x i ∈ Icc (0 : ℝ) 1 ∧
                  ρ i / 2 ≤ y i ∧
                    (y i : ℝ) ≤ ε * (S i).q ∧
                      1 / 3 * ((⌈(S i).q - s' i⌉₊ : ℕ) : ℝ) ≤ y i ∧
                        (y i : ℝ) ≤ 3 * (⌈(S i).q - s' i⌉₊ : ℕ)) →
              Tendsto y L atTop ∧
                (∀ᶠ i in L, ‖(y i : ℂ) * v i‖ ≤ 1 / 10) ∧
                  (∀ᶠ i in L,
                      ((y i : ℝ) / (⌈(S i).q - s' i⌉₊ : ℕ),
                          ((⌈(S i).q - s' i⌉₊ : ℕ) : ℂ) * v i) ∈
                        Kc (1 / 3) 3 1) ∧
                    (∀ᶠ i in L,
                        (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * ((S i).q - y i + x i)))) ∧
                      (∀ᶠ i in L,
                          ‖pos (S i).comp (y i) (v i)
                                  ((S i).w (v i) ((S i).q - y i + x i))‖ ≤
                              1 / 600 ∧
                            ‖pos (S i).comp (y i) (v i)
                                  ((S i).w (v i) ((S i).q - y i + x i))‖ ≤
                              (η i * ρ i + C * ls (S i).q) / (π * y i)) ∧
                        Tendsto
                            (fun i =>
                              (S i).comp.e (y i) (v i) /
                                (S i).comp.e ⌈(S i).q - s' i⌉₊ (v i))
                            L (𝓝 1) ∧
                          Tendsto
                            (fun i =>
                              pos (S i).comp ⌈(S i).q - s' i⌉₊ (v i)
                                    ((S i).w (v i) ((S i).q - y i + x i)) -
                                  posU (y i / (⌈(S i).q - s' i⌉₊ : ℕ))
                                    ((⌈(S i).q - s' i⌉₊ : ℕ) * v i) -
                                (S i).comp.e (y i) (v i) /
                                    (S i).comp.e ⌈(S i).q - s' i⌉₊ (v i) *
                                  pos (S i).comp (y i) (v i)
                                    ((S i).w (v i) ((S i).q - y i + x i)))
                            L (𝓝 0) :=
  by
  set m : ι → ℕ := fun i => ⌈(S i).q - s' i⌉₊ with hm
  have hη1 : ∀ᶠ i in L, η i ≤ 1 := hη.mono fun i h => h.trans (by norm_num)
  have hk := hL.k_top H
  have hbas := On.basic H hL
  have hρm : ∀ᶠ i in L, ρ i ≤ m i :=
    hs.mono fun i h => (by linarith [h.2] : ρ i ≤ (S i).q - s' i).trans (Nat.le_ceil _)
  have hρt : Tendsto ρ L atTop :=
    tendsto_atTop_mono' L (hOn.mono fun i h => h.lo) (hL.rpow_top (by norm_num))
  have hmt : Tendsto m L atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]; exact tendsto_atTop_mono' L hρm hρt
  have hmle : ∀ᶠ i in L, (m i : ℝ) ≤ ε * (S i).q :=
    by
    filter_upwards [hs, hbas, hOn, hη1,
      (hL.qr.const_mul_atTop h0).eventually_ge_atTop 2] with i a1 a2 a3 a4 a5
    have b1 := (a2 _ _ _ _ a4 a3).1
    have := Nat.ceil_lt_add_one (show 0 ≤ (S i).q - s' i by linarith [a1.2])
    simp only [hm]; linarith [a1.1]
  have hyv :
    ∀ᶠ i in L, ∀ y : ℕ, ∀ K : ℝ, (y : ℝ) ≤ K * (S i).q → ‖(y : ℂ) * v i‖ ≤ K * (4 * π) :=
    by
    filter_upwards [hbas, hOn, hη1, hL.qr.eventually_gt_atTop 0] with i a2 a3 a4 a5 y K h
    have b1 := (a2 _ _ _ _ a4 a3).2.2.2.2.1
    have hK : 0 ≤ K := by
      by_contra h2; push Not at h2
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    rw [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ K * (S i).q * ‖v i‖ := by gcongr
      _ = K * ((S i).q * ‖v i‖) := by ring
      _ ≤ _ := by gcongr
  have hmv :
    ∀ᶠ i in L, ‖(m i : ℂ) * v i‖ ≤ 1 / 100 * (4 * (π / 4)) ∧ ‖(m i : ℂ) * v i‖ ≤ 1 / 100 :=
    by
    filter_upwards [hyv, hmle,
      hL.rpow_small (show (0 : ℝ) < 1 by norm_num) (show 0 < (1 : ℝ) / 4000 by norm_num),
      hs, hbas, hOn, hη1, hL.qr.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5 a6 a7 a8
    have b1 := (a5 _ _ _ _ a7 a6).1
    rw [Real.rpow_zero, Real.rpow_one] at a3
    have b2 := Nat.ceil_lt_add_one (show 0 ≤ (S i).q - s' i by linarith [a4.2])
    have b3 : (m i : ℝ) ≤ 3 / 4000 * (S i).q := by simp only [hm]; nlinarith [a4.1]
    have := a1 _ _ b3
    constructor <;> nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨hmt, hmv.mono fun i h => h.2, fun y x hyx => ?_⟩
  have hyt : Tendsto y L atTop :=
    by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' L (hyx.mono fun i h => h.2.1) (hρt.atTop_div_const two_pos)
  have hyv' : ∀ᶠ i in L, ‖(y i : ℂ) * v i‖ ≤ 1 / 10 :=
    by
    filter_upwards [hyv, hyx] with i a1 a2
    refine (a1 _ _ a2.2.2.1).trans ?_
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hK : ∀ᶠ i in L, ((y i : ℝ) / m i, (m i : ℂ) * v i) ∈ Kc (1 / 3) 3 1 :=
    by
    filter_upwards [hmv, hyv', hyx, hmt.eventually_gt_atTop 0] with i a1 a2 a3 a4
    have b1 : (0 : ℝ) < m i := by exact_mod_cast a4
    refine
      ⟨⟨by rw [le_div_iff₀ b1]; exact a3.2.2.2.1, by rw [div_le_iff₀ b1]; exact a3.2.2.2.2⟩,
        by simp only; linarith [a1.2], ?_⟩
    simp only [norm_mul, Complex.norm_natCast] at a2 ⊢
    rw [show (y i : ℝ) / m i * (m i * ‖v i‖) = y i * ‖v i‖ by field_simp]; linarith
  have hOn' : ∀ᶠ i in L, On (S i) (1 / 1000) (ρ i) (v i) (τ i) :=
    by
    filter_upwards [hOn, hη, hbas] with i a1 a2 a3
    exact a1.mono a2 (a3 _ _ _ _ (a2.trans (by norm_num)) a1).1.le
  have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hpos :
    ∀ᶠ i in L,
      (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * ((S i).q - y i + x i))) ∧
        ‖pos (S i).comp (y i) (v i) ((S i).w (v i) ((S i).q - y i + x i))‖ ≤ 1 / 600 ∧
          ‖pos (S i).comp (y i) (v i) ((S i).w (v i) ((S i).q - y i + x i))‖ ≤
            (η i * ρ i + C * ls (S i).q) / (π * y i) :=
    by
    filter_upwards [h203, hOn', hyx, hOn, hyt.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5
    obtain ⟨⟨b1, b2⟩, b3⟩ := a1 _ _ _ a2 (y i) a3.2.1 a3.2.2.1
    obtain ⟨b4, b5, b6⟩ := b3 (x i) a3.1
    refine ⟨b4, b5, ?_⟩
    refine
      pos_of_A b1 (by exact_mod_cast a5) (b2.trans (by linarith [Passage.cw_pos]))
        (by rw [mem_ball_zero_iff]; linarith) ?_
    have :=
      norm_le_norm_add_norm_sub'
        ((S i).comp.A (y i) (v i) ((S i).w (v i) ((S i).q - y i + x i))) (τ i)
    linarith [a4.tau]
  obtain ⟨c1, c2⟩ :=
    seq_change H hk (ε := 1) one_pos (by linarith) hyt hmt (r' := 1 / 3) (by norm_num)
      (by norm_num) (hyx.mono fun i h => h.2.2.2.1)
      (hyx.mono fun i h => by linarith [h.2.2.2.2])
      (hyv'.mono fun i h => h.trans (by linarith))
      (hmv.mono fun i h => h.2.trans (by linarith))
  refine
    ⟨hyt, hyv', hK, hpos.mono fun i h => h.1, hpos.mono fun i h => h.2, c1, c2.congr' ?_⟩
  filter_upwards [seq_e H hk (ε := 1) one_pos (by linarith) hyt
      (hyv'.mono fun i h => h.trans (by linarith))] with
    i a1
  rw [pos_change (J := m i) a1.2]; ring

end

end MLC.SibP

/-! ### part K4 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-- the turn `m_s` of `s` in Section 20.4, with the `ε` of Lemma 20.3 -/
noncomputable def mt (q : ℕ) (ε s : ℝ) : ℕ := if s ≤ (1 - ε / 2) * q then ⌊s⌋₊ else ⌈q - s⌉₊

lemma f_deriv (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have := ((hasDerivAt_id z).pow 2).add_const c
  have e : f c = fun w => (id w) ^ 2 + c := by funext w; simp [f]
  rw [e]
  convert this using 1
  simp

lemma f_diff (c : ℂ) : Differentiable ℂ (f c) := fun z => (f_deriv c z).differentiableAt

/-- the critical points of an iterate of `f_c` are the points of the backward orbit of `0` -/
lemma crit_pt {c : ℂ} {N : ℕ} {x : ℂ} (h : deriv (f c)^[N] x = 0) : ∃ j < N, (f c)^[j] x = 0 := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    have h1 : HasDerivAt (f c)^[N + 1] (2 * (f c)^[N] x * deriv (f c)^[N] x) x := by
      rw [Function.iterate_succ']
      exact (f_deriv c _).comp x (((f_diff c).iterate N) x).hasDerivAt
    rw [h1.deriv] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact ⟨N, by omega, by simpa using h2⟩
    · obtain ⟨j, hj, h3⟩ := ih h2; exact ⟨j, by omega, h3⟩

/-- the critical values of `F^l` are points `z_t`, `1 ≤ t ≤ ln` -/
lemma Rec.crit_val {R : Rec} {v : ℂ} {l : ℕ} {x : ℂ} (h : deriv (R.F v)^[l] x = 0) :
    ∃ t, 1 ≤ t ∧ t ≤ l * R.n ∧ (R.F v)^[l] x = R.z v t := by
  rw [F, ← Function.iterate_mul] at h
  obtain ⟨j, hj, h1⟩ := crit_pt h
  refine ⟨R.n * l - j, by omega, by rw [mul_comm]; omega, ?_⟩
  rw [F, ← Function.iterate_mul, z, ← h1, ← Function.iterate_add_apply]; congr 1; omega

lemma ulim {ι : Type*} (U : Ultrafilter ι) {x : ι → ℂ} {B : ℝ} (h : ∀ᶠ i in U, ‖x i‖ ≤ B) :
    ∃ a : ℂ, ‖a‖ ≤ B ∧ Tendsto x U (𝓝 a) := by
  obtain ⟨a, ha, h1⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map x) (by
    rw [le_principal_iff]
    change ∀ᶠ i in (U : Filter ι), x i ∈ closedBall 0 B
    filter_upwards [h] with i hi using by simpa using hi)
  exact ⟨a, by simpa using ha, h1⟩

lemma div_ratio {ι : Type*} {L : Filter ι} {m : ι → ℕ} (hm : Tendsto m L atTop) {k : ℕ}
    (hk : 0 < k) : Tendsto (fun i => ((m i / k : ℕ) : ℝ) / m i) L (𝓝 (1 / k)) :=
  by
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have h1 :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / k) (by positivity)).comp hmr
  refine h1.congr fun i => ?_
  simp only [Function.comp]
  rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}
/-- The critical values in the proof of Lemma 20.4, `s ≤ s_*`. -/
lemma cvA (H : Fam S r) (U : Ultrafilter ι) (hL : Lg S U) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {η ρ s : ι → ℝ}
    {v τ : ι → ℂ} {t : ι → ℕ} (hη : ∀ᶠ i in U, η i ≤ 1) (hOn : ∀ᶠ i in U, On (S i) (η i) (ρ i)
        (v i) (τ i))
    (hs : ∀ᶠ i in U, (ls (S i).q : ℝ) ≤ s i ∧ s i ≤ (1 - ε / 2) * (S i).q)
    (ht : ∀ᶠ i in U, t i ≤ ll (S i).q * (S i).n)
    (hPQ : Tendsto (fun i => ‖(S i).z (v i) (t i) + (S i).w (v i) (s i)‖ / ‖(S i).comp.e ⌊s i⌋₊ (v
        i)‖) U (𝓝 0)) :
    False := by
  have hk := hL.k_top H
  have hbas := On.basic H hL
  have hπ := Real.pi_pos
  obtain ⟨hmt, hmv, hw⟩ := pkgA H hL h0 h1 hη hOn hs
  set m : ι → ℕ := fun i => ⌊s i⌋₊ with hm
  have hM : π * (2 - ε / 4) < 2 * π := by nlinarith
  obtain ⟨a, ha1, ha⟩ := ulim U hmv
  have ha2 : ‖a‖ < 2 * π := ha1.trans_lt hM
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hmt
  have hfl : ∀ᶠ i in U, (m i : ℝ) ≤ s i ∧ s i < m i + 1 ∧ (4 : ℝ) ≤ m i := by
    filter_upwards [hs, hmr.eventually_ge_atTop 4] with i a1 a2
    exact ⟨Nat.floor_le ((Nat.cast_nonneg _).trans a1.1), Nat.lt_floor_add_one _, a2⟩
  have hdiv : ∀ i, ((m i / 4 : ℕ) : ℝ) ≤ m i / 4 := fun i => by exact_mod_cast Nat.cast_div_le
  -- the points `w(s - ν)`
  have hrange : ∀ᶠ i in U, ∀ ν : ℕ, ν ≤ m i / 4 + 1 → s i / 2 ≤ s i - ν ∧ s i - ν ≤ 2 * s i ∧
      s i - ν ≤ (1 - ε / 4) * (S i).q := by
    filter_upwards [hfl, hs] with i a1 a2 ν hν
    have b1 : (ν : ℝ) ≤ m i / 4 + 1 := by
      have : (ν : ℝ) ≤ ((m i / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hν
      linarith [hdiv i]
    have b2 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have b3 : (0 : ℝ) ≤ (S i).q := Nat.cast_nonneg _
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [a2.2]
  obtain ⟨C, hC, hCb⟩ := pos_bdd (σ₀ := 1 / 2) (σ₁ := 3) (by norm_num) hM
  have hQ' : ∀ᶠ i in U, ∀ ν : ℕ, ν ≤ m i / 4 + 1 → ‖pos (S i).comp (m i) (v i) ((S i).w (v i)
      (s i - ν))‖ ≤ C + 1 := by
    refine ev_all' fun ν M hM' hν => ?_
    obtain ⟨-, -, hw'⟩ := pkgA H (hL.mono hM') h0 h1 (hη.filter_mono hM') (hOn.filter_mono hM')
        (hs.filter_mono hM')
    obtain ⟨b1, -, b3⟩ := hw' (fun i => s i - ν i) (by
      filter_upwards [hrange.filter_mono hM', hν] with i a1 a2 using a1 _ a2)
    filter_upwards [b1, Metric.tendsto_nhds.1 b3 1 one_pos] with i a1 a2
    rw [dist_zero_right] at a2
    have := norm_le_norm_add_norm_sub' (pos (S i).comp (m i) (v i) ((S i).w (v i) (s i - ν i)))
      (posW ((s i - ν i) / m i) (m i * v i))
    have b4 := (hCb _ a1).1
    simp only at b4
    linarith
  obtain ⟨-, hGs, -⟩ := hw s (by
    filter_upwards [hrange] with i a1; simpa using a1 0 (by omega))
  have hit : ∀ᶠ i in U, ∀ ν : ℕ, ((S i).F (v i))^[ν] ((S i).w (v i) (s i)) = (S i).w (v i)
      (s i - ν) := by
    filter_upwards [hGs, hbas, hOn, hη] with i a1 a2 a3 a4 ν
    exact Rec.F_iter_w (a2 _ _ _ _ a4 a3).2.2.2.2.2.2 (H.hn i) a1 ν
  have hΛ : Tendsto (fun i => ((m i / 4 : ℕ) : ℝ) / m i) U (𝓝 (1 / 4)) := by
    simpa using div_ratio hmt (k := 4) (by norm_num)
  have hvr : ∀ᶠ i in U, ‖v i‖ < r := by
    filter_upwards [hbas, hOn, hη] with i a2 a3 a4 using (a2 _ _ _ _ a4 a3).2.2.2.2.2.1
  have T1 := cv_core H U hL (m := m) (Λ := fun i => m i / 4) (t := t) (v := v) (P :=
      fun i => (S i).z (v i) (t i))
    (Q := fun i => (S i).w (v i) (s i)) (a := a) (lam := 1 / 4) (R := C + 1) hmt ha ha2 (by
        norm_num)
    (by nlinarith [norm_nonneg a]) hΛ hvr (On.lv H hL hη hOn) (ht.mono fun i h => ⟨rfl, h⟩) (by
      filter_upwards [hQ', hit] with i a1 a2 ν hν
      rw [a2]; exact a1 ν hν) hPQ
  -- the direct limit
  obtain ⟨-, -, b3⟩ := hw (fun i => s i - ((m i / 4 + 1 : ℕ) : ℝ)) (by
      filter_upwards [hrange] with i a1 using a1 _ le_rfl)
  have hinv : Tendsto (fun i => 1 / (m i : ℝ)) U (𝓝 0) := hmr.const_div_atTop 1
  have hsm : Tendsto (fun i => s i / m i) U (𝓝 1) := by
    have h2 : Tendsto (fun i => 1 + 1 / (m i : ℝ)) U (𝓝 1) := by simpa using hinv.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [hfl] with i a1; rw [le_div_iff₀ (by linarith)]; linarith
    · filter_upwards [hfl] with i a1
      have : (0 : ℝ) < m i := by linarith
      rw [div_le_iff₀ this]; field_simp; linarith
  have hσ : Tendsto (fun i => (s i - ((m i / 4 + 1 : ℕ) : ℝ)) / m i) U (𝓝 (3 / 4)) := by
    have := hsm.sub (hΛ.add hinv)
    rw [show (1 : ℝ) - (1 / 4 + 0) = 3 / 4 by norm_num] at this
    refine this.congr fun i => ?_
    push_cast; ring
  have hσa : (3 / 4 : ℝ) * ‖a‖ < 2 * π := by nlinarith [norm_nonneg a]
  have hW := (posW_cont (t := ((3 / 4 : ℝ), a)) (by norm_num) ha2 hσa).tendsto.comp
      (hσ.prodMk_nhds ha)
  have hX := b3.add hW
  rw [zero_add] at hX
  have hX' : Tendsto (fun i => pos (S i).comp (m i) (v i) ((S i).w (v i) (s i - ((m i / 4 + 1 : ℕ)
      : ℝ)))) U
      (𝓝 (posW (3 / 4) a)) := by
    refine hX.congr fun i => ?_
    simp only [Function.comp]
    exact sub_add_cancel _ _
  have hε' : ∀ᶠ i in U, ‖(m i : ℂ) * v i‖ ≤ 2 * π - π * ε / 4 := hmv.mono fun i h => h.trans (by
      linarith)
  have hsmall : π * ε / 4 < 2 * π := by nlinarith
  have T2 := seq_dF H hk (by positivity) hsmall hmt hε'
    (hQ'.mono fun i h => h _ le_rfl)
  have T3 : Tendsto (fun i => kap (m i * v i) * exp (2 * π * I
      * pos (S i).comp (m i) (v i) ((S i).w (v i) (s i - ((m i / 4 + 1 : ℕ) : ℝ))))) U
      (𝓝 (kap a * exp (2 * π * I * posW (3 / 4) a))) :=
    (kap_tendsto ha2 ha).mul ((Complex.continuous_exp.tendsto _).comp (hX'.const_mul _))
  have T4 := T2.add T3
  rw [zero_add, kap_exp (by norm_num) ha2 hσa] at T4
  refine lim_ne_A ha2 (tendsto_nhds_unique (T4.congr' ?_) T1)
  filter_upwards [hit, seq_e H hk (by positivity) hsmall hmt hε'] with i a1 a2
  rw [a1, ch_pos a2.2, sub_add_cancel]; rfl
/-- The critical values in the proof of Lemma 20.4, `s > s_*`. -/
lemma cvB (H : Fam S r) (U : Ultrafilter ι) (hL : Lg S U) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in U, C203 (S i) ε C) {η ρ s : ι → ℝ}
    {v τ : ι → ℂ} {t : ι → ℕ} (hη : ∀ᶠ i in U, η i ≤ 1 / 1000) (hη0 : Tendsto η U (𝓝 0))
    (hOn : ∀ᶠ i in U, On (S i) (η i) (ρ i) (v i) (τ i))
    (hs : ∀ᶠ i in U, (1 - ε / 2) * (S i).q < s i ∧ s i ≤ (S i).q - ρ i)
    (ht : ∀ᶠ i in U, t i ≤ ll (S i).q * (S i).n)
    (hPQ : Tendsto (fun i => ‖(S i).z (v i) (t i) + (S i).w (v i) (s i)‖
      / ‖(S i).comp.e ⌈(S i).q - s i⌉₊ (v i)‖) U (𝓝 0)) : False := by
  have hk := hL.k_top H
  have hbas := On.basic H hL
  have hπ := Real.pi_gt_three
  have hη1 : ∀ᶠ i in U, η i ≤ 1 := hη.mono fun i h => h.trans (by norm_num)
  obtain ⟨hmt, hmv, hw⟩ := pkgB H hL h0 h1 h203 hη hOn hs
  set m : ι → ℕ := fun i => ⌈(S i).q - s i⌉₊ with hm
  obtain ⟨a, ha1, ha⟩ := ulim U hmv
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hmt
  have hρ0 : ∀ᶠ i in U, 0 < ρ i := by
    filter_upwards [hbas, hOn, hη1] with i a2 a3 a4 using (a2 _ _ _ _ a4 a3).1
  -- `s = q - m + x`, `x ∈ [0,1)`
  have hfl : ∀ᶠ i in U, (S i).q - s i ≤ m i ∧ (m i : ℝ) < (S i).q - s i + 1 ∧ (4 : ℝ)
      ≤ m i ∧ ρ i ≤ m i := by
    filter_upwards [hs, hmr.eventually_ge_atTop 4, hρ0] with i a1 a2 a3
    have b1 : (S i).q - s i ≤ m i := Nat.le_ceil _
    exact ⟨b1, Nat.ceil_lt_add_one (by linarith [a1.2]), a2, by linarith [a1.2]⟩
  set x : ι → ℝ := fun i => s i - (S i).q + m i with hx
  have hdiv : ∀ i, ((m i / 2 : ℕ) : ℝ) ≤ m i / 2 := fun i => by exact_mod_cast Nat.cast_div_le
  have hrange : ∀ᶠ i in U, ∀ ν : ℕ, ν ≤ m i / 2 + 1 → x i ∈ Icc (0 : ℝ) 1 ∧ ρ i / 2 ≤ ((m i + ν :
      ℕ) : ℝ) ∧
      ((m i + ν : ℕ) : ℝ) ≤ ε * (S i).q ∧ 1 / 3 * (m i : ℝ) ≤ ((m i + ν : ℕ) : ℝ) ∧
      ((m i + ν : ℕ) : ℝ) ≤ 3 * m i := by
    filter_upwards [hfl, hs, hρ0, (hL.qr.const_mul_atTop h0).eventually_ge_atTop 20]
        with i a1 a2 a3 a4 ν hν
    have b1 : (ν : ℝ) ≤ m i / 2 + 1 := by
      have : (ν : ℝ) ≤ ((m i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hν
      linarith [hdiv i]
    have b2 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    push_cast
    refine ⟨⟨by simp only [hx]; linarith, by simp only [hx]; linarith⟩, by linarith, ?_,
        by linarith, by linarith⟩
    linarith [a2.1]
  have hpt : ∀ i (ν : ℕ), s i - ν = (S i).q - ((m i + ν : ℕ) : ℝ) + x i := fun i ν => by
    simp only [hx]; push_cast; ring
  obtain ⟨C', hC', hCb⟩ := pos_bdd (σ₀ := 1 / 3) (σ₁ := 3) (M := 1) (by norm_num) (by linarith)
  have hQ' : ∀ᶠ i in U, ∀ ν : ℕ, ν ≤ m i / 2 + 1 →
      ‖pos (S i).comp (m i) (v i) ((S i).w (v i) (s i - ν))‖ ≤ C' + 2 := by
    refine ev_all' fun ν M hM' hν => ?_
    obtain ⟨-, -, hw'⟩ := pkgB H (hL.mono hM') h0 h1 (h203.filter_mono hM') (hη.filter_mono hM')
      (hOn.filter_mono hM') (hs.filter_mono hM')
    obtain ⟨-, -, b3, -, b5, b6, b7⟩ := hw' (fun i => m i + ν i) x (by
      filter_upwards [hrange.filter_mono hM', hν] with i a1 a2 using a1 _ a2)
    filter_upwards [b3, b5, Metric.tendsto_nhds.1 b6 1 one_pos, Metric.tendsto_nhds.1 b7 (1 / 2)
        (by norm_num)]
      with i a1 a2 a3 a4
    rw [dist_zero_right] at a4
    rw [dist_eq_norm] at a3
    rw [hpt]
    have b8 := (hCb _ a1).2
    simp only at b8
    set z := pos (S i).comp (m i + ν i) (v i) ((S i).w (v i) ((S i).q - ((m i + ν i : ℕ) : ℝ)
        + x i))
    set e := (S i).comp.e (m i + ν i) (v i) / (S i).comp.e (m i) (v i) with he
    have b9 : ‖e‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' e 1; rw [norm_one] at this; linarith
    have b10 : ‖e * z‖ ≤ 1 / 2 := by
      rw [norm_mul]; nlinarith [norm_nonneg z, a2.1, norm_nonneg e]
    have e1 : ∀ p u y : ℂ, p = (p - u - y) + u + y := fun p u y => by ring
    rw [e1 (pos (S i).comp (m i) (v i) _) (posU (((m i + ν i : ℕ) : ℝ) / m i) (m i * v i)) (e * z)]
    refine norm_add₃_le.trans ?_
    have a4' := a4.le
    simp only [hm] at a4' b8 ⊢
    linarith
  have hGs : ∀ᶠ i in U, (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * s i)) := by
    obtain ⟨-, -, -, b4, -⟩ := hw m x (by filter_upwards [hrange] with i a1; simpa using a1 0 (by
        omega))
    refine b4.mono fun i h => ?_
    have := hpt i 0
    simp only [Nat.cast_zero, sub_zero, add_zero] at this
    rwa [this]
  have hit : ∀ᶠ i in U, ∀ ν : ℕ, ((S i).F (v i))^[ν] ((S i).w (v i) (s i)) = (S i).w (v i)
      (s i - ν) := by
    filter_upwards [hGs, hbas, hOn, hη1] with i a1 a2 a3 a4 ν
    exact Rec.F_iter_w (a2 _ _ _ _ a4 a3).2.2.2.2.2.2 (H.hn i) a1 ν
  have hΛ : Tendsto (fun i => ((m i / 2 : ℕ) : ℝ) / m i) U (𝓝 (1 / 2)) := by
    simpa using div_ratio hmt (k := 2) (by norm_num)
  have hvr : ∀ᶠ i in U, ‖v i‖ < r := by
    filter_upwards [hbas, hOn, hη1] with i a2 a3 a4 using (a2 _ _ _ _ a4 a3).2.2.2.2.2.1
  have T1 := cv_core H U hL (m := m) (Λ := fun i => m i / 2) (t := t) (v := v) (P :=
      fun i => (S i).z (v i) (t i))
    (Q := fun i => (S i).w (v i) (s i)) (a := a) (lam := 1 / 2) (R := C' + 2) hmt ha (by linarith)
        (by norm_num)
    (by nlinarith [norm_nonneg a]) hΛ hvr (On.lv H hL hη1 hOn) (ht.mono fun i h => ⟨rfl, h⟩) (by
      filter_upwards [hQ', hit] with i a1 a2 ν hν
      rw [a2]; exact a1 ν hν) hPQ
  -- the direct limit, in the chart at the turn `y = m + Λ + 1`
  set y : ι → ℕ := fun i => m i + (m i / 2 + 1) with hy
  obtain ⟨hyt, hyv, -, -, hpy, -, -⟩ := hw y x (by
    filter_upwards [hrange] with i a1 using a1 _ le_rfl)
  have hinv : Tendsto (fun i => 1 / (m i : ℝ)) U (𝓝 0) := hmr.const_div_atTop 1
  have hym : Tendsto (fun i => (y i : ℝ) / m i) U (𝓝 (3 / 2)) := by
    have := (hΛ.add hinv).const_add 1
    rw [show (1 : ℝ) + (1 / 2 + 0) = 3 / 2 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [hmr.eventually_gt_atTop 0] with i a1
    simp only [hy]; push_cast; field_simp
  have hmne : ∀ᶠ i in U, (m i : ℂ) ≠ 0 := (hmt.eventually_gt_atTop 0).mono fun i h => by
      exact_mod_cast h.ne'
  have hyva : Tendsto (fun i => (y i : ℂ) * v i) U (𝓝 ((3 / 2 : ℝ) * a)) := by
    have := ((Complex.continuous_ofReal.tendsto (3 / 2)).comp hym).mul ha
    refine this.congr' ?_
    filter_upwards [hmne] with i a1
    change ((((y i : ℝ) / (m i : ℝ) : ℝ)) : ℂ) * ((m i : ℂ) * v i) = _
    push_cast; field_simp
  have hp0 : Tendsto (fun i => pos (S i).comp (y i) (v i) ((S i).w (v i) ((S i).q - y i + x i)))
      U (𝓝 0) := by
    have h2 : Tendsto (fun i => |η i| + |C| * ((ls (S i).q : ℝ) / ρ i)) U (𝓝 0) := by
      have h3 : Tendsto (fun i => (ls (S i).q : ℝ) / ρ i) U (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hL.rpow_small (show (1 / 25 : ℝ) < 3 / 20 by norm_num) (half_pos hδ), hOn,
            hρ0]
          with i a1 a2 a3
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ a3]
        have := ls_le (S i).q
        nlinarith [a2.lo]
      simpa using hη0.abs.add (h3.const_mul |C|)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hpy, hfl, hρ0] with i a1 a2 a3
    have b1 : ρ i ≤ y i := a2.2.2.2.trans (by exact_mod_cast Nat.le_add_right _ _)
    refine a1.2.trans ?_
    have b2 : (0 : ℝ) < y i := a3.trans_le b1
    have b3 : η i * ρ i + C * ls (S i).q ≤ (|η i| + |C| * ((ls (S i).q : ℝ) / ρ i)) * ρ i := by
      rw [add_mul, mul_assoc |C|, div_mul_cancel₀ _ a3.ne']
      gcongr <;> exact le_abs_self _
    have b4 : 0 ≤ |η i| + |C| * ((ls (S i).q : ℝ) / ρ i) := by positivity
    rw [div_le_iff₀ (by positivity)]
    refine b3.trans (mul_le_mul_of_nonneg_left ?_ b4)
    nlinarith
  have h32 : ‖((3 / 2 : ℝ) * a : ℂ)‖ < 2 * π := by
    rw [norm_mul, Complex.norm_real]; norm_num; linarith
  have hyv' : ∀ᶠ i in U, ‖(y i : ℂ) * v i‖ ≤ 2 * π - 1 := hyv.mono fun i h => h.trans (by linarith)
  have T2 := seq_dF H hk one_pos (by linarith) hyt hyv' (hpy.mono fun i h => h.1)
  have T3 : Tendsto (fun i => kap (y i * v i) * exp (2 * π * I
      * pos (S i).comp (y i) (v i) ((S i).w (v i) ((S i).q - y i + x i)))) U (𝓝 (kap ((3 / 2 : ℝ)
          * a))) := by
    have := (kap_tendsto h32 hyva).mul ((Complex.continuous_exp.tendsto _).comp (hp0.const_mul (2
        * π * I)))
    simpa [Function.comp] using this
  have T4 := T2.add T3
  rw [zero_add] at T4
  have T5 := ((Complex.continuous_ofReal.tendsto (3 / 2)).comp hym).mul T1
  refine lim_ne_B (ha1.trans (by norm_num)) (tendsto_nhds_unique (T4.congr' ?_) T5)
  filter_upwards [hit, seq_e H hk one_pos (by linarith) hyt hyv', hmne] with i a1 a2 a3
  rw [a1, ch_pos a2.2, sub_add_cancel, hpt]
  simp only [Function.comp, hy]
  change _ = _ * (_ * (deriv ((S i).comp.F (v i)) _ - 1))
  push_cast; field_simp

end

end MLC.SibP

/-! ### part K5 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι X : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- a uniform statement from ultrafilters -/
lemma by_ultra [Nonempty X] {Q P : ι → X → Prop}
    (h :
      ∀ U : Ultrafilter ι,
        (U : Filter ι) ≤ L → ∀ x : ι → X, (∀ᶠ i in U, Q i (x i)) → ∀ᶠ i in U, P i (x i)) :
    ∀ᶠ i in L, ∀ x, Q i x → P i x :=
  by
  refine ev_all fun x => ?_
  rw [Filter.Eventually, mem_iff_ultrafilter]
  intro U hU
  rcases U.em (fun i => Q i (x i)) with h1 | h1
  · exact (h U hU x h1).mono fun i hi _ => hi
  · exact h1.mono fun i hi h2 => absurd h2 hi

/-- a constant from ultrafilters: the constant is `1/(N+1)` -/
lemma by_ultraN [Nonempty X] {Q P : ℕ → ι → X → Prop}
    (h :
      ∀ U : Ultrafilter (ℕ × ι),
        Tendsto Prod.fst (U : Filter (ℕ × ι)) atTop →
          Tendsto Prod.snd (U : Filter (ℕ × ι)) L →
            ∀ x : ℕ × ι → X, (∀ᶠ i in U, Q i.1 i.2 (x i)) → ∀ᶠ i in U, P i.1 i.2 (x i)) :
    ∃ N, ∀ᶠ i in L, ∀ x, Q N i x → P N i x :=
  by
  have h1 : ∀ᶠ i in (atTop : Filter ℕ) ×ˢ L, ∀ x, Q i.1 i.2 x → P i.1 i.2 x :=
    by_ultra (Q := fun i : ℕ × ι => Q i.1 i.2) (P := fun i : ℕ × ι => P i.1 i.2)
      fun U hU x hx => h U (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU) x hx
  exact h1.curry.exists

lemma inv_top {κ : Type*} {M : Filter κ} {g : κ → ℕ} (hg : Tendsto g M atTop) :
    Tendsto (fun i => 1 / ((g i : ℝ) + 1)) M (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp hg

lemma pos_sub_ratio {c : Comp} {m : ℕ} {v z w y : ℂ} :
    ‖z + w‖ / ‖c.e m v‖ ≤ ‖z + y‖ / ‖c.e m v‖ + ‖pos c m v y - pos c m v w‖ := by
  rw [pos, pos, ← sub_div, norm_div, ← add_div]
  gcongr
  calc ‖z + w‖ = ‖(z + y) - (y - c.u m v - (w - c.u m v))‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _

/-- (20.3) at the points `w(q - y + r)` with `η → 0`: the positions tend to `0`. -/
lemma pkgB0 (hL : Lg S L) {C : ℝ} {η ρ : ι → ℝ} {v τ z : ι → ℂ} {y : ι → ℕ}
    (hη0 : Tendsto η L (𝓝 0)) (hOn : ∀ᶠ i in L, On (S i) (η i) (ρ i) (v i) (τ i))
    (hρ0 : ∀ᶠ i in L, 0 < ρ i) (hy : ∀ᶠ i in L, ρ i / 2 ≤ y i)
    (hp :
      ∀ᶠ i in L,
        ‖pos (S i).comp (y i) (v i) (z i)‖ ≤ (η i * ρ i + C * ls (S i).q) / (π * y i)) :
    Tendsto (fun i => pos (S i).comp (y i) (v i) (z i)) L (𝓝 0) :=
  by
  have hπ := Real.pi_gt_three
  have h2 : Tendsto (fun i => |η i| + |C| * ((ls (S i).q : ℝ) / ρ i)) L (𝓝 0) :=
    by
    have h3 : Tendsto (fun i => (ls (S i).q : ℝ) / ρ i) L (𝓝 0) :=
      by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hL.rpow_small (show (1 / 25 : ℝ) < 3 / 20 by norm_num) (half_pos hδ),
        hOn, hρ0] with i a1 a2 a3
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ a3]
      have := ls_le (S i).q
      nlinarith [a2.lo]
    simpa using hη0.abs.add (h3.const_mul |C|)
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hp, hy, hρ0] with i a1 a2 a3
  refine a1.trans ?_
  have b2 : (0 : ℝ) < y i := by linarith
  have b3 : η i * ρ i + C * ls (S i).q ≤ (|η i| + |C| * ((ls (S i).q : ℝ) / ρ i)) * ρ i :=
    by
    rw [add_mul, mul_assoc |C|, div_mul_cancel₀ _ a3.ne']
    gcongr <;> exact le_abs_self _
  have b4 : 0 ≤ |η i| + |C| * ((ls (S i).q : ℝ) / ρ i) := by positivity
  rw [div_le_iff₀ (by positivity)]
  refine b3.trans (mul_le_mul_of_nonneg_left ?_ b4)
  nlinarith

/-- `s` lies in an interval `I` of Lemma 20.4 with the left end `a` -/
def Pair (q : ℕ) (ε δ ρ a s : ℝ) : Prop :=
  (ls q : ℝ) ≤ a ∧
    a ≤ s ∧
      s ≤ q - ρ ∧
        ((a ≤ (1 - ε / 2) * q ∧ s ≤ (1 + δ) * a ∧ s ≤ (1 - ε / 4) * q) ∨
          ((1 - ε / 2) * q < a ∧ q - a ≤ (1 + δ) * (q - s)))

private lemma Pair.first_range {q : ℕ} {ε δ ρ a s : ℝ} (h : Pair q ε δ ρ a s)
    (ha : a ≤ (1 - ε / 2) * q) :
    (ls q : ℝ) ≤ a ∧ a ≤ s ∧ s ≤ (1 + δ) * a ∧ s ≤ (1 - ε / 4) * q := by
  rcases h.2.2.2 with hr | hr
  · exact ⟨h.1, h.2.1, hr.2.1, hr.2.2⟩
  · exact (not_lt_of_ge ha hr.1).elim

private lemma Pair.second_range {q : ℕ} {ε δ ρ a s : ℝ} (h : Pair q ε δ ρ a s)
    (ha : (1 - ε / 2) * q < a) :
    a ≤ s ∧ s ≤ q - ρ ∧ q - a ≤ (1 + δ) * (q - s) := by
  rcases h.2.2.2 with hr | hr
  · exact (not_lt_of_ge hr.1 ha).elim
  · exact ⟨h.2.1, h.2.2.1, hr.2⟩

private lemma floor_ratios_tendsto_one (U : Ultrafilter ι) {a s δ : ι → ℝ}
    (hfloor : Tendsto (fun i => ⌊a i⌋₊) U atTop) (ha0 : ∀ᶠ i in U, 0 ≤ a i)
    (hrs : ∀ᶠ i in U, a i ≤ s i ∧ s i ≤ (1 + δ i) * a i)
    (hδ0 : Tendsto δ U (𝓝 0)) :
    Tendsto (fun i => a i / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 1) ∧
      Tendsto (fun i => s i / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 1) := by
  have hmr : Tendsto (fun i => ((⌊a i⌋₊ : ℕ) : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp hfloor
  have hinv : Tendsto (fun i => 1 / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 0) := hmr.const_div_atTop 1
  have hr1 : Tendsto (fun i => a i / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 1) :=
    by
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun i => 1 + 1 / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 1) by
          simpa using hinv.const_add 1)
        ?_ ?_
    · filter_upwards [ha0, hmr.eventually_gt_atTop 0] with i a1 a2
      rw [le_div_iff₀ a2, one_mul]; exact Nat.floor_le a1
    · filter_upwards [ha0, hmr.eventually_gt_atTop 0] with i a1 a2
      rw [div_le_iff₀ a2]; have := Nat.lt_floor_add_one (a i); field_simp; linarith
  have hr2 : Tendsto (fun i => s i / ((⌊a i⌋₊ : ℕ) : ℝ)) U (𝓝 1) :=
    by
    have h2 : Tendsto (fun i => (1 + δ i) * (a i / ((⌊a i⌋₊ : ℕ) : ℝ))) U (𝓝 1) := by
      simpa using (hδ0.const_add 1).mul hr1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr1 h2 ?_ ?_
    · filter_upwards [hrs, hmr.eventually_gt_atTop 0] with i a1 a2
      gcongr; exact a1.1
    · filter_upwards [hrs, hmr.eventually_gt_atTop 0] with i a1 a2
      rw [mul_div_assoc']; gcongr; exact a1.2
  exact ⟨hr1, hr2⟩

private lemma ceil_ratio_tendsto_one (U : Ultrafilter ι) {m y : ι → ℕ} {δ b a t : ι → ℝ}
    (hmr : Tendsto (fun i => (m i : ℝ)) U atTop)
    (ht : ∀ᶠ i in U, a i ≤ t i ∧ b i - a i ≤ (1 + δ i) * (b i - t i))
    (hyb : ∀ᶠ i in U, b i - t i ≤ y i ∧ (y i : ℝ) < b i - t i + 1)
    (hmb : ∀ᶠ i in U, b i - a i ≤ m i ∧ (m i : ℝ) < b i - a i + 1)
    (hδ : ∀ᶠ i in U, 0 ≤ δ i ∧ δ i ≤ 1) (hδ0 : Tendsto δ U (𝓝 0)) :
    Tendsto (fun i => (y i : ℝ) / m i) U (𝓝 1) := by
  have hinv : Tendsto (fun i => 1 / (m i : ℝ)) U (𝓝 0) := hmr.const_div_atTop 1
  have h2 : Tendsto (fun i => 1 + 1 / (m i : ℝ)) U (𝓝 1) := by
    simpa using hinv.const_add 1
  have h3 : Tendsto (fun i => (1 - 1 / (m i : ℝ)) / (1 + δ i)) U (𝓝 1) :=
    by
    have := (hinv.const_sub 1).div (hδ0.const_add 1) (by norm_num)
    rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h2 ?_ ?_
  · filter_upwards [ht, hyb, hmb, hδ, hmr.eventually_gt_atTop 0] with i a1 a2 a3 a4
      a5
    have : 0 < 1 + δ i := by linarith [a4.1]
    rw [div_le_div_iff₀ this a5]
    field_simp
    nlinarith [a1.2, a2.1, a3.2]
  · filter_upwards [ht, hyb, hmb, hmr.eventually_gt_atTop 0] with i a1 a2 a3 a5
    rw [div_le_iff₀ a5]; field_simp
    linarith [a1.1, a2.2, a3.1]

/-- The position of `w(s)` in the chart at the turn of the left end, along a sequence. -/
lemma pair_lim (H : Fam S r) (U : Ultrafilter ι) (hL : Lg S U) {ε C : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 1000) (h203 : ∀ᶠ i in U, C203 (S i) ε C) {η δ ρ a s : ι → ℝ} {v τ : ι → ℂ}
    (hη : ∀ᶠ i in U, η i ≤ 1 / 1000) (hδ : ∀ᶠ i in U, 0 ≤ δ i ∧ δ i ≤ 1)
    (hOn : ∀ᶠ i in U, On (S i) (η i) (ρ i) (v i) (τ i))
    (hP : ∀ᶠ i in U, Pair (S i).q ε (δ i) (ρ i) (a i) (s i)) :
    Tendsto (fun i => mt (S i).q ε (a i)) U atTop ∧
      (∀ᶠ i in U, ‖((mt (S i).q ε (a i) : ℕ) : ℂ) * v i‖ ≤ 2 * π - π * ε / 4) ∧ (∃ R : ℝ,
            ∀ᶠ i in U, ‖pos (S i).comp (mt (S i).q ε (a i)) (v i) ((S i).w (v i) (s i))‖ ≤ R) ∧
          Tendsto (fun i =>
                ‖(S i).ze (v i) 0 (s i) + (S i).w (v i) (s i)‖ /
                  ‖(S i).comp.e (mt (S i).q ε (a i)) (v i)‖)
              U (𝓝 0) ∧
            (Tendsto η U (𝓝 0) → Tendsto δ U (𝓝 0) → Tendsto (fun i =>
                    pos (S i).comp (mt (S i).q ε (a i)) (v i) ((S i).w (v i) (s i)) -
                      pos (S i).comp (mt (S i).q ε (a i)) (v i) ((S i).w (v i) (a i)))
                  U (𝓝 0)) :=
  by
  have hπ := Real.pi_gt_three
  have hη1 : ∀ᶠ i in U, η i ≤ 1 := hη.mono fun i h => h.trans (by norm_num)
  have hbas := On.basic H hL
  have hρ0 : ∀ᶠ i in U, 0 < ρ i := by
    filter_upwards [hbas, hOn, hη1] with i a2 a3 a4 using (a2 _ _ _ _ a4 a3).1
  have hOn1 : ∀ᶠ i in U, On (S i) 1 (ρ i) (v i) (τ i) := by
    filter_upwards [hOn, hη1, hρ0] with i a1 a2 a3 using a1.mono a2 a3.le
  have hsmall : π * ε / 4 < 2 * π := by nlinarith
  have hM : π * (2 - ε / 4) = 2 * π - π * ε / 4 := by ring
  have hMlt : π * (2 - ε / 4) < 2 * π := by
    rw [hM]; have : 0 < π * ε / 4 := by positivity
    linarith
  have hs0 : ∀ᶠ i in U, 0 ≤ s i := hP.mono fun i h => (Nat.cast_nonneg _).trans (h.1.trans h.2.1)
  rcases U.em (fun i => a i ≤ (1 - ε / 2) * (S i).q) with hA | hB
  · -- the first range
    have hmt : ∀ᶠ i in U, mt (S i).q ε (a i) = ⌊a i⌋₊ := hA.mono fun i h => ite_eq_left h
    have hP' := (hP.and hA).mono fun i h => h.1.first_range h.2
    obtain ⟨c1, c2, c3⟩ :=
      pkgA H hL h0 (by linarith) hη1 hOn (hP'.and hA |>.mono fun i h => ⟨h.1.1, h.2⟩)
    have ha0 : ∀ᶠ i in U, 0 ≤ a i := hP'.mono fun i h => (Nat.cast_nonneg _).trans h.1
    have hrs : ∀ᶠ i in U, a i / 2 ≤ s i ∧ s i ≤ 2 * a i ∧ s i ≤ (1 - ε / 4) * (S i).q :=
      by
      filter_upwards [hP', hδ, ha0] with i a1 a2 a3
      exact ⟨by linarith [a1.2.1], by nlinarith [a1.2.2.1, a2.2], a1.2.2.2⟩
    have hra : ∀ᶠ i in U, a i / 2 ≤ a i ∧ a i ≤ 2 * a i ∧ a i ≤ (1 - ε / 4) * (S i).q :=
      by
      filter_upwards [hP', ha0] with i a1 a3
      exact ⟨by linarith, by linarith, by linarith [a1.2.1, a1.2.2.2]⟩
    obtain ⟨d1, -, d3⟩ := c3 s hrs
    obtain ⟨e1, -, e3⟩ := c3 a hra
    have hc1 : Tendsto (fun i => mt (S i).q ε (a i)) U atTop :=
      c1.congr' (hmt.mono fun i h => h.symm)
    have hc2 : ∀ᶠ i in U, ‖((mt (S i).q ε (a i) : ℕ) : ℂ) * v i‖ ≤ 2 * π - π * ε / 4 := by
      filter_upwards [c2, hmt] with i a1 a2; rw [a2, ← hM]; exact a1
    obtain ⟨C', hC', hCb⟩ := pos_bdd (σ₀ := 1 / 2) (σ₁ := 3) (by norm_num) hMlt
    have hbd : ∀ᶠ i in U,
        ‖pos (S i).comp (mt (S i).q ε (a i)) (v i) ((S i).w (v i) (s i))‖ ≤ C' + 1 :=
      by
      filter_upwards [d1, Metric.tendsto_nhds.1 d3 1 one_pos, hmt] with i a1 a2 a3
      rw [dist_zero_right] at a2
      rw [a3]
      have := norm_le_norm_add_norm_sub' (pos (S i).comp ⌊a i⌋₊ (v i) ((S i).w (v i) (s i)))
          (posW (s i / ⌊a i⌋₊) (⌊a i⌋₊ * v i))
      have b4 := (hCb _ a1).1
      simp only at b4
      linarith
    refine ⟨hc1, hc2, ⟨_, hbd⟩, ?_, fun hη0 hδ0 => ?_⟩
    · refine opp_small H hL (ε := π * ε / 4) (by positivity) hsmall le_rfl hc1 hOn1 hc2 hbd (c :=
          ε / 8) (by positivity) (by linarith) hs0 ?_
          (hP.mono fun i h => by linarith [h.2.2.1])
      filter_upwards [hP', hmt, ha0,
        (hL.qr.const_mul_atTop h0).eventually_ge_atTop 100] with i a1 a2 a3 a4
      rw [a2]
      have b1 : ((⌊a i⌋₊ : ℕ) : ℝ) ≤ (S i).q :=
        by
        refine (Nat.floor_le a3).trans (a1.2.1.trans (a1.2.2.2.trans ?_))
        have : (0 : ℝ) ≤ (S i).q := Nat.cast_nonneg _
        nlinarith
      nlinarith [a1.2.2.2]
    · obtain ⟨α, hα1, hα⟩ := ulim U c2
      obtain ⟨hr1, hr2⟩ :=
        floor_ratios_tendsto_one U c1 ha0 (hP'.mono fun i h => ⟨h.2.1, h.2.2.1⟩) hδ0
      have hα2 : ‖α‖ < 2 * π := hα1.trans_lt hMlt
      have hW := posW_cont (t := ((1 : ℝ), α)) one_pos hα2 (by simpa using hα2)
      have f1 := d3.add (hW.tendsto.comp (hr2.prodMk_nhds hα))
      have f2 := e3.add (hW.tendsto.comp (hr1.prodMk_nhds hα))
      have f3 := f1.sub f2
      rw [sub_self] at f3
      refine f3.congr' ?_
      filter_upwards [hmt] with i a1
      rw [a1]; simp only [Function.comp]; ring
  · -- the second range
    have hB' : ∀ᶠ i in U, (1 - ε / 2) * (S i).q < a i := hB.mono fun i h => not_le.1 h
    have hmt : ∀ᶠ i in U, mt (S i).q ε (a i) = ⌈(S i).q - a i⌉₊ :=
      hB.mono fun i h => ite_eq_right h
    have hP' := (hP.and hB').mono fun i h => h.1.second_range h.2
    obtain ⟨c1, c2, c3⟩ := pkgB H hL h0 h1 h203 hη hOn
        (hP'.and hB' |>.mono fun i h => ⟨h.2, by linarith [h.1.1, h.1.2.1]⟩)
    set m : ι → ℕ := fun i => ⌈(S i).q - a i⌉₊ with hm
    have hc1 : Tendsto (fun i => mt (S i).q ε (a i)) U atTop :=
      c1.congr' (hmt.mono fun i h => h.symm)
    have hc2 : ∀ᶠ i in U, ‖((mt (S i).q ε (a i) : ℕ) : ℂ) * v i‖ ≤ 2 * π - π * ε / 4 := by
      filter_upwards [c2, hmt] with i a1 a2; rw [a2]; refine a1.trans ?_; nlinarith
    have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) U atTop :=
      tendsto_natCast_atTop_atTop.comp c1
    have hmb : ∀ᶠ i in U, (S i).q - a i ≤ m i ∧ (m i : ℝ) < (S i).q - a i + 1 :=
      by
      filter_upwards [hP', hρ0] with i a1 a2
      exact
        ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith [a1.1, a1.2.1])⟩
          -- the general point
    have hgen : ∀ t : ι → ℝ, (∀ᶠ i in U,
            a i ≤ t i ∧ t i ≤ (S i).q - ρ i ∧ (S i).q - a i ≤ (1 + δ i) * ((S i).q - t i)) →
          (∃ R : ℝ, ∀ᶠ i in U, ‖pos (S i).comp (m i) (v i) ((S i).w (v i) (t i))‖ ≤ R) ∧
            (Tendsto η U (𝓝 0) →
              Tendsto δ U (𝓝 0) →
                Tendsto (fun i => pos (S i).comp (m i) (v i) ((S i).w (v i) (t i))) U
                  (𝓝 0)) :=
      by
      intro t ht
      set y : ι → ℕ := fun i => ⌈(S i).q - t i⌉₊ with hy
      set x : ι → ℝ := fun i => t i - (S i).q + y i with hx
      have hyb : ∀ᶠ i in U, (S i).q - t i ≤ y i ∧ (y i : ℝ) < (S i).q - t i + 1 :=
        by
        filter_upwards [ht, hρ0] with i a1 a2
        exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith [a1.2.1])⟩
      have hpt : ∀ i, (S i).q - (y i : ℝ) + x i = t i := fun i => by simp only [hx]; ring
      have hrange : ∀ᶠ i in U, x i ∈ Icc (0 : ℝ) 1 ∧ ρ i / 2 ≤ y i ∧
              (y i : ℝ) ≤ ε * (S i).q ∧ 1 / 3 * (m i : ℝ) ≤ y i ∧ (y i : ℝ) ≤ 3 * m i :=
        by
        filter_upwards [ht, hρ0, hyb, hmb, hB', hδ,
          (hL.qr.const_mul_atTop h0).eventually_ge_atTop 2,
          hmr.eventually_ge_atTop 100] with i a1 a2 a3 a4 a5 a6 a7 a8
        have b1 : 0 ≤ (S i).q - t i := by linarith [a1.2.1]
        have b2 : (S i).q - a i ≤ 2 * ((S i).q - t i) := by nlinarith [a1.2.2, a6.2]
        refine
          ⟨⟨by simp only [hx]; linarith [a3.1], by simp only [hx]; linarith [a3.2]⟩, by
            linarith [a1.2.1, a3.1], by linarith [a3.2, a1.1], by linarith [a3.1, a4.2], by
            linarith [a3.2, a4.1, a1.1]⟩
      obtain ⟨-, -, b3, -, b5, b6, b7⟩ := c3 y x hrange
      obtain ⟨C', hC', hCb⟩ :=
        pos_bdd (σ₀ := 1 / 3) (σ₁ := 3) (M := 1) (by norm_num) (by linarith)
      have e1 : ∀ p u y : ℂ, p = (p - u - y) + u + y := fun p u y => by ring
      constructor
      · refine ⟨C' + 2, ?_⟩
        filter_upwards [b3, b5, Metric.tendsto_nhds.1 b6 1 one_pos,
          Metric.tendsto_nhds.1 b7 (1 / 2) (by norm_num)] with i a1 a2 a3 a4
        rw [dist_zero_right] at a4
        rw [dist_eq_norm] at a3
        rw [hpt] at a2 a4
        have b8 := (hCb _ a1).2
        simp only at b8
        set z := pos (S i).comp (y i) (v i) ((S i).w (v i) (t i))
        set e := (S i).comp.e (y i) (v i) / (S i).comp.e (m i) (v i) with he
        have b9 : ‖e‖ ≤ 2 := by
          have := norm_le_norm_add_norm_sub' e 1; rw [norm_one] at this; linarith
        have b10 : ‖e * z‖ ≤ 1 / 2 := by
          rw [norm_mul]
          nlinarith [norm_nonneg z, a2.1, norm_nonneg e]
        rw [e1 (pos (S i).comp (m i) (v i) _) (posU ((y i : ℝ) / m i) (m i * v i)) (e * z)]
        refine norm_add₃_le.trans ?_
        have a4' := a4.le
        linarith
      · intro hη0 hδ0
        have g3 :=
          pkgB0 hL (z := fun i => (S i).w (v i) ((S i).q - y i + x i)) hη0 hOn hρ0
            (hrange.mono fun i h => h.2.1) (b5.mono fun i h => h.2)
        obtain ⟨α, hα1, hα⟩ := ulim U c2
        have hα2 : ‖α‖ < 2 * π := by linarith
        have hW := posU_cont (t := ((1 : ℝ), α)) one_pos hα2 (by simpa using hα2)
        have hr := ceil_ratio_tendsto_one U hmr
          (ht.mono fun i h => ⟨h.1, h.2.2⟩) hyb hmb hδ hδ0
        have g4 := (b7.add (hW.tendsto.comp (hr.prodMk_nhds hα))).add (b6.mul g3)
        rw [posU_one, mul_zero, add_zero, add_zero] at g4
        refine g4.congr fun i => ?_
        rw [hpt]; simp only [Function.comp]; ring
    obtain ⟨⟨R, g1⟩, g2⟩ := hgen s hP'
    have hbd :
      ∀ᶠ i in U, ‖pos (S i).comp (mt (S i).q ε (a i)) (v i) ((S i).w (v i) (s i))‖ ≤ R := by
      filter_upwards [g1, hmt] with i a1 a2; rw [a2]; exact a1
    refine ⟨hc1, hc2, ⟨_, hbd⟩, ?_, fun hη0 hδ0 => ?_⟩
    · refine
        opp_small H hL (ε := π * ε / 4) (by positivity) hsmall le_rfl hc1 hOn1 hc2 hbd (c :=
          1 / 4) (by positivity) (by norm_num) hs0 ?_
          (hP.mono fun i h => by linarith [h.2.2.1])
      filter_upwards [hP', hmt, hmb, hmr.eventually_ge_atTop 100, hδ, hρ0] with i a1 a2 a3
        a4 a5 a6
      rw [a2]
      have b1 : 0 ≤ (S i).q - s i := by linarith [a1.2.1]
      have b2 : (S i).q - a i ≤ 2 * ((S i).q - s i) := by nlinarith [a1.2.2, a5.2]
      simp only [hm] at a3 a4 ⊢
      linarith [a3.2]
    · have f := (g2 hη0 hδ0).sub ((hgen a (by
                  filter_upwards [hP', hρ0, hδ] with i a1 a2 a3
                  exact ⟨le_rfl, a1.1.trans a1.2.1, by nlinarith [a1.1, a1.2.1, a3.1]⟩)).2
            hη0 hδ0)
      rw [sub_self] at f
      refine f.congr' ?_
      filter_upwards [hmt] with i a1
      rw [a1]

end

end MLC.SibP

/-! ### part K6 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-! ## The cover of `[l_*, q - ρ]` -/

/-- a chain of `N` steps in the relation `G` from `a` to `b` -/
def Reach (G : ℝ → ℝ → Prop) (N : ℕ) (a b : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, x 0 = a ∧ x N = b ∧ ∀ j < N, G (x j) (x (j + 1))

lemma Reach.trans {G : ℝ → ℝ → Prop} {M N : ℕ} {a b c : ℝ} (h1 : Reach G M a b)
    (h2 : Reach G N b c) : Reach G (M + N) a c :=
  by
  obtain ⟨x, x0, x1, x2⟩ := h1
  obtain ⟨y, y0, y1, y2⟩ := h2
  refine ⟨fun j => if j < M then x j else y (j - M), ?_, ?_, fun j hj => ?_⟩
  · by_cases h : 0 < M
    · simp [h, x0]
    · obtain rfl : M = 0 := by omega
      simp [y0, ← x1, x0]
  · simp [y1]
  · change
      G (if j < M then x j else y (j - M)) (if j + 1 < M then x (j + 1) else y (j + 1 - M))
    by_cases h : j + 1 < M
    · rw [ite_eq_left h, ite_eq_left (by omega)]; exact x2 j (by omega)
    · by_cases h' : j < M
      · have e : j + 1 = M := by omega
        have := x2 j h'
        rw [ite_eq_right h, ite_eq_left h', e, Nat.sub_self, y0]
        rwa [e, x1] at this
      · rw [ite_eq_right h, ite_eq_right h', show j + 1 - M = j - M + 1 by omega]
        exact y2 _ (by omega)

lemma Reach.mono {G G' : ℝ → ℝ → Prop} {N : ℕ} {a b : ℝ} (h : Reach G N a b)
    (hG : ∀ x y, G x y → G' x y) : Reach G' N a b := by
  obtain ⟨x, h0, h1, h2⟩ := h; exact ⟨x, h0, h1, fun j hj => hG _ _ (h2 j hj)⟩

/-- the points `a(1+δ)^ν` -/
lemma reach_geom {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ N : ℕ,
      (N : ℝ) ≤ 1 + Real.log (b / a) / Real.log (1 + δ) ∧
        Reach (fun x y => a ≤ x ∧ x ≤ y ∧ y ≤ b ∧ y ≤ (1 + δ) * x) N a b :=
  by
  have h1 : 1 < 1 + δ := by linarith
  have hl : 0 < Real.log (1 + δ) := Real.log_pos h1
  have hb : 0 < b := ha.trans_le hab
  have h2 : 0 ≤ Real.log (b / a) := Real.log_nonneg (by rwa [one_le_div ha])
  have hN := Nat.le_ceil (Real.log (b / a) / Real.log (1 + δ))
  have hN' :=
    Nat.ceil_lt_add_one (show 0 ≤ Real.log (b / a) / Real.log (1 + δ) by positivity)
  set N := ⌈Real.log (b / a) / Real.log (1 + δ)⌉₊
  have h3 : b ≤ a * (1 + δ) ^ N :=
    by
    rw [div_le_iff₀ hl, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity),
      div_le_iff₀ ha] at hN
    linarith
  refine
    ⟨N, by linarith, fun j => min (a * (1 + δ) ^ j) b, by simpa using hab, by
      simpa using h3, fun j _ => ?_⟩
  have h4 : a ≤ a * (1 + δ) ^ j := le_mul_of_one_le_right ha.le (one_le_pow₀ h1.le)
  have h5 : a * (1 + δ) ^ j ≤ a * (1 + δ) ^ (j + 1) := by gcongr; exacts [h1.le, by omega]
  refine ⟨le_min h4 hab, min_le_min_right _ h5, min_le_right _ _, ?_⟩
  change min (a * (1 + δ) ^ (j + 1)) b ≤ (1 + δ) * min (a * (1 + δ) ^ j) b
  rcases min_cases (a * (1 + δ) ^ j) b with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact (min_le_left _ _).trans (le_of_eq (by ring))
  · exact (min_le_right _ _).trans (by nlinarith)

/-- the cover of `[l_*, q - ρ]` by at most `C₃ log(2q)` intervals -/
lemma reach_cover {ε δ : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₃ : ℝ,
      0 < C₃ ∧
        ∀ (q : ℕ) (ρ : ℝ),
          1 ≤ q →
            1 ≤ ls q →
              (ls q : ℝ) ≤ (1 - ε / 2) * q →
                1 ≤ ρ →
                  ρ ≤ ε / 2 * q →
                    ∃ N : ℕ,
                      (N : ℝ) ≤ C₃ * Real.log (2 * q) ∧
                        Reach (fun a b => a ≤ b ∧ ∀ s ∈ Icc a b, Pair q ε δ ρ a s) N (ls q)
                          (q - ρ) :=
  by
  have hl : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine
    ⟨2 / Real.log 2 + 2 / Real.log (1 + δ), by positivity, fun q ρ hq hls hls' hρ hρ' => ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlsr : (1 : ℝ) ≤ ls q := by exact_mod_cast hls
  set S := (1 - ε / 2) * (q : ℝ) with hS
  have hqS : (q : ℝ) - S = ε / 2 * q := by rw [hS]; ring
  obtain ⟨N₁, hN₁, r₁⟩ := reach_geom hδ (a := ls q) (b := S) (by linarith) hls'
  obtain ⟨N₂, hN₂, x, x0, x1, x2⟩ :=
    reach_geom hδ (a := ρ) (b := q - S) (by linarith) (by rw [hqS]; exact hρ')
  have r₂ : Reach (fun a b => a ≤ b ∧ ∀ s ∈ Icc a b, Pair q ε δ ρ a s) N₂ S (q - ρ) :=
    by
    refine ⟨fun j => q - x (N₂ - j), by simp [x1], by simp [x0], fun j hj => ?_⟩
    have h := x2 (N₂ - (j + 1)) (by omega)
    rw [show N₂ - (j + 1) + 1 = N₂ - j by omega] at h
    simp only at h ⊢
    refine ⟨by linarith, fun s hs => ⟨by linarith, hs.1, by linarith [hs.2], ?_⟩⟩
    have h6 : (q : ℝ) - (q - x (N₂ - j)) ≤ (1 + δ) * (q - s) :=
      by
      have : x (N₂ - (j + 1)) ≤ q - s := by linarith [hs.2]
      nlinarith
    by_cases h7 : S < q - x (N₂ - j)
    · exact Or.inr ⟨h7, h6⟩
    · have h8 : (q : ℝ) - x (N₂ - j) = S := by linarith
      refine Or.inl ⟨h8.le, ?_, ?_⟩ <;> rw [h8] at h6 <;> rw [hqS] at h6
      · rw [h8]
        have : s - S ≤ δ * (q - s) := by linarith
        have h9 : (q : ℝ) - s ≤ S := by linarith [hs.1, (by nlinarith : ε / 2 * q ≤ S)]
        nlinarith
      · have : ε / 2 * q ≤ 2 * (q - s) := by nlinarith [hs.2, h.1]
        linarith
  refine
    ⟨N₁ + N₂, ?_,
      (r₁.mono fun a b h => ⟨h.2.1, fun s hs => ⟨h.1, hs.1, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩⟩).trans
        r₂⟩
  · have h2q : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
    have a1 : Real.log (S / ls q) ≤ Real.log (2 * q) :=
      by
      refine Real.log_le_log (div_pos (by nlinarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have a2 : Real.log ((q - S) / ρ) ≤ Real.log (2 * q) :=
      by
      rw [hqS]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have a3 : 1 ≤ 1 / Real.log 2 * Real.log (2 * q) := by
      rw [one_div_mul_eq_div, one_le_div hl2]; exact Real.log_le_log two_pos (by linarith)
    push_cast
    calc
      (N₁ : ℝ) + N₂ ≤
          (1 + Real.log (S / ls q) / Real.log (1 + δ)) +
            (1 + Real.log ((q - S) / ρ) / Real.log (1 + δ)) :=
        add_le_add hN₁ hN₂
      _ ≤
          (1 / Real.log 2 * Real.log (2 * q) + Real.log (2 * q) / Real.log (1 + δ)) +
            (1 / Real.log 2 * Real.log (2 * q) + Real.log (2 * q) / Real.log (1 + δ)) :=
        by gcongr
      _ = _ := by ring
  · nlinarith [hs.2, h.2.2.1]
  · linarith [hs.1, hs.2, h.2.2.1]
  · exact hs.2.trans h.2.2.2
  · have := hs.2.trans h.2.2.1
    nlinarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- The critical values in Lemma 20.4: `c₃` and `η₀`. -/
lemma crit_far (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) :
    ∃ c₃ > 0,
      ∃ η₀ > 0,
        η₀ ≤ 1 / 1000 ∧
          ∀ᶠ i in L,
            ∀ (ρ s : ℝ) (v τ : ℂ) (t : ℕ),
              On (S i) η₀ ρ v τ →
                (ls (S i).q : ℝ) ≤ s →
                  s ≤ (S i).q - ρ →
                    t ≤ ll (S i).q * (S i).n →
                      c₃ * ‖(S i).comp.e (mt (S i).q ε s) v‖ ≤
                        ‖(S i).z v t + (S i).w v s‖ :=
  by
  have key :
    ∃ N : ℕ,
      ∀ᶠ i in L,
        ∀ x : ℝ × ℝ × ℂ × ℂ × ℕ,
          (On (S i) (min (1 / ((N : ℝ) + 1)) (1 / 1000)) x.1 x.2.2.1 x.2.2.2.1 ∧
              (ls (S i).q : ℝ) ≤ x.2.1 ∧
                x.2.1 ≤ (S i).q - x.1 ∧ x.2.2.2.2 ≤ ll (S i).q * (S i).n) →
            1 / ((N : ℝ) + 1) * ‖(S i).comp.e (mt (S i).q ε x.2.1) x.2.2.1‖ ≤
              ‖(S i).z x.2.2.1 x.2.2.2.2 + (S i).w x.2.2.1 x.2.1‖ :=
    by
    refine by_ultraN fun U hU1 hU2 x hx => ?_
    by_contra hneg
    have hneg' := Ultrafilter.eventually_not.2 hneg
    have H' := H.comp' (Prod.snd : ℕ × ι → ι)
    have hL' : Lg (S ∘ Prod.snd) (U : Filter (ℕ × ι)) := hL.comp' hU2
    have h203' : ∀ᶠ i in (U : Filter (ℕ × ι)), C203 ((S ∘ Prod.snd) i) ε C :=
      hU2.eventually h203
    have hη0 :
      Tendsto (fun i : ℕ × ι => min (1 / ((i.1 : ℝ) + 1)) (1 / 1000)) (U : Filter (ℕ × ι))
        (𝓝 0) :=
      by
      have := (inv_top hU1).min (tendsto_const_nhds (x := (1 / 1000 : ℝ)))
      simpa using this
    have hη :
      ∀ᶠ i in (U : Filter (ℕ × ι)), min (1 / ((i.1 : ℝ) + 1)) (1 / 1000) ≤ (1 / 1000 : ℝ) :=
      Eventually.of_forall fun i => min_le_right _ _
    have hPQ :
      Tendsto
        (fun i : ℕ × ι =>
          ‖(S i.2).z (x i).2.2.1 (x i).2.2.2.2 + (S i.2).w (x i).2.2.1 (x i).2.1‖ /
            ‖(S i.2).comp.e (mt (S i.2).q ε (x i).2.1) (x i).2.2.1‖)
        U (𝓝 0) :=
      by
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ (inv_top hU1)
      filter_upwards [hneg'] with i a1
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (not_le.1 a1).le
    rcases U.em (fun i => (x i).2.1 ≤ (1 - ε / 2) * (S i.2).q) with hA | hB
    · refine
        cvA H' U hL' h0 (h1.trans (by norm_num)) (η := fun i =>
          min (1 / ((i.1 : ℝ) + 1)) (1 / 1000)) (ρ := fun i => (x i).1) (s := fun i =>
          (x i).2.1) (v := fun i => (x i).2.2.1) (τ := fun i => (x i).2.2.2.1) (t :=
          fun i => (x i).2.2.2.2) (hη.mono fun i h => h.trans (by norm_num))
          (hx.mono fun i h => h.1) ?_ (hx.mono fun i h => h.2.2.2) ?_
      · filter_upwards [hx, hA] with i a1 a2 using ⟨a1.2.1, a2⟩
      · refine hPQ.congr' ?_
        filter_upwards [hA] with i a1
        rw [mt, ite_eq_left a1]; rfl
    · refine
        cvB H' U hL' h0 h1 h203' (η := fun i => min (1 / ((i.1 : ℝ) + 1)) (1 / 1000)) (ρ :=
          fun i => (x i).1) (s := fun i => (x i).2.1) (v := fun i => (x i).2.2.1) (τ :=
          fun i => (x i).2.2.2.1) (t := fun i => (x i).2.2.2.2) hη hη0
          (hx.mono fun i h => h.1) ?_ (hx.mono fun i h => h.2.2.2) ?_
      · filter_upwards [hx, hB] with i a1 a2 using ⟨not_le.1 a2, a1.2.2.1⟩
      · refine hPQ.congr' ?_
        filter_upwards [hB] with i a1
        rw [mt, ite_eq_right a1]; rfl
  obtain ⟨N, hN⟩ := key
  refine
    ⟨1 / ((N : ℝ) + 1), by positivity, min (1 / ((N : ℝ) + 1)) (1 / 1000), by positivity,
      min_le_right _ _, ?_⟩
  filter_upwards [hN] with i a1 ρ s v τ t b1 b2 b3 b4
  exact a1 (ρ, s, v, τ, t) ⟨b1, b2, b3, b4⟩

/-- The points `ζ_0(s)` in Lemma 20.4: `δ₀` and `η`. -/
lemma ze_near (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) {c : ℝ} (hc : 0 < c) :
    ∃ δ₀ > 0,
      δ₀ ≤ 1 / 1000 ∧
        ∀ᶠ i in L,
          ∀ (ρ a s : ℝ) (v τ : ℂ),
            On (S i) δ₀ ρ v τ →
              Pair (S i).q ε δ₀ ρ a s →
                ‖(S i).ze v 0 s + (S i).w v a‖ ≤ c * ‖(S i).comp.e (mt (S i).q ε a) v‖ :=
  by
  have key :
    ∃ N : ℕ,
      ∀ᶠ i in L,
        ∀ x : ℝ × ℝ × ℝ × ℂ × ℂ,
          (On (S i) (min (1 / ((N : ℝ) + 1)) (1 / 1000)) x.1 x.2.2.2.1 x.2.2.2.2 ∧
              Pair (S i).q ε (min (1 / ((N : ℝ) + 1)) (1 / 1000)) x.1 x.2.1 x.2.2.1) →
            ‖(S i).ze x.2.2.2.1 0 x.2.2.1 + (S i).w x.2.2.2.1 x.2.1‖ ≤
              c * ‖(S i).comp.e (mt (S i).q ε x.2.1) x.2.2.2.1‖ :=
    by
    refine by_ultraN fun U hU1 hU2 x hx => ?_
    have H' := H.comp' (Prod.snd : ℕ × ι → ι)
    have hL' : Lg (S ∘ Prod.snd) (U : Filter (ℕ × ι)) := hL.comp' hU2
    have h203' : ∀ᶠ i in (U : Filter (ℕ × ι)), C203 ((S ∘ Prod.snd) i) ε C :=
      hU2.eventually h203
    have hη0 :
      Tendsto (fun i : ℕ × ι => min (1 / ((i.1 : ℝ) + 1)) (1 / 1000)) (U : Filter (ℕ × ι))
        (𝓝 0) :=
      by
      have := (inv_top hU1).min (tendsto_const_nhds (x := (1 / 1000 : ℝ)))
      simpa using this
    have hη :
      ∀ᶠ i in (U : Filter (ℕ × ι)), min (1 / ((i.1 : ℝ) + 1)) (1 / 1000) ≤ (1 / 1000 : ℝ) :=
      Eventually.of_forall fun i => min_le_right _ _
    obtain ⟨c1, c2, -, c4, c5⟩ :=
      pair_lim H' U hL' h0 h1 h203' (η := fun i => min (1 / ((i.1 : ℝ) + 1)) (1 / 1000))
        (δ := fun i => min (1 / ((i.1 : ℝ) + 1)) (1 / 1000)) (ρ := fun i => (x i).1) (a :=
        fun i => (x i).2.1) (s := fun i => (x i).2.2.1) (v := fun i => (x i).2.2.2.1) (τ :=
        fun i => (x i).2.2.2.2) hη
        (Eventually.of_forall fun i =>
          ⟨by positivity, (min_le_right _ _).trans (by norm_num)⟩)
        (hx.mono fun i h => h.1) (hx.mono fun i h => h.2)
    have c6 := c4.add (c5 hη0 hη0).norm
    rw [norm_zero, add_zero] at c6
    have hπ := Real.pi_gt_three
    have he := seq_e H' (hL'.k_top H') (ε := π * ε / 4) (by positivity) (by nlinarith) c1 c2
    filter_upwards [c6.eventually (gt_mem_nhds hc), he] with i a1 a2
    have a3 :
      0 < ‖((S ∘ Prod.snd) i).comp.e (mt ((S ∘ Prod.snd) i).q ε (x i).2.1) (x i).2.2.2.1‖ :=
      norm_pos_iff.2 a2.2
    exact ((div_le_iff₀ a3).1 (pos_sub_ratio.trans a1.le))
  obtain ⟨N, hN⟩ := key
  refine ⟨min (1 / ((N : ℝ) + 1)) (1 / 1000), by positivity, min_le_right _ _, ?_⟩
  filter_upwards [hN] with i a1 ρ a s v τ b1 b2
  exact a1 (ρ, a, s, v, τ) ⟨b1, b2⟩

/-- `F'(ζ_0(s)) = -1 + o(1)` -/
lemma dF_ze (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ i in L,
      ∀ (ρ s : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ → (ls (S i).q : ℝ) ≤ s → s ≤ (S i).q - ρ →
        ‖deriv ((S i).F v) ((S i).ze v 0 s) + 1‖ ≤ κ := by
  have key : ∀ᶠ i in L, ∀ x : ℝ × ℝ × ℂ × ℂ,
      (On (S i) (1 / 1000) x.1 x.2.2.1 x.2.2.2 ∧ (ls (S i).q : ℝ) ≤ x.2.1 ∧ x.2.1 ≤ (S i).q - x.1) →
      ‖deriv ((S i).F x.2.2.1) ((S i).ze x.2.2.1 0 x.2.1) + 1‖ ≤ κ := by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    have hπ := Real.pi_gt_three
    obtain ⟨c1, c2, ⟨R, c3⟩, c4, -⟩ := pair_lim H U hL' h0 h1 (h203.filter_mono hU) (η :=
        fun _ => 1 / 1000)
      (δ := fun _ => 0) (ρ := fun i => (x i).1) (a := fun i => (x i).2.1) (s := fun i => (x i).2.1)
      (v := fun i => (x i).2.2.1) (τ := fun i => (x i).2.2.2) (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩) (hx.mono fun i h => h.1) (by
        filter_upwards [hx] with i a1
        refine ⟨a1.2.1, le_rfl, a1.2.2, ?_⟩
        have : (0 : ℝ) ≤ (S i).q := Nat.cast_nonneg _
        by_cases h : (x i).2.1 ≤ (1 - ε / 2) * (S i).q
        · exact Or.inl ⟨h, by linarith, by nlinarith⟩
        · exact Or.inr ⟨not_le.1 h, by linarith⟩)
    have hk := hL'.k_top H
    have hs : π * ε / 4 < 2 * π := by nlinarith
    have he := seq_e H hk (ε := π * ε / 4) (by positivity) hs c1 c2
    -- the point `-ζ_0(s)` in the chart
    have hR : ∀ᶠ i in U, ‖pos (S i).comp (mt (S i).q ε (x i).2.1) (x i).2.2.1 (-(S i).ze (x
        i).2.2.1 0 (x i).2.1)‖
        ≤ R + 1 := by
      filter_upwards [c3, c4.eventually (gt_mem_nhds one_pos)] with i a1 a2
      have e1 : ‖pos (S i).comp (mt (S i).q ε (x i).2.1) (x i).2.2.1 (-(S i).ze (x i).2.2.1 0 (x
          i).2.1)
          - pos (S i).comp (mt (S i).q ε (x i).2.1) (x i).2.2.1 ((S i).w (x i).2.2.1 (x i).2.1)‖
          = ‖(S i).ze (x i).2.2.1 0 (x i).2.1 + (S i).w (x i).2.2.1 (x i).2.1‖
            / ‖(S i).comp.e (mt (S i).q ε (x i).2.1) (x i).2.2.1‖ := by
        rw [pos, pos, ← sub_div, norm_div]; congr 1
        rw [← norm_neg]; congr 1; ring
      have := norm_le_norm_add_norm_sub' (pos (S i).comp (mt (S i).q ε (x i).2.1)
          (x i).2.2.1 (-(S i).ze (x i).2.2.1 0 (x i).2.1))
        (pos (S i).comp (mt (S i).q ε (x i).2.1) (x i).2.2.1 ((S i).w (x i).2.2.1 (x i).2.1))
      rw [e1] at this; linarith
    obtain ⟨Cg, hCg, hgb⟩ := g_bdd (M := 2 * π - π * ε / 4)
      (by linarith [show 0 < π * ε / 4 by positivity]) (R + 1)
    have c5 := to_one c1 (seq_dF H hk (by positivity) hs c1 c2 hR) (C := Cg) (by
      filter_upwards [c2, hR] with i a1 a2 using (hgb _ _ a1 a2).2)
    filter_upwards [Metric.tendsto_nhds.1 c5 κ hκ, he] with i a1 a2
    rw [ch_pos a2.2, Rec.comp_F, dist_eq_norm] at a1
    have e2 := Rec.dF_odd (v := (x i).2.2.1) (H.hn i) ((S i).ze (x i).2.2.1 0 (x i).2.1)
    rw [Rec.F] at e2 ⊢
    rw [e2] at a1
    rw [← norm_neg]
    refine le_trans (le_of_eq ?_) a1.le
    congr 1; ring
  filter_upwards [key] with i a1 ρ s v τ b1 b2 b3 using a1 (ρ, s, v, τ) ⟨b1, b2, b3⟩

/-- **[Jas26b, Lemma 20.4]** "There are absolute constants `η ∈ (0, c'_ω/10]`, `c₃ > 0` and `C₃`
with the following
property for large `p`. Let `q^{3/20} ≤ ρ ≤ q^{1/4}` and `|τ| ≤ ηρ`. Then `F'(ζ₀(s)) = -1 + o(1)`
for
`l_* ≤ s ≤ q - ρ`, and `[l_*, q - ρ]` is the union of at most `C₃ log(2q)` closed intervals `I`,
each with a disk `D_I`
of radius `c₃|e_{m_{s_I}}|` about `-w(s_I)`, where `s_I` is the left end of `I`, such that `D_I`
contains no critical
value of `F^l` and `ζ₀(s)` lies in the concentric disk of half the radius for every `s ∈ I`."

The intervals are `[x_j, x_{j+1}]`, `j < N`, with `x_0 = l_*`, `x_N = q - ρ`. The constants depend
on the family `S` and
on the filter `L`; they are the same for all records of the family, so they do not depend on `q`,
`m` or the
component. The paper has `c'_ω = cw`. -/
theorem lemma_20_4 (H : Fam S r) (hL : Lg S L) : ∃ ε η c₃ C₃ : ℝ, 0 < ε ∧ ε ≤ 1 / 1000 ∧ 0 < η ∧ η
    ≤ cw / 10 ∧
    η ≤ 1 / 1000 ∧ 0 < c₃ ∧ 0 < C₃ ∧ (∃ C, 0 < C ∧ ∀ᶠ i in L, C203 (S i) ε C) ∧
    (∀ κ > 0, ∀ᶠ i in L, ∀ (ρ s : ℝ) (v τ : ℂ), On (S i) η ρ v τ → (ls (S i).q : ℝ)
        ≤ s → s ≤ (S i).q - ρ →
      ‖deriv ((S i).F v) ((S i).ze v 0 s) + 1‖ ≤ κ) ∧
    ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) η ρ v τ → ∃ N : ℕ, (N : ℝ) ≤ C₃ * Real.log (2 * (S
        i).q) ∧
      Reach (fun a b => (ls (S i).q : ℝ) ≤ a ∧ a ≤ b ∧ b ≤ (S i).q - ρ ∧
        (∀ y : ℂ, deriv ((S i).F v)^[ll (S i).q] y = 0 →
          ((S i).F v)^[ll (S i).q] y ∉ ball (-(S i).w v a) (c₃ * ‖(S i).comp.e (mt (S i).q ε a)
              v‖)) ∧
        ∀ s ∈ Icc a b, (S i).ze v 0 s ∈ closedBall (-(S i).w v a) (c₃ * ‖(S i).comp.e (mt (S i).q
            ε a) v‖ / 2))
        N (ls (S i).q) ((S i).q - ρ) := by
  obtain ⟨ε, C, h0, h1, hC, h203⟩ := lemma_20_3 H
  have h203' : ∀ᶠ i in L, C203 (S i) ε C := h203 L hL (1 / 1000) le_rfl
  obtain ⟨c₃, hc₃, η₀, hη₀, hη₀', hcv⟩ := crit_far H hL h0 h1 h203'
  obtain ⟨δ₀, hδ₀, hδ₀', hnear⟩ := ze_near H hL h0 h1 h203' (half_pos hc₃)
  obtain ⟨C₃, hC₃, hcov⟩ := reach_cover h0 h1 hδ₀ (hδ₀'.trans (by norm_num))
  have hcw := Passage.cw_pos
  refine ⟨ε, min (min η₀ δ₀) (cw / 10), c₃, C₃, h0, h1, by positivity, min_le_right _ _,
    (min_le_left _ _).trans ((min_le_left _ _).trans hη₀'), hc₃, hC₃, ⟨C, hC, h203'⟩,
        fun κ hκ => ?_, ?_⟩
  · filter_upwards [dF_ze H hL h0 h1 h203' hκ, On.basic H hL] with i a1 a2 ρ s v τ b1
    have b2 : min (min η₀ δ₀) (cw / 10) ≤ 1 / 1000 := (min_le_left _ _).trans ((min_le_left _
        _).trans hη₀')
    exact a1 ρ s v τ (b1.mono b2 (a2 _ _ _ _ (b2.trans (by norm_num)) b1).1.le)
  · filter_upwards [hcv, hnear, On.basic H hL, hL.q_top.eventually_ge_atTop 1,
      hL.ls_top.eventually_ge_atTop 1,
      hL.rpow_small (show (1 / 25 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
      hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show 0 < ε / 2 by positivity)]
      with i a1 a2 a3 a4 a5 a6 a7 ρ v τ b1
    have b2 : min (min η₀ δ₀) (cw / 10) ≤ 1 / 1000 := (min_le_left _ _).trans ((min_le_left _
        _).trans hη₀')
    have hρ := (a3 _ _ _ _ (b2.trans (by norm_num)) b1).1
    rw [Real.rpow_one] at a6 a7
    have hq : (1 : ℝ) ≤ (S i).q := by exact_mod_cast a4
    have hρ1 : 1 ≤ ρ := (Real.one_le_rpow hq (by norm_num)).trans b1.lo
    obtain ⟨N, hN, hR⟩ := hcov (S i).q ρ a4 a5 ((ls_le _).trans (by nlinarith)) hρ1 (b1.hi.trans a7)
    refine ⟨N, hN, ?_⟩
    obtain ⟨x, x0, x1, x2⟩ := hR
    refine ⟨x, x0, x1, fun j hj => ?_⟩
    obtain ⟨c1, c2⟩ := x2 j hj
    have c3 := c2 (x j) ⟨le_rfl, c1⟩
    refine ⟨c3.1, c1, (c2 _ ⟨c1, le_rfl⟩).2.2.1, fun y hy => ?_, fun s hs => ?_⟩
    · obtain ⟨t, -, ht, e⟩ := Rec.crit_val hy
      rw [e, mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt]
      exact a1 ρ _ v τ t (b1.mono ((min_le_left _ _).trans (min_le_left _ _)) hρ.le)
          c3.1 c3.2.2.1 ht
    · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      refine (a2 ρ _ s v τ (b1.mono ((min_le_left _ _).trans (min_le_right _ _)) hρ.le)
          (c2 s hs)).trans (le_of_eq ?_)
      ring

end

end MLC.SibP

/-! ### part M1 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-! ## Lifts over a disk without critical values -/

/--
A lift of a path in the half disk by a polynomial without critical values in the disk moves at
most a constant
times the distance from its start to a critical point. -/
lemma lift_disk (P : Polynomial ℂ) {b : ℂ} {R : ℝ} (hR : 0 < R)
    (hcv : ∀ x, P.derivative.eval x = 0 → P.eval x ∉ ball b R) {α β : ℝ} {Z : ℝ → ℂ}
    (hZ : ContinuousOn Z (Icc α β))
    (hb : ∀ s ∈ Icc α β, P.eval (Z s) ∈ closedBall b (R / 2)) {κ : ℂ}
    (hκ : P.derivative.eval κ = 0) : ∀ s ∈ Icc α β, ‖Z s - Z α‖ ≤ 32768 * ‖κ - Z α‖ := by
  classical
  intro s hs
  have hα : α ∈ Icc α β := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub : closedBall b (R / 2) ⊆ ball b R := closedBall_subset_ball (by linarith)
  set z₀ := P.eval (Z α) with hz₀
  have hz : z₀ ∈ ball b R := hsub (hb α hα)
  set S : Set ℂ := (P.eval '' {k | P.derivative.eval k = 0})ᶜ
  have hS : ball b R ⊆ S := by rintro y hy ⟨x, hx, rfl⟩; exact hcv x hx hy
  have hcov := (P.isCoveringMapOn_eval.mono hS).isCoveringMap_restrictPreimage
  have : ContractibleSpace (ball b R) := (convex_ball b R).contractibleSpace ⟨_, hz⟩
  have : LocallyPathConnectedSpace (ball b R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (ball b R)) ⟨z₀, hz⟩ ⟨Z α, hz⟩
      rfl
  let G : ℂ → ℂ := fun y =>
    if h : y ∈ ball b R then ((g ⟨y, h⟩ : P.eval ⁻¹' ball b R) : ℂ) else 0
  have hGe : ∀ y (h : y ∈ ball b R), G y = (g ⟨y, h⟩ : P.eval ⁻¹' ball b R) := fun y h =>
    dite_eq_left h
  have hPG : ∀ y ∈ ball b R, P.eval (G y) = y := fun y h =>
    by
    rw [hGe y h]
    have := congrFun hg ⟨y, h⟩
    exact congrArg Subtype.val this
  have hGc : ContinuousOn G (ball b R) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp g.continuous).congr fun y => ?_
    rw [domRestrict_apply, hGe _ y.property]; rfl
  have hGa : G z₀ = Z α := by rw [hGe z₀ hz, hg0]
  have hder : ∀ y ∈ ball b R, HasDerivAt G (P.derivative.eval (G y))⁻¹ y := fun y h =>
    by
    have hne : P.derivative.eval (G y) ≠ 0 := fun h0 => hcv _ h0 (by rw [hPG y h]; exact h)
    refine
      HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds h))
        (P.hasDerivAt _) hne ?_
    filter_upwards [isOpen_ball.mem_nhds h] with z hz using hPG z hz
  have hGd : DifferentiableOn ℂ G (ball b R) := fun y h =>
    (hder y h).differentiableAt.differentiableWithinAt
  have hGi : InjOn G (ball b R) := fun y h z h' he => by
    rw [← hPG y h, he, hPG z h']
      -- the path is the lift
  have hlift : ∀ t ∈ Icc α β, Z t = G (P.eval (Z t)) :=
    by
    have : PreconnectedSpace (Icc α β) := Subtype.preconnectedSpace isPreconnected_Icc
    let g₁ : Icc α β → P.eval ⁻¹' ball b R := fun t => ⟨Z t, hsub (hb t t.property)⟩
    let g₂ : Icc α β → P.eval ⁻¹' ball b R := fun t => g ⟨P.eval (Z t), hsub (hb t t.property)⟩
    have hZ' : Continuous fun t : Icc α β => Z t :=
      continuousOn_iff_continuous_domRestrict.1 hZ
    have c1 : Continuous g₁ := hZ'.subtype_mk _
    have c2 : Continuous g₂ := g.continuous.comp ((P.continuous.comp hZ').subtype_mk _)
    have he :
      (ball b R).restrictPreimage P.eval ∘ g₁ = (ball b R).restrictPreimage P.eval ∘ g₂ :=
      by
      funext t
      have := congrFun hg ⟨P.eval (Z t), hsub (hb t t.property)⟩
      exact this.symm
    have := hcov.eq_of_comp_eq c1 c2 he ⟨α, hα⟩ hg0.symm
    intro t ht
    rw [hGe _ (hsub (hb t ht))]
    exact
      congrArg Subtype.val
        (congrFun this ⟨t, ht⟩)
          -- Koebe
  have hκn : κ ∉ G '' ball b R := by
    rintro ⟨y, hy, rfl⟩
    exact hcv _ hκ (by rw [hPG y hy]; exact hy)
  have hsmall : ball z₀ (R / 2) ⊆ ball b R :=
    ball_subset_ball' (by have := hb α hα; rw [mem_closedBall] at this; linarith)
  have hq := koebe.quarter (half_pos hR) (hGd.mono hsmall) (hGi.mono hsmall)
  rw [hGa] at hq
  have h1 : R / 2 * ‖deriv G z₀‖ / 4 ≤ ‖κ - Z α‖ :=
    by
    by_contra h
    push Not at h
    obtain ⟨y, hy, e⟩ := hq (show κ ∈ ball (Z α) _ by rw [mem_ball, dist_eq_norm]; exact h)
    exact hκn ⟨y, hsmall hy, e⟩
  have hd : ∀ y ∈ closedBall b (R / 2), ‖deriv G y‖ ≤ 4096 * ‖deriv G z₀‖ :=
    by
    intro y hy
    have a1 :=
      (koebe.dist hR hGd hGi (ρ := 1 / 2) (by norm_num) (w := y)
          (by rw [mem_closedBall, dist_eq_norm] at hy; linarith)).1
    have a2 :=
      (koebe.dist hR hGd hGi (ρ := 1 / 2) (by norm_num) (w := z₀)
          (by have := hb α hα; rw [mem_closedBall, dist_eq_norm] at this; linarith)).2
    norm_num at a1 a2
    linarith
  have h2 :=
    (convex_closedBall b (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hGd.differentiableAt (isOpen_ball.mem_nhds (hsub hy)))) hd (hb α hα)
      (hb s hs)
  rw [← hlift s hs, ← hlift α hα] at h2
  have h3 : ‖P.eval (Z s) - P.eval (Z α)‖ ≤ R :=
    by
    have a1 := hb s hs
    have a2 := hb α hα
    rw [mem_closedBall] at a1 a2
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ b).trans (by linarith)
  calc
    _ ≤ _ := h2
    _ ≤ 4096 * ‖deriv G z₀‖ * R := by gcongr
    _ = 32768 * (R / 2 * ‖deriv G z₀‖ / 4) := by ring
    _ ≤ _ := by gcongr

/-- the iterates of `F` are polynomials -/
lemma Rec.poly (R : Rec) (v : ℂ) (l : ℕ) :
    ∃ P : Polynomial ℂ,
      P.eval = (R.F v)^[l] ∧ ∀ x, P.derivative.eval x = deriv (R.F v)^[l] x :=
  by
  let P : Polynomial ℂ :=
    (Polynomial.X ^ 2 + Polynomial.C (R.c v)).comp^[R.n * l] Polynomial.X
  have hP : P.eval = (R.F v)^[l] := by
    funext x
    have h1 : (fun x => (Polynomial.X ^ 2 + Polynomial.C (R.c v)).eval x) = f (R.c v) := by
      funext x; simp [f]
    have h2 :=
      Polynomial.iterate_comp_eval (p := Polynomial.X ^ 2 + Polynomial.C (R.c v)) (q :=
        Polynomial.X) (R.n * l) x
    rw [h1] at h2; rw [Rec.F, ← Function.iterate_mul];
    exact h2.trans (by rw [Polynomial.eval_X])
  exact ⟨P, hP, fun x => by rw [← hP]; exact (P.hasDerivAt x).deriv.symm⟩

/-! ## Following the outgoing coordinates downwards -/

section one
variable {c : Comp} {v : ℂ} {C : ℝ}

lemma pos_of_b {j : ℕ} (hE : Est c j v (1 / 400)) (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {P : ℂ}
    (hP : pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 50)) :
    π * j * ‖pos c j v P - (-1 / 2)‖ ≤ ‖c.b j v P‖ + j / 200 := by
  have h1 := (hE.bx_lips hj hv hP (y := -1 / 2) (mem_ball_self (by norm_num))).1
  have h2 := hE.bx_half hj hv
  rw [show c.bx j v (pos c j v P) = c.b j v P by rw [Comp.bx, ch_pos hE.he]] at h1
  exact h1.trans ((norm_sub_le _ _).trans (by linarith))

/--
The outgoing transitions from the turn `N` down to the turn `a`, for a point with a known
coordinate.
-/
lemma follow_down (h6 : StepInt C) (hC : 0 < C) {a N : ℕ} (ha : 2 ≤ a) (haC : 2000 * C0 ≤ a)
    (haN : a ≤ N) (hE : ∀ j, a ≤ j → j ≤ N → Est c j v (1 / 400))
    (hv : ∀ j, a ≤ j → j ≤ N → ‖(j : ℂ) * v‖ ≤ 2 * cw) {Z : ℂ}
    (hZ : pos c N v Z ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (hb : ‖c.b N v Z‖ + 128 * C * C0 ^ 2 ≤ a / 400) :
    ∀ k,
      a + k ≤ N →
        pos c (N - k) v ((c.F v)^[k] Z) ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
          ‖c.b (N - k) v ((c.F v)^[k] Z) - c.b N v Z‖ ≤
            128 * C * C0 ^ 2 * (1 / (((N - k : ℕ) : ℝ) - 1) - 1 / ((N : ℝ) - 1)) :=
  by
  have hC0 := Passage.C0_pos
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  set C' := 128 * C * C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by positivity
  have hN1 : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hp :
    ∀ j,
      a ≤ j →
        j ≤ N →
          ∀ P,
            pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 50) →
              ‖c.b j v P - c.b N v Z‖ ≤ C' → pos c j v P ∈ ball (-1 / 2 : ℂ) (1 / 200) :=
    by
    intro j h1 h2 P h3 h4
    have h5 : (a : ℝ) ≤ j := by exact_mod_cast h1
    have h7 : ‖c.b j v P‖ ≤ a / 400 := by
      have := norm_le_norm_add_norm_sub' (c.b j v P) (c.b N v Z); linarith
    have h8 := pos_of_b (hE j h1 h2) (by linarith) (hv j h1 h2) h3
    rw [mem_ball, dist_eq_norm]
    by_contra h
    push Not at h
    have h9 : π * j * (1 / 200) ≤ π * j * ‖pos c j v P - -1 / 2‖ := by gcongr
    have h10 : (0 : ℝ) ≤ j := by linarith
    nlinarith [Real.pi_gt_three]
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Function.iterate_zero, id, sub_self, norm_zero, mul_zero,
      le_refl, and_true]
    exact hp N haN le_rfl _ hZ (by simpa using hC'0.le)
  | succ k ih =>
    intro hk
    obtain ⟨y, hy, hyk⟩ : ∃ y, N - (k + 1) = y ∧ N - k = y + 1 := ⟨_, rfl, by omega⟩
    have hay : a ≤ y := by omega
    have hyN : y < N := by omega
    have hy' : (a : ℝ) ≤ y := by exact_mod_cast hay
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [hyk] at i1 i2
    rw [hy, Function.iterate_succ_apply']
    set W := (c.F v)^[k] Z
    have E0 := hE y hay hyN.le
    have E1 := hE (y + 1) (by omega) (by omega)
    obtain ⟨⟨x, hx, hx1⟩, h2⟩ := E0.step_out h6 (by linarith) (haC.trans hy') i1
    rw [ch_pos E1.he] at hx1 h2
    rw [Comp.bx, ch_pos E1.he] at h2
    have ht := Passage.tele hC'0 (x := (y : ℝ)) (by linarith)
    have hyc : ((y + 1 : ℕ) : ℝ) - 1 = y := by push_cast; ring
    rw [hyc] at i2
    have h3 :
      ‖c.b y v (c.F v W) - c.b N v Z‖ ≤ C' * (1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 1)) :=
      by
      have e :
        c.b y v (c.F v W) - c.b N v Z =
          (c.b y v (c.F v W) - c.b (y + 1) v W) + (c.b (y + 1) v W - c.b N v Z) :=
        by ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (h2.trans ht) i2).trans (le_of_eq ?_));
      ring
    refine ⟨hp y hay hyN.le _ (by rw [hx1, pos_ch E0.he]; exact hx) (h3.trans ?_), h3⟩
    have hNr : (y : ℝ) + 1 ≤ N := by exact_mod_cast hyN
    have hpN : 0 < 1 / ((N : ℝ) - 1) :=
      by
      have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      positivity
    have hpy : 1 / ((y : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith

end one

end MLC.SibP

/-! ### part M2 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/-! ## The limiting flow at `m v → 0` -/

lemma g0_eq (y : ℂ) : g 0 y = -exp (2 * π * I * y) / (2 * π * I) := by
  simp [Passage.g, Passage.kap, Passage.hq_zero]

lemma g0_deriv (y : ℂ) : HasDerivAt (g 0) (-exp (2 * π * I * y)) y := by
  have h := ((((hasDerivAt_id y).const_mul (2 * π * I : ℂ)).cexp).neg).div_const (2 * π * I)
  have e : (g 0) = fun y => -exp (2 * π * I * id y) / (2 * π * I) := funext fun y => g0_eq y
  rw [e]
  refine h.congr_deriv ?_
  have := tpi_ne
  simp only [id, mul_one]; field_simp

lemma g_close {R κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ a : ℂ, ‖a‖ < ε → ∀ y : ℂ, ‖y‖ ≤ R → ‖g a y - g 0 y‖ ≤ κ :=
  by
  have hc : ContinuousAt kap 0 :=
    (Passage.kap_diffOn.differentiableAt (ball_mem_nhds 0 (by positivity))).continuousAt
  set K := Real.exp (2 * π * R) with hK
  have hK0 : 0 < K := Real.exp_pos _
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.continuousAt_iff.1 hc (κ / (2 * K)) (by positivity)
  refine ⟨min ε₁ κ, by positivity, fun a ha y hy => ?_⟩
  have hπ := Real.pi_gt_three
  have e : g a y - g 0 y = ((kap a - kap 0) * exp (2 * π * I * y) - a) / (2 * π * I) := by
    simp only [Passage.g]; ring
  have h2 : ‖exp (2 * π * I * y)‖ ≤ K :=
    by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Passage.norm_tpi]; gcongr
  have h3 : ‖kap a - kap 0‖ ≤ κ / (2 * K) :=
    by
    have := h1 (x := a) (by rw [dist_zero_right]; exact ha.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this; exact this.le
  rw [e, norm_div, Passage.norm_tpi, div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h4 : ‖a‖ ≤ κ := (ha.trans_le (min_le_right _ _)).le
  calc
    ‖kap a - kap 0‖ * ‖exp (2 * π * I * y)‖ + ‖a‖ ≤ κ / (2 * K) * K + κ := by gcongr
    _ = κ * (3 / 2) := by field_simp; ring
    _ ≤ κ * (2 * π) := by gcongr; linarith

/-- the inverse of `y ↦ e^{-2πiy}` near `-1/2` -/
noncomputable def Lw (W : ℂ) : ℂ := -(log (-W) + π * I) / (2 * π * I)

lemma Lw_exp {y : ℂ} (hy : y ∈ ball (-1 / 2 : ℂ) (1 / 4)) : Lw (exp (-(2 * π * I * y))) = y := by
  have hπ := Real.pi_pos
  rw [mem_ball, dist_eq_norm] at hy
  have h1 : -exp (-(2 * π * I * y)) = exp (-(2 * π * I * y) - π * I) := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have h2 : (-(2 * π * I * y) - π * I).im = -(2 * π * (y + 1 / 2).re) := by
    simp; ring
  have h3 : |(y + 1 / 2).re| < 1 / 4 := by
    refine (abs_re_le_norm _).trans_lt ?_
    have : y + 1 / 2 = y - (-1 / 2) := by ring
    rw [this]; exact hy
  rw [abs_lt] at h3
  rw [Lw, h1, Complex.log_exp (by rw [h2]; nlinarith) (by rw [h2]; nlinarith)]
  have := tpi_ne
  field_simp; ring

lemma Lw_cont {W : ℂ} (hW : -W ∈ slitPlane) : ContinuousAt Lw W := by
  have h1 : ContinuousAt (fun W : ℂ => log (-W)) W :=
    (continuousAt_clog hW).comp continuous_neg.continuousAt
  exact ((h1.add continuousAt_const).neg).div_const _

lemma slit_of {υ : ℂ} (h1 : ‖υ‖ = 1) (h2 : υ ≠ -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -(-1 - υ / 800) - t ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : υ.im = 0
  · left
    have h3 : υ.re ^ 2 = 1 := by
      have := Complex.sq_norm υ
      rw [h1, Complex.normSq_apply, him] at this; nlinarith
    have h4 : υ.re = 1 := by
      rcases sq_eq_one_iff.1 (by linarith : υ.re ^ 2 = 1) with h | h
      · exact h
      · exact absurd (Complex.ext (by simp [h]) (by simp [him])) h2
    simp [h4]; linarith [ht.2]
  · right
    simp only [neg_sub, sub_neg_eq_add, sub_im, add_im, div_ofNat_im, one_im, add_zero, ofReal_im,
      sub_zero, ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
    exact him

/-- the path of the limiting flow `dW/dt = 1`, `W = e^{-2πix}` -/
lemma flow_path {W0 : ℂ} (hW : ∀ t ∈ Icc (0 : ℝ) 1, -W0 - t ∈ slitPlane) :
    ContinuousOn (fun t : ℝ => Lw (W0 + t)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => Lw (W0 + t)) (g 0 (Lw (W0 + t))) (Icc 0 1) t :=
  by
  have hd :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Lw (W0 + t)) (g 0 (Lw (W0 + t))) t :=
    by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => -W0 - (t : ℂ)) (-1) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub (-W0)
    have h2 := (h1.clog_real (hW t ht)).add_const (π * I : ℂ) |>.neg.div_const (2 * π * I)
    have e1 :
      (fun t : ℝ => Lw (W0 + t)) = fun t : ℝ => -(log (-W0 - t) + π * I) / (2 * π * I) := by
      funext t; rw [Lw, show -(W0 + (t : ℂ)) = -W0 - t by ring]
    rw [e1]
    refine h2.congr_deriv ?_
    have hne : -W0 - (t : ℂ) ≠ 0 := slitPlane_ne_zero (hW t ht)
    rw [g0_eq]
    have e2 : 2 * π * I * Lw (W0 + t) = -(log (-W0 - t) + π * I) := by
      rw [Lw]; have := tpi_ne; field_simp; ring_nf
    rw [e2, Complex.exp_neg, Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
    have := tpi_ne
    field_simp
  exact
    ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, fun t ht =>
      (hd t ht).hasDerivWithinAt⟩

lemma pos_iter {c : Comp} {j : ℕ} {v : ℂ} (he : c.e j v ≠ 0) (m : ℕ) (z : ℂ) :
    pos c j v ((c.F v)^[m] z) = (fun y => y + c.D j v y)^[m] (pos c j v z) := by
  have step : ∀ z : ℂ, pos c j v (c.F v z) = pos c j v z + c.D j v (pos c j v z) := by
    intro z
    have : c.D j v (pos c j v z) = (c.F v z - z) / c.e j v := by rw [Comp.D, ch_pos he]
    rw [this, pos, pos]; field_simp; ring
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]

end MLC.SibP

/-! ### part M3 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma Lg.l_top (hL : Lg S L) : Tendsto (fun i => ll (S i).q) L atTop :=
  tendsto_nat_floor_atTop.comp (hL.rpow_top (by norm_num))

lemma ll_le (q : ℕ) : (ll q : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)

lemma Lg.l_small (hL : Lg S L) :
    ∀ᶠ i in L,
      (ll (S i).q : ℝ) + 5 ≤ ((S i).q : ℝ) ^ (3 / 20 : ℝ) ∧
        ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ (S i).q :=
  by
  filter_upwards [hL.rpow_small (show (1 / 10 : ℝ) < 3 / 20 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    (hL.rpow_top (a := 3 / 20) (by norm_num)).eventually_ge_atTop 10,
    hL.qr.eventually_ge_atTop 1] with i a1 a2 a3
  have := ll_le (S i).q
  refine ⟨by linarith, ?_⟩
  calc
    ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ((S i).q : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le a3 (by norm_num)
    _ = _ := Real.rpow_one _
private lemma normalized_direction_of_norm_tendsto_atTop {U : Ultrafilter ι} {B : ι → ℂ}
    (hBt : Tendsto (fun i => ‖B i‖) U atTop)
    {δ : ℝ} (hδ : 0 < δ) (hdir : ∀ᶠ i in U, δ ≤ ‖B i / ‖B i‖ + 1‖) :
    ∃ υ : ℂ, Tendsto (fun i => B i / ‖B i‖) U (𝓝 υ) ∧ ‖υ‖ = 1 ∧ υ ≠ -1 := by
  obtain ⟨υ, -, hυ⟩ := ulim U (x := fun i => B i / ‖B i‖) (B := 1) (Eventually.of_forall fun i => by
    rw [norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _)
  have hυn : ‖υ‖ = 1 := by
    have h2 : Tendsto (fun i => ‖B i / ‖B i‖‖) U (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hBt.eventually_gt_atTop 0] with i hi
      rw [norm_div, Complex.norm_real, norm_norm, div_self hi.ne']
    exact tendsto_nhds_unique hυ.norm h2
  have hυ2 : υ ≠ -1 := by
    intro h
    have h3 := (hυ.add_const 1).norm
    rw [h, neg_add_cancel, norm_zero] at h3
    obtain ⟨i, hi1, hi2⟩ := (hdir.and (h3.eventually (gt_mem_nhds hδ))).exists
    linarith
  exact ⟨υ, hυ, hυn, hυ2⟩

private lemma outgoing_position_limit (H : Fam S r) {U : Ultrafilter ι}
    {j1 l : ι → ℕ} {v B : ι → ℂ} {s : ι → ℝ} {υ : ℂ} {C' : ℝ}
    (hk : Tendsto (fun i => (S i).k) U atTop)
    (hj1t : Tendsto j1 U atTop) (hj1r : Tendsto (fun i => (j1 i : ℝ)) U atTop)
    (hj1l : ∀ᶠ i in U, j1 i + 1 ≤ l i)
    (hjv : ∀ᶠ i in U, ∀ j : ℕ, j ≤ l i →
      ‖(j : ℂ) * v i‖ ≤ (l i : ℝ) * ‖v i‖ ∧ ‖(j : ℂ) * v i‖ ≤ cw)
    (hlv : Tendsto (fun i => (l i : ℝ) * ‖v i‖) U (𝓝 0))
    (hBj : Tendsto (fun i => B i / (j1 i : ℂ)) U (𝓝 (υ / 800)))
    (hdown : ∀ᶠ i in U, (S i).comp.e (j1 i) (v i) ≠ 0 ∧
      pos (S i).comp (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
      ‖(S i).comp.b (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) - B i‖ ≤ C')
    (hυn : ‖υ‖ = 1) (hυ2 : υ ≠ -1) :
    let W0 : ℂ := -1 - υ / 800
    Tendsto (fun i => pos (S i).comp (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i))) U
      (𝓝 (Lw (W0 + ((0 : ℝ) : ℂ)))) := by
  intro W0
  have hW0 : W0 = -1 - υ / 800 := rfl
  set y0 : ι → ℂ := fun i => pos (S i).comp (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) with hy0
  have hcw := Passage.cw_pos
  have hcw8 := Passage.cw_spec.2.1
  have hEy : Tendsto (fun i => Passage.E (y0 i)) U (𝓝 (2 + υ / 800)) := by
    have hA : Tendsto (fun i => -(S i).comp.Ax (j1 i) (v i) (y0 i) / (j1 i : ℂ) - Passage.E (y0
        i)) U (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro δ' hδ'
      obtain ⟨k₂, J₂, -, hest2⟩ := Passage.exists_est H.pass (δ := δ' / 2) (by positivity)
      have hC2 := Passage.C2_pos
      filter_upwards [hk.eventually_ge_atTop k₂, hj1t.eventually_ge_atTop J₂, hjv, hj1l, hdown,
        hlv.eventually (gt_mem_nhds (show 0 < δ' / (2 * Passage.C2 + 1) by positivity))]
            with i a1 a2 a3 a4 a5 a6
      have hj := a3 (j1 i) (by omega)
      have E2 := (hest2 i a1 _ a2 (v i) (hj.2.trans (by linarith))).2
      have := E2.Ax_est (x := y0 i) (Passage.ball_half_sub (ball_subset_ball (by norm_num) a5.2.1))
      rw [dist_zero_right]
      refine this.trans_lt ?_
      have h7 : Passage.C2 * ‖(j1 i : ℂ) * v i‖ < δ' / 2 := by
        calc _ ≤ Passage.C2 * ((l i : ℝ) * ‖v i‖) := by gcongr; exact hj.1
          _ ≤ Passage.C2 * (δ' / (2 * Passage.C2 + 1)) := by gcongr
          _ < δ' / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hb' : Tendsto (fun i => (S i).comp.b (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i))
        / (j1 i : ℂ)) U
        (𝓝 (υ / 800)) := by
      have h2 : Tendsto (fun i => ((S i).comp.b (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) - B i)
          / (j1 i : ℂ)) U
          (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (hj1r.const_div_atTop C')
        filter_upwards [hdown, hj1t.eventually_gt_atTop 0] with i a1 a2
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right a1.2.2 (Nat.cast_nonneg _)
      have := h2.add hBj
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [hj1t.eventually_gt_atTop 0] with i a1
      have : (j1 i : ℂ) ≠ 0 := by exact_mod_cast a1.ne'
      field_simp; ring
    have h3 := (hb'.const_add 2).sub hA
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hdown, hj1t.eventually_gt_atTop 0] with i a1 a2
    have : (j1 i : ℂ) ≠ 0 := by exact_mod_cast a2.ne'
    simp only [hy0, Comp.Ax, ch_pos a1.1, Comp.b]
    field_simp; ring
  have hWy : Tendsto (fun i => exp (-(2 * π * I * y0 i))) U (𝓝 W0) := by
    have h := hEy.const_sub 1
    rw [show (1 : ℂ) - (2 + υ / 800) = W0 by rw [hW0]; ring] at h
    refine h.congr fun i => ?_
    simp [Passage.E]
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, -W0 - t ∈ slitPlane := fun t ht => slit_of hυn hυ2 ht
  have hy0lim : Tendsto y0 U (𝓝 (Lw (W0 + ((0 : ℝ) : ℂ)))) := by
    have h0 : -W0 ∈ slitPlane := by simpa using hslit 0 ⟨le_rfl, zero_le_one⟩
    have := (Lw_cont h0).tendsto.comp hWy
    rw [Complex.ofReal_zero, add_zero]
    refine this.congr' ?_
    filter_upwards [hdown] with i a1
    simp only [Function.comp]
    exact Lw_exp (ball_subset_ball (by norm_num) a1.2.1)
  exact hy0lim

private lemma direction_limit_div_ceil (U : Ultrafilter ι) {B : ι → ℂ} {j1 : ι → ℕ} {υ : ℂ}
    (hBt : Tendsto (fun i => ‖B i‖) U atTop)
    (hj1b : ∀ i, 800 * ‖B i‖ ≤ j1 i ∧ (j1 i : ℝ) < 800 * ‖B i‖ + 1)
    (hj1t : Tendsto j1 U atTop)
    (hυ : Tendsto (fun i => B i / ‖B i‖) U (𝓝 υ)) :
    Tendsto (fun i => B i / (j1 i : ℂ)) U (𝓝 (υ / 800)) := by
  have hinv : Tendsto (fun i => 1 / ‖B i‖) U (𝓝 0) := hBt.const_div_atTop 1
  have hr : Tendsto (fun i => ‖B i‖ / (j1 i : ℝ)) U (𝓝 (1 / 800)) := by
    have hlo : Tendsto (fun i => 1 / (800 + 1 / ‖B i‖)) U (𝓝 (1 / 800)) := by
      simpa using (hinv.const_add 800).inv₀ (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hBt.eventually_gt_atTop 0] with i a1
      have e : 1 / (800 + 1 / ‖B i‖) = ‖B i‖ / (800 * ‖B i‖ + 1) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith [(hj1b i).1]) (hj1b i).2.le
    · filter_upwards [hBt.eventually_gt_atTop 0] with i a1
      have := (hj1b i).1
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have := hυ.mul ((Complex.continuous_ofReal.tendsto _).comp hr)
  rw [show υ * ((1 / 800 : ℝ) : ℂ) = υ / 800 by push_cast; ring] at this
  refine this.congr' ?_
  filter_upwards [hBt.eventually_gt_atTop 0, hj1t.eventually_gt_atTop 0] with i a1 a2
  have a3 : (‖B i‖ : ℂ) ≠ 0 := by exact_mod_cast a1.ne'
  have a4 : (j1 i : ℂ) ≠ 0 := by exact_mod_cast a2.ne'
  simp only [Function.comp]; push_cast; field_simp

/-- The bounds of `g 0` and of its derivative on the disk of radius `R`. -/
private lemma norm_g_zero_le_and_norm_deriv_le {R Cg : ℝ} (hCg : Cg = Real.exp (2 * π * R) + 1)
    {y : ℂ} (hy : ‖y‖ ≤ R) : ‖g 0 y‖ ≤ Cg ∧ ‖deriv (g 0) y‖ ≤ Cg := by
  have hπ := Real.pi_gt_three
  have hCg1 : 1 ≤ Cg := by have := Real.exp_pos (2 * π * R); linarith
  have h2 : ‖exp (2 * π * I * y)‖ ≤ Real.exp (2 * π * R) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Passage.norm_tpi]; gcongr
  rw [(g0_deriv y).deriv, g0_eq, norm_div, norm_neg, Passage.norm_tpi]
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (exp (2 * π * I * y))]
  · linarith

/-- The direction step in the proof of Lemma 20.5, along an ultrafilter. -/
lemma dir_core (H : Fam S r) (U : Ultrafilter ι) (hL : Lg S U) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1
    / 1000) (h203 : ∀ᶠ i in U, C203 (S i) ε C) {ρ s : ι → ℝ} {v τ : ι → ℂ} (hOn : ∀ᶠ i in U, On (S
    i) (1 / 1000) (ρ i) (v i) (τ i)) (hs : ∀ᶠ i in U, (ls (S i).q : ℝ) ≤ s i ∧ s i ≤ (S i).q - ρ
    i) (hZ : ∀ᶠ i in U, pos (S i).comp (ll (S i).q) (v i) ((S i).ze (v i) (ll (S i).q) (s i)) ∈
    ball (-1 / 2 : ℂ) (1 / 50)) (hB1 : ∀ᶠ i in U, (ls (S i).q : ℝ) ≤ ‖(S i).comp.b (ll (S i).q) (v
    i) ((S i).ze (v i) (ll (S i).q) (s i))‖) (hB2 : Tendsto (fun i => ‖(S i).comp.b (ll (S i).q)
    (v i) ((S i).ze (v i) (ll (S i).q) (s i))‖ / (ll (S i).q : ℝ)) U (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hdir : ∀ᶠ i in U, δ ≤ ‖(S i).comp.b (ll (S i).q) (v i) ((S i).ze (v i) (ll (S i).q) (s i)) /
    ‖(S i).comp.b (ll (S i).q) (v i) ((S i).ze (v i) (ll (S i).q) (s i))‖ + 1‖) : False := by
  set l : ι → ℕ := fun i => ll (S i).q with hl
  set B : ι → ℂ := fun i => (S i).comp.b (l i) (v i) ((S i).ze (v i) (l i) (s i)) with hBdef
  have hk := hL.k_top H
  have hπ := Real.pi_gt_three
  have hbas := On.basic H hL
  have hlt : Tendsto l U atTop := hL.l_top
  have hlr : Tendsto (fun i => ((l i : ℕ) : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hlt
  have hlv : Tendsto (fun i => (l i : ℝ) * ‖v i‖) U (𝓝 0) :=
    On.lv H hL (Eventually.of_forall fun _ => by norm_num) hOn
  have hBt : Tendsto (fun i => ‖B i‖) U atTop := tendsto_atTop_mono' (U : Filter ι) (f₁ := fun i
    => ((ls (S i).q : ℕ) : ℝ)) (f₂ := fun i => ‖B i‖) hB1 (tendsto_natCast_atTop_atTop.comp
    hL.ls_top)
  obtain ⟨υ, hυ, hυn, hυ2⟩ := normalized_direction_of_norm_tendsto_atTop hBt hδ hdir
  -- the turn `j₁ = ⌈800|b|⌉`
  set j1 : ι → ℕ := fun i => ⌈800 * ‖B i‖⌉₊ with hj1
  have hj1b : ∀ i, 800 * ‖B i‖ ≤ j1 i ∧ (j1 i : ℝ) < 800 * ‖B i‖ + 1 := fun i =>
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hj1r : Tendsto (fun i => ((j1 i : ℕ) : ℝ)) U atTop :=
    tendsto_atTop_mono (fun i => (hj1b i).1) (hBt.const_mul_atTop (by norm_num))
  have hj1t : Tendsto j1 U atTop := by rwa [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hj1l : ∀ᶠ i in U, j1 i + 1 ≤ l i := by
    filter_upwards [hB2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num)),
      hlr.eventually_ge_atTop 1000] with i a1 a2
    have a3 : (0 : ℝ) < l i := by linarith
    rw [div_lt_iff₀ a3] at a1
    have := (hj1b i).2
    have : ((j1 i + 1 : ℕ) : ℝ) ≤ l i := by push_cast; linarith
    exact_mod_cast this
  have hBj := direction_limit_div_ceil U hBt hj1b hj1t hυ
  -- estimates on the turns between `j₁` and `l`
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hC0 := Passage.C0_pos
  have hcw := Passage.cw_pos
  have hcw8 := Passage.cw_spec.2.1
  set C' := 128 * C6 * C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by positivity
  have hjv : ∀ᶠ i in U, ∀ j : ℕ, j ≤ l i → ‖(j : ℂ) * v i‖ ≤ (l i : ℝ) * ‖v i‖ ∧ ‖(j : ℂ)
      * v i‖ ≤ cw := by
    filter_upwards [hlv.eventually (gt_mem_nhds hcw)] with i a1 j hj
    rw [norm_mul, Complex.norm_natCast]
    have : (j : ℝ) * ‖v i‖ ≤ (l i : ℝ) * ‖v i‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (norm_nonneg _)
    exact ⟨this, this.trans a1.le⟩
  -- the domains
  have hdom : ∀ᶠ i in U, Bot ((S i).c (v i)) ((S i).Bo (v i)) ((S i).G (v i)) ∧ l i < (S i).q ∧
      (S i).G (v i) 0 < (2 : ℝ) ^ (-((S i).n * ((l i : ℝ) + s i))) := by
    filter_upwards [hOn, hbas, hs, hL.l_small] with i a1 a2 a3 a4
    obtain ⟨-, -, -, -, -, -, T⟩ := a2 _ _ _ _ (by norm_num) a1
    have a5 := a1.lo
    refine ⟨T, ?_, a1.dom (H.hn i) (by linarith)⟩
    have : (l i : ℝ) < (S i).q := by linarith
    exact_mod_cast this
  -- following the outgoing coordinate down to `j₁`
  have hdown : ∀ᶠ i in U, (S i).comp.e (j1 i) (v i) ≠ 0 ∧
      pos (S i).comp (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
      ‖(S i).comp.b (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) - B i‖ ≤ C' := by
    filter_upwards [hjv, hj1l, hZ, hk.eventually_ge_atTop k₁, hj1t.eventually_ge_atTop (max J₁ 2),
      hj1r.eventually_ge_atTop (2000 * C0), hBt.eventually_ge_atTop (C' + 1), hdom]
      with i a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨T, a9, a10⟩ := a8
    simp only [max_le_iff] at a5
    have hE : ∀ j, j1 i ≤ j → j ≤ l i → Est (S i).comp j (v i) (1 / 400) := fun j h1 h2 =>
      (hest i a4 j (a5.1.trans h1) (v i) ((a1 j h2).2.trans (by linarith))).2
    have hb : ‖(S i).comp.b (l i) (v i) ((S i).ze (v i) (l i) (s i))‖ + C' ≤ (j1 i : ℝ) / 400 := by
      have := (hj1b i).1; change ‖B i‖ + C' ≤ _; linarith
    have key := follow_down h6 hC6 a5.2 a6 (by omega) hE (fun j h1 h2 => (a1 j h2).2.trans (by
        linarith)) a3 hb
      (l i - j1 i) (by omega)
    rw [show l i - (l i - j1 i) = j1 i by omega] at key
    have hit : ((S i).comp.F (v i))^[l i - j1 i] ((S i).ze (v i) (l i) (s i)) = (S i).ze (v i)
        (j1 i) (s i) := by
      have e : j1 i + (l i - j1 i) = l i := by omega
      have := Rec.F_iter_ze (j := j1 i) (s := s i) T (H.hn i) (l i - j1 i) (by rw [e]; exact a9)
        (by rw [e]; exact a10)
      rw [e] at this
      exact this
    rw [hit] at key
    refine ⟨(hE (j1 i) le_rfl (by omega)).he, key.1, key.2.trans ?_⟩
    have b1 : (2 : ℝ) ≤ j1 i := by exact_mod_cast a5.2
    have b2 : ((j1 i + 1 : ℕ) : ℝ) ≤ l i := by exact_mod_cast a2
    push_cast at b2
    have b3 : 1 / ((j1 i : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have b4 : 0 ≤ 1 / ((l i : ℝ) - 1) := by
      have : (0 : ℝ) ≤ (l i : ℝ) - 1 := by linarith
      positivity
    nlinarith
  -- the position at `j₁`
  set y0 : ι → ℂ := fun i => pos (S i).comp (j1 i) (v i) ((S i).ze (v i) (j1 i) (s i)) with hy0
  set W0 : ℂ := -1 - υ / 800 with hW0
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, -W0 - t ∈ slitPlane := fun t ht => slit_of hυn hυ2 ht
  obtain ⟨hxc, hxd⟩ := flow_path hslit
  have hy0lim : Tendsto y0 U (𝓝 (Lw (W0 + ((0 : ℝ) : ℂ)))) :=
    outgoing_position_limit H hk hj1t hj1r hj1l hjv hlv hBj hdown hυn hυ2
  -- the flow over `j₁` turns
  obtain ⟨R0, hR0⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  have hR0' : 0 ≤ R0 := (norm_nonneg _).trans (hR0 0 ⟨le_rfl, zero_le_one⟩)
  set Cg := Real.exp (2 * π * (R0 + 2)) + 1 with hCg
  have hCg1 : 1 ≤ Cg := by have := Real.exp_pos (2 * π * (R0 + 2)); linarith
  set ηf := Real.exp (-Cg) / 4 with hηf
  have hηf0 : 0 < ηf := by positivity
  have hpn : ∀ y ∈ Passage.pathNhd (fun t : ℝ => Lw (W0 + t)) 1 (2 * 1), ‖y‖ ≤ R0 + 2 := by
    rintro y ⟨t, ht, hy⟩
    have := norm_le_norm_add_norm_sub' y (Lw (W0 + t))
    linarith [hR0 t ht]
  have hgb : ∀ y : ℂ, ‖y‖ ≤ R0 + 2 → ‖g 0 y‖ ≤ Cg ∧ ‖deriv (g 0) y‖ ≤ Cg :=
    fun _ hy => norm_g_zero_le_and_norm_deriv_le hCg hy
  obtain ⟨εg, hεg, hgc⟩ := g_close (R := R0 + 2) (half_pos hηf0)
  obtain ⟨k₃, J₃, -, h165⟩ := Passage.prop_16_5a H.pass (ε := π) Real.pi_pos (by linarith)
      (R0 + 2) (half_pos hηf0)
  have hy0d : ∀ᶠ i in U, ‖y0 i - Lw (W0 + ((0 : ℝ) : ℂ))‖ ≤ ηf := by
    filter_upwards [Metric.tendsto_nhds.1 hy0lim ηf hηf0] with i a1
    rw [dist_eq_norm] at a1; exact a1.le
  have hflow : ∀ᶠ i in U, ‖pos (S i).comp (j1 i) (v i) ((S i).ze (v i) 0 (s i))‖ ≤ R0 + 1 := by
    filter_upwards [hk.eventually_ge_atTop k₃, hj1t.eventually_ge_atTop J₃, hjv, hj1l,
      hlv.eventually (gt_mem_nhds hεg), hj1r.eventually_ge_atTop (Cg ^ 2 / ηf + 1), hy0d, hdown,
      hdom] with i a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨T, a10, a11⟩ := a9
    have hjv1 := a3 (j1 i) (by omega)
    have hj : (1 : ℝ) ≤ j1 i := by
      have : 0 < Cg ^ 2 / ηf := by positivity
      linarith
    have hj0 : (0 : ℝ) < j1 i := by linarith
    have hG : ∀ y ∈ Passage.pathNhd (fun t : ℝ => Lw (W0 + t)) 1 (2 * 1),
        ‖(y + (S i).comp.D (j1 i) (v i) y) - y - g 0 y / ((j1 i : ℝ) : ℂ)‖ ≤ ηf / (j1 i : ℝ) := by
      intro y hy
      have b1 := (h165 i a1 _ a2 (v i) (hjv1.2.trans (by linarith))).2.2 y (hpn y hy)
      have b2 := hgc _ (hjv1.1.trans_lt a5) y (hpn y hy)
      have e : (y + (S i).comp.D (j1 i) (v i) y) - y - g 0 y / ((j1 i : ℝ) : ℂ)
          = ((j1 i : ℂ) * (S i).comp.D (j1 i) (v i) y - g 0 y) / (j1 i : ℂ) := by
        have : (j1 i : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
        push_cast; field_simp; ring
      rw [e, norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ hj0.le
      have := norm_sub_le_norm_sub_add_norm_sub ((j1 i : ℂ) * (S i).comp.D (j1 i) (v i) y)
        (g ((j1 i : ℂ) * v i) y) (g 0 y)
      linarith
    have hsmall : Real.exp Cg * (‖y0 i - Lw (W0 + ((0 : ℝ) : ℂ))‖ + ηf + Cg ^ 2 / (j1 i : ℝ))
        < 1 := by
      have c1 : Cg ^ 2 / (j1 i : ℝ) ≤ ηf := by
        rw [div_le_iff₀ hj0]
        have := (div_le_iff₀ hηf0).1 (show Cg ^ 2 / ηf ≤ (j1 i : ℝ) by linarith)
        linarith
      have c2 : Real.exp Cg * ηf = 1 / 4 := by
        rw [hηf, mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have c3 : Real.exp Cg * (‖y0 i - Lw (W0 + ((0 : ℝ) : ℂ))‖ + ηf + Cg ^ 2 / (j1 i : ℝ))
          ≤ Real.exp Cg * (ηf + ηf + ηf) := by gcongr
      linarith
    have L1 := Passage.lemma_16_1a (x := fun t : ℝ => Lw (W0 + t)) (g := g 0) (G := fun y => y +
      (S i).comp.D (j1 i) (v i) y) (s₁ := 1) (ϱ := 1) (Cg := Cg) (η := ηf) (N := (j1 i : ℝ)) (U :=
      univ) isOpen_univ le_rfl hj hxd (subset_univ _) (fun y _ => (g0_deriv
      y).differentiableAt.differentiableWithinAt) hCg1 (fun y hy => (hgb y (hpn y hy)).1) (fun y
      hy => (hgb y (hpn y hy)).2) hηf0.le hG le_rfl hsmall (j1 i) (by rw [mul_one])
    rw [div_self hj0.ne', ← pos_iter a8.1] at L1
    have hit : ((S i).comp.F (v i))^[j1 i] ((S i).ze (v i) (j1 i) (s i)) = (S i).ze (v i) 0 (s i)
        := by
      have e : 0 + j1 i = j1 i := by omega
      have := Rec.F_iter_ze (j := 0) (s := s i) T (H.hn i) (j1 i) (by rw [e]; omega) (by
        rw [e]; refine Rec.lower T a11 ?_
        have : (0 : ℝ) ≤ (S i).n := Nat.cast_nonneg _
        have : (j1 i : ℝ) ≤ l i := by exact_mod_cast (by omega : j1 i ≤ l i)
        nlinarith)
      rw [e] at this
      exact this
    rw [hit] at L1
    have := norm_le_norm_add_norm_sub' (pos (S i).comp (j1 i) (v i) ((S i).ze (v i) 0 (s i)))
      (Lw (W0 + ((1 : ℝ) : ℂ)))
    linarith [hR0 1 ⟨zero_le_one, le_rfl⟩]
  -- the derivative at `ζ_0(s)`
  obtain ⟨Cq, hCq, hgq⟩ := g_bdd (M := π) (by linarith) (R0 + 1)
  have hj1v : ∀ᶠ i in U, ‖(j1 i : ℂ) * v i‖ ≤ 2 * π - π := by
    filter_upwards [hjv, hj1l] with i a1 a2
    exact (a1 (j1 i) (by omega)).2.trans (by linarith)
  have hd1 := seq_dF H hk (ε := π) Real.pi_pos (by linarith) hj1t hj1v hflow
  have hd2 := to_one hj1t hd1 (C := Cq) (by
    filter_upwards [hj1v, hflow] with i a1 a2 using (hgq _ _ (by linarith) a2).2)
  have hd3 := dF_ze H hL h0 h1 h203 (κ := 1 / 2) (by norm_num)
  have hfin : ∀ᶠ i in (U : Filter ι), False := by
    filter_upwards [Metric.tendsto_nhds.1 hd2 (1 / 2) (by norm_num), hd3, hOn, hs, hdown]
        with i a1 a2 a3 a4 a5
    have b1 := a2 _ _ _ _ a3 a4.1 a4.2
    rw [ch_pos a5.1, dist_eq_norm, Rec.comp_F] at a1
    rw [Rec.F] at b1
    have : ‖(2 : ℂ)‖ ≤ 1 := by
      have e : (2 : ℂ) = (deriv (f ((S i).c (v i)))^[(S i).n] ((S i).ze (v i) 0 (s i)) + 1)
       - (deriv (f ((S i).c (v i)))^[(S i).n] ((S i).ze (v i) 0 (s i)) - 1) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith
    norm_num at this
  obtain ⟨_, h⟩ := hfin.exists
  exact h
end

end MLC.SibP

/-! ### part M4 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma Rec.ze_cont {R : Rec} {v : ℂ} (T : Bot (R.c v) (R.Bo v) (R.G v)) (j : ℕ) :
    ContinuousOn (R.ze v j) {s | R.G v 0 < (2 : ℝ) ^ (-(R.n * (j + s)))} := by
  refine T.diff.continuousOn.comp (((dp_cont _).comp (continuous_const.mul
    (continuous_const.add continuous_id))).continuousOn) fun s hs => ?_
  simpa [dp_re] using hs

/--
One interval in the proof of Lemma 20.5: the lift of `ζ₀` over a disk without critical values
stays within a
constant times the distance to a critical point, in the chart at `l`. -/
lemma one_interval {R : Rec} {v : ℂ} {l : ℕ} (hE : Est R.comp l v (1 / 400))
    (hl : (0 : ℝ) < l) (hv : ‖(l : ℂ) * v‖ ≤ 2 * cw) {a b : ℝ} {c₀ : ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hcv : ∀ y : ℂ, deriv (R.F v)^[l] y = 0 → (R.F v)^[l] y ∉ ball c₀ ϱ)
    (hz : ∀ s ∈ Icc a b, R.ze v 0 s ∈ closedBall c₀ (ϱ / 2))
    (hc : ContinuousOn (R.ze v l) (Icc a b))
    (hF : ∀ s ∈ Icc a b, (R.F v)^[l] (R.ze v l s) = R.ze v 0 s) {κ : ℂ}
    (hκ : deriv (R.F v)^[l] κ = 0) (hκp : pos R.comp l v κ ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (ha : pos R.comp l v (R.ze v l a) ∈ ball (-1 / 2 : ℂ) (1 / 100)) {K : ℝ}
    (hK : ‖R.comp.b l v (R.ze v l a) - R.comp.b l v κ‖ ≤ K)
    (hKs : 32768 * K / (π * l) ≤ 1 / 100) :
    ∀ s ∈ Icc a b,
      pos R.comp l v (R.ze v l s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖R.comp.b l v (R.ze v l s) - R.comp.b l v (R.ze v l a)‖ ≤ 3 * 32768 * K :=
  by
  obtain ⟨P, hP, hP'⟩ := Rec.poly R v l
  have he := hE.he
  have hen : 0 < ‖R.comp.e l v‖ := norm_pos_iff.2 he
  have hπ := Real.pi_pos
  have ha' : pos R.comp l v (R.ze v l a) ∈ ball (-1 / 2 : ℂ) (1 / 50) :=
    ball_subset_ball (by norm_num) ha
  have hbx : ∀ z : ℂ, R.comp.bx l v (pos R.comp l v z) = R.comp.b l v z := fun z => by
    rw [Comp.bx, ch_pos he]
      -- the distance to the critical point
  have h1 := (hE.bx_lips hl hv ha' hκp).1
  rw [hbx, hbx] at h1
  have hd : ‖κ - R.ze v l a‖ ≤ ‖R.comp.e l v‖ * (K / (π * l)) :=
    by
    have e :
      κ - R.ze v l a = R.comp.e l v * (pos R.comp l v κ - pos R.comp l v (R.ze v l a)) := by
      rw [pos, pos]; field_simp; ring
    rw [e, norm_mul, norm_sub_rev]
    gcongr
    rw [le_div_iff₀ (by positivity)]; linarith
  have hlift :=
    lift_disk P hϱ (b := c₀)
      (fun x hx => by
        rw [hP'] at hx; rw [show P.eval x = (R.F v)^[l] x from congrFun hP x]
        exact hcv x hx)
      hc
      (fun s hs => by
        rw [show P.eval (R.ze v l s) = _ from congrFun hP _, hF s hs]
        exact hz s hs)
      (κ := κ) (by rw [hP']; exact hκ)
  intro s hs
  have h2 := hlift s hs
  have h3 :
    ‖pos R.comp l v (R.ze v l s) - pos R.comp l v (R.ze v l a)‖ ≤ 32768 * K / (π * l) :=
    by
    have e :
      pos R.comp l v (R.ze v l s) - pos R.comp l v (R.ze v l a) =
        (R.ze v l s - R.ze v l a) / R.comp.e l v :=
      by rw [pos, pos]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ hen]
    calc
      _ ≤ 32768 * ‖κ - R.ze v l a‖ := h2
      _ ≤ 32768 * (‖R.comp.e l v‖ * (K / (π * l))) := by gcongr
      _ = _ := by ring
  have h4 : pos R.comp l v (R.ze v l s) ∈ ball (-1 / 2 : ℂ) (1 / 50) :=
    by
    rw [mem_ball, dist_eq_norm] at ha ⊢
    have :=
      norm_sub_le_norm_sub_add_norm_sub (pos R.comp l v (R.ze v l s))
        (pos R.comp l v (R.ze v l a)) (-1 / 2)
    linarith
  refine ⟨h4, ?_⟩
  have h5 := (hE.bx_lips hl hv h4 ha').2
  rw [hbx, hbx] at h5
  calc
    _ ≤ _ := h5
    _ ≤ 3 * π * l * (32768 * K / (π * l)) := by gcongr
    _ = _ := by field_simp

/-- the growth along the intervals is `o(l)` -/
lemma growth_small {ι : Type*} {S : ι → Rec} {L : Filter ι} (hL : Lg S L) {A κ : ℝ}
    (hκ : 0 < κ) :
    ∀ᶠ i in L,
      Real.exp (Real.log (2 * (S i).q) / 100) *
          (l1 (S i).q + A * Real.log (2 * (S i).q) * ls (S i).q) ≤
        κ * ll (S i).q :=
  by
  have hA := abs_nonneg A
  filter_upwards [hL.qr.eventually_ge_atTop 1,
    hL.rpow_small (show (9 / 100 : ℝ) < 1 / 10 by norm_num)
      (show 0 < κ / (4 * (2 + |A| * 200)) by positivity),
    (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 2] with i a1 a2 a3
  set q : ℝ := ((S i).q : ℝ) with hq
  have hq0 : 0 < q := by linarith
  have hl : q ^ (1 / 10 : ℝ) / 2 ≤ ll (S i).q :=
    by
    have := Nat.lt_floor_add_one (q ^ (1 / 10 : ℝ))
    rw [ll]; linarith
  have hlog : Real.log (2 * q) ≤ 200 * q ^ (1 / 100 : ℝ) :=
    by
    have h1 :=
      Real.log_le_rpow_div (x := 2 * q) (by positivity) (show (0 : ℝ) < 1 / 100 by norm_num)
    rw [Real.mul_rpow (by norm_num) hq0.le] at h1
    have h2 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h3 : 0 ≤ q ^ (1 / 100 : ℝ) := by positivity
    nlinarith
  have hexp : Real.exp (Real.log (2 * q) / 100) ≤ 2 * q ^ (1 / 100 : ℝ) :=
    by
    rw [show Real.log (2 * q) / 100 = (1 / 100 : ℝ) * Real.log (2 * q) by ring, ←
      Real.log_rpow (by positivity), Real.exp_log (by positivity),
      Real.mul_rpow (by norm_num) hq0.le]
    have : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    gcongr
  have hl1 : (l1 (S i).q : ℝ) ≤ 2 * q ^ (8 / 100 : ℝ) :=
    by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ q ^ (3 / 50 : ℝ) by positivity)
    have h2 : q ^ (3 / 50 : ℝ) ≤ q ^ (8 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    have h3 : (1 : ℝ) ≤ q ^ (8 / 100 : ℝ) := Real.one_le_rpow a1 (by norm_num)
    rw [l1]; linarith
  have hls : (ls (S i).q : ℝ) ≤ q ^ (1 / 25 : ℝ) := ls_le _
  have hlogls : |A| * Real.log (2 * q) * ls (S i).q ≤ |A| * 200 * q ^ (8 / 100 : ℝ) :=
    by
    have h0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    calc
      |A| * Real.log (2 * q) * ls (S i).q ≤
          |A| * (200 * q ^ (1 / 100 : ℝ)) * q ^ (1 / 25 : ℝ) :=
        by gcongr
      _ = |A| * 200 * (q ^ (1 / 100 : ℝ) * q ^ (1 / 25 : ℝ)) := by ring
      _ ≤ |A| * 200 * q ^ (8 / 100 : ℝ) :=
        by
        rw [← Real.rpow_add hq0]
        gcongr
        norm_num
  have hAl : A * Real.log (2 * q) * ls (S i).q ≤ |A| * Real.log (2 * q) * ls (S i).q :=
    by
    have h0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    gcongr; exact le_abs_self A
  have hsum :
    (l1 (S i).q : ℝ) + A * Real.log (2 * q) * ls (S i).q ≤
      (2 + |A| * 200) * q ^ (8 / 100 : ℝ) :=
    by linarith
  have hsum0 :
    0 ≤ (l1 (S i).q : ℝ) + A * Real.log (2 * q) * ls (S i).q ∨
      (l1 (S i).q : ℝ) + A * Real.log (2 * q) * ls (S i).q < 0 :=
    le_or_gt _ _
  have hprod : q ^ (1 / 100 : ℝ) * q ^ (8 / 100 : ℝ) = q ^ (9 / 100 : ℝ) := by
    rw [← Real.rpow_add hq0]; norm_num
  rcases hsum0 with h | h
  · calc
      _ ≤ 2 * q ^ (1 / 100 : ℝ) * ((2 + |A| * 200) * q ^ (8 / 100 : ℝ)) := by gcongr
      _ = 2 * (2 + |A| * 200) * q ^ (9 / 100 : ℝ) := by rw [← hprod]; ring
      _ ≤ 2 * (2 + |A| * 200) * (κ / (4 * (2 + |A| * 200)) * q ^ (1 / 10 : ℝ)) := by gcongr
      _ = κ * (q ^ (1 / 10 : ℝ) / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  · have :
      Real.exp (Real.log (2 * q) / 100) *
          ((l1 (S i).q : ℝ) + A * Real.log (2 * q) * ls (S i).q) <
        0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) h
    have : 0 ≤ κ * ll (S i).q := by positivity
    linarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/--
The direction step in the proof of Lemma 20.5: "For every `δ > 0` there is `c₄ > 0` such that for
large `p`,
`l_* ≤ |b| ≤ c₄ l` implies `|b/|b| + 1| < δ`", while `ζ_l(s)` is in the outgoing chart at `l`.
-/
theorem direction (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₄ > 0,
      ∀ᶠ i in L,
        ∀ (ρ s : ℝ) (v τ : ℂ),
          On (S i) (1 / 1000) ρ v τ →
            (ls (S i).q : ℝ) ≤ s →
              s ≤ (S i).q - ρ →
                pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈
                    ball (-1 / 2 : ℂ) (1 / 50) →
                  (ls (S i).q : ℝ) ≤
                      ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ →
                    ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤
                        c₄ * ll (S i).q →
                      ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s) /
                              ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ +
                            1‖ <
                        δ :=
  by
  have key :
    ∃ N : ℕ,
      ∀ᶠ i in L,
        ∀ x : ℝ × ℝ × ℂ × ℂ,
          (On (S i) (1 / 1000) x.1 x.2.2.1 x.2.2.2 ∧
              (ls (S i).q : ℝ) ≤ x.2.1 ∧
                x.2.1 ≤ (S i).q - x.1 ∧
                  pos (S i).comp (ll (S i).q) x.2.2.1
                        ((S i).ze x.2.2.1 (ll (S i).q) x.2.1) ∈
                      ball (-1 / 2 : ℂ) (1 / 50) ∧
                    (ls (S i).q : ℝ) ≤
                        ‖(S i).comp.b (ll (S i).q) x.2.2.1
                            ((S i).ze x.2.2.1 (ll (S i).q) x.2.1)‖ ∧
                      ‖(S i).comp.b (ll (S i).q) x.2.2.1
                            ((S i).ze x.2.2.1 (ll (S i).q) x.2.1)‖ ≤
                        1 / ((N : ℝ) + 1) * ll (S i).q) →
            ‖(S i).comp.b (ll (S i).q) x.2.2.1 ((S i).ze x.2.2.1 (ll (S i).q) x.2.1) /
                    ‖(S i).comp.b (ll (S i).q) x.2.2.1
                        ((S i).ze x.2.2.1 (ll (S i).q) x.2.1)‖ +
                  1‖ <
              δ :=
    by
    refine by_ultraN fun U hU1 hU2 x hx => ?_
    by_contra hneg
    have hneg' := Ultrafilter.eventually_not.2 hneg
    have hL' : Lg (S ∘ Prod.snd) (U : Filter (ℕ × ι)) := hL.comp' hU2
    refine
      dir_core (H.comp' Prod.snd) U hL' h0 h1 (hU2.eventually h203) (ρ := fun i => (x i).1)
        (s := fun i => (x i).2.1) (v := fun i => (x i).2.2.1) (τ := fun i => (x i).2.2.2)
        (hx.mono fun i h => h.1) (hx.mono fun i h => ⟨h.2.1, h.2.2.1⟩)
        (hx.mono fun i h => h.2.2.2.1) (hx.mono fun i h => h.2.2.2.2.1) ?_ hδ
        (hneg'.mono fun i h => not_lt.1 h)
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ (inv_top hU1)
    filter_upwards [hx, hL'.l_top.eventually_gt_atTop 0] with i a1 a2
    have a3 : (0 : ℝ) < (ll ((S ∘ Prod.snd) i).q : ℕ) := by exact_mod_cast a2
    rw [div_le_iff₀ a3]; exact a1.2.2.2.2.2
  obtain ⟨N, hN⟩ := key
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hN] with i a1 ρ s v τ b1 b2 b3 b4 b5 b6
  exact a1 (ρ, s, v, τ) ⟨b1, b2, b3, b4, b5, b6⟩

end

end MLC.SibP

/-! ### part M5 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- the units at the turns `m_s` do not vanish -/
lemma e_ne (H : Fam S r) (hL : Lg S L) {ε C : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 1000)
    (h203 : ∀ᶠ i in L, C203 (S i) ε C) :
    ∀ᶠ i in L,
      ∀ (ρ a : ℝ) (v τ : ℂ),
        On (S i) (1 / 1000) ρ v τ →
          (ls (S i).q : ℝ) ≤ a → a ≤ (S i).q - ρ → (S i).comp.e (mt (S i).q ε a) v ≠ 0 :=
  by
  have key :
    ∀ᶠ i in L,
      ∀ x : ℝ × ℝ × ℂ × ℂ,
        (On (S i) (1 / 1000) x.1 x.2.2.1 x.2.2.2 ∧
            (ls (S i).q : ℝ) ≤ x.2.1 ∧ x.2.1 ≤ (S i).q - x.1) →
          (S i).comp.e (mt (S i).q ε x.2.1) x.2.2.1 ≠ 0 :=
    by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    have hπ := Real.pi_gt_three
    obtain ⟨c1, c2, -, -, -⟩ :=
      pair_lim H U hL' h0 h1 (h203.filter_mono hU) (η := fun _ => 1 / 1000) (δ := fun _ =>
        0) (ρ := fun i => (x i).1) (a := fun i => (x i).2.1) (s := fun i => (x i).2.1) (v :=
        fun i => (x i).2.2.1) (τ := fun i => (x i).2.2.2)
        (Eventually.of_forall fun _ => le_rfl)
        (Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩) (hx.mono fun i h => h.1)
        (by
          filter_upwards [hx] with i a1
          refine ⟨a1.2.1, le_rfl, a1.2.2, ?_⟩
          have : (0 : ℝ) ≤ (S i).q := Nat.cast_nonneg _
          by_cases h : (x i).2.1 ≤ (1 - ε / 2) * (S i).q
          · exact Or.inl ⟨h, by linarith, by nlinarith⟩
          · exact Or.inr ⟨not_le.1 h, by linarith⟩)
    have he := seq_e H (hL'.k_top H) (ε := π * ε / 4) (by positivity) (by nlinarith) c1 c2
    exact he.mono fun i h => h.2
  filter_upwards [key] with i a1 ρ a v τ b1 b2 b3 using a1 (ρ, a, v, τ) ⟨b1, b2, b3⟩
private lemma norm_lt_one_hundredth_of_coordinate {B l c : ℝ} {z : ℂ}
    (hl : 0 < l) (hc : c ≤ 1 / (32768 * 100)) (hB : B ≤ c / 2 * l)
    (h : π * l * ‖z - (-1 / 2)‖ ≤ B + l / 200) : ‖z - (-1 / 2)‖ < 1 / 100 := by
  have hc' : c / 2 ≤ 1 / 100 := by linarith only [hc]
  have hsmall := hB.trans (mul_le_mul_of_nonneg_right hc' hl.le)
  have hπl := mul_lt_mul_of_pos_right Real.pi_gt_three hl
  by_contra! hlarge
  have hbound := mul_le_mul_of_nonneg_left hlarge (mul_nonneg Real.pi_pos.le hl.le)
  linarith only [hsmall, hπl, hbound, h, hl]

private lemma chain_growth_monotone {A δ : ℝ} {q : ℕ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    Monotone (fun j : ℕ => (1 + A * δ) ^ j * (l1 q + j * (2 * A) * ls q)) := by
  intro j n hj
  have h1 : (1 + A * δ) ^ j ≤ (1 + A * δ) ^ n :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hA hδ)) hj
  have h2 : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine mul_le_mul h1 (add_le_add_right ?_ _) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
    (Nat.cast_nonneg _)

private lemma chain_growth_bound {A δ C₃ : ℝ} {N q : ℕ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) (hq : 1 ≤ q) (hN : (N : ℝ) ≤ C₃ * Real.log (2 * q))
    (hδC : C₃ * (A * δ) ≤ 1 / 100) :
    (1 + A * δ) ^ N * (l1 q + N * (2 * A) * ls q) ≤
      Real.exp (Real.log (2 * q) / 100) * (l1 q + C₃ * (2 * A) * Real.log (2 * q) * ls q) := by
  have h1 : (1 + A * δ) ^ N ≤ Real.exp (Real.log (2 * q) / 100) := by
    calc (1 + A * δ) ^ N ≤ Real.exp (A * δ) ^ N := by
          gcongr; linarith only [Real.add_one_le_exp (A * δ)]
      _ = Real.exp (N * (A * δ)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (Real.log (2 * q) / 100) := by
          refine Real.exp_le_exp.2 ?_
          have hlog : (0 : ℝ) ≤ Real.log (2 * q) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq
            linarith)
          calc (N : ℝ) * (A * δ) ≤ C₃ * Real.log (2 * q) * (A * δ) := by gcongr
            _ = Real.log (2 * q) * (C₃ * (A * δ)) := by ring
            _ ≤ Real.log (2 * q) * (1 / 100) := by gcongr
            _ = _ := by ring
  have h2 : (l1 q : ℝ) + N * (2 * A) * ls q ≤ l1 q + C₃ * (2 * A) * Real.log (2 * q) * ls q := by
    have : (N : ℝ) * (2 * A) * ls q ≤ C₃ * Real.log (2 * q) * (2 * A) * ls q := by gcongr
    linarith
  calc
    (1 + A * δ) ^ N * (l1 q + N * (2 * A) * ls q) ≤
        Real.exp (Real.log (2 * q) / 100) * (l1 q + N * (2 * A) * ls q) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

private lemma nearby_critical_coordinate {b : ℂ} {coord : ℂ → ℂ} {P : ℂ → Prop}
    {L Cκ δ R : ℝ} (hL : 1 ≤ L) (hCκ : Cκ + 1 ≤ L) (hδ : 0 ≤ δ) (hR : 1 ≤ R)
    (hb : ‖b‖ ≤ R) (hdir : L ≤ ‖b‖ → ‖b / (‖b‖ : ℂ) + 1‖ ≤ δ)
    (hcrit : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ R → ∃ x, P x ∧ ‖coord x + j‖ ≤ Cκ) :
    ∃ x, P x ∧ ‖b - coord x‖ ≤ δ * ‖b‖ + 2 * L := by
  rcases le_or_gt L ‖b‖ with h | h
  · have hnorm := norm_nonneg b
    have hpos : 0 < ‖b‖ := zero_lt_one.trans_le (hL.trans h)
    let j := ⌊‖b‖⌋₊
    have hj : (j : ℝ) ≤ ‖b‖ := Nat.floor_le hnorm
    have hj₁ : 1 ≤ j := Nat.le_floor (by exact_mod_cast hL.trans h)
    obtain ⟨x, hx, hcoord⟩ := hcrit j hj₁ (hj.trans hb)
    have herror : ‖b + (‖b‖ : ℂ)‖ ≤ δ * ‖b‖ := by
      have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show b + (‖b‖ : ℂ) = (‖b‖ : ℂ) * (b / (‖b‖ : ℂ) + 1) by
        field_simp, norm_mul, norm_real, Real.norm_of_nonneg hnorm, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hdir h) hnorm
    have hfloor : ‖(‖b‖ : ℂ) - j‖ ≤ 1 := by
      have hlt := Nat.lt_floor_add_one ‖b‖
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hj)]
      linarith only [hlt]
    refine ⟨x, hx, ?_⟩
    rw [show b - coord x = (b + (‖b‖ : ℂ)) - ((‖b‖ : ℂ) - j) - (coord x + j) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hcoord).trans ?_)
    linarith only [herror, hfloor, hCκ, hL]
  · obtain ⟨x, hx, hcoord⟩ := hcrit 1 le_rfl (by simpa only [Nat.cast_one] using hR)
    refine ⟨x, hx, ?_⟩
    rw [show b - coord x = (b + 1) - (coord x + (1 : ℕ)) by push_cast; ring]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hcoord).trans ?_)
    rw [norm_one]
    linarith only [h, hCκ, mul_nonneg hδ (norm_nonneg b)]

private lemma chain_step_bound {l δ c B L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1 / 100) (hc : c ≤ 1 / (32768 * 100)) (hB : B ≤ c / 2 * l)
    (hL : 32768 * (2 * L) ≤ 1 / 200 * (π * l)) :
    32768 * (δ * B + 2 * L) / (π * l) ≤ 1 / 100 := by
  have hB' : B ≤ 1 / (32768 * 100) / 2 * l :=
    hB.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) hl.le)
  have hδB := mul_le_mul_of_nonneg_left hB' hδ
  have hsmall := mul_le_mul_of_nonneg_right hδ₁
    (show 0 ≤ 1 / (32768 * 100) / 2 * l by positivity)
  have hπ := mul_lt_mul_of_pos_right Real.pi_gt_three hl
  rw [div_le_iff₀ (mul_pos Real.pi_pos hl)]
  nlinarith only [hδB, hsmall, hL, hπ, hl]

/-- **[Jas26b, Lemma 20.5]** "For large `p`, if `q^{3/20} ≤ ρ ≤ q^{1/4}` and `|τ| ≤ ηρ`, then
`ζ_l(s)` lies within
`1/50` of `-1/2` in the chart at `l` and `|b_l(ζ_l(s))| = o(l)` (`-4 ≤ s ≤ q - ρ`), (20.7)."

`η` is the constant of Lemma 20.4 (`lemma_20_4`), and the statement holds for every smaller `η` too.
Hypotheses:
* `h194`: the conclusion of [Jas26b, Lemma 19.4] (NEW), as stated in the paper: at every parameter
  with
  `|T - q| ≤ q^{1/4}`, for `-4 ≤ s ≤ l_*` the point `ζ_l(s)` is defined (`G_c(0) < 2^{-n(l+s)}`),
  lies within `1/50` of
  `-1/2` in the chart at `l`, and `b_l(ζ_l(s)) = o(l₁)` uniformly in `s`. It is not proved in this
  file.
* `hcrit`: the paragraph "Critical points" of the proof of Lemma 20.5 (NEW): there are `c' > 0`
  and `C` such that for
  `1 ≤ i ≤ c' l` there is a critical point `κ_i` of `F^l` in the outgoing chart at `l` with
  `b_l(κ_i) = -i + O(1)`. The
  paper derives it from [Jas26b, Lemma 18.5, Proposition 18.4] (the zero `τ_*` of `Ψ`) and Lemma
  20.1(b) (holomorphic
  motion of the roots of `f^j = 0`, [Sło91], ACCEPTED), with `c' = c'_2/2`; that derivation is not
  formalized here. -/
theorem lemma_20_5 (H : Fam S r) (hL : Lg S L)
    (h194 : ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ)
          + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q)
    (hcrit : ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ) :
    ∃ η > 0, η ≤ cw / 10 ∧ η ≤ 1 / 1000 ∧ ∀ κ > 0, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i)
        η ρ v τ →
      ∀ s ∈ Icc (-4 : ℝ) ((S i).q - ρ),
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * ll (S i).q := by
  obtain ⟨ε, η, c₃, C₃, h0, h1, hη0, hηcw, hη1, hc₃, hC₃, ⟨C, hC, h203⟩, -, hcov⟩ := lemma_20_4 H hL
  obtain ⟨c', hc', Cκ, hcr⟩ := hcrit
  set A : ℝ := 3 * 32768 with hA
  set δ : ℝ := 1 / (C₃ * A * 100 + 100) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_pos hC₃ (show (0 : ℝ)
        < A by norm_num)]
  have hδC : C₃ * (A * δ) ≤ 1 / 100 := by
    rw [hδ, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨c₄₀, hc₄₀, hdir⟩ := direction H hL h0 h1 h203 hδ0
  set c₄ := min c₄₀ (min c' (1 / (32768 * 100))) with hc₄
  have hc₄0 : 0 < c₄ := by positivity
  have hc₄1 : c₄ ≤ c₄₀ := min_le_left _ _
  have hc₄2 : c₄ ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hc₄3 : c₄ ≤ 1 / (32768 * 100) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη0, hηcw, hη1, fun κ hκ => ?_⟩
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  have hk := hL.k_top H
  have hlt := hL.l_top
  -- `l_*` is small compared with `l`
  have hls_l : ∀ᶠ i in L, 32768 * (2 * (ls (S i).q : ℝ)) ≤ 1 / 200 * (π * ll (S i).q) ∧
      (ls (S i).q : ℝ) ≤ ll (S i).q := by
    filter_upwards [hL.rpow_small (show (1 / 25 : ℝ) < 1 / 10 by norm_num)
      (show (0 : ℝ) < 1 / (65536 * 400) by norm_num),
      (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 2] with i a1 a2
    have b1 := ls_le (S i).q
    have b2 : ((S i).q : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ ll (S i).q := by
      have := Nat.lt_floor_add_one (((S i).q : ℝ) ^ (1 / 10 : ℝ))
      rw [ll]; linarith
    constructor <;> nlinarith
  -- `l |v|` is small
  have hlv : ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) η ρ v τ → ((ll (S i).q : ℝ) : ℝ)
      * ‖v‖ ≤ cw := by
    filter_upwards [On.basic H hL, hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num)
      (show 0 < cw / (4 * π) by positivity)] with i a1 a2 ρ v τ hOn
    obtain ⟨-, -, -, -, b5, -⟩ := a1 _ _ _ _ (hη1.trans (by norm_num)) hOn
    rw [Real.rpow_one] at a2
    have := ll_le (S i).q
    calc (ll (S i).q : ℝ) * ‖v‖ ≤ cw / (4 * π) * (S i).q * ‖v‖ := by gcongr; linarith
      _ = cw / (4 * π) * ((S i).q * ‖v‖) := by ring
      _ ≤ cw / (4 * π) * (4 * π) := by gcongr
      _ = cw := by field_simp
  filter_upwards [h194 κ hκ, h194 1 one_pos, hcr, hdir, hcov, On.basic H hL,
      hk.eventually_ge_atTop k₁,
    hlt.eventually_ge_atTop (max J₁ 1), hls_l, hlv, growth_small hL (A := C₃ * (2 * A))
        (lt_min hκ (half_pos hc₄0)),
    growth_small hL (A := 0) one_pos, hL.l_small, e_ne H hL h0 h1 h203,
        hL.ls_top.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.comp hL.ls_top).eventually_ge_atTop (Cκ + 1),
    (tendsto_natCast_atTop_atTop.comp hlt).eventually_ge_atTop (2 / c'),
        hL.q_top.eventually_ge_atTop 1]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 ρ v τ hOn s hs
  set l := ll (S i).q with hl
  set q := (S i).q with hq
  simp only [max_le_iff] at a8
  simp only [Function.comp] at a16 a17
  obtain ⟨b1, b2, b3, -, b5, b6, T⟩ := a6 _ _ _ _ (hη1.trans (by norm_num)) hOn
  have hOn' : On (S i) (1 / 1000) ρ v τ := hOn.mono hη1 b1.le
  have hl0 : (0 : ℝ) < l := by exact_mod_cast a8.2
  have hlv2 : ‖(l : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]; linarith [a10 ρ v τ hOn]
  have E := (hest i a7 l a8.1 v hlv2).2
  have hexp1 : 1 ≤ Real.exp (Real.log (2 * q) / 100) := Real.one_le_exp (by
    have : (0 : ℝ) ≤ Real.log (2 * q) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ q := by exact_mod_cast a18
      linarith)
    positivity)
  have hl1l : (l1 q : ℝ) ≤ l := by
    have := a12; simp only [zero_mul, add_zero, one_mul] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) (l1 q)]
  rcases le_or_gt s (ls q) with hsl | hsl
  · -- `s ≤ l_*`: Lemma 19.4
    obtain ⟨-, c2, c3⟩ := a1 v τ hOn.T b3 s ⟨hs.1, hsl⟩
    exact ⟨c2, c3.trans (by gcongr)⟩
  -- `s ≥ l_*`: the intervals of Lemma 20.4
  obtain ⟨N, hN, x, x0, xN, hx⟩ := a5 ρ v τ hOn
  have hρl : (l : ℝ) + 5 ≤ ρ := a13.1.trans hOn.lo
  have hdomG : ∀ t : ℝ, t ≤ q - ρ → (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((l : ℝ) + t))) :=
      fun t ht =>
    hOn.dom (H.hn i) (by linarith)
  have hlq : l < q := by
    have : (l : ℝ) < q := by linarith [a13.2, hOn.lo]
    exact_mod_cast this
  have hF : ∀ t : ℝ, t ≤ q - ρ → ((S i).F v)^[l] ((S i).ze v l t) = (S i).ze v 0 t := by
    intro t ht
    have e : 0 + l = l := by omega
    have := Rec.F_iter_ze (j := 0) (s := t) T (H.hn i) l (by rw [e]; exact hlq)
      (by rw [e]; exact hdomG t ht)
    rw [e] at this; exact this
  have hmono : ∀ j ≤ N, x 0 ≤ x j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (hx j (by omega)).2.1
  -- the bound along the chain
  set M : ℕ → ℝ := fun j => (1 + A * δ) ^ j * (l1 q + j * (2 * A) * ls q) with hM
  have hM0 : ∀ j, 0 ≤ M j := fun j => by positivity
  have hA0 : 0 ≤ A := by norm_num [hA]
  have hMmono := chain_growth_monotone (q := q) hA0 hδ0.le
  have hMN : M N ≤ min κ (c₄ / 2) * l := by
    refine le_trans ?_ a11
    exact chain_growth_bound hA0 hδ0.le a18 hN hδC
  have claim : ∀ j ≤ N, ∀ t ∈ Icc (x 0) (x j),
      pos (S i).comp l v ((S i).ze v l t) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
      ‖(S i).comp.b l v ((S i).ze v l t)‖ ≤ M j := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      have ht' : t = ls q := by rw [← x0]; exact le_antisymm ht.2 ht.1
      have ht4 : -4 ≤ t := ht'.symm ▸ (show (-4 : ℝ) ≤ ls q from
        (by norm_num : (-4 : ℝ) ≤ 0).trans (Nat.cast_nonneg _))
      obtain ⟨-, c2, c3⟩ := a2 v τ hOn.T b3 t ⟨ht4, ht'.le⟩
      exact ⟨c2, by simpa [hM] using c3⟩
    | succ j ih =>
      intro hj t ht
      obtain ⟨g1, g2, g3, g4, g5⟩ := hx j (by omega)
      rcases le_or_gt t (x j) with htj | htj
      · obtain ⟨c1, c2⟩ := ih (by omega) t ⟨ht.1, htj⟩
        exact ⟨c1, c2.trans (hMmono (Nat.le_succ j))⟩
      · set a := x j with ha
        obtain ⟨p1, p2⟩ := ih (by omega) a ⟨hmono j (by omega), le_rfl⟩
        set B := ‖(S i).comp.b l v ((S i).ze v l a)‖ with hB
        have hBc : B ≤ c₄ / 2 * l := p2.trans ((hMmono (by omega : j ≤ N)).trans (hMN.trans (by
            gcongr; exact min_le_right _ _)))
        have p3 : pos (S i).comp l v ((S i).ze v l a) ∈ ball (-1 / 2 : ℂ) (1 / 100) :=
          mem_ball_iff_norm.2
            (norm_lt_one_hundredth_of_coordinate hl0 hc₄3 hBc (pos_of_b E hl0 hlv2 p1))
        -- Select a critical point with a nearby outgoing coordinate.
        have hindex : 1 ≤ c' * (l : ℝ) := by
          have h := (div_le_iff₀ hc').1 a17
          linarith only [h]
        have hc₄half : c₄ / 2 ≤ c₄ := div_le_self hc₄0.le (by norm_num)
        have hlimit : B ≤ c' * l :=
          hBc.trans (mul_le_mul_of_nonneg_right (hc₄half.trans hc₄2) hl0.le)
        have hdirB : (ls q : ℝ) ≤ B →
            ‖(S i).comp.b l v ((S i).ze v l a) / (B : ℂ) + 1‖ ≤ δ := fun hB =>
          (a4 ρ a v τ hOn' g1 (g2.trans g3) p1 hB
            (hBc.trans (mul_le_mul_of_nonneg_right (hc₄half.trans hc₄1) hl0.le))).le
        obtain ⟨κ₀, ⟨hκ₀, hκp⟩, hKb⟩ := nearby_critical_coordinate
          (coord := (S i).comp.b l v) (b := (S i).comp.b l v ((S i).ze v l a))
          (P := fun x => deriv ((S i).F v)^[l] x = 0 ∧
            pos (S i).comp l v x ∈ ball (-1 / 2 : ℂ) (1 / 50))
          (by exact_mod_cast a15) a16 hδ0.le hindex hlimit hdirB
          (fun j hj hj' => by
            obtain ⟨x, hx, hx', hcoord⟩ := a3 ρ v τ hOn' j hj hj'
            exact ⟨x, ⟨hx, hx'⟩, hcoord⟩)
        -- the interval
        have hne := a14 ρ a v τ hOn' g1 (g2.trans g3)
        have hϱ : 0 < c₃ * ‖(S i).comp.e (mt q ε a) v‖ :=
          mul_pos hc₃ (norm_pos_iff.2 hne)
        have hKs : 32768 * (δ * B + 2 * ls q) / (π * l) ≤ 1 / 100 :=
          chain_step_bound hl0 hδ0.le hδ1 hc₄3 hBc a9.1
        have hint := one_interval E hl0 hlv2 hϱ g4 g5 ((Rec.ze_cont T l).mono fun t ht => hdomG t
            (ht.2.trans g3))
          (fun t ht => hF t (ht.2.trans g3)) hκ₀ hκp p3 hKb hKs t ⟨htj.le, ht.2⟩
        refine ⟨hint.1, ?_⟩
        have h1 := norm_le_norm_add_norm_sub' ((S i).comp.b l v ((S i).ze v l t))
            ((S i).comp.b l v ((S i).ze v l a))
        have h2 : (1 : ℝ) ≤ (1 + A * δ) ^ (j + 1) :=
          one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num [hA]) hδ0.le))
        have hsucc : M (j + 1) =
            (1 + A * δ) * M j + (1 + A * δ) ^ (j + 1) * (2 * A * ls q) := by
          simp only [hM]
          push_cast
          ring
        have h4 : 2 * A * (ls q : ℝ) ≤ (1 + A * δ) ^ (j + 1) * (2 * A * ls q) :=
          le_mul_of_one_le_left (by positivity) h2
        have h5 : A * (δ * B) ≤ A * (δ * M j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p2 hδ0.le) (by norm_num [hA])
        have h6 : ‖(S i).comp.b l v ((S i).ze v l t) -
            (S i).comp.b l v ((S i).ze v l a)‖ ≤ A * (δ * B + 2 * ls q) := hint.2
        rw [hsucc]
        linarith only [h1, p2, h4, h5, h6]
  obtain ⟨c1, c2⟩ := claim N le_rfl s ⟨by rw [x0]; exact hsl.le, by rw [xN]; exact hs.2⟩
  exact ⟨c1, c2.trans (hMN.trans (by gcongr; exact min_le_left _ _))⟩

end

end MLC.SibP

/-! ### part M6 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma UU_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + Real.log (2 * x) ^ 2) / x ^ b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log 2 ^ 2) / x ^ b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hb)
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ b) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ (b / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (half_pos hb)).tendsto_div_nhds_zero
  have h4 := (h1.add (h2.const_mul (2 * Real.log 2))).add (h3.pow 2)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have e1 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
  have e2 : x ^ b = (x ^ (b / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have e3 : 0 < x ^ (b / 2) := Real.rpow_pos_of_pos hx _
  rw [e1, e2]
  field_simp
  ring

section
variable {ι : Type*} {S : ι → Rec} {L : Filter ι}

/--
The hypothesis `Lg` holds for records with `q = ⌊p^{θ/2}⌋` (Section 14.1), `θ > 0`, along any
filter on which
`p → ∞`. -/
lemma Lg.of_theta {θ : ℝ} (hθ : 0 < θ) (hq : ∀ i, (S i).q = ⌊((S i).p : ℝ) ^ (θ / 2)⌋₊)
    (hp : Tendsto (fun i => (S i).p) L atTop) : Lg S L :=
  by
  have hp' : Tendsto (fun i => ((S i).p : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hp
  have hy : Tendsto (fun i => ((S i).p : ℝ) ^ (θ / 2)) L atTop :=
    (tendsto_rpow_atTop (half_pos hθ)).comp hp'
  refine ⟨?_, fun a ha => ?_⟩
  · have := (tendsto_nat_floor_atTop (α := ℝ)).comp hy
    refine this.congr fun i => ?_
    simp [hq i]
  · have hr := (UU_ratio (b := a * (θ / 2)) (by positivity)).comp hp'
    have hr2 := hr.const_mul ((2 : ℝ) ^ a)
    rw [mul_zero] at hr2
    refine squeeze_zero' (Eventually.of_forall fun i => by unfold UU; positivity) ?_ hr2
    filter_upwards [hy.eventually_ge_atTop 1, hp'.eventually_gt_atTop 0] with i a1 a2
    simp only [Function.comp]
    set y := ((S i).p : ℝ) ^ (θ / 2)
    have hfl : y / 2 ≤ (S i).q := by
      rw [hq i]
      have := Nat.lt_floor_add_one y
      have : (1 : ℝ) ≤ ⌊y⌋₊ := by
        exact_mod_cast
          Nat.one_le_iff_ne_zero.2 (by intro h; rw [Nat.floor_eq_zero] at h; linarith)
      linarith
    have hpow : (y / 2) ^ a ≤ ((S i).q : ℝ) ^ a :=
      Real.rpow_le_rpow (by positivity) hfl ha.le
    have hy2 : (y / 2) ^ a = ((S i).p : ℝ) ^ (a * (θ / 2)) / 2 ^ a := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul a2.le, mul_comm]
    have hU : 0 ≤ UU (S i).p := by unfold UU; positivity
    have hpos : 0 < ((S i).p : ℝ) ^ (a * (θ / 2)) := Real.rpow_pos_of_pos a2 _
    have h2a : 0 < (2 : ℝ) ^ a := by positivity
    calc
      UU (S i).p / ((S i).q : ℝ) ^ a ≤ UU (S i).p / ((S i).p ^ (a * (θ / 2)) / 2 ^ a) := by
        rw [← hy2]; gcongr
      _ = 2 ^ a * ((1 + Real.log (2 * (S i).p) ^ 2) / (S i).p ^ (a * (θ / 2))) := by
        unfold UU; field_simp

end

end MLC.SibP

/-! ### part M7 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- **[Jas26b, Lemma 20.5] in the form of the field `Chains.Ray.lem205`**: along the parameter
ray, at the depth
`nd`, `q - 4 ≤ d ≤ 2q - ρ`, the outgoing coordinate `b_l(z_{(q-l)n})` of the critical orbit is
`o(l)`. Here (20.1)
with `m = 0`, `j = q - l` identifies `z_{(q-l)n}` with `ζ_l(d - q)`, and `lemma_20_5` (with its
hypotheses `h194`,
`hcrit`) applies at `s = d - q`. The field `Ray.lem205` asks for the bound `ε(q) l` with a
function `ε` of `q` alone;
here it is `κ l` for every `κ > 0`, eventually along `L`. -/
theorem lemma_20_5_ray (H : Fam S r) (hL : Lg S L)
    (h194 : ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ)
          + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q)
    (hcrit : ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ) :
    ∃ η > 0, η ≤ cw / 10 ∧ η ≤ 1 / 1000 ∧ ∀ κ > 0, ∀ᶠ i in L, ∀ ρ : ℝ,
      ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → ∀ d : ℝ, ((S i).q : ℝ)
          - 4 ≤ d →
      d ≤ 2 * (S i).q - ρ → ∀ v τ : ℂ, (S i).OnRay v d → Tq (S i).q v τ → ‖τ‖ ≤ η * ρ →
      ‖(S i).comp.b (ll (S i).q) v ((S i).z v ((S i).n * ((S i).q - ll (S i).q)))‖ ≤ κ * ll (S
          i).q := by
  obtain ⟨η, hη0, hηcw, hη1, h205⟩ := lemma_20_5 H hL h194 hcrit
  refine ⟨η, hη0, hηcw, hη1, fun κ hκ => ?_⟩
  filter_upwards [h205 κ hκ, hL.l_small, On.basic H hL] with i a1 a2 a3 ρ hlo hhi d hd1 hd2 v τ hR
      hT hτ
  have hq := H.q2 i
  have hlq : ll (S i).q < (S i).q := by
    have : (ll (S i).q : ℝ) < (S i).q := by linarith [a2.1, a2.2]
    exact_mod_cast this
  have hG : (S i).G v 0 ≤ (2 : ℝ) ^ (-((S i).n * ((S i).q - 4 : ℝ))) := by
    rw [hR.1]
    have : (1 : ℝ) ≤ (S i).n := by exact_mod_cast H.hn i
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hOn : On (S i) η ρ v τ := ⟨hT, hlo, hhi, hτ, hG⟩
  obtain ⟨-, -, -, -, -, -, T⟩ := a3 _ _ _ _ (hη1.trans (by norm_num)) hOn
  have hR' : (S i).OnRay v ((((0 : ℕ) : ℝ) + 1) * (S i).q + (d - (S i).q)) := by
    convert hR using 2; push_cast; ring
  have hz := Rec.z_eq_ze T (H.hn i) (m := 0) (j := (S i).q - ll (S i).q) (by omega) (by omega)
      hR' hq
  have e1 : (S i).q - ((S i).q - ll (S i).q) = ll (S i).q := by omega
  have e2 : 0 * (S i).q + ((S i).q - ll (S i).q) = (S i).q - ll (S i).q := by omega
  rw [e1, e2] at hz
  rw [hz]
  exact (a1 ρ v τ hOn (d - (S i).q) ⟨by linarith, by linarith⟩).2

end

end MLC.SibP

/-! ### part M8 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

/--
The point `z_{(mq+J)n} = ζ_{q-J}(s)` and the point `w(q - J + s)` of the portrait ray (proof of
Lemma 20.6, first
range): both have the depth `n(j + s)`, `j = q - J`, and their angles differ by `(γ_j - ϑ₀)/2 <
2^{-n(j-1)}`
(Proposition 14.1(d)); Koebe's theorems, through `near_pt`, with an omitted point `P` of larger
depth.
-/
lemma Rec.ze_w {R : Rec} {v : ℂ} (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 2 ≤ R.n)
    (hAB : R.A < R.B) (hB : R.B < 2 ^ R.n - 1) (hq : 2 ≤ R.q) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j < R.q) {s : ℝ} (hs : s ≤ -4) (hd : 0 ≤ (j : ℝ) + s) {P : ℂ}
    (h0 : R.G v 0 ≤ (2 : ℝ) ^ (-(R.n * ((j : ℝ) + s) + 1)))
    (hP : R.G v P ≤ (2 : ℝ) ^ (-(R.n * ((j : ℝ) + s) + 1))) :
    ‖R.ze v j s - R.w v ((j : ℝ) + s)‖ ≤
      32 * ‖R.w v ((j : ℝ) + s) - P‖ * (4 * (2 : ℝ) ^ (R.n * (1 + s))) :=
  by
  have hn1 : 1 ≤ R.n := by omega
  have hn' : (2 : ℝ) ≤ R.n := by exact_mod_cast hn
  set d := (R.n : ℝ) * ((j : ℝ) + s) with hd'
  have hd0 : 0 ≤ d := by positivity
  have hG : R.G v 0 < (2 : ℝ) ^ (-d) :=
    h0.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
  obtain ⟨m, hm⟩ := Sib.half_angle (A := R.A) (B := R.B) hn1 hj
  obtain ⟨g1, g2, -⟩ := Sib.gam_bounds hn1 hAB hB hq h1 hj.le
  set x := 2 ^ (R.n - 1) * R.th0 with hx
  set x' := x + (R.ga j - R.th0) / 2 with hx'
  have e1 : R.ze v j s = R.Bo v (dp x' d) :=
    by
    rw [ze]
    refine Bo_congr T rfl (by simpa [hd'] using hG) ⟨m, ?_⟩
    rw [ga, hm, hx', hx, th0, ga]
  have hγ0 : 0 < R.ga j - R.th0 := by rw [ga, th0]; exact g1
  have hγ1 : R.ga j - R.th0 ≤ (2 : ℝ) ^ (-(R.n * ((j : ℝ) - 1))) :=
    by
    rw [ga, th0]
    refine g2.le.trans (le_of_eq ?_)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, Nat.cast_mul,
      Nat.cast_sub (by omega)];
    simp
  have hgap : 2 * π * |x' - x| * (2 : ℝ) ^ d ≤ 4 * (2 : ℝ) ^ (R.n * (1 + s)) :=
    by
    have h1 : |x' - x| = (R.ga j - R.th0) / 2 := by
      rw [hx', add_sub_cancel_left, abs_of_pos (by linarith)]
    rw [h1]
    have h2 :
      (2 : ℝ) ^ (-(R.n * ((j : ℝ) - 1))) * (2 : ℝ) ^ d = (2 : ℝ) ^ (R.n * (1 + s)) := by
      rw [← Real.rpow_add two_pos]; congr 1; rw [hd']; ring
    have h3 : 0 < (2 : ℝ) ^ d := by positivity
    calc
      2 * π * ((R.ga j - R.th0) / 2) * (2 : ℝ) ^ d = π * ((R.ga j - R.th0) * (2 : ℝ) ^ d) :=
        by ring
      _ ≤ 4 * ((2 : ℝ) ^ (-(R.n * ((j : ℝ) - 1))) * (2 : ℝ) ^ d) := by
        refine mul_le_mul Real.pi_le_four (by gcongr) (by positivity) (by norm_num)
      _ = _ := by rw [h2]
  have h16 : 4 * (2 : ℝ) ^ (R.n * (1 + s)) ≤ 1 / 4 :=
    by
    have : (2 : ℝ) ^ (R.n * (1 + s)) ≤ (2 : ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h4 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [Real.rpow_neg two_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast];
      norm_num
    rw [h4] at this; linarith
  have := near_pt T (x := x) (x' := x') (d := d) (by linarith) h0 hP (hgap.trans h16)
  rw [e1]
  have ew : R.w v ((j : ℝ) + s) = R.Bo v (dp x d) := rfl
  rw [ew]
  refine this.trans ?_
  gcongr

/--
The step integrals (Section 20.1): in a pole-free neighborhood of the chart at `J`, the
coordinates at `J` and at
`y ≥ J` of a point differ by the sum of the step integrals from `u_J` to `u_y`, which is `y - J +
O((y - J)/J²)`
(Lemma 16.6). The primitive is taken in the chart at `K`. -/
lemma step_sum {c : Comp} {v : ℂ} {C δ δ' : ℝ} (h6 : StepInt C) (hC : 0 < C) {K J y : ℕ}
    (hJy : J ≤ y) (hEK : Est c K v δ) (hE : ∀ j, J ≤ j → j < y → Est c j v δ')
    (hJ : 64 * C0 ≤ J) (hJ0 : (0 : ℝ) < J)
    (hu : ∀ j, J ≤ j → j ≤ y → c.u j v ∈ c.ch K v '' Passage.Nn) {P : ℂ}
    (hP : P ∈ c.ch K v '' Passage.Nn) :
    ‖c.A J v P - c.A y v P - ((y : ℂ) - J)‖ ≤
      ((y : ℝ) - J) * (64 * C * C0 ^ 2 / (J : ℝ) ^ 2) :=
  by
  obtain ⟨Φ, -, hΦ⟩ := hEK.exists_prim
  have key :
    ∀ k,
      J ≤ k →
        k ≤ y →
          ‖Φ (c.u k v) - Φ (c.u J v) - ((k : ℂ) - J)‖ ≤
            ((k : ℝ) - J) * (64 * C * C0 ^ 2 / (J : ℝ) ^ 2) :=
    by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hky
      have hk' : (J : ℝ) ≤ k := by exact_mod_cast hk
      have hs :=
        (hE k hk (by omega)).step_int h6 (by linarith) (hJ.trans hk') (x := 0)
          Passage.zero_mem_Nn
      simp only [Comp.ch, mul_zero, add_zero] at hs
      have hF : c.F v (c.u k v) = c.u (k + 1) v := by
        rw [Comp.u, Comp.u, Function.iterate_succ_apply']
      rw [hF, hΦ _ (hu k hk (by omega)) _ (hu (k + 1) (by omega) hky)] at hs
      have h1 := ih (by omega)
      have h2 : 64 * C * C0 ^ 2 / (k : ℝ) ^ 2 ≤ 64 * C * C0 ^ 2 / (J : ℝ) ^ 2 :=
        by
        have : 0 ≤ 64 * C * C0 ^ 2 := by have := Passage.C0_pos; positivity
        gcongr
      have e :
        Φ (c.u (k + 1) v) - Φ (c.u J v) - (((k + 1 : ℕ) : ℂ) - J) =
          (Φ (c.u k v) - Φ (c.u J v) - ((k : ℂ) - J)) +
            (Φ (c.u (k + 1) v) - Φ (c.u k v) - 1) :=
        by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      push_cast
      nlinarith
  have hA : c.A J v P - c.A y v P = Φ (c.u y v) - Φ (c.u J v) := by
    rw [Comp.A, Comp.A, hΦ _ (hu J le_rfl hJy) _ hP, hΦ _ (hu y hJy le_rfl) _ hP]; ring
  rw [hA]
  exact key y hJy le_rfl

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/--
(16.3) along sequences, for the origins: if `j/J → σ ∈ [1/2, 1]` and `Jv → 0`, then the unit at
`j` is
`(1 + o(1)) e_J` and the origin `u_j` has the position `posU(σ, 0) + o(1)` in the chart at `J`.
-/
lemma seq_posJ (H : Fam S r) (hL : Lg S L) {j J : ι → ℕ} {v : ι → ℂ} {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hJ : Tendsto J L atTop)
    (hjJ : Tendsto (fun i => (j i : ℝ) / J i) L (𝓝 σ))
    (hv : Tendsto (fun i => (J i : ℂ) * v i) L (𝓝 0)) :
    Tendsto (fun i => (S i).comp.e (j i) (v i) / (S i).comp.e (J i) (v i)) L (𝓝 1) ∧
      Tendsto (fun i => pos (S i).comp (J i) (v i) ((S i).comp.u (j i) (v i))) L
        (𝓝 (posU σ 0)) :=
  by
  have hπ := Real.pi_pos
  have hJr : Tendsto (fun i => ((J i : ℕ) : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp hJ
  have hr1 : ∀ᶠ i in L, (j i : ℝ) / J i ∈ Icc (1 / 4 : ℝ) 2 :=
    hjJ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hJ1 := hJr.eventually_gt_atTop 0
  have hjr : Tendsto (fun i => ((j i : ℕ) : ℝ)) L atTop :=
    by
    refine tendsto_atTop_mono' L ?_ (hJr.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [hr1, hJ1] with i a1 a2
    have := a1.1; rw [le_div_iff₀ a2] at this; linarith
  have hj : Tendsto j L atTop := tendsto_natCast_atTop_iff.1 hjr
  have hjv : Tendsto (fun i => (j i : ℂ) * v i) L (𝓝 0) :=
    by
    have :
      Tendsto (fun i => (((j i : ℝ) / J i : ℝ) : ℂ) * ((J i : ℂ) * v i)) L
        (𝓝 ((σ : ℂ) * 0)) :=
      ((Complex.continuous_ofReal.tendsto σ).comp hjJ).mul hv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hJ1] with i a1
    have : (J i : ℂ) ≠ 0 := by exact_mod_cast a1.ne'
    push_cast; field_simp
  have hs1 : ∀ᶠ i in L, ‖(j i : ℂ) * v i‖ ≤ 2 * π - π :=
    by
    filter_upwards [Metric.tendsto_nhds.1 hjv π hπ] with i a1
    rw [dist_zero_right] at a1; linarith
  have hs2 : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - π :=
    by
    filter_upwards [Metric.tendsto_nhds.1 hv π hπ] with i a1
    rw [dist_zero_right] at a1; linarith
  have h1 : ∀ᶠ i in L, 1 / 4 * (J i : ℝ) ≤ j i :=
    by
    filter_upwards [hr1, hJ1] with i a1 a2
    have := a1.1; rw [le_div_iff₀ a2] at this; linarith
  have h2 : ∀ᶠ i in L, 1 / 4 * (j i : ℝ) ≤ J i :=
    by
    filter_upwards [hr1, hJ1] with i a1 a2
    have := a1.2; rw [div_le_iff₀ a2] at this; linarith
  obtain ⟨c1, c2⟩ :=
    seq_change H (hL.k_top H) (ε := π) hπ (by linarith) hj hJ (r' := 1 / 4) (by norm_num)
      (by norm_num) h1 h2 hs1 hs2
  refine ⟨c1, ?_⟩
  have hc :=
    (posU_cont (t := (σ, 0)) (show (0 : ℝ) < σ by linarith)
          (show ‖(0 : ℂ)‖ < 2 * π by rw [norm_zero]; linarith)
          (show σ * ‖(0 : ℂ)‖ < 2 * π by rw [norm_zero, mul_zero]; linarith)).tendsto.comp
      (hjJ.prodMk_nhds hv)
  have := c2.add hc
  rw [zero_add] at this
  refine this.congr fun i => ?_
  change _ = ((S i).comp.u (j i) (v i) - (S i).comp.u (J i) (v i)) / (S i).comp.e (J i) (v i)
  exact sub_add_cancel _ _

lemma Lg.J_top (hL : Lg S L) : Tendsto (fun i => JJ (S i).q) L atTop :=
  tendsto_nat_floor_atTop.comp (hL.rpow_top (by norm_num))

lemma Lg.J_ge (hL : Lg S L) : ∀ᶠ i in L, ((S i).q : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ JJ (S i).q := by
  filter_upwards [(hL.rpow_top (a := 2 / 5) (by norm_num)).eventually_ge_atTop 2] with i a1
  have := Nat.lt_floor_add_one (((S i).q : ℝ) ^ (2 / 5 : ℝ))
  rw [JJ]; linarith

lemma J_le (q : ℕ) : (JJ q : ℝ) ≤ (q : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)

/-- `J v → 0` in the setting -/
lemma On.Jv (H : Fam S r) (hL : Lg S L) {ρ : ι → ℝ} {v τ : ι → ℂ}
    (h : ∀ᶠ i in L, On (S i) 1 (ρ i) (v i) (τ i)) :
    Tendsto (fun i => (JJ (S i).q : ℂ) * v i) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hπ := Real.pi_pos
  filter_upwards [On.basic H hL, h, hL.rpow_small (show (2 / 5 : ℝ) < 1 by norm_num)
    (show 0 < δ / (8 * π) by positivity)] with i a1 a2 a3
  obtain ⟨-, -, -, -, b5, -⟩ := a1 _ _ _ _ le_rfl a2
  rw [Real.rpow_one] at a3
  rw [dist_zero_right, norm_mul, Complex.norm_natCast]
  calc (JJ (S i).q : ℝ) * ‖v i‖ ≤ δ / (8 * π) * (S i).q * ‖v i‖ :=
        mul_le_mul_of_nonneg_right ((J_le _).trans a3) (norm_nonneg _)
    _ = δ / (8 * π) * ((S i).q * ‖v i‖) := by ring
    _ ≤ δ / (8 * π) * (4 * π) := by gcongr
    _ = δ / 2 := by field_simp; ring
    _ < δ := by linarith

/--
The origins `u_j`, `J ≤ j ≤ J + ρ + 1`, in the chart at `J` (proof of Lemma 20.6: "as `y/J → 1`
and `y|v| → 0`,
(16.3) puts all origins `u_j`, `J ≤ j ≤ y`, at `o(1)` in the chart at `J`, and the units have
ratios `1 + o(1)`").
-/
lemma chart_J (H : Fam S r) (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ (ρ : ℝ) (v τ : ℂ) (j : ℕ),
        On (S i) 1 ρ v τ →
          JJ (S i).q ≤ j →
            (j : ℝ) ≤ JJ (S i).q + ρ + 1 →
              ‖pos (S i).comp (JJ (S i).q) v ((S i).comp.u j v)‖ ≤ 1 / 100 ∧
                ‖(S i).comp.e j v / (S i).comp.e (JJ (S i).q) v - 1‖ ≤ 1 / 100 :=
  by
  have key :
    ∀ᶠ i in L,
      ∀ x : ℝ × ℂ × ℂ × ℕ,
        (On (S i) 1 x.1 x.2.1 x.2.2.1 ∧
            JJ (S i).q ≤ x.2.2.2 ∧ (x.2.2.2 : ℝ) ≤ JJ (S i).q + x.1 + 1) →
          ‖pos (S i).comp (JJ (S i).q) x.2.1 ((S i).comp.u x.2.2.2 x.2.1)‖ ≤ 1 / 100 ∧
            ‖(S i).comp.e x.2.2.2 x.2.1 / (S i).comp.e (JJ (S i).q) x.2.1 - 1‖ ≤ 1 / 100 :=
    by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    have hratio : Tendsto (fun i => ((x i).2.2.2 : ℝ) / JJ (S i).q) U (𝓝 1) :=
      by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hx, hL'.J_ge,
        hL'.rpow_small (show (1 / 4 : ℝ) < 2 / 5 by norm_num)
          (show 0 < δ / 8 by positivity),
        hL'.qr.eventually_ge_atTop 1] with i a1 a2 a3 a4
      have hJ0 : (0 : ℝ) < JJ (S i).q :=
        by
        have : (1 : ℝ) ≤ ((S i).q : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow a4 (by norm_num)
        linarith
      have b1 : (JJ (S i).q : ℝ) ≤ (x i).2.2.2 := by exact_mod_cast a1.2.1
      have b2 := a1.2.2
      have b3 := a1.1.hi
      have b4 : (1 : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow a4 (by norm_num)
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : 1 ≤ ((x i).2.2.2 : ℝ) / JJ (S i).q := by rw [le_div_iff₀ hJ0]; linarith
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hJ0]
        nlinarith
    obtain ⟨c1, c2⟩ :=
      seq_posJ H hL' (by norm_num) le_rfl hL'.J_top hratio
        (On.Jv H hL' (hx.mono fun i h => h.1))
    rw [posU_one] at c2
    filter_upwards [Metric.tendsto_nhds.1 c1 (1 / 100) (by norm_num),
      Metric.tendsto_nhds.1 c2 (1 / 100) (by norm_num)] with i a1 a2
    rw [dist_eq_norm] at a1
    rw [dist_zero_right] at a2
    exact ⟨a2.le, a1.le⟩
  filter_upwards [key] with i a1 ρ v τ j b1 b2 b3 using a1 (ρ, v, τ, j) ⟨b1, b2, b3⟩

/-- The origin `u_{⌊J/2⌋}` is at a bounded position in the chart at `J`, by (16.3). -/
lemma chart_half (H : Fam S r) (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ (ρ : ℝ) (v τ : ℂ),
        On (S i) 1 ρ v τ →
          ‖pos (S i).comp (JJ (S i).q) v ((S i).comp.u (JJ (S i).q / 2) v)‖ ≤
            ‖posU (1 / 2) 0‖ + 1 :=
  by
  have key :
    ∀ᶠ i in L,
      ∀ x : ℝ × ℂ × ℂ,
        On (S i) 1 x.1 x.2.1 x.2.2 →
          ‖pos (S i).comp (JJ (S i).q) x.2.1 ((S i).comp.u (JJ (S i).q / 2) x.2.1)‖ ≤
            ‖posU (1 / 2) 0‖ + 1 :=
    by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    have hratio := div_ratio hL'.J_top (k := 2) (by norm_num)
    rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hratio
    obtain ⟨-, c2⟩ := seq_posJ H hL' le_rfl (by norm_num) hL'.J_top hratio (On.Jv H hL' hx)
    filter_upwards [Metric.tendsto_nhds.1 c2 1 one_pos] with i a1
    rw [dist_eq_norm] at a1
    have :=
      norm_le_norm_add_norm_sub'
        (pos (S i).comp (JJ (S i).q) (x i).2.1 ((S i).comp.u (JJ (S i).q / 2) (x i).2.1))
        (posU (1 / 2) 0)
    linarith
  filter_upwards [key] with i a1 ρ v τ b1 using a1 (ρ, v, τ) b1

end

end MLC.SibP

/-! ### part M9 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma two_rpow_neg_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (hn : q ^ 2 ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / q ^ 2 :=
  by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← one_div]
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : 0 < q ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) h2]; linarith

lemma kappa_bound {q J R π' : ℝ} (hR : 0 < R) (hJ : 1 ≤ J) (hJq : J ≤ q) (hπ : 3 < π')
    (hq : 1000 * (128 * (1 + R) * 3 * π') ≤ q) :
    128 * (1 / 80 + R) / q ^ 2 * (3 * π' * J) ≤ 1 ∧ 128 * (1 / 80 + R) / q ^ 2 ≤ 1 / 1000 := by
  set K := 128 * (1 + R) * 3 * π' with hK
  have hK0 : 0 < K := by positivity
  have hq0 : 0 < q := by nlinarith
  have hq1 : 1 ≤ q := by nlinarith
  have e1 : 128 * (1 / 80 + R) ≤ 128 * (1 + R) := by linarith
  have e2 : 128 * (1 / 80 + R) * (3 * π' * J) ≤ K * q := by
    rw [hK]
    have : 0 ≤ 128 * (1 / 80 + R) := by positivity
    calc 128 * (1 / 80 + R) * (3 * π' * J) ≤ 128 * (1 + R) * (3 * π' * q) := by gcongr
      _ = _ := by ring
  have e3 : K * q ≤ q ^ 2 / 1000 := by nlinarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 128 * (1 + R) ≤ K := by rw [hK]; nlinarith
    nlinarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}
private lemma ray_depth_sub_half {m n J q : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n)
    (hJq : J ≤ q) (hq : 1 ≤ q) (s : ℝ) :
    (n : ℝ) * (((q - J : ℕ) : ℝ) + s) + 1 ≤
      n * ((m + 1) * q + s) - n * (J / 2 : ℕ) := by
    rw [Nat.cast_sub hJq]
    have b1 : ((J / 2 : ℕ) : ℝ) ≤ J / 2 := by
      exact Nat.cast_div_le
    have b2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have b3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have c1 : (m : ℝ) * q ≥ q := le_mul_of_one_le_left (by positivity) b2
    have c2 : 1 ≤ (m : ℝ) * q + J - ((J / 2 : ℕ) : ℝ) := by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith only [b1, c1, hq', Nat.cast_nonneg (α := ℝ) J]
    have c3 := mul_le_mul_of_nonneg_left c2 (show (0 : ℝ) ≤ n by positivity)
    linarith

private lemma ray_green_at_half_turn {R : Rec} {v : ℂ} {m J : ℕ} {s : ℝ}
    (T : Bot (R.c v) (R.Bo v) (R.G v)) (hR : R.OnRay v ((m + 1) * R.q + s))
    (hnm : (R.n : ℝ) * (((R.q - J : ℕ) : ℝ) + s) + 1 ≤
      R.n * ((m + 1) * R.q + s) - R.n * (J / 2 : ℕ)) :
    R.G v (R.comp.u (J / 2) v) ≤
      (2 : ℝ) ^ (-((R.n : ℝ) * (((R.q - J : ℕ) : ℝ) + s) + 1)) := by
  rw [Rec.comp_u, Rec.G_z T, hR.1, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast at hnm ⊢
  linarith only [hnm]

private lemma ray_green_zero_at_depth {R : Rec} {v : ℂ} {a d : ℝ}
    (hR : R.OnRay v a) (hdepth : d ≤ (R.n : ℝ) * a) :
    R.G v 0 ≤ (2 : ℝ) ^ (-d) := by
  rw [hR.1]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hdepth)

private lemma chart_coordinate_change_le_one {c : Comp} {J n q : ℕ}
    {v W P : ℂ} {s R₀ : ℝ} (EJ : Est c J v (1 / 400)) (hJ0 : (0 : ℝ) < J)
    (hJn : 1 ≤ J) (hJq : J ≤ q) (hJv2 : ‖(J : ℂ) * v‖ ≤ 2 * cw)
    (hWJ : ‖pos c J v W‖ ≤ 1 / 80) (hhalf : ‖pos c J v (c.u (J / 2) v)‖ ≤ R₀)
    (hq1 : (1 : ℝ) ≤ q) (hnq : (q : ℝ) ^ 2 ≤ n) (hs2 : s ≤ -4) (hR₀0 : 0 < R₀)
    (a11 : 1000 * (128 * (1 + R₀) * 3 * π) ≤ (q : ℝ))
    (hzw : ‖P - W‖ ≤ 32 * ‖W - c.u (J / 2) v‖ * (4 * (2 : ℝ) ^ ((n : ℝ) * (1 + s)))) :
    ‖pos c J v P‖ ≤ 1 / 80 + 1 / 1000 ∧ ‖c.A J v P - c.A J v W‖ ≤ 1 := by
  have heJ : 0 < ‖c.e J v‖ := norm_pos_iff.2 EJ.he
  have hπ := Real.pi_gt_three
  have hWu : ‖W - c.u (J / 2) v‖ ≤ ‖c.e J v‖ * (1 / 80 + R₀) := by
    have e : W - c.u (J / 2) v
        = c.e J v * (pos c J v W - pos c J v (c.u (J / 2) v))
            := by
      simp only [pos]; field_simp [EJ.he]; ring
    rw [e, norm_mul]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add hWJ hhalf)
  have h2n : (2 : ℝ) ^ ((n : ℝ) * (1 + s)) ≤ 1 / (q : ℝ) ^ 2 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (two_rpow_neg_le hq1 hnq)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have := mul_nonneg this (show (0 : ℝ) ≤ -4 - s by linarith)
    linarith
  set κn : ℝ := 128 * (1 / 80 + R₀) / (q : ℝ) ^ 2 with hκn
  have hPW : ‖pos c J v P - pos c J v W‖ ≤ κn := by
    have e : pos c J v P - pos c J v W = (P - W) / c.e J v := by
      simp only [pos]; field_simp [EJ.he]; ring
    rw [e, norm_div, div_le_iff₀ heJ]
    calc ‖P - W‖ ≤ 32 * ‖W - c.u (J / 2) v‖ * (4 * (2 : ℝ) ^ ((n : ℝ) * (1 + s))) := hzw
      _ ≤ 32 * (‖c.e J v‖ * (1 / 80 + R₀)) * (4 * (1 / (q : ℝ) ^ 2)) := by gcongr
      _ = κn * ‖c.e J v‖ := by rw [hκn]; ring
  obtain ⟨hκ1, hκ2⟩ := kappa_bound hR₀0 (Nat.one_le_cast.2 hJn)
    (Nat.cast_le.2 hJq) hπ a11
  rw [← hκn] at hκ1 hκ2
  have hPJ : ‖pos c J v P‖ ≤ 1 / 80 + 1 / 1000 := by
    have := norm_le_norm_add_norm_sub' (pos c J v P) (pos c J v W)
    linarith
  have hlips := (EJ.Ax_lips hJ0 hJv2 (x := pos c J v P) (y := pos c J v W)
    (by rw [mem_ball, dist_zero_right]; linarith) (by rw [mem_ball, dist_zero_right]; linarith)).2
  rw [Comp.Ax, Comp.Ax, ch_pos EJ.he, ch_pos EJ.he] at hlips
  have hAPW : ‖c.A J v P - c.A J v W‖ ≤ 1 := by
    refine hlips.trans ?_
    calc 3 * π * J * ‖pos c J v P - pos c J v W‖ ≤ 3 * π * J * κn := by gcongr
      _ ≤ 1 := by linarith
  exact ⟨hPJ, hAPW⟩

private lemma position_norm_of_chart_change {c : Comp} {y J : ℕ} {v W : ℂ} (he : c.e y v ≠ 0)
    (hW : ‖pos c y v W‖ ≤ 1 / 600)
    (hu : ‖pos c J v (c.u y v)‖ ≤ 1 / 100)
    (hscale : ‖c.e y v / c.e J v - 1‖ ≤ 1 / 100) :
    ‖pos c J v W‖ ≤ 1 / 80 := by
  have hratio := norm_le_norm_add_norm_sub' (c.e y v / c.e J v) 1
  rw [norm_one] at hratio
  have hb : ‖c.e y v / c.e J v‖ ≤ 1 + 1 / 100 := by linarith only [hratio, hscale]
  rw [pos_change he W]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hprod := mul_le_mul hb hW (norm_nonneg _) (by norm_num)
  have hu' : ‖(c.u y v - c.u J v) / c.e J v‖ ≤ 1 / 100 := hu
  linarith only [hprod, hu']

private lemma step_sum_le_one {c : Comp} {v W : ℂ} {C : ℝ} {J y N : ℕ}
    (h6 : StepInt C) (hC : 0 < C) (hEJ : Est c J v (1 / 400))
    (hE : ∀ j, J ≤ j → j < y → Est c j v (1 / 400)) (hy : y = J + N)
    (hJ : 64 * C0 ≤ J) (hJ0 : (0 : ℝ) < J) (hN : (N : ℝ) ≤ J)
    (hC' : 64 * C * C0 ^ 2 ≤ J)
    (hu : ∀ j, J ≤ j → j ≤ y → c.u j v ∈ c.ch J v '' Passage.Nn)
    (hW : W ∈ c.ch J v '' Passage.Nn) : ‖c.A J v W - c.A y v W - N‖ ≤ 1 := by
  have hJy : J ≤ y := by rw [hy]; exact Nat.le_add_right J N
  have hsum := step_sum h6 hC hJy hEJ hE hJ hJ0 hu hW
  have hcy : (y : ℂ) - J = N := by rw [hy]; push_cast; ring
  have hry : (y : ℝ) - J = N := by rw [hy]; push_cast; ring
  rw [hcy, hry] at hsum
  have hC0 : 0 ≤ 64 * C * C0 ^ 2 := by positivity
  refine hsum.trans ?_
  calc (N : ℝ) * (64 * C * C0 ^ 2 / (J : ℝ) ^ 2) ≤ J * (J / (J : ℝ) ^ 2) := by gcongr
    _ = 1 := by field_simp

private lemma first_range_coordinate_bounds {q N : ℕ} {C ρ s : ℝ} {z : ℂ}
    (hC : 0 < C) (hN : (N : ℝ) < -s + 1) (hs : -ρ ≤ s)
    (hρ : (q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ)
    (hsmall₁ : (q : ℝ) ^ (1 / 25 : ℝ) ≤ 1 / (2 * (C + 1)) * (q : ℝ) ^ (3 / 20 : ℝ))
    (hlarge₁ : 10 ≤ (q : ℝ) ^ (3 / 20 : ℝ))
    (hsmall₂ : (q : ℝ) ^ (1 / 25 : ℝ) ≤ 1 / (4 * (C + 1)) * (q : ℝ) ^ (1 / 10 : ℝ))
    (hlarge₂ : 8 ≤ (q : ℝ) ^ (1 / 10 : ℝ)) (hz : ‖z - N‖ ≤ C * ls q + 2) :
    ‖z‖ ≤ 2 * ρ ∧ |z.im| ≤ ll q := by
  have hls := ls_le q
  have half_bound :
      C * (ls q : ℝ) ≤ (q : ℝ) ^ (3 / 20 : ℝ) / 2 := calc
    _ ≤ (C + 1) * (1 / (2 * (C + 1)) * (q : ℝ) ^ (3 / 20 : ℝ)) := by
      gcongr
      · linarith only [hC]
      · exact hls.trans hsmall₁
    _ = _ := by field_simp
  have quarter_bound :
      C * (ls q : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) / 4 := calc
    _ ≤ (C + 1) * (1 / (4 * (C + 1)) * (q : ℝ) ^ (1 / 10 : ℝ)) := by
      gcongr
      · linarith only [hC]
      · exact hls.trans hsmall₂
    _ = _ := by field_simp
  constructor
  · have h := norm_le_norm_add_norm_sub' z (N : ℂ)
    rw [Complex.norm_natCast] at h
    linarith only [h, hz, hρ, hN, hs, half_bound, hlarge₁]
  · have hf := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / 10 : ℝ))
    rw [← show ll q = ⌊(q : ℝ) ^ (1 / 10 : ℝ)⌋₊ from rfl] at hf
    have hIm : z.im = (z - N).im := by simp
    rw [hIm]
    refine (Complex.abs_im_le_norm _).trans (hz.trans ?_)
    linarith only [hf, quarter_bound, hlarge₂]

/-- **[Jas26b, Lemma 20.6], the first range** `-ρ' ≤ s ≤ -4`: "`β_m - τ = ⌈-s⌉ + O(l_* + 1)`; in
particular
`|β_m - τ| ≤ C₇ ρ'` and `|Im(β_m - τ)| ≤ l`". Here `β_m = A_J(z_{(mq+J)n})`, the parameter is on
the ray at the depth
`nd`, `d = (m+1)q + s`, with `T = q + τ`, `|τ| ≤ ηρ`; the statement is at one parameter, as in the
paper's proof of
this range. The constant in `O(l_* + 1)` is `C` (from Lemma 20.3), and `C₇ = 2` here. -/
theorem lemma_20_6_first (H : Fam S r) (hL : Lg S L) : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, η ≤ 1 / 1000 → ∀ᶠ
    i in L,
    ∀ (m : ℕ) (ρ' ρ s : ℝ) (v τ : ℂ), 1 ≤ m → ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ →
      ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → (S i).OnRay v ((m + 1) * (S i).q + s) → Tq (S i).q v τ →
          ‖τ‖ ≤ η * ρ →
      -ρ' ≤ s → s ≤ -4 →
      ‖pos (S i).comp (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q)))‖ < 1 / 50 ∧
      ‖(S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q))) - τ - ⌈-s⌉₊‖
        ≤ C * ls (S i).q + 2 ∧
      ‖(S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q)))
          - τ‖ ≤ 2 * ρ' ∧
      |((S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q))) - τ).im|
        ≤ ll (S i).q := by
  obtain ⟨ε, C, h0, h1, hC, h203⟩ := lemma_20_3 H
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  have h6' : StepInt C6 := h6
  have hC0 := Passage.C0_pos
  have hcw := Passage.cw_pos
  set R₀ : ℝ := ‖posU (1 / 2) 0‖ + 1 with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨C, hC, fun η hη => ?_⟩
  have hJr : Tendsto (fun i => ((JJ (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.J_top
  filter_upwards [h203 L hL (1 / 1000) le_rfl, On.basic H hL, chart_J H hL, chart_half H hL,
      hL.J_ge,
    hL.rpow_small (show (1 / 4 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num),
    (hL.rpow_top (a := 2 / 5) (by norm_num)).eventually_ge_atTop 4,
    hL.rpow_small (show (2 / 5 : ℝ) < 1 by norm_num) (show 0 < ε / 3 by positivity),
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show 0 < ε / 3 by positivity),
    hL.qr.eventually_ge_atTop (3 / ε), hL.qr.eventually_ge_atTop (1000 * (128 * (1 + R₀) * 3 * π)),
    hJr.eventually_ge_atTop (64 * C0 + 64 * C6 * C0 ^ 2 + 2),
    hL.rpow_small (show (1 / 25 : ℝ) < 3 / 20 by norm_num) (show 0 < 1 / (2 * (C + 1))
        by positivity),
    (hL.rpow_top (a := 3 / 20) (by norm_num)).eventually_ge_atTop (2 * 5),
    hL.rpow_small (show (1 / 25 : ℝ) < 1 / 10 by norm_num) (show 0 < 1 / (4 * (C + 1))
        by positivity),
    (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 8]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    m ρ' ρ s v τ hm hρ'1 hρ'2 hρ hR hT hτ hs1 hs2
  rw [Real.rpow_one] at a8 a9
  set q := (S i).q with hqdef
  set n := (S i).n with hndef
  set J := JJ q with hJdef
  have hq1 : (1 : ℝ) ≤ q := by
    have : (4 : ℝ) ≤ (q : ℝ) ^ (2 / 5 : ℝ) := a7
    by_contra h; push Not at h
    have : (q : ℝ) ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) h.le (by norm_num)
    linarith
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hJ1 : (q : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ J := by linarith only [a5, a6, a7]
  have hJq : (J : ℝ) + (q : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ ε * q := by
    have := J_le q
    have : (1 : ℝ) ≤ ε / 3 * q := by have := (div_le_iff₀ h0).1 a10; linarith
    linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJn : 1 ≤ J := by exact_mod_cast (show (1 : ℝ) ≤ J by linarith)
  have hε1 : ε * q ≤ q := mul_le_of_le_one_left (by positivity) (by linarith)
  have hJqn : J + 1 ≤ q := by
    have : (J : ℝ) + 1 ≤ q := by linarith
    exact_mod_cast this
  have hq2 := H.q2 i
  have hn1 := H.hn i
  have hnq : (q : ℝ) ^ 2 ≤ n := by
    have : q ^ 2 ≤ n := le_trans (H.kq i) (H.kn i)
    exact_mod_cast this
  have hn2 : 2 ≤ n :=
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
      _ ≤ n := le_trans (H.kq i) (H.kn i)
  -- the setting
  have hρ0 : 0 < ρ' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hρ'1
  have hdepth : (q : ℝ) - 4 ≤ (m + 1) * q + s := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have b1 : (2 : ℝ) * q ≤ (m + 1) * q := by gcongr; linarith
    have b2 : (J : ℝ) ≤ q := Nat.cast_le.2 (Nat.le_of_lt hJqn)
    linarith
  have hG : (S i).G v 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * ((q : ℝ) - 4))) := by
    rw [hR.1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hdepth this
      linarith)
  have hOn : On (S i) (1 / 1000) ρ v τ := ⟨hT, hρ'1.trans hρ'2, hρ, hτ.trans (by
    have : 0 ≤ ρ := hρ0.le.trans hρ'2
    exact mul_le_mul_of_nonneg_right hη this), hG⟩
  obtain ⟨-, -, -, hv0, hqv, -, T⟩ := a2 _ _ _ _ (by norm_num) hOn
  -- the depth `y`
  set N := ⌈-s⌉₊ with hN
  have hN1 : -s ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < -s + 1 := Nat.ceil_lt_add_one (by linarith)
  set y := J + N with hy
  have hyr : (y : ℝ) = J + N := Nat.cast_add J N
  set t : ℝ := q - J + s with ht
  have hyt : (q : ℝ) - y + (s + N) = t := by rw [hyr, ht]; ring
  have hy1 : ρ / 2 ≤ y := by rw [hyr]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
  have hy2 : (y : ℝ) ≤ ε * q := by rw [hyr]; linarith
  have hyJ : (y : ℝ) ≤ J + ρ + 1 := by rw [hyr]; linarith
  obtain ⟨⟨Ey, hyv⟩, hW⟩ := a1 ρ v τ hOn y hy1 hy2
  obtain ⟨-, hWp, hWA⟩ := hW (s + N) ⟨by linarith, by linarith⟩
  rw [hyt] at hWp hWA
  -- the charts between `J` and `y`
  have hE : ∀ j, J ≤ j → j ≤ y → Est (S i).comp j v (1 / 400) ∧ ‖(j : ℂ) * v‖ ≤ cw := by
    intro j hj1 hj2
    have b1 : (J : ℝ) ≤ j := by exact_mod_cast hj1
    have b2 : (j : ℝ) ≤ y := by exact_mod_cast hj2
    exact (a1 ρ v τ hOn j (by linarith) (by linarith)).1
  obtain ⟨EJ, hJv⟩ := hE J le_rfl (Nat.le_add_right J N)
  have hpu : ∀ j, J ≤ j → j ≤ y → ‖pos (S i).comp J v ((S i).comp.u j v)‖ ≤ 1 / 100 ∧
      ‖(S i).comp.e j v / (S i).comp.e J v - 1‖ ≤ 1 / 100 := fun j hj1 hj2 =>
    a3 ρ v τ j (hOn.mono (by norm_num) (hρ0.le.trans hρ'2)) hj1 (by
      have : (j : ℝ) ≤ y := by exact_mod_cast hj2
      linarith)
  have hmem : ∀ z, ‖pos (S i).comp J v z‖ < 1 / 8 → z ∈ (S i).comp.ch J v '' Passage.Nn :=
      fun z hz =>
    ⟨pos (S i).comp J v z, Passage.ball_zero_sub (by rwa [mem_ball, dist_zero_right]),
        ch_pos EJ.he z⟩
  -- the point `w(q - J + s)` in the chart at `J`
  set W := (S i).w v t with hWdef
  have hJy : J ≤ y := Nat.le_add_right J N
  obtain ⟨hu, he⟩ := hpu y hJy le_rfl
  have hWJ := position_norm_of_chart_change Ey.he hWp hu he
  have hNj : (N : ℝ) ≤ J := by linarith only [hN2, hs1, hρ'2, hρ, hJ1]
  have hJlarge : 64 * C0 ≤ J := by
    linarith only [a12, show 0 ≤ 64 * C6 * C0 ^ 2 by positivity]
  have hsum' := step_sum_le_one h6' hC6 EJ (fun j h1 h2 => (hE j h1 h2.le).1) hy
    hJlarge hJ0 hNj (by linarith only [a12, hC0])
    (fun j h1 h2 => hmem _ ((hpu j h1 h2).1.trans_lt (by norm_num)))
    (hmem W (hWJ.trans_lt (by norm_num)))
  -- the point `P = z_{(mq+J)n} = ζ_{q-J}(s)`
  have hR' : (S i).OnRay v ((((m : ℕ) : ℝ) + 1) * (S i).q + s) := hR
  have hz := Rec.z_eq_ze T hn1 (m := m) (j := J) hJn (Nat.le_of_lt hJqn) hR' hq2
  set P := (S i).z v (n * (m * q + J)) with hPdef
  have hqJ : (((q - J : ℕ) : ℕ) : ℝ) = q - J := Nat.cast_sub (Nat.le_of_lt hJqn)
  have hd0 : 0 ≤ (((q - J : ℕ)) : ℝ) + s := by rw [hqJ]; linarith
  have hnm := ray_depth_sub_half (J := J) (q := q) hm hn1
    (Nat.le_of_lt hJqn) (one_le_two.trans hq2) s
  have hP0 := ray_green_at_half_turn T hR' hnm
  have hnJ0 : (0 : ℝ) ≤ n * (J / 2 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdepth :
      (n : ℝ) * (((q - J : ℕ) : ℝ) + s) + 1 ≤ n * ((m + 1) * q + s) :=
    hnm.trans (sub_le_self _ hnJ0)
  have h00 := ray_green_zero_at_depth hR' hdepth
  have hzw := Rec.ze_w T hn2 (H.hAB i) (H.hB i) hq2 (j := q - J)
    (Nat.sub_pos_of_lt hJqn) (Nat.sub_lt (zero_lt_two.trans_le hq2) hJn) hs2 hd0 h00 hP0
  rw [hqJ, ← hz] at hzw
  have hWt : (S i).w v ((q : ℝ) - J + s) = W := rfl
  rw [hWt] at hzw
  -- `|P - W| = O(2^{-3n} |e_J|)`
  have hhalf := a4 ρ v τ (hOn.mono (by norm_num) (hρ0.le.trans hρ'2))
  have hJv2 : ‖(J : ℂ) * v‖ ≤ 2 * cw := by linarith only [hJv, hcw]
  obtain ⟨hPJ, hAPW⟩ := chart_coordinate_change_le_one EJ hJ0 hJn (Nat.le_of_lt hJqn)
    hJv2 hWJ hhalf hq1 hnq hs2 hR₀0 a11 hzw
  -- the coordinate
  have hmain : ‖(S i).comp.A J v P - τ - N‖ ≤ C * ls q + 2 := by
    have e : (S i).comp.A J v P - τ - N = ((S i).comp.A J v P - (S i).comp.A J v W)
        + ((S i).comp.A J v W - (S i).comp.A y v W - N) + ((S i).comp.A y v W - τ) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hAPW, hsum', hWA]
  exact ⟨hPJ.trans_lt (by norm_num), hmain,
    first_range_coordinate_bounds hC hN2 hs1 hρ'1 a13 (by linarith only [a14]) a15 a16 hmain⟩

end

end MLC.SibP

/-! ### part M10 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}
private lemma quotient_le_half_mul {K l C : ℝ} (hK : 0 < K) (hl : 1 ≤ l)
    (h : 2 * C / K + 1 ≤ l) : C / l ≤ K / 2 * l := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have h' : 2 * C / K ≤ l := by linarith only [h]
  rw [div_le_iff₀ hK] at h'
  rw [div_le_iff₀ hl0]
  have hs := mul_le_mul_of_nonneg_left hl (mul_nonneg (half_pos hK).le hl0.le)
  nlinarith only [h', hs]

private lemma chart_parameter_bound {c₂ l J : ℝ} {β τ : ℂ} (hc₁ : c₂ ≤ 1 / 100 / 4)
    (hl₀ : 0 ≤ l) (hJ₀ : 0 < J) (hlJ : l ≤ J)
    (hτ : ‖τ‖ ≤ c₂ * J / 4) (hβ : ‖β - τ‖ < c₂ * l / 2) :
    ‖β‖ ≤ J / 1600 + J / 800 := by
  have h₁ := mul_le_mul_of_nonneg_right hc₁ hl₀
  have h₂ := mul_le_mul_of_nonneg_right hc₁ hJ₀.le
  have h₃ := norm_le_norm_add_norm_sub' β τ
  nlinarith only [h₁, h₂, h₃, hlJ, hJ₀, hτ, hβ]

/-- The second range of Lemma 20.6, at one parameter: if `P = z_{(mq+J)n}` lies within `1/200` of
`u_J` in the chart
at `J` and `|A_J(P) - τ| < c₂ l/2`, then Proposition 16.9(b) (with `F^{q-J-l}(P) = ζ_l(s)` by
(20.1) and
`b_l(ζ_l(s)) = o(l)` by Lemma 20.5) gives `A_J(P) - τ = o(l)`, and then the position is `o(1)`.
This is the step
"at such `s` the uniqueness gives `P(s) = Q(s)`" of the paper; the hypotheses `h194`, `hcrit` are
those of
`lemma_20_5`. -/
theorem range2_key (H : Fam S r) (hL : Lg S L)
    (h194 : ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ)
          + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q)
    (hcrit : ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ) :
    ∃ η > 0, η ≤ 1 / 1000 ∧ ∃ c₂ > 0, c₂ ≤ 1 / 400 ∧ ∀ κ > 0, ∀ᶠ i in L, ∀ (m : ℕ) (ρ s : ℝ)
        (v τ : ℂ), 1 ≤ m →
      ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      (S i).OnRay v ((m + 1) * (S i).q + s) → Tq (S i).q v τ → ‖τ‖ ≤ η * ρ → -4 ≤ s → s ≤ (S i).q
          - ρ →
      ‖pos (S i).comp (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q)))‖ < 1 / 200 →
      ‖(S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q))) - τ‖
        < c₂ * ll (S i).q / 2 →
      ‖pos (S i).comp (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q)))‖ ≤ 1 / 400 ∧
      ‖(S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (m * (S i).q + JJ (S i).q))) - τ‖
        ≤ κ * ll (S i).q := by
  obtain ⟨η, hη0, -, hη1, h205⟩ := lemma_20_5 H hL h194 hcrit
  obtain ⟨c₂, Cp, l₀, k₀, hc0, hc1, hCp, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  refine ⟨η, hη0, hη1, c₂, hc0, by linarith, fun κ hκ => ?_⟩
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  set κ' := min (κ / 2) (c₂ / 4) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hκ'1 : κ' ≤ κ / 2 := min_le_left _ _
  have hκ'2 : κ' ≤ c₂ / 4 := min_le_right _ _
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.l_top
  have hJr : Tendsto (fun i => ((JJ (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.J_top
  filter_upwards [h205 κ' hκ'0, On.basic H hL, (hL.k_top H).eventually_ge_atTop (max k₀ k₁),
    hL.l_top.eventually_ge_atTop (max l₀ 1), hL.J_top.eventually_ge_atTop J₁, hL.l_small, hL.J_ge,
    hL.rpow_small (show (1 / 10 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) < 1 / 2000 by norm_num),
    hL.rpow_small (show (1 / 4 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) < c₂ / 16 by positivity),
    hL.rpow_small (show (2 / 5 : ℝ) < 1 by norm_num) (show (0 : ℝ) < min c₂ (cw / (4 * π))
        by positivity),
    hlr.eventually_ge_atTop (2 * Cp / κ + 1), hL.qr.eventually_ge_atTop 1]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 m ρ s v τ hm hρ1 hρ2 hR hT hτ hs1 hs2 hp hA
  simp only [max_le_iff] at a3 a4
  rw [Real.rpow_one] at a10
  set q := (S i).q with hqdef
  set n := (S i).n with hndef
  set J := JJ q with hJdef
  set l := ll q with hldef
  have hq2 := H.q2 i
  have hn1 := H.hn i
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hρ1
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 a4.2
  have hl0 : (0 : ℝ) < l := by linarith
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow a12 (by norm_num)
  have hq10 : (l : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := ll_le q
  have hlJ : (l : ℝ) ≤ J := by linarith
  have hlJn : l ≤ J := Nat.cast_le.1 hlJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJq : (J : ℝ) ≤ c₂ * q := by
    have := J_le q
    have : min c₂ (cw / (4 * π)) * (q : ℝ) ≤ c₂ * q := by gcongr; exact min_le_left _ _
    linarith
  have hlq : (l : ℝ) < q := by linarith [a6.1, a6.2]
  have hJlq : J + l ≤ q := by
    have h1 : (J : ℝ) + l ≤ q := by
      have : c₂ * (q : ℝ) ≤ q / 400 := by
        have : c₂ ≤ 1 / 400 := by linarith
        nlinarith
      linarith
    exact Nat.cast_le.1 (by push_cast; exact h1)
  -- the setting at this parameter
  have hdepth : (q : ℝ) - 4 ≤ (m + 1) * q + s := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have b1 : (2 : ℝ) * q ≤ (m + 1) * q := by gcongr; linarith
    linarith
  have hG : (S i).G v 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * ((q : ℝ) - 4))) := by
    rw [hR.1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hdepth this
      linarith)
  have hOn : On (S i) η ρ v τ := ⟨hT, hρ1, hρ2, hτ, hG⟩
  obtain ⟨-, b2, b3, -, b5, -, T⟩ := a2 _ _ _ _ (hη1.trans (by norm_num)) hOn
  have hτq : ‖τ‖ ≤ (q : ℝ) ^ (1 / 4 : ℝ) := b3
  -- Lemma 20.5
  obtain ⟨z1, z2⟩ := a1 ρ v τ hOn s ⟨hs1, hs2⟩
  -- (20.1): `F^{q-J-l}(P) = ζ_l(s)`
  have hR' : (S i).OnRay v ((((m : ℕ) : ℝ) + 1) * (S i).q + s) := hR
  have hz := Rec.z_eq_ze T hn1 (m := m) (j := q - l) (by omega) (by omega) hR' hq2
  have e1 : q - (q - l) = l := by omega
  rw [e1] at hz
  set P := (S i).z v (n * (m * q + J)) with hPdef
  have hF : ((S i).F v)^[q - J - l] P = (S i).ze v l s := by
    rw [hPdef, Rec.F_iter_z, ← hz, ← Nat.mul_add]
    congr 2
    have : J + l ≤ q := hJlq
    change q - J - l + (m * q + J) = m * q + (q - l)
    omega
  -- the chart at `J`
  have hJv : ‖(J : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]
    have : (J : ℝ) ≤ min c₂ (cw / (4 * π)) * q := (J_le q).trans a10
    have : (J : ℝ) * ‖v‖ ≤ cw / (4 * π) * q * ‖v‖ := by
      gcongr; exact this.trans (by gcongr; exact min_le_right _ _)
    have : cw / (4 * π) * q * ‖v‖ ≤ cw := by
      calc cw / (4 * π) * q * ‖v‖ = cw / (4 * π) * (q * ‖v‖) := by ring
        _ ≤ cw / (4 * π) * (4 * π) := by gcongr
        _ = cw := by field_simp
    linarith
  obtain ⟨-, EJ⟩ := hest i a3.2 J a5 v hJv
  -- Proposition 16.9(b)
  have hτJ : ‖τ‖ ≤ c₂ * J / 4 := by
    refine hτq.trans (a9.trans ?_)
    have hmult := mul_le_mul_of_nonneg_left a7 (show 0 ≤ c₂ / 8 by positivity)
    linarith only [hmult, mul_nonneg hc0.le hJ0.le]
  have hτJ' : ‖τ‖ ≤ c₂ * J :=
    hτJ.trans (by linarith only [mul_nonneg hc0.le hJ0.le])
  obtain ⟨-, hb⟩ := h169 i a3.1 q J l a4.1 hlJn hJq v τ hT hτJ'
  have hbb : ‖(S i).comp.b l v ((S i).ze v l s)‖ ≤ c₂ * l / 4 := by
    refine z2.trans ?_
    have : κ' * l ≤ c₂ / 4 * l := by gcongr
    linarith
  obtain ⟨-, hbnd⟩ := hb hτJ _ hbb
  set β := (S i).comp.A J v P with hβ
  have hβbound := chart_parameter_bound hc1 (Nat.cast_nonneg l) hJ0 hlJ hτJ hA
  have hβJ : ‖β‖ < J / 100 := hβbound.trans_lt (by linarith only [hJ0])
  obtain ⟨x1, x2⟩ := EJ.xin_spec hJ0 hJv hβJ
  have hpP : pos (S i).comp J v P ∈ ball (0 : ℂ) (1 / 50) := by
    rw [mem_ball, dist_zero_right]; linarith
  have hAx : (S i).comp.Ax J v (pos (S i).comp J v P) = β := by
    rw [Comp.Ax, ch_pos EJ.he]
  have hx : (S i).comp.xin J β v = pos (S i).comp J v P :=
    EJ.Ax_inj hJ0 hJv (ball_subset_ball (by norm_num) x1) hpP (x2.trans hAx.symm)
  have hb2 := hbnd β hA.le (by
    rw [hx, ch_pos EJ.he]; exact congrArg _ hF)
  -- the bound on `A_J(P) - τ`
  have hfin : ‖β - τ‖ ≤ κ * l := by
    have e : β - τ = (β - (τ - (S i).comp.b l v ((S i).ze v l s))) - (S i).comp.b l v ((S i).ze v
        l s) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have c1 := quotient_le_half_mul hκ hl1 a11
    have c2 := mul_le_mul_of_nonneg_right hκ'1 (Nat.cast_nonneg (α := ℝ) l)
    linarith only [hb2, z2, c1, c2]
  exact ⟨pos_le_one_over_four_hundred EJ hJ0 hJv hpP hβbound, hfin⟩

end

end MLC.SibP

/-! ### part M11 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/--
Along a continuous path of parameters, the position of `z_{(mq+J)n}` in the chart at `J` is
continuous, and so is
its coordinate `A_J` where the position is in the pole-free neighborhood (holomorphic dependence,
Section 16.5).
-/
lemma path_cont (H : Fam S r) (i : ι) (m J : ℕ) {a b : ℝ} {v : ℝ → ℂ}
    (hv : ContinuousOn v (Icc a b)) (hr : ∀ t ∈ Icc a b, ‖v t‖ < r)
    (hE : ∀ t ∈ Icc a b, Est (S i).comp J (v t) (1 / 400)) :
    ContinuousOn
        (fun t => pos (S i).comp J (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + J))))
        (Icc a b) ∧
      ∀ t ∈ Icc a b,
        ‖pos (S i).comp J (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + J)))‖ < 1 / 8 →
          ContinuousWithinAt
            (fun t => (S i).comp.A J (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + J))))
            (Icc a b) t :=
  by
  have hmaps : MapsTo v (Icc a b) (ball (0 : ℂ) r) := fun t ht =>
    mem_ball_zero_iff.2 (hr t ht)
  have hu : ∀ j, ContinuousOn (fun t => (S i).comp.u j (v t)) (Icc a b) := fun j =>
    (Passage.u_an H.pass i j).continuousOn.comp hv hmaps
  have he : ContinuousOn (fun t => (S i).comp.e J (v t)) (Icc a b) :=
    (Passage.e_an H.pass i J).continuousOn.comp hv hmaps
  have eP :
    ∀ t,
      (S i).z (v t) ((S i).n * (m * (S i).q + J)) = (S i).comp.u (m * (S i).q + J) (v t) :=
    fun t => ((S i).comp_u _ _).symm
  have hpos :
    ContinuousOn
      (fun t => pos (S i).comp J (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + J))))
      (Icc a b) :=
    by
    simp only [eP, pos]
    exact ((hu _).sub (hu J)).div he fun t ht => (hE t ht).he
  refine ⟨hpos, fun t ht hsm => ?_⟩
  have hmem :
    (S i).z (v t) ((S i).n * (m * (S i).q + J)) ∈ (S i).comp.ch J (v t) '' Passage.Nn :=
    ⟨_, Passage.ball_zero_sub (by rwa [mem_ball, dist_zero_right]), ch_pos (hE t ht).he _⟩
  have hd := Passage.A_joint H.pass i (hr t ht) (hE t ht) hmem
  have hP :
    ContinuousWithinAt (fun t => (S i).z (v t) ((S i).n * (m * (S i).q + J))) (Icc a b) t :=
    by simp only [eP]; exact hu _ t ht
  have :=
    hd.continuousAt.comp_continuousWithinAt (f := fun t =>
      (v t, (S i).z (v t) ((S i).n * (m * (S i).q + J)))) ((hv t ht).prodMk hP)
  exact this
private lemma norm_bounds_on_interval {a b u₁ u₂ v₁ v₂ : ℝ} {f₁ f₂ : ℝ → ℂ}
    (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ∀ t ∈ Icc a b, ‖f₁ t‖ < v₁ → ContinuousWithinAt f₂ (Icc a b) t)
    (hstart₁ : ‖f₁ a‖ ≤ u₁) (hstart₂ : ‖f₂ a‖ ≤ u₂)
    (himprove : ∀ t ∈ Icc a b, ‖f₁ t‖ < v₁ → ‖f₂ t‖ < v₂ →
      ‖f₁ t‖ ≤ u₁ ∧ ‖f₂ t‖ ≤ u₂) :
    ∀ t ∈ Icc a b, ‖f₁ t‖ ≤ u₁ ∧ ‖f₂ t‖ ≤ u₂ := by
  set K₁ := Icc a b ∩ f₁ ⁻¹' closedBall 0 u₁
  set K := K₁ ∩ f₂ ⁻¹' closedBall 0 u₂
  have hK₁ : IsClosed K₁ := hf₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hK₂ : ContinuousOn f₂ K₁ := by
    intro t ht
    exact (hf₂ t ht.1 ((mem_closedBall_zero_iff.mp ht.2).trans_lt h₁)).mono inter_subset_left
  have hK : IsClosed (K ∩ Icc a b) := by
    rw [inter_eq_left.2 (fun t (ht : t ∈ K) => ht.1.1)]
    exact hK₂.preimage_isClosed_of_isClosed hK₁ isClosed_closedBall
  intro t ht
  have ha : a ∈ K := ⟨⟨⟨le_rfl, ht.1.trans ht.2⟩, mem_closedBall_zero_iff.2 hstart₁⟩,
    mem_closedBall_zero_iff.2 hstart₂⟩
  have hright : ∀ x ∈ K ∩ Ico a b, K ∈ 𝓝[>] x := by
    intro x ⟨hxK, hx⟩
    have hxI := Ico_subset_Icc_self hx
    have hstrict₁ := (mem_closedBall_zero_iff.mp hxK.1.2).trans_lt h₁
    have hstrict₂ := (mem_closedBall_zero_iff.mp hxK.2).trans_lt h₂
    have e₁ := (hf₁ x hxI).norm.eventually (gt_mem_nhds hstrict₁)
    have e₂ := (hf₂ x hxI hstrict₁).norm.eventually (gt_mem_nhds hstrict₂)
    have e : K ∈ 𝓝[Icc a b] x := by
      filter_upwards [self_mem_nhdsWithin, e₁, e₂] with y hy hy₁ hy₂
      obtain ⟨bound₁, bound₂⟩ := himprove y hy hy₁ hy₂
      exact ⟨⟨hy, mem_closedBall_zero_iff.2 bound₁⟩, mem_closedBall_zero_iff.2 bound₂⟩
    have := nhdsWithin_mono x (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 le_rfl)) e
    rwa [nhdsWithin_Ioo_eq_nhdsGT hx.2] at this
  have htK := hK.Icc_subset_of_forall_mem_nhdsWithin ha hright ht
  exact ⟨mem_closedBall_zero_iff.1 htK.1.2, mem_closedBall_zero_iff.1 htK.2⟩

/-- **[Jas26b, Lemma 20.6]** "Let `m ≥ 1` and `q^{3/20} ≤ ρ' ≤ ρ ≤ q^{1/4}`, and let `c` run
through the points of the
ray of depth `nd`, `d = (m+1)q + s`, for `s` in an interval `[-ρ', s₁]` with `s₁ ≤ q - ρ`, on
which `|τ| ≤ ηρ`. Then
`β_m` is defined and `β_m - τ = ⌈-s⌉ + O(l_* + 1)` for `-ρ' ≤ s ≤ min(s₁, -4)`, `= o(l)` for `-4 ≤
s ≤ s₁` (20.10). In
particular `|β_m - τ| ≤ C₇ ρ'` and `|Im(β_m - τ)| ≤ l`."

The parameter runs along the ray as a continuous path `v(s)` (`c = ψ_H(e^{v})`, `T = 2πi/v = q +
τ`). `β_m` is defined
means the position of `z_{(mq+J)n}` in the chart at `J` is less than `1/50`. Here `C₇ = 2`, the
constant of
`O(l_* + 1)` is `C`, and `o(l)` is `≤ κ l` for every `κ > 0`, eventually along `L`. Hypotheses
`h194`, `hcrit`: as in
`lemma_20_5`. -/
theorem lemma_20_6 (H : Fam S r) (hL : Lg S L)
    (h194 : ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ)
          + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q)
    (hcrit : ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ) :
    ∃ η > 0, η ≤ 1 / 1000 ∧ ∃ C > 0, ∀ κ > 0, ∀ᶠ i in L, ∀ (m : ℕ) (ρ' ρ s₁ : ℝ) (v τ : ℝ → ℂ),
        1 ≤ m →
      ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ)
          → s₁ ≤ (S i).q - ρ →
      ContinuousOn v (Icc (-ρ') s₁) →
      (∀ t ∈ Icc (-ρ') s₁, (S i).OnRay (v t) ((m + 1) * (S i).q + t) ∧ Tq (S i).q (v t) (τ t) ∧
        ‖τ t‖ ≤ η * ρ) →
      ∀ t ∈ Icc (-ρ') s₁,
        ‖pos (S i).comp (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q)))‖
            < 1 / 50 ∧
        (t ≤ -4 → ‖(S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S
            i).q)))
          - τ t - ⌈-t⌉₊‖ ≤ C * ls (S i).q + 2) ∧
        (-4 ≤ t → ‖(S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S
            i).q)))
          - τ t‖ ≤ κ * ll (S i).q) ∧
        ‖(S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q)))
            - τ t‖
          ≤ 2 * ρ' ∧
        |((S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q)))
            - τ t).im|
          ≤ ll (S i).q := by
  obtain ⟨η, hη0, hη1, c₂, hc₂, hc₂1, hkey⟩ := range2_key H hL h194 hcrit
  obtain ⟨C, hC, hfirst⟩ := lemma_20_6_first H hL
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  refine ⟨η, hη0, hη1, C, hC, fun κ hκ => ?_⟩
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  set κ'' := min κ (c₂ / 4) with hκ''
  have hκ''0 : 0 < κ'' := by positivity
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.l_top
  filter_upwards [hkey κ'' hκ''0, hfirst η hη1, On.basic H hL, (hL.k_top H).eventually_ge_atTop k₁,
    hL.J_top.eventually_ge_atTop J₁, hL.l_small, hL.J_ge,
    hL.rpow_small (show (1 / 10 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) < 1 / 2000 by norm_num),
    hL.rpow_small (show (1 / 4 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) < 1 / 3200 by norm_num),
    hL.rpow_small (show (2 / 5 : ℝ) < 1 by norm_num) (show (0 : ℝ) < cw / (4 * π) by positivity),
    hL.rpow_small (show (1 / 25 : ℝ) < 1 / 10 by norm_num) (show 0 < c₂ / (16 * (C + 1))
        by positivity),
    hlr.eventually_ge_atTop (6 * 16 / c₂), (hL.rpow_top (a := 1 / 10) (by
        norm_num)).eventually_ge_atTop 2,
    hL.qr.eventually_ge_atTop 1]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 m ρ' ρ s₁ v τ hm hρ1 hρ2 hρ3 hs₁ hv
        hpath t ht
  rw [Real.rpow_one] at a10
  set q := (S i).q with hqdef
  set J := JJ q with hJdef
  set l := ll q with hldef
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow a14 (by norm_num)
  have hρ'5 : 5 ≤ ρ' := by have := a6.1; have : (0 : ℝ) ≤ l := Nat.cast_nonneg _; linarith
  have hl2 : ((q : ℝ) ^ (1 / 10 : ℝ)) / 2 ≤ l := by
    have := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / 10 : ℝ))
    rw [hldef, ll]; linarith
  have hlρ : (l : ℝ) ≤ ρ' := by linarith [a6.1]
  have hJ0 : (0 : ℝ) < J := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow a14 (by norm_num)
    linarith
  have hlJ : (l : ℝ) ≤ J / 1000 := by have := ll_le q; linarith
  have hτJ0 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ J / 1600 := by linarith
  -- the bounds `C l_* + 6 ≤ c₂ l/4`
  have hls : C * ls q + 6 ≤ c₂ * l / 4 := by
    have b1 : C * (ls q : ℝ) ≤ c₂ * l / 8 := by
      calc C * (ls q : ℝ) ≤ (C + 1) * (c₂ / (16 * (C + 1)) * (q : ℝ) ^ (1 / 10 : ℝ)) := by
            gcongr
            · linarith
            · exact (ls_le q).trans a11
        _ = c₂ * ((q : ℝ) ^ (1 / 10 : ℝ) / 2) / 8 := by field_simp; ring
        _ ≤ c₂ * l / 8 := by gcongr
    have b2 : 6 ≤ c₂ * l / 8 := by
      have := a12; rw [div_le_iff₀ hc₂] at this; linarith
    linarith
  -- the setting at each depth of the interval
  have hOn : ∀ t ∈ Icc (-ρ') s₁, On (S i) η ρ (v t) (τ t) := by
    intro t ht
    obtain ⟨p1, p2, p3⟩ := hpath t ht
    have hdepth : (q : ℝ) - 4 ≤ (m + 1) * q + t := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have b1 : (2 : ℝ) * q ≤ (m + 1) * q := by gcongr; linarith
      have : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q := by
        have := Real.rpow_le_rpow_of_exponent_le a14 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      linarith [ht.1]
    refine ⟨p2, hρ1.trans hρ2, hρ3, p3, ?_⟩
    rw [p1.1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ (S i).n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hdepth this
      linarith)
  have hbas : ∀ t ∈ Icc (-ρ') s₁, ‖v t‖ < r ∧ Est (S i).comp J (v t) (1 / 400) ∧ ‖(J : ℂ)
      * v t‖ ≤ 2 * cw ∧
      ‖τ t‖ ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
    intro t ht
    obtain ⟨-, -, b3, -, b5, b6, -⟩ := a3 _ _ _ _ (hη1.trans (by norm_num)) (hOn t ht)
    have hJv : ‖(J : ℂ) * v t‖ ≤ 2 * cw := by
      rw [norm_mul, Complex.norm_natCast]
      have : (J : ℝ) ≤ cw / (4 * π) * q := (J_le q).trans a10
      have : (J : ℝ) * ‖v t‖ ≤ cw / (4 * π) * q * ‖v t‖ := by gcongr
      have : cw / (4 * π) * q * ‖v t‖ ≤ cw := by
        calc cw / (4 * π) * q * ‖v t‖ = cw / (4 * π) * (q * ‖v t‖) := by ring
          _ ≤ cw / (4 * π) * (4 * π) := by gcongr
          _ = cw := by field_simp
      linarith
    exact ⟨b6, (hest i a4 J a5 (v t) hJv).2, hJv, b3⟩
  have hfirst' : ∀ t ∈ Icc (-ρ') s₁, t ≤ -4 → _ := fun t ht h4 =>
    a2 m ρ' ρ t (v t) (τ t) hm hρ1 hρ2 hρ3 (hpath t ht).1 (hpath t ht).2.1 (hpath t ht).2.2 ht.1 h4
  set f₁ := fun t => pos (S i).comp J (v t) ((S i).z (v t) ((S i).n * (m * q + J))) with hf₁
  set f₂ := fun t => (S i).comp.A J (v t) ((S i).z (v t) ((S i).n * (m * q + J))) - τ t with hf₂
  -- the strict conditions give the bounds (Proposition 16.9(b) and Lemma 20.5)
  have hstrict : ∀ t ∈ Icc (-ρ') s₁, -4 ≤ t → ‖f₁ t‖ < 1 / 200 → ‖f₂ t‖ < c₂ * l / 2 →
      ‖f₁ t‖ ≤ 1 / 400 ∧ ‖f₂ t‖ ≤ κ'' * l := fun t ht h4 h1 h2 =>
    a1 m ρ t (v t) (τ t) hm (hρ1.trans hρ2) hρ3 (hpath t ht).1 (hpath t ht).2.1 (hpath t ht).2.2 h4
      (ht.2.trans hs₁) h1 h2
  have hκc : κ'' * l ≤ c₂ * l / 4 := by
    have bound := mul_le_mul_of_nonneg_right
      (min_le_right κ (c₂ / 4)) (Nat.cast_nonneg (α := ℝ) l)
    linarith only [bound]
  -- the conclusion at a depth where the strict conditions hold
  have hconc : ∀ t ∈ Icc (-ρ') s₁, -4 ≤ t → ‖f₁ t‖ < 1 / 200 → ‖f₂ t‖ < c₂ * l / 2 →
      ‖f₁ t‖ < 1 / 50 ∧ ‖f₂ t‖ ≤ κ * l ∧ ‖f₂ t‖ ≤ 2 * ρ' ∧ |(f₂ t).im| ≤ l := by
    intro t ht h4 h1 h2
    obtain ⟨c1, c2⟩ := hstrict t ht h4 h1 h2
    have c3 : κ'' * l ≤ κ * l :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have c4 : c₂ * (l : ℝ) / 4 ≤ l := by
      have bound := mul_le_mul_of_nonneg_right (show c₂ ≤ 4 by linarith only [hc₂1])
        (Nat.cast_nonneg (α := ℝ) l)
      linarith only [bound]
    have hf2 := c2.trans (hκc.trans c4)
    exact ⟨by linarith only [c1], c2.trans c3,
      hf2.trans (by linarith only [hlρ, hρ'5]), (Complex.abs_im_le_norm _).trans hf2⟩
  rcases lt_or_ge t (-4) with h4 | h4
  · obtain ⟨c1, c2, c3, c4⟩ := hfirst' t ht h4.le
    exact ⟨c1, fun _ => c2, fun h => absurd h (not_le.2 h4), c3, c4⟩
  -- the second range: the set `Σ` is closed and open in `[-4, s₁]`
  have hsub : Icc (-4 : ℝ) s₁ ⊆ Icc (-ρ') s₁ := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨hc1, hc2⟩ := path_cont H i m J (hv.mono hsub) (fun t ht => (hbas t (hsub ht)).1)
    (fun t ht => (hbas t (hsub ht)).2.1)
  have hτc : ∀ t ∈ Icc (-4 : ℝ) s₁, ContinuousWithinAt τ (Icc (-4 : ℝ) s₁) t := by
    intro t ht
    have e : ∀ u ∈ Icc (-4 : ℝ) s₁, τ u = 2 * π * I / v u - q := fun u hu => by
      rw [(hpath u (hsub hu)).2.1]; ring
    have htau : ‖τ t‖ ≤ q / 2 := by
      have hpower := Real.rpow_le_rpow_of_exponent_le a14 (show (2 / 5 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at hpower
      exact (hbas t (hsub ht)).2.2.2.trans (by linarith only [hτJ0, hpower, J_le q])
    have hqpos : 0 < q := by exact_mod_cast lt_of_lt_of_le zero_lt_one a14
    have hvn := ((hpath t (hsub ht)).2.1.bound htau hqpos).1
    have hcv : ContinuousWithinAt (fun u => 2 * π * I / v u - q) (Icc (-4 : ℝ) s₁) t :=
      (continuousWithinAt_const.div (hv.mono hsub t ht) hvn).sub continuousWithinAt_const
    exact hcv.congr (fun u hu => e u hu) (e t ht)
  have hf2c : ∀ t ∈ Icc (-4 : ℝ) s₁, ‖f₁ t‖ < 1 / 8 → ContinuousWithinAt f₂ (Icc (-4 : ℝ) s₁) t :=
    fun t ht hm1 => (hc2 t ht hm1).sub (hτc t ht)
  have hm4 : (-4 : ℝ) ∈ Icc (-ρ') s₁ := ⟨by linarith, h4.trans ht.2⟩
  obtain ⟨c1, c2, -, -⟩ := hfirst' (-4) hm4 le_rfl
  have hN : (⌈-(-4 : ℝ)⌉₊ : ℝ) ≤ 4 := by
    have : ⌈-(-4 : ℝ)⌉₊ ≤ 4 := Nat.ceil_le.2 (by norm_num)
    exact_mod_cast this
  have hf2 : ‖f₂ (-4)‖ ≤ c₂ * l / 4 := by
    have e : f₂ (-4) = (f₂ (-4) - ⌈-(-4 : ℝ)⌉₊) + ⌈-(-4 : ℝ)⌉₊ := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    have : ‖f₂ (-4) - ⌈-(-4 : ℝ)⌉₊‖ ≤ C * ls q + 2 := c2
    exact (add_le_add this hN).trans (by linarith)
  have hf1 : ‖f₁ (-4)‖ ≤ 1 / 400 := by
    obtain ⟨-, E, hJv, hτ4⟩ := hbas (-4) hm4
    let P := (S i).z (v (-4)) ((S i).n * (m * q + J))
    have hprod := mul_le_mul_of_nonneg_right hc₂1 (Nat.cast_nonneg (α := ℝ) l)
    have hA : ‖(S i).comp.A J (v (-4)) P‖ ≤ J / 1600 + J / 800 := by
      have htriangle := norm_le_norm_add_norm_sub' ((S i).comp.A J (v (-4)) P) (τ (-4))
      change _ ≤ ‖τ (-4)‖ + ‖f₂ (-4)‖ at htriangle
      linarith only [htriangle, hτ4, hτJ0, hf2, hprod, hlJ, hJ0]
    exact pos_le_one_over_four_hundred E hJ0 hJv (by rwa [mem_ball, dist_zero_right]) hA
  have hl0 : 0 < c₂ * (l : ℝ) := by
    have : (0 : ℝ) < l := by linarith
    positivity
  have hb₁ : (1 / 400 : ℝ) < 1 / 200 := by norm_num
  have hb₂ : c₂ * (l : ℝ) / 4 < c₂ * l / 2 := by linarith only [hl0]
  obtain ⟨b1, b2⟩ :=
    norm_bounds_on_interval hb₁ hb₂ hc1
      (fun x hx h => hf2c x hx (h.trans (by norm_num))) hf1 hf2
      (fun x hx h1 h2 =>
        let ⟨p1, p2⟩ := hstrict x (hsub hx) hx.1 h1 h2
        ⟨p1, p2.trans hκc⟩) t ⟨h4, ht.2⟩
  obtain ⟨c1, c2, c3, c4⟩ := hconc t ht h4 (b1.trans_lt hb₁) (b2.trans_lt hb₂)
  exact ⟨c1, fun h => (hfirst' t ht h).2.1, fun _ => c2, c3, c4⟩

end

end MLC.SibP

/-! ### part M12 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

lemma E_half : Passage.E (-1 / 2) = 2 := by
  rw [Passage.E, show -(2 * π * I * (-1 / 2 : ℂ)) = π * I by ring, Complex.exp_pi_mul_I]; norm_num

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma Lg.l1_top (hL : Lg S L) : Tendsto (fun i => l1 (S i).q) L atTop :=
  tendsto_nat_ceil_atTop.comp (hL.rpow_top (by norm_num))
/-- **[Jas26b, Lemma 19.4]**, from the positions: "For large `p` the following holds at every
parameter
`ψ_H(e^{2πi/T})` with `|T - q| ≤ q^{1/4}`. For `-4 ≤ s ≤ l_*` the point `ζ_l(s)` is defined, it
lies within `1/50`
of `-1/2` in the chart at `l`, and `b_l(ζ_l(s)) = o(l₁)`, uniformly in `s`."

Hypothesis `h193` (NEW; its proof in the paper is the first half of the proof of Lemma 19.4, from
Lemma 19.3,
Proposition 16.5(b), Rouché's theorem, (19.6), (16.2) and Proposition 16.5(c), not formalized
here): for
`l₁ ≤ j ≤ l` and `-4 ≤ s ≤ l_*` the point `ζ_j(s)` is defined and lies at `-1/2 + o(1)` in the
chart at `j`, uniformly.
The second half of the proof is formalized: `b_{l₁}(ζ_{l₁}(s)) = o(l₁)` by Lemma 16.7(a) (`E(-1/2)
= 2`), and the
outgoing transitions from `l₁` to `l` change the coordinate by `O(1/l₁)` (`follow_out`, from Lemma
16.6). The
conclusion is the hypothesis `h194` of `lemma_20_5`. -/
theorem lemma_19_4 (H : Fam S r) (hL : Lg S L)
    (h193 : ∀ δ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ j : ℕ, l1 (S i).q ≤ j → j ≤ ll (S i).q → ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q),
        (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((j : ℝ) + s))) ∧
        ‖pos (S i).comp j v ((S i).ze v j s) + 1 / 2‖ ≤ δ) :
    ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (2 : ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ)
          + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q := by
  intro κ hκ
  obtain ⟨C7, hC7, h167⟩ := Passage.lemma_16_7a H.pass
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  have h6' : StepInt C6 := h6
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  obtain ⟨k₀, j₀, h7⟩ := h167 (κ / 8) (by positivity)
  have hEc : ContinuousAt Passage.E (-1 / 2) := (Passage.E_deriv _).continuousAt
  obtain ⟨δ₁, hδ₁, hE⟩ := Metric.continuousAt_iff.1 hEc (κ / 8) (by positivity)
  set δ := min (δ₁ / 2) (1 / 400) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 400 := min_le_right _ _
  have hδ2 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  have hC0 := Passage.C0_pos
  set K := 128 * C6 * C0 ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set δ'' := min (2 * cw) (κ / (4 * C7)) / (4 * π) with hδ''
  have hδ''0 : 0 < δ'' := by positivity
  have hl1r : Tendsto (fun i => ((l1 (S i).q : ℕ) : ℝ)) L atTop :=
      tendsto_natCast_atTop_atTop.comp hL.l1_top
  filter_upwards [h193 δ hδ0, (hL.k_top H).eventually_ge_atTop (max k₀ k₁),
    hL.l1_top.eventually_ge_atTop (max j₀ (max J₁ 2)), hl1r.eventually_ge_atTop (2000 * C0 + 2 * K
        / κ),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) hδ''0,
    hL.rpow_small (show (3 / 50 : ℝ) < 1 / 10 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num),
    (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 4, hL.l_small,
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v τ hT hτ s hs
  simp only [max_le_iff] at a2 a3
  rw [Real.rpow_one] at a5 a9
  set q := (S i).q with hqdef
  set l := ll q with hldef
  set m := l1 q with hmdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast a10
  have hvq : (q : ℝ) * ‖v‖ ≤ 4 * π := (hT.bound (by linarith) a10).2.2.1
  have hl : (l : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := ll_le q
  have hl2 : ((q : ℝ) ^ (1 / 10 : ℝ)) / 2 ≤ l := by
    have := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / 10 : ℝ))
    rw [hldef, ll]; linarith
  have hml : m ≤ l := by
    have h1 : (m : ℝ) < (q : ℝ) ^ (3 / 50 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (m : ℝ) ≤ l := by linarith
    exact_mod_cast h2
  have hlq : l + 1 < q := by
    have : (l : ℝ) + 1 < q := by linarith [a8.1, a8.2]
    exact_mod_cast this
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast a3.2.2
  -- `j |v|` is small for `j ≤ l`
  have hjv : ∀ j : ℕ, j ≤ l → (j : ℝ) * ‖v‖ ≤ min (2 * cw) (κ / (4 * C7)) := by
    intro j hj
    have hj' : (j : ℝ) ≤ l := by exact_mod_cast hj
    calc (j : ℝ) * ‖v‖ ≤ δ'' * q * ‖v‖ := by gcongr; linarith
      _ = δ'' * (q * ‖v‖) := by ring
      _ ≤ δ'' * (4 * π) := by gcongr
      _ = _ := by rw [hδ'']; field_simp
  have hjv2 : ∀ j : ℕ, j ≤ l → ‖(j : ℂ) * v‖ ≤ 2 * cw := fun j hj => by
    rw [norm_mul, Complex.norm_natCast]; exact (hjv j hj).trans (min_le_left _ _)
  have hEst : ∀ j, m ≤ j → j ≤ l → ‖v‖ < r ∧ Est (S i).comp j v (1 / 400) := fun j h1 h2 =>
    hest i a2.2 j (by have := a3.2.1; omega) v (hjv2 j h2)
  obtain ⟨hvr, -⟩ := hEst m le_rfl hml
  have T := H.bot i v hvr
  -- the positions
  have hpos : ∀ j, m ≤ j → j ≤ l → pos (S i).comp j v ((S i).ze v j s) ∈ ball (-1 / 2 : ℂ)
      (1 / 200) := by
    intro j h1 h2
    have := (a1 v τ hT hτ j h1 h2 s hs).2
    rw [mem_ball, dist_eq_norm, sub_eq_add_neg, show -(-1 / 2 : ℂ) = 1 / 2 by ring]
    linarith
  -- the coordinate at `l₁`, by Lemma 16.7(a)
  obtain ⟨-, b1⟩ := (a1 v τ hT hτ m le_rfl hml s hs)
  set x := pos (S i).comp m v ((S i).ze v m s) with hx
  have hxN : x ∈ Passage.Nn := Passage.ball_half_sub (by
    rw [mem_ball, dist_eq_norm, sub_eq_add_neg, show -(-1 / 2 : ℂ) = 1 / 2 by ring]; linarith)
  obtain ⟨-, h7x⟩ := h7 i a2.1 m a3.1 v (hjv2 m hml)
  obtain ⟨c1, -, -⟩ := h7x x hxN
  have hEx : ‖Passage.E x - 2‖ < κ / 8 := by
    have := hE (x := x) (by rw [dist_eq_norm, sub_eq_add_neg,
        show -(-1 / 2 : ℂ) = 1 / 2 by ring]; linarith)
    rwa [dist_eq_norm, E_half] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have hbm : ‖(S i).comp.b m v ((S i).ze v m s)‖ ≤ κ * m / 2 := by
    have e : (S i).comp.b m v ((S i).ze v m s)
        = m * ((-(S i).comp.Ax m v x / m - Passage.E x) + (Passage.E x - 2)) := by
      rw [Comp.b, Comp.Ax, hx, ch_pos (hEst m le_rfl hml).2.he]
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp; ring
    rw [e, norm_mul, Complex.norm_natCast]
    have h1 : C7 * (m * ‖v‖) ≤ κ / 4 := by
      have := (hjv m hml).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h2 := norm_add_le (-(S i).comp.Ax m v x / m - Passage.E x) (Passage.E x - 2)
    calc (m : ℝ) * ‖(-(S i).comp.Ax m v x / m - Passage.E x) + (Passage.E x - 2)‖
        ≤ m * ((C7 * (m * ‖v‖) + κ / 8) + κ / 8) := by gcongr; linarith
      _ ≤ m * (κ / 2) := by gcongr; linarith
      _ = κ * m / 2 := by ring
  -- the outgoing transitions from `l₁` to `l`
  have hmC : 2000 * C0 ≤ (m : ℝ) := by
    have : 0 ≤ 2 * K / κ := by positivity
    linarith
  have hfo := follow_out h6' hC6 (c := (S i).comp) (v := v) (a := m) (N := l) (by exact_mod_cast
      hm2)
    hmC (fun j h1 h2 => (hEst j h1 h2).2) (W := fun j => (S i).ze v j s) hpos (fun j h1 h2 => by
      have hG := (a1 v τ hT hτ (j + 1) (by omega) (by omega) s hs).1
      exact Rec.F_ze T (H.hn i) (by omega) (by push_cast at hG ⊢; exact hG)) l hml le_rfl
  obtain ⟨g1, g2⟩ := a1 v τ hT hτ l hml le_rfl s hs
  refine ⟨g1, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, sub_eq_add_neg, show -(-1 / 2 : ℂ) = 1 / 2 by ring]; linarith
  · have h1 : K * (1 / ((m : ℝ) - 1) - 1 / ((l : ℝ) - 1)) ≤ K := by
      have hml' : (m : ℝ) ≤ l := by exact_mod_cast hml
      have hl1 : (2 : ℝ) ≤ l := by linarith
      have e1 : 1 / ((m : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hl0 : (0 : ℝ) < l - 1 := by linarith
      have e2 : 0 ≤ 1 / ((l : ℝ) - 1) := by positivity
      have e3 : 1 / ((m : ℝ) - 1) - 1 / ((l : ℝ) - 1) ≤ 1 := by linarith
      calc K * (1 / ((m : ℝ) - 1) - 1 / ((l : ℝ) - 1)) ≤ K * 1 := by gcongr
        _ = K := mul_one K
    have h2 : K ≤ κ * m / 2 := by
      have : 2 * K / κ ≤ m := by linarith
      rw [div_le_iff₀ hκ] at this; linarith
    have := norm_le_norm_add_norm_sub' ((S i).comp.b l v ((S i).ze v l s)) ((S i).comp.b m v ((S
        i).ze v m s))
    have h3 : ‖(S i).comp.b l v ((S i).ze v l s) - (S i).comp.b m v ((S i).ze v m s)‖ ≤ K * (1 /
        ((m : ℝ) - 1) - 1 / ((l : ℝ) - 1)) := hfo
    linarith

end

end MLC.SibP

/-! ### part M13 -/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.SibP
open MLC.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open MLC.Chains (UU ll JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- **The field `Chains.Ray.passage`**: "Proposition 16.9(a) with `j = l`, `β = 0`: `b_l(u_{q-l})
= τ + O(1/l)`".
At every parameter with `T = 2πi/v = q + τ`, `|τ| ≤ c₂ l`, the outgoing coordinate of `z_{(q-l)n}
= u_{q-l}` is within
`C/l` of `τ`. On the ray at the depth `nd`, `d = q + s`, (20.1) with `m = 0` identifies this point
with `ζ_l(s)`
(`Rec.z_eq_ze`); the bound itself holds at every such parameter. -/
theorem ray_passage (H : Fam S r) (hL : Lg S L) : ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∀ᶠ i in L, ∀ v τ : ℂ,
    Tq (S i).q v τ → ‖τ‖ ≤ c₂ * ll (S i).q →
    ‖(S i).comp.b (ll (S i).q) v ((S i).z v ((S i).n * ((S i).q - ll (S i).q))) - τ‖ ≤ C / ll (S
        i).q := by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  refine ⟨c₂, C, hc0, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₀ k₁), hL.l_top.eventually_ge_atTop (max
      l₀ (max J₁ 1)),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min c₂ (cw / (4 * π))
        by positivity), hL.l_small,
    hL.q_top.eventually_gt_atTop 0]
    with i a1 a2 a3 a4 a5 v τ hT hτ
  simp only [max_le_iff] at a1 a2
  rw [Real.rpow_one] at a3
  set q := (S i).q with hqdef
  set l := ll q with hldef
  have hl : (l : ℝ) ≤ min c₂ (cw / (4 * π)) * q := (ll_le q).trans a3
  have hlq : (l : ℝ) ≤ c₂ * q := hl.trans (by gcongr; exact min_le_left _ _)
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 a2.2.2
  have hτq : ‖τ‖ ≤ q / 2 := by
    have : c₂ * (l : ℝ) ≤ q / 2 := by
      have : (l : ℝ) ≤ q := by linarith [a4.1, a4.2]
      have : c₂ ≤ 1 / 2 := by linarith
      nlinarith
    linarith
  have hqv := (hT.bound hτq a5).2.2.1
  have hlv : ‖(l : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]
    have : (l : ℝ) * ‖v‖ ≤ cw / (4 * π) * q * ‖v‖ := by gcongr; exact hl.trans (by
        gcongr; exact min_le_right _ _)
    have : cw / (4 * π) * q * ‖v‖ ≤ cw := by
      calc cw / (4 * π) * q * ‖v‖ = cw / (4 * π) * (q * ‖v‖) := by ring
        _ ≤ cw / (4 * π) * (4 * π) := by gcongr
        _ = cw := by field_simp
    linarith
  obtain ⟨-, E⟩ := hest i a1.2 l a2.2.1 v hlv
  have h0 := (h169 i a1.1 q l l a2.1 le_rfl hlq v τ hT hτ).1 0 (by rw [norm_zero]; positivity)
      (by simpa using hτ)
  obtain ⟨x, ⟨⟨hx1, hx2⟩, -, hx3⟩, -⟩ := h0
  have hx0 : x = 0 := by
    have e1 : (S i).comp.Ax l v x = (S i).comp.Ax l v 0 := by
      rw [Passage.Est.Ax_zero]; exact hx2
    exact E.Ax_inj (by linarith) hlv (ball_subset_ball (by norm_num) hx1) (mem_ball_self (by
        norm_num)) e1
  rw [hx0, sub_zero] at hx3
  have hu : ((S i).comp.F v)^[q - l - l] ((S i).comp.ch l v 0) = (S i).z v ((S i).n * (q - l)) := by
    simp only [Comp.ch, mul_zero, add_zero]
    rw [Comp.u, ← Function.iterate_add_apply, ← Rec.comp_u]
    congr 1
    have : 2 * (l : ℝ) ≤ q := by
      have : c₂ * (q : ℝ) ≤ q / 2 := by
        have : c₂ ≤ 1 / 2 := by linarith
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        nlinarith
      linarith
    have : 2 * l ≤ q := by exact_mod_cast this
    omega
  rw [hu] at hx3
  exact hx3

end

end MLC.SibP

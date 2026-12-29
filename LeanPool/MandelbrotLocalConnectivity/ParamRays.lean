/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Collars
public import LeanPool.MandelbrotLocalConnectivity.Visits
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.Crossing
public import LeanPool.MandelbrotLocalConnectivity.Chart

/-!
# [Jas26b], Sections 17.5, 17.6, 17.7: the two parameter rays at the root

* `Full.prop_17_10`: Proposition 17.10, the position of `w^±(s)` in the chart at `u_J`, formula
  (17.2), with derivatives.
* `Full.prop_17_11_ab`, `Full.prop_17_11_c`: Proposition 17.11.
* `Full.prop_17_12`: Proposition 17.12, `c⁺` lies on the ray of the smaller angle.
* `Full.prop_17_13`: Proposition 17.13.
* `Full.lemma_17_14`: Lemma 17.14.
* `Full.crossing_fields`, `Full.ray_start`, `Full.ray_tail`, `Full.h1710`: the forms consumed in
  `MLC/Crossing.lean`, `MLC/Chains.lean`,
  `MLC/SiblingPassage.lean`.

**Conventions.** `b : Bool` is the sign: `true` is `+`, `false` is `-`. `v = log μ`, `a = Jv`, `T
= 2πi/v`. All limits are cutoffs
`k ≥ k₀`, `J ≥ K₀U` (`d ≥ K₀U`), and `k₀`, `K₀` are chosen before the component.

**Hypotheses.** `Schottky` (ACCEPTED, [Ahlfors, Conformal invariants]); the class `𝓒` with `Entry
𝓒`, which is Proposition 17.7 and is
proved in `MLC/Collars.lean` (`Near.Cyc.prop_17_7` with `Near.Cyc.lemma_17_4`) from the hypotheses
stated there; the structure `Full`, which
joins `Visits.Sat` (Sections 15, 16), the vertices and portrait rays of Section 17.1, and the
Böttcher coordinate (ACCEPTED); `Par`, `Wk`, the
parameter plane at the root (ACCEPTED, but `Par.inj`, which is NEW, Theorem 2.1); `Lem2` (NEW,
Lemma 2.2(a) and Lemma 2.3(b), for 17.14 only).

**Differences from the proofs of the paper.** Rouché's theorem in 17.11 is replaced by the
contraction principle, with the derivatives in
17.10. The count of transversal crossings in 17.12 is replaced by `Side.first_hit`, on the
variation of the argument along the arc: neither a
regular value nor Lemma 2.3(b) is needed.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu)
open MLC.Passage (cover ell X hq PassageHyp)

/-! ## The setting -/

/-- The coordinate `2^{-d} + 2πiϑ`, in the logarithm of the Böttcher coordinate, of the point of
depth `d` on the external ray of
angle `ϑ`. -/
noncomputable def dp (ϑ d : ℝ) : ℂ := (((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * I * ϑ

/-- **PROVED where used** (`RecordWire.Boe.bot`; Böttcher; Douady-Hubbard; [Milnor, Dynamics in
one complex variable, §9, §18]). `B` is the inverse of the logarithm
of the Böttcher coordinate of `f_c` at infinity, on the half-plane `Re ζ > G_c(0)`, and `G` is the
Green function. -/
structure Bot (c : ℂ) (B : ℂ → ℂ) (G : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ B {ζ | G 0 < ζ.re}
  sq : ∀ ζ : ℂ, G 0 < ζ.re → f c (B ζ) = B (2 * ζ)
  per : ∀ ζ : ℂ, G 0 < ζ.re → B (ζ + 2 * π * I) = B ζ
  inj : ∀ ζ ζ' : ℂ, G 0 < ζ.re → G 0 < ζ'.re → B ζ = B ζ' → ∃ m : ℤ, ζ' = ζ + m * (2 * π * I)
  green : ∀ ζ : ℂ, G 0 < ζ.re → G (B ζ) = ζ.re
  /-- `G z` is the escape potential of `z` -/
  lim : ∀ z, HasGreen c z (G z)

/-- **A satellite component with everything that Sections 17.5 and 17.6 use.** `Y` is the
component near its root with its critical orbit
(Sections 15 and 16), `A` the vertices, `R` the portrait rays over `|μ| < 1` (Section 17.1), `U =
1 + log²(2p)`.
ACCEPTED: `θ j` is the external angle of the portrait ray `j`; at `c = ψ_H(e^v)`, `|v| < rad Λ`,
`B v` is the inverse of the logarithm of
the Böttcher coordinate and `G v` the Green function; `B` is holomorphic in both variables where
it is defined; for `|e^v| < 1` the point
of depth `d` of the portrait ray `j` is the point with the coordinate `2^{-d} + 2πi θ_j`. -/
structure Full (C Λ : ℝ) where
  /-- The satellite with its chart near the root. -/
  Y : Visits.Sat C Λ
  /-- The vertices of the portrait over that chart. -/
  A : Vert Y.toCyc
  /-- The dynamical rays landing at the vertices. -/
  R : Rays Y.toCyc A
  /-- The auxiliary size parameter for the component estimates. -/
  U : ℝ
  one_le : 1 ≤ U
  /-- The external angles of the labeled portrait rays. -/
  θ : ℤ → ℝ
  /-- The inverse logarithmic Böttcher map as a function of the chart parameter. -/
  B : ℂ → ℂ → ℂ
  /-- The Green function of the quadratic map as a function of the chart parameter. -/
  G : ℂ → ℂ → ℝ
  bot : ∀ v, ‖v‖ < rad Λ → Bot (Y.ψ (exp v)) (B v) (G v)
  joint : ∀ v ζ : ℂ, ‖v‖ < rad Λ → G v 0 < ζ.re → AnalyticAt ℂ (fun p : ℂ × ℂ => B p.1 p.2) (v, ζ)
  pt_eq : ∀ j d v, ‖v‖ < rad Λ → v.re < 0 → R.pt j d (exp v) = B v (dp (θ j) d)

lemma dp_re (ϑ d : ℝ) : (dp ϑ d).re = (2 : ℝ) ^ (-d) := by simp [dp]

lemma dp_mul (ϑ d : ℝ) (N : ℕ) : (2 : ℂ) ^ N * dp ϑ d = dp (2 ^ N * ϑ) (d - N) := by
  have h : (2 : ℝ) ^ (-(d - N)) = 2 ^ N * 2 ^ (-d) := by
    rw [show -(d - N) = (N : ℝ) + -d by ring, Real.rpow_add two_pos, Real.rpow_natCast]
  rw [dp, dp, h]; push_cast; ring

lemma dp_add_int (ϑ d : ℝ) (m : ℤ) : dp (ϑ + m) d = dp ϑ d + m * (2 * π * I) := by
  rw [dp, dp]; push_cast; ring

lemma dp_cont (ϑ : ℝ) : Continuous (dp ϑ) := by
  unfold dp
  have : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) := continuous_const.rpow continuous_neg fun _ =>
      Or.inl two_ne_zero
  fun_prop

namespace Bot
variable {c : ℂ} {B : ℂ → ℂ} {G : ℂ → ℝ} (T : Bot c B G)
include T

lemma G_nonneg (z : ℂ) : 0 ≤ G z := (T.lim z).nonneg

lemma G_iter (z : ℂ) (N : ℕ) : G ((f c)^[N] z) = 2 ^ N * G z := (T.lim _).unique ((T.lim
    z).iterate N)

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

/-- points of the same depth at angles that differ by an integer are equal -/
lemma congr {x x' d d' : ℝ} (hd : d = d') (hG : G 0 < (2 : ℝ) ^ (-d)) (h : ∃ m : ℤ, x = x' + m)
    : B (dp x d) = B (dp x' d') := by
  subst hd
  obtain ⟨m, rfl⟩ := h
  rw [dp_add_int, T.per_int (by rwa [dp_re])]

/-- a point of positive potential is not a point of a bounded orbit -/
lemma ne_of_bdd {ζ z : ℂ} (h : G 0 < ζ.re) (hz : Bornology.IsBounded (range fun m : ℕ => (f c)^[m]
    z)) : B ζ ≠ z := fun h' => by
  have h1 := T.green _ h
  rw [h', (T.lim z).eq_zero hz] at h1
  linarith [T.G_nonneg 0]

end Bot

namespace Full
variable {C Λ : ℝ}

/-- the data of Sections 17.1 to 17.4 -/
def sat (X : Full C Λ) : Near.Cyc.Sat C Λ := ⟨X.Y.toCyc, X.A, X.R, X.U, X.one_le⟩

/-- the period of `H` -/
abbrev n (X : Full C Λ) : ℕ := X.Y.n
/-- the last denominator of `H` -/
abbrev k (X : Full C Λ) : ℕ := X.Y.k

/-- the data of Section 16.5 in the phase `0` -/
noncomputable def cp (Z : Visits.Sat C Λ) : Passage.Comp := Visits.comp ⟨Z, 0, Z.n_pos⟩

/-- the number of the ray `w⁺` (`b = true`), with the edge `(w_{-h}, w_0)`, and of `w⁻` (`b =
false`), with the edge `(w_0, w_h)`;
the edge of the ray `j` is `(w_{e+j}, w_{e+j+h})`, by Proposition 17.9 -/
noncomputable def ix (X : Full C Λ) (b : Bool) : ℤ := if b then -X.sat.edge - X.Y.h else -X.sat.edge

/-- the point `w^±(s)` of depth `ns`, at `c = ψ_H(e^v)` -/
noncomputable def w (X : Full C Λ) (b : Bool) (v : ℂ) (s : ℝ) : ℂ := X.B v (dp (X.θ (X.ix b))
    (X.n * s))

/-- the visit `u_j` -/
noncomputable def u (X : Full C Λ) (j : ℕ) (v : ℂ) : ℂ := (cp X.Y).u j v
/-- the unit `e_j` -/
noncomputable def e (X : Full C Λ) (j : ℕ) (v : ℂ) : ℂ := (cp X.Y).e j v

/-- the left side of (17.2) -/
noncomputable def lhs (X : Full C Λ) (b : Bool) (J : ℕ) (s : ℝ) (v : ℂ) : ℂ := (X.w b v s - X.u J
    v) / X.e J v

end Full

/-- `∓1/2` -/
noncomputable def sg (b : Bool) : ℂ := if b then -(1 / 2) else 1 / 2

/-- The right side of (17.2): `∓1/2 - (1/(2πi)) log((e^{-σa} - 1)/(1 - e^a))`, with the logarithm
that is real at `a = 0`
(`exp_rhs`, `rhs_log_zero`). -/
noncomputable def rhs (b : Bool) (σ : ℝ) (a : ℂ) : ℂ := sg b - 1 / (2 * π * I) * (Real.log σ + ell
    (-σ * a) - ell a)

/-- the domain of (17.2) -/
def Dm : Set (ℝ × ℂ) := {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π}

lemma Dm_iff {σ : ℝ} {a : ℂ} : (σ, a) ∈ Dm ↔ 0 < σ ∧ ‖a‖ < 2 * π ∧ σ * ‖a‖ < 2 * π := by
  rw [Dm, mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rw [mul_max_of_nonneg _ _ (norm_nonneg _), max_lt_iff, mul_one, mul_comm σ]

lemma isOpen_Dm : IsOpen Dm := by
  have : Dm = {t : ℝ × ℂ | 0 < t.1} ∩ {t | ‖t.2‖ * max 1 t.1 < 2 * π} := rfl
  rw [this]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (by fun_prop) continuous_const)

lemma ell_cont {α : Type*} [TopologicalSpace α] {g : α → ℂ} {x : α} (hg : ContinuousAt g x)
    (h : ‖g x‖ < 2 * π) :
    ContinuousAt (fun y => ell (g y)) x :=
  (Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using h))).continuousAt.comp hg

lemma norm_neg_mul {σ : ℝ} (hσ : 0 < σ) (a : ℂ) : ‖-(σ : ℂ) * a‖ = σ * ‖a‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]

lemma rhs_cont (b : Bool) : ContinuousOn (fun t : ℝ × ℂ => rhs b t.1 t.2) Dm := by
  rintro ⟨σ, a⟩ h
  obtain ⟨h1, h2, h3⟩ := Dm_iff.1 h
  refine ContinuousAt.continuousWithinAt ?_
  unfold rhs
  refine continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.sub (ContinuousAt.add ?_ ?_)
      ?_))
  · exact continuous_ofReal.continuousAt.comp (continuousAt_fst.log h1.ne')
  · exact ell_cont (by fun_prop) (by simpa only [norm_neg_mul h1] using h3)
  · exact ell_cont (by fun_prop) h2

lemma rhs_diff (b : Bool) {σ : ℝ} {a : ℂ} (h : (σ, a) ∈ Dm) : DifferentiableAt ℂ (rhs b σ) a := by
  obtain ⟨h1, h2, h3⟩ := Dm_iff.1 h
  have e1 : DifferentiableAt ℂ ell a := Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds
      (by simpa using h2))
  have e2 : DifferentiableAt ℂ ell (-σ * a) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by
      simpa only [mem_ball_zero_iff, norm_neg_mul h1] using h3))
  have e3 : DifferentiableAt ℂ (fun a => ell (-σ * a)) a :=
    DifferentiableAt.comp (g := ell) (f := fun a : ℂ => -(σ : ℂ) * a) a e2 (by fun_prop)
  unfold rhs
  exact (((e3.const_add _).sub e1).const_mul _).const_sub _

/-- `ell a = a + ell (-a)` -/
lemma ell_neg {a : ℂ} (ha : ‖a‖ < 2 * π) : ell a = a + ell (-a) := by
  have hb : ∀ a ∈ ball (0 : ℂ) (2 * π), ‖a‖ < 2 * π ∧ ‖-a‖ < 2 * π := fun a ha => by
    rw [norm_neg]; exact ⟨by simpa using ha, by simpa using ha⟩
  have h := Passage.const_of_exp (U := ball (0 : ℂ) (2 * π)) (f := fun a => ell a - (a + ell (-a)))
    (convex_ball _ _).isPreconnected (fun a ha => ContinuousAt.continuousWithinAt
      ((ell_cont continuousAt_id (hb a ha).1).sub (continuousAt_id.add (ell_cont (by fun_prop)
          (hb a ha).2))))
    (fun a ha => ?_) (s := a) (t := 0) (by simpa using ha) (mem_ball_self (by positivity))
  · simp only [neg_zero, Passage.ell_zero, add_zero, sub_self] at h
    exact sub_eq_zero.1 h
  · obtain ⟨h1, h2⟩ := hb a ha
    rw [exp_sub, exp_add, Passage.exp_ell h1, Passage.exp_ell h2]
    have h3 := Passage.hq_mul a
    have h4 := Passage.hq_mul (-a)
    have h5 := Passage.hq_ne h2
    have h6 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
    rw [div_eq_one_iff_eq (mul_ne_zero (exp_ne_zero _) h5)]
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    · refine mul_left_cancel₀ h0 ?_
      linear_combination h3 + exp a * h4 + h6

/-- for `t > 0`: `log t + ell t = t + log (1 - e^{-t})`, the real logarithm of `e^t - 1` -/
lemma ell_pos {t : ℝ} (ht : 0 < t) (ht' : t < 2 * π) : (Real.log t : ℂ) + ell t =
    t + (Real.log (1 - Real.exp (-t)) : ℝ) := by
  have h1 := Passage.X_real (t := Real.log t) (Real.log_lt_log ht ht')
  unfold X at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero Passage.tpi_ne)) h1
  rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log ht] at h2
  rw [ell_neg (by rwa [norm_real, Real.norm_of_nonneg ht.le])]
  rw [show (t : ℂ) * -1 = -t by ring] at h2
  linear_combination h2

/-- the limit of the directed coordinates of `w^±(s)` at `w_0`, on the covering -/
noncomputable def Pw (b : Bool) (σ : ℝ) (ξ : ℂ) : ℂ := sg b - 1 / (2 * π * I) * (Real.log σ + ell
    (-σ * exp ξ) + (ξ - π * I))

lemma Pw_sub_X (b : Bool) (σ : ℝ) (ξ : ℂ) : Pw b σ ξ - X ξ = rhs b σ (exp ξ) := by
  unfold Pw X rhs; ring

/-- the middles at the level `t`, in the chart at `w_0` -/
lemma X₀_mid {t : ℝ} (ht : 0 < t) (ht' : t < 2 * π) :
    X₀ (π + t * I) = 1 / 2 - 1 / (2 * π * I) * (Real.log t + ell t) := by
  have h1 : 1 + exp (I * (π + t * I)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [show I * (π + t * I) = π * I + (-t : ℝ) by push_cast; linear_combination (t : ℂ) * I_sq,
        exp_add, exp_pi_mul_I, ← ofReal_exp]
    push_cast; ring
  have h2 : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  rw [ell_pos ht ht', X₀, h1, ← ofReal_log h2]
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 := I_ne_zero
  field_simp
  linear_combination ((t : ℂ) + (Real.log (1 - Real.exp (-t)) : ℝ)) * I_sq

lemma Pw_line (b : Bool) {σ x : ℝ} (hσ : 0 < σ) (h : σ * Real.exp x < 2 * π) :
    Pw b σ (x + π * I) = X₀ (π + ((σ * Real.exp x : ℝ) : ℂ) * I) + (sg b - 1 / 2) := by
  have h0 : 0 < σ * Real.exp x := by positivity
  rw [X₀_mid h0 h, Real.log_mul hσ.ne' (Real.exp_pos x).ne', Real.log_exp, Pw, exp_add,
      exp_pi_mul_I]
  push_cast
  rw [show -(σ : ℂ) * (exp x * -1) = σ * exp x by ring]
  ring

end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu)
open MLC.Passage (cover ell X hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

lemma u_eq (X : Full C Λ) (j : ℕ) (v : ℂ) : X.u j v = (f (X.Y.ψ (exp v)))^[j * X.n] 0 := by
  have := Visits.comp_u ⟨X.Y, 0, X.Y.n_pos⟩ j v
  rw [u, cp, this, uu]; rfl

lemma ix_edge (X : Full C Λ) (b : Bool) : X.sat.edge + X.ix b = if b then -(X.Y.h : ℤ) else 0 := by
  cases b
  · simp [ix]
  · simp only [ix, ite_true]; ring

lemma phyp (hC : 0 < C) (hS : Schottky) : PassageHyp (fun Z : Visits.Sat C Λ => cp Z) (rad Λ) :=
    Visits.passageHyp_zero hC hS

lemma u_an (X : Full C Λ) (j : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (X.u j) v := by
  have := Visits.uu_an X.Y j 0 hv
  refine this.congr (Eventually.of_forall fun v => ?_)
  rw [u_eq, uu]; rfl

lemma e_an (hC : 0 < C) (hS : Schottky) (X : Full C Λ) (j : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ)
    : AnalyticAt ℂ (X.e j) v :=
  Passage.e_an (phyp hC hS) X.Y j v (by simpa using hv)

/-- the condition for the points of depth `ns` to exist -/
lemma w_an (X : Full C Λ) (b : Bool) {v : ℂ} {s : ℝ} (hv : ‖v‖ < rad Λ) (h : X.G v 0 < (2 : ℝ)
    ^ (-(X.n * s))) :
    AnalyticAt ℂ (fun v => X.w b v s) v :=
  AnalyticAt.comp (g := fun p : ℂ × ℂ => X.B p.1 p.2) (f := fun v => (v, dp (X.θ (X.ix b))
      (X.n * s)))
    (X.joint v _ hv (by rwa [dp_re])) (analyticAt_id.prod analyticAt_const)

lemma w_ne (X : Full C Λ) (b : Bool) {s₀ : ℂ} {s : ℝ} (hv : ‖exp s₀‖ < rad Λ) (h : X.G (exp s₀)
    0 < (2 : ℝ) ^ (-(X.n * s))) (i : ℤ) :
    X.w b (exp s₀) s ≠ X.Y.w i (br s₀) := by
  refine (X.bot _ hv).ne_of_bdd (by rwa [dp_re]) ?_
  have := Near.Cyc.w_bdd (Z := X.Y.toCyc) (Visits.br_lt hv) i
  rwa [Visits.c_br _ hv] at this

/-- the directed coordinate at `w_0` of `w^±(s)`, on the covering: `v = e^ξ / J` -/
noncomputable def gW (X : Full C Λ) (b : Bool) (s : ℝ) (J : ℕ) (ξ : ℂ) : ℂ :=
  X.Y.chart 0 (br (ξ - Real.log J)) (X.w b (exp (ξ - Real.log J)) s)

lemma gW_spec (X : Full C Λ) (b : Bool) {s : ℝ} {J : ℕ} {ξ : ℂ} (hv : ‖exp (ξ - Real.log J)‖ < rad
    Λ)
    (h : X.G (exp (ξ - Real.log J)) 0 < (2 : ℝ) ^ (-(X.n * s))) :
    DifferentiableAt ℂ (X.gW b s J) ξ ∧ X.gW b s J ξ ≠ 0 ∧ X.gW b s J ξ ≠ 1 := by
  have hs := Visits.br_lt hv
  have hδ := Cyc.δ_ne (Z := X.Y.toCyc) hs 0
  have hd1 : DifferentiableAt ℂ (fun ξ : ℂ => ξ - Real.log J) ξ := by fun_prop
  have hb1 : DifferentiableAt ℂ br (ξ - Real.log J) :=
    Visits.br_diff ((hv.trans_le (min_le_left _ _)).trans Visits.one_lt_two_pi)
  have hb : DifferentiableAt ℂ (fun ξ : ℂ => br (ξ - Real.log J)) ξ := DifferentiableAt.comp (g :=
      br) ξ hb1 hd1
  have hw : DifferentiableAt ℂ (fun ξ : ℂ => X.w b (exp (ξ - Real.log J)) s) ξ :=
    DifferentiableAt.comp (g := fun v => X.w b v s) (f := fun ξ : ℂ => exp (ξ - Real.log J))
        ξ (X.w_an b hv h).differentiableAt hd1.cexp
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => X.Y.w 0 (br (ξ - Real.log J))) ξ :=
    DifferentiableAt.comp (g := X.Y.w 0) (f := fun ξ : ℂ => br (ξ - Real.log J)) ξ (X.Y.w_diff 0 _
        hs) hb
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => X.Y.δ 0 (br (ξ - Real.log J))) ξ :=
    DifferentiableAt.comp (g := X.Y.δ 0) (f := fun ξ : ℂ => br (ξ - Real.log J)) ξ (Cyc.δ_diff (Z
        := X.Y.toCyc) hs 0) hb
  refine ⟨(hw.sub h1).div h2 hδ, div_ne_zero (sub_ne_zero.2 (X.w_ne b hv h 0)) hδ, fun h7 => ?_⟩
  rw [gW, Near.Cyc.chart, div_eq_one_iff_eq hδ] at h7
  simp only [Cyc.δ, sub_left_inj] at h7
  exact X.w_ne b hv h _ h7

lemma tendsto_J {U : Filter ℕ} {X : ℕ → Full C Λ} {J : ℕ → ℕ} (hJ : Tendsto (fun ν => (J ν : ℝ)
    / (X ν).U) U atTop) :
    Tendsto J U atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun ν => ?_) hJ
  exact div_le_self (Nat.cast_nonneg _) (X ν).one_le

/-- **The negative axis.** By Proposition 17.9(a), (d), in the chart at `w_0`. -/
lemma line_lim (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {U : Filter ℕ} {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ x : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k)
        U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀)
    (h : σ₀ * Real.exp x < 2 * π) (b : Bool) :
    Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν) (x + π * I)) U (𝓝 (Pw b σ₀ (x + π * I))) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ'
  set t₀ := σ₀ * Real.exp x with ht₀
  have ht0 : 0 < t₀ := by positivity
  set t : ℕ → ℝ := fun ν => σ ν * Real.exp x with ht
  have htl : Tendsto t U (𝓝 t₀) := hσ.mul_const _
  have hsb : Tendsto (fun ν => (br ((x : ℂ) + π * I - Real.log (J ν))).re) U atBot := by
    have h1 : ∀ r : ℝ, ∀ᶠ ν in U, (br ((x : ℂ) + π * I - Real.log (J ν))).re ≤ r := fun r => by
      have h2 : Tendsto (fun ν => Real.log (J ν)) U atTop := Real.tendsto_log_atTop.comp hJr
      filter_upwards [h2.eventually_ge_atTop x, h2.eventually_ge_atTop (x + Real.log 2 - r)]
          with ν h3 h4
      have h5 : ((x : ℂ) + π * I - Real.log (J ν)).re = x - Real.log (J ν) := by
        rw [sub_re, add_re, ofReal_re, ofReal_re]; simp
      have h6 := Visits.br_re (s := (x : ℂ) + π * I - Real.log (J ν)) (by
        rw [norm_exp, h5, Real.exp_le_one_iff]; linarith)
      rw [h5] at h6; linarith
    exact tendsto_atBot.2 h1
  -- the point in the chart of its edge
  have key : Tendsto (fun ν => (X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (br ((x : ℂ)
      + π * I - Real.log (J ν)))
      ((X ν).w b (exp ((x : ℂ) + π * I - Real.log (J ν))) (σ ν * J ν))) U (𝓝 (X₀ (π + t₀ * I))) :=
          by
    have h0 : Tendsto (fun ν => X₀ (π + t ν * I)) U (𝓝 (X₀ (π + t₀ * I))) := by
      have h1 : ContinuousAt X₀ (π + t₀ * I) := (Near.hasDerivAt_X₀ (by simpa using
          ht0)).continuousAt
      refine h1.tendsto.comp (tendsto_const_nhds.add (Tendsto.mul_const _ ?_))
      exact (continuous_ofReal.tendsto _).comp htl
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, K, H⟩ := Near.Cyc.prop_17_9 hC hS hE (a := t₀ / 2) (b := 2 * t₀) (ε := ε / 4)
        (by positivity) (by positivity)
    obtain ⟨N₂, J₂, hJ₂, H2⟩ := Near.Cyc.real_cutoff (Near.Cyc.par_close (C := C) (Λ := Λ)
        hC hS (a := t₀ / 2) (b := 2 * t₀)
      (ε := ε / 4) (by positivity) (by positivity) 1)
    filter_upwards [hk.eventually_ge_atTop N, hk.eventually_ge_atTop N₂, hJ.eventually_ge_atTop (K
        * Real.exp x),
      hJr.eventually_ge_atTop (J₂ * Real.exp x), hJr.eventually_gt_atTop 0, htl.eventually
          (Icc_mem_nhds (by linarith : t₀ / 2 < t₀)
      (by linarith : t₀ < 2 * t₀)), Metric.tendsto_nhds.1 h0 (ε / 4) (by positivity),
      hJr.eventually_gt_atTop (Real.exp x / rad Λ), (Real.tendsto_log_atTop.comp
          hJr).eventually_ge_atTop x]
      with ν a1 a2 a3 a4 a5 a6 a7 a8 a9
    have hx := Real.exp_pos x
    set J' := (J ν : ℝ) / Real.exp x with hJ'd
    have hJ'0 : 0 < J' := by positivity
    have b1 : K * (X ν).sat.U ≤ J' := by
      rw [le_div_iff₀ (by linarith [(X ν).one_le])] at a3
      rw [hJ'd, le_div_iff₀ hx]; change K * (X ν).U * _ ≤ _; linarith
    have b2 : J₂ ≤ J' := by rwa [hJ'd, le_div_iff₀ hx]
    have e1 : (x : ℂ) + π * I - Real.log (J ν) = ((x - Real.log (J ν) : ℝ) : ℂ) + π * I :=
        by push_cast; ring
    have e2 : Real.exp (x - Real.log (J ν)) = 1 / J' := by rw [Real.exp_sub, Real.exp_log a5,
        hJ'd, one_div_div]
    have e3 : exp ((x : ℂ) + π * I - Real.log (J ν)) = ((-1 / J' : ℝ) : ℂ) := by
      rw [e1, exp_add, exp_pi_mul_I, ← ofReal_exp, e2]; push_cast; ring
    have e4 : br ((x : ℂ) + π * I - Real.log (J ν)) = sJ J' := by
      rw [e1, Visits.br_real (by
        have : 0 < Real.log (2 * π) := Real.log_pos Visits.one_lt_two_pi
        simp only [Function.comp_apply] at a9; linarith), e2, sJ, neg_div]
    have hvr : ‖exp ((x : ℂ) + π * I - Real.log (J ν))‖ < rad Λ := by
      rw [e3, norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (by positivity), hJ'd,
          one_div_div, div_lt_iff₀ a5]
      rwa [div_lt_iff₀ Visits.rad_pos, mul_comm] at a8
    have e5 : (X ν).sat.p J' (t ν) ((X ν).ix b) = (X ν).w b (exp ((x : ℂ) + π * I - Real.log (J
        ν))) (σ ν * J ν) := by
      have h1 := (X ν).pt_eq ((X ν).ix b) ((X ν).n * (σ ν * J ν)) _ hvr (by
        rw [e3, ofReal_re, neg_div]; have : 0 < 1 / J' := by positivity
        linarith)
      rw [w, ← h1, Near.Cyc.Sat.p, e3, ← ofReal_exp]
      congr 1
      change ((X ν).n : ℝ) * t ν * J' = _
      rw [ht, hJ'd]; field_simp
    obtain ⟨-, -, c1⟩ := H _ (hX ν) a1 J' b1 (t ν) a6 ((X ν).ix b)
    have c2 := (H2 (X ν).Y.toCyc a2 J' b2 ((X ν).sat.edge + (X ν).ix b)).1 (π + t ν * I) (by
      simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; rw [abs_of_pos (by linarith)];
          push_cast; linarith)
      (by simpa using a6)
    rw [e5] at c1
    rw [e4]
    rw [dist_eq_norm] at a7 ⊢
    change ‖(X ν).Y.chart _ _ _ - (X ν).Y.chart _ _ ((X ν).Y.par _ _ _)‖ ≤ _ at c1
    simp only at c2
    calc _ = ‖((X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).w b (exp ((x : ℂ)
        + π * I - Real.log (J ν))) (σ ν * J ν))
          - (X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).Y.par ((X ν).sat.edge + (X
              ν).ix b) (sJ J') (π + t ν * I)))
          + ((X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).Y.par ((X ν).sat.edge + (X
              ν).ix b) (sJ J') (π + t ν * I))
            - X₀ (π + t ν * I)) + (X₀ (π + t ν * I) - X₀ (π + t₀ * I))‖ := by congr 1; ring
      _ ≤ _ := norm_add₃_le
      _ < ε := by linarith
  rw [Pw_line b hσ₀ h, ← ht₀]
  cases b with
  | false =>
    simp only [ix_edge, sg, Bool.false_eq_true, ite_false, sub_self, add_zero] at key ⊢
    exact key
  | true =>
    simp only [ix_edge, sg, ite_true] at key ⊢
    have hr0 := Visits.tendsto_lim (𝓕 := U) (Z := fun ν => (X ν).Y.toCyc)
      (s := fun ν => br ((x : ℂ) + π * I - Real.log (J ν))) (fun ν => -((X ν).Y.h : ℤ)) hk hsb
    have hr1 := (Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS).comp hr0
    have hr : Tendsto (fun ν => (X ν).Y.δ (-(X ν).Y.h + (X ν).Y.h) (br ((x : ℂ) + π * I - Real.log
        (J ν))) /
        (X ν).Y.δ (-(X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν)))) U (𝓝 1) := hr1
    have h1 := (key.sub_const 1).div hr one_ne_zero
    have e0 : X₀ (π + t₀ * I) + (-(1 / 2) - 1 / 2) = (X₀ (π + t₀ * I) - 1) / 1 := by ring
    rw [e0]
    refine h1.congr' ?_
    filter_upwards [hsb.eventually_lt_atBot Λ] with ν hs
    have d1 := Cyc.δ_ne (Z := (X ν).Y.toCyc) hs (-(X ν).Y.h)
    have d2 := Cyc.δ_ne (Z := (X ν).Y.toCyc) hs 0
    have d3 : (X ν).Y.w 0 (br ((x : ℂ) + π * I - Real.log (J ν))) = (X ν).Y.w (-(X ν).Y.h)
        (br ((x : ℂ) + π * I - Real.log (J ν)))
        + (X ν).Y.δ (-(X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν))) := by
      rw [Cyc.δ, neg_add_cancel]; ring
    simp only [Pi.div_apply]
    rw [gW, Near.Cyc.chart, Near.Cyc.chart, d3, neg_add_cancel]
    field_simp
    ring

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (cover ell X hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

/-- the points of depth `ns`, `s ≤ M J`, exist for `|Jv| ≤ R₀`, if `R₀ M < 2π`: by Lemma 16.4 -/
lemma green_lt (hC : 0 < C) (hS : Schottky) {R₀ M : ℝ} (hR : 0 < R₀) (hM : 1 ≤ M)
    (h : R₀ * M < 2 * π) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ X : Full C Λ, k₀ ≤ X.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ R₀ →
      ‖v‖ < rad Λ ∧ ∀ s : ℝ, s ≤ M * J → X.G v 0 < (2 : ℝ) ^ (-(X.n * s)) := by
  have hpi := Real.pi_pos
  set δ := (2 * π / R₀ - M) / 3 with hδ
  have hδ0 : 0 < δ := by
    have : M < 2 * π / R₀ := by rw [lt_div_iff₀ hR]; linarith
    simp only [hδ]; linarith
  have hMδ : (M + 3 * δ) * R₀ = 2 * π := by simp only [hδ]; field_simp; ring
  obtain ⟨k₀, J₀, Cε, H⟩ := Visits.lemma_16_4 (C := C) (Λ := Λ) hC hS (ε := δ * R₀)
      (by positivity) (by
    have : 0 < M * R₀ := by positivity
    nlinarith [mul_pos hδ0 hR])
  obtain ⟨J₁, hJ₁, h1⟩ := Visits.small_v (Visits.rad_pos (Λ := Λ))
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (max (1 / δ) (Real.logb 2 (|Cε| + 1) / δ))
  refine ⟨k₀, max J₀ (max J₁ J₂), hJ₁.trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun X hk J hJ v hv => ?_⟩
  simp only [max_le_iff] at hJ
  have hR2 : R₀ ≤ 2 * π := by nlinarith
  have hvr := h1 J hJ.2.1 v (hv.trans hR2)
  refine ⟨hvr, fun s hs => ?_⟩
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ₁.trans hJ.2.1
  have c0 : (J₂ : ℝ) ≤ J := by exact_mod_cast hJ.2.2
  have c1 := (le_max_left _ _).trans_lt (hJ₂.trans_le c0)
  have c2 := (le_max_right _ _).trans_lt (hJ₂.trans_le c0)
  rw [div_lt_iff₀ hδ0] at c1 c2
  set N := ⌈J * (M + δ)⌉₊ with hN
  have hN1 : J * (M + δ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < J * (M + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNJ : J₀ ≤ N := by
    have : (J : ℝ) ≤ N := by nlinarith
    exact hJ.1.trans (by exact_mod_cast this)
  have h2 := (H X.Y hk N hNJ v (by
    rw [norm_mul, norm_natCast] at hv ⊢
    have h3 : (N : ℝ) * ‖v‖ ≤ (J * (M + 2 * δ)) * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); nlinarith
    have h4 : (J * (M + 2 * δ)) * ‖v‖ ≤ (M + 2 * δ) * R₀ := by
      rw [show (J * (M + 2 * δ)) * ‖v‖ = (M + 2 * δ) * (J * ‖v‖) by ring]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    linarith)).2 _ ((X.bot v hvr).lim 0)
  refine h2.trans_lt ?_
  have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  have h5 : Cε < (2 : ℝ) ^ ((N * X.n : ℝ) - X.n * s) := by
    have h6 : Real.logb 2 (|Cε| + 1) < (N * X.n : ℝ) - X.n * s := by
      have h7 : J * δ ≤ N - s := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X.n - 1) (by nlinarith : (0 : ℝ) ≤ N - s)]
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)] at h6
    linarith [le_abs_self Cε]
  have h8 : (0 : ℝ) < 2 ^ (-(N * X.n : ℝ)) := by positivity
  calc _ < (2 : ℝ) ^ ((N * X.n : ℝ) - X.n * s) * 2 ^ (-(N * X.n : ℝ)) :=
      mul_lt_mul_of_pos_right h5 h8
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

lemma Pw_diff (b : Bool) {σ : ℝ} {ξ : ℂ} (hσ : 0 < σ) (h : σ * ‖exp ξ‖ < 2 * π) : DifferentiableAt
    ℂ (Pw b σ) ξ := by
  have e2 : DifferentiableAt ℂ ell (-σ * exp ξ) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by
      simpa only [mem_ball_zero_iff, norm_neg_mul hσ] using h))
  have e3 : DifferentiableAt ℂ (fun ξ => ell (-σ * exp ξ)) ξ :=
    DifferentiableAt.comp (g := ell) (f := fun ξ : ℂ => -(σ : ℂ) * exp ξ) ξ e2 (by fun_prop)
  unfold Pw
  exact (((e3.const_add _).add (by fun_prop)).const_mul _).const_sub _

/-- **Complex `a`**: the directed coordinates of `w^±(s)` converge on the covering, along an
ultrafilter. Schottky's theorem and the
identity theorem on one large disk centered on the line `Im ξ = π` replace Montel's theorem on the
slit disk. -/
lemma cover_lim (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k)
        U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀)
        (b : Bool)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hRσ : R₀ * max 1 σ₀ < 2 * π) {ξ : ℕ → ℂ} {ξ₀ : ℂ} (hξ : Tendsto ξ U
        (𝓝 ξ₀)) (hξ₀ : ξ₀.re < Real.log R₀) :
    Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν) (ξ ν)) U (𝓝 (Pw b σ₀ ξ₀)) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  -- the disk
  set η := Real.log R₀ - ξ₀.re with hη
  have hη0 : 0 < η := by simp only [hη]; linarith
  set ρ := ((ξ₀.im - π) ^ 2 + η ^ 2) / η with hρ
  have hρ0 : 0 < ρ := by positivity
  set c : ℂ := ((Real.log R₀ - ρ : ℝ) : ℂ) + π * I with hc
  have hcre : c.re = Real.log R₀ - ρ := by rw [hc, add_re, ofReal_re]; simp
  have hcim : c.im = π := by rw [hc, add_im, ofReal_im]; simp
  have hmem : ξ₀ ∈ ball c ρ := by
    rw [mem_ball_iff_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hρ0.le ?_
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, hcre, hcim]
    have h1 : ρ * η = (ξ₀.im - π) ^ 2 + η ^ 2 := by simp only [hρ]; field_simp
    have h2 : ξ₀.re - (Real.log R₀ - ρ) = ρ - η := by simp only [hη]; ring
    rw [h2]
    have h3 := sq_nonneg (ξ₀.im - π)
    nlinarith [mul_pos hη0 hη0]
  have hre : ∀ z ∈ ball c ρ, z.re < Real.log R₀ := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have := (Complex.re_le_norm (z - c)).trans_lt hz
    rw [sub_re, hcre] at this; linarith
  have hexp : ∀ z ∈ ball c ρ, ‖exp z‖ < R₀ := fun z hz => by
    rw [norm_exp, ← Real.exp_log hR₀]; exact Real.exp_lt_exp.2 (hre z hz)
  -- a bound `M` for `σ`
  obtain ⟨M, hM1, hM2⟩ : ∃ M, max 1 σ₀ < M ∧ R₀ * M < 2 * π := by
    have h1 : max 1 σ₀ < 2 * π / R₀ := by rw [lt_div_iff₀ hR₀]; linarith
    obtain ⟨M, h2, h3⟩ := exists_between h1
    exact ⟨M, h2, by rw [lt_div_iff₀ hR₀] at h3; linarith⟩
  have hσM := hσ.eventually_lt_const ((le_max_right _ _).trans_lt hM1)
  obtain ⟨k₀, J₀, hJ₀, hG⟩ := green_lt (C := C) (Λ := Λ) hC hS hR₀ ((le_max_left _ _).trans
      hM1.le) hM2
  have hgood : ∀ᶠ ν in U, ∀ z ∈ ball c ρ, DifferentiableAt ℂ ((X ν).gW b (σ ν * J ν) (J ν)) z ∧
      (X ν).gW b (σ ν * J ν) (J ν) z ≠ 0 ∧ (X ν).gW b (σ ν * J ν) (J ν) z ≠ 1 := by
    filter_upwards [hk.eventually_ge_atTop k₀, hJ'.eventually_ge_atTop J₀, hσM] with ν h1 h2 h3 z hz
    have hJ1 : 0 < J ν := hJ₀.trans h2
    have hJ0 : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
    obtain ⟨h4, h5⟩ := hG (X ν) h1 (J ν) h2 (exp (z - Real.log (J ν))) (by
      rw [Visits.exp_sub_log hJ1, mul_div_cancel₀ _ hJ0]; exact (hexp z hz).le)
    exact (X ν).gW_spec b h4 (h5 _ (mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg _)))
  have hline : ∀ x : ℝ, x < Real.log R₀ → Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν)
      (x + π * I)) U (𝓝 (Pw b σ₀ (x + π * I))) :=
    fun x hx => line_lim hC hS hE hX hk hJ hσ hσ₀ (by
      have h1 : Real.exp x < R₀ := (Real.lt_log_iff_exp_lt hR₀).1 hx
      have h2 : σ₀ * Real.exp x < σ₀ * R₀ := by gcongr
      nlinarith [le_max_right 1 σ₀]) b
  -- local bounds
  have hb : ∀ z ∈ ball c ρ, ∃ r > 0, ball z r ⊆ ball c ρ ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r,
      ‖(X ν).gW b (σ ν * J ν) (J ν) y‖ ≤ S := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    set r := (ρ - ‖z - c‖) / 3 with hr
    have hr0 : 0 < r := by simp only [hr]; linarith
    have hz3 : ‖z - c‖ + 3 * r = ρ := by simp only [hr]; ring
    have hyc : ∀ y ∈ ball z r, ‖y - c‖ < ‖z - c‖ + r := fun y hy => by
      rw [mem_ball_iff_norm] at hy
      have := norm_add_le (y - z) (z - c)
      rw [sub_add_sub_cancel] at this; linarith
    obtain ⟨S, hS'⟩ := Near.Cyc.along' hS (‖Pw b σ₀ c‖ + 1) r ρ hr0
    refine ⟨r, hr0, fun y hy => by rw [mem_ball_iff_norm]; linarith [hyc y hy], S, ?_⟩
    have h1 := hline (Real.log R₀ - ρ) (by linarith)
    filter_upwards [hgood, Visits.ev_le h1] with ν h2 h3 y hy
    refine hS' _ c y (by linarith [hyc y hy]) (fun x hx => ?_) h3
    have h4 : ball x r ⊆ ball c ρ := fun t ht => by
      have h5 : x ∈ closedBall c (‖z - c‖ + r) := (convex_closedBall _ _).segment_subset
        (mem_closedBall_self (by positivity)) (by rw [mem_closedBall_iff_norm]; exact (hyc y
            hy).le) hx
      rw [mem_closedBall_iff_norm] at h5
      rw [mem_ball_iff_norm] at ht ⊢
      have := norm_add_le (t - x) (x - c)
      rw [sub_add_sub_cancel] at this; linarith
    exact ⟨fun t ht => (h2 t (h4 ht)).1.differentiableWithinAt, fun t ht => (h2 t (h4 ht)).2⟩
  obtain ⟨G, hGd, hG1, hG2, -⟩ := Visits.holo_limit' U (hgood.mono fun ν h z hz => (h z
      hz).1.differentiableWithinAt) hb
  -- the identity theorem
  have heq : EqOn G (Pw b σ₀) (ball c ρ) := by
    have hPd : DifferentiableOn ℂ (Pw b σ₀) (ball c ρ) := fun z hz => (Pw_diff b hσ₀ (by
      have h2 : σ₀ * ‖exp z‖ < σ₀ * R₀ := by have := hexp z hz; gcongr
      nlinarith [le_max_right 1 σ₀])).differentiableWithinAt
    have hc' : c ∈ ball c ρ := mem_ball_self hρ0
    refine (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        (hPd.analyticOnNhd isOpen_ball)
      (convex_ball c ρ).isPreconnected hc' ?_
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + π * I) (𝓝[≠] (Real.log R₀ - ρ)) (𝓝[≠] c) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + π * I).tendsto _).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        refine hx ?_
        have h2 := congrArg re h
        rw [hcre, add_re, ofReal_re] at h2
        simpa using h2
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (Real.log R₀ - ρ), (x : ℂ) + π * I ∈ ball c ρ :=
      (h1.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hc')
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ hx) (hline x ?_)
    have := hre _ hx
    rw [add_re, ofReal_re] at this; simpa using this
  have := hG2 ξ ξ₀ hmem hξ
  rwa [heq hmem] at this

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (cover ell hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

/-- `rhs` along sequences -/
lemma rhs_lim {U : Filter ℕ} (b : Bool) {σ : ℕ → ℝ} {a : ℕ → ℂ} {σ₀ : ℝ} {a₀ : ℂ}
    (hσ : Tendsto σ U (𝓝 σ₀)) (ha : Tendsto a U (𝓝 a₀))
    (h : (σ₀, a₀) ∈ Dm) : Tendsto (fun ν => rhs b (σ ν) (a ν)) U (𝓝 (rhs b σ₀ a₀)) := by
  have h1 : Tendsto (fun t : ℝ × ℂ => rhs b t.1 t.2) (𝓝 (σ₀, a₀)) (𝓝 (rhs b σ₀ a₀)) :=
      (rhs_cont b).continuousAt (isOpen_Dm.mem_nhds h)
  exact Tendsto.comp (g := fun t : ℝ × ℂ => rhs b t.1 t.2) (f := fun ν => (σ ν, a ν))
      h1 (hσ.prodMk_nhds ha)

/-- (17.2) on a circle `|a| = R₁` -/
lemma circle_lim (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k)
        U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀)
        (b : Bool)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hRσ : R₁ * max 1 σ₀ < 2 * π) {a : ℕ → ℂ} (ha : ∀ ν, ‖a ν‖ = R₁) :
    Tendsto (fun ν => (X ν).lhs b (J ν) (σ ν * J ν) (a ν / J ν) - rhs b (σ ν) (a ν)) U (𝓝 0) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  have hR2 : R₁ < 2 * π := by nlinarith [le_max_left 1 σ₀]
  obtain ⟨R₀, h1, h2⟩ : ∃ R₀, R₁ < R₀ ∧ R₀ * max 1 σ₀ < 2 * π := by
    have hm : 0 < max 1 σ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : R₁ < 2 * π / max 1 σ₀ := by rwa [lt_div_iff₀ hm]
    obtain ⟨R₀, h2, h3⟩ := exists_between h1
    exact ⟨R₀, h2, by rwa [lt_div_iff₀ hm] at h3⟩
  set ξ : ℕ → ℂ := fun ν => Complex.log (a ν) with hξ
  have ha0 : ∀ ν, a ν ≠ 0 := fun ν h => by have := ha ν; rw [h, norm_zero] at this; linarith
  have hξm : ∀ ν, ξ ν ∈ ann R₁ R₁ := fun ν => Visits.log_mem_ann hR₁ (ha ν).ge (ha ν).le
  have hξe : ∀ ν, exp (ξ ν) = a ν := fun ν => exp_log (ha0 ν)
  obtain ⟨ξ₀, hξ₀, hξl⟩ := Visits.exists_ulim_mem U (Visits.ann_compact R₁ R₁)
      (Eventually.of_forall hξm)
  have hre : ξ₀.re = Real.log R₁ := le_antisymm hξ₀.1.2 hξ₀.1.1
  have hW := cover_lim hC hS hE U hX hk hJ hσ hσ₀ b (hR₁.trans h1)
      h2 hξl (by rw [hre]; exact Real.log_lt_log hR₁ h1)
  have hcov := Visits.ann_cover (a₀ := R₁) hR₁ hR2
  -- `u_J` and `e_J`
  have hu : Tendsto (fun ν => (X ν).e (J ν) (a ν / J ν) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν))))
      U (𝓝 1) ∧
      Tendsto (fun ν => ((X ν).u (J ν) (a ν / J ν) - (X ν).Y.w 0 (br (ξ ν - Real.log (J ν))))
          / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν)))
        - Passage.X (ξ ν)) U (𝓝 0) := by
    have key : ∀ ε > 0, ∀ᶠ ν in U, ‖(X ν).e (J ν) (a ν / J ν) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J
        ν))) - 1‖ < ε ∧
        ‖((X ν).u (J ν) (a ν / J ν) - (X ν).Y.w 0 (br (ξ ν - Real.log (J ν)))) / (X ν).Y.δ 0 (br
            (ξ ν - Real.log (J ν)))
          - Passage.X (ξ ν)‖ < ε := fun ε hε => by
      obtain ⟨k₀, J₀, H⟩ := Passage.e_div_d0 (phyp (C := C) (Λ := Λ) hC hS) (Visits.ann_compact R₁
          R₁) hcov one_pos le_rfl (half_pos hε)
      filter_upwards [hk.eventually_ge_atTop k₀, hJ'.eventually_ge_atTop (max J₀ 1)] with ν h3 h4
      have h5 := H (X ν).Y h3 (J ν) ((le_max_left _ _).trans h4) (ξ ν - Real.log (J ν))
          (by rw [sub_add_cancel]; exact hξm ν) (J ν)
        (by rw [one_mul]) le_rfl
      rw [sub_add_cancel, Visits.exp_sub_log (by omega), hξe] at h5
      exact ⟨h5.1.trans_lt (by linarith), h5.2.trans_lt (by linarith)⟩
    exact ⟨Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun ν h => by rw [dist_eq_norm]; exact
      h.1,
      Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun ν h => by
        rw [dist_eq_norm, sub_zero]; exact h.2⟩
  have hXl : Tendsto (fun ν => Passage.X (ξ ν)) U (𝓝 (Passage.X ξ₀)) := (Visits.X_deriv (hcov
      hξ₀)).continuousAt.tendsto.comp hξl
  have h3 := (hW.sub ((hu.2.add hXl))).div hu.1 one_ne_zero
  rw [zero_add, Pw_sub_X, div_one] at h3
  have hal : Tendsto a U (𝓝 (exp ξ₀)) := by
    have := (continuous_exp.tendsto ξ₀).comp hξl
    exact this.congr fun ν => hξe ν
  have hD : (σ₀, exp ξ₀) ∈ Dm := ⟨hσ₀, by
    change ‖exp ξ₀‖ * _ < _
    rwa [norm_exp, hre, Real.exp_log hR₁]⟩
  have h4 := h3.sub (rhs_lim b hσ hal hD)
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [hJ'.eventually_ge_atTop 1, (Visits.br_atBot hJ' (Eventually.of_forall fun ν =>
      hcov (hξm ν))).eventually_lt_atBot Λ]
    with ν h5 h6
  have hδ := Cyc.δ_ne (Z := (X ν).Y.toCyc) h6 0
  congr 1
  simp only [Pi.div_apply]
  rw [sub_add_cancel, gW, Near.Cyc.chart, Visits.exp_sub_log h5, hξe, ← sub_div,
      sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hδ]
  rfl

/-- `(w^±(s) - u_J)/e_J` is holomorphic in `v` -/
lemma lhs_an (hC : 0 < C) (hS : Schottky) (X : Full C Λ) (b : Bool) {J : ℕ} {s : ℝ} {v : ℂ}
    (hv : ‖v‖ < rad Λ)
    (h : X.G v 0 < (2 : ℝ) ^ (-(X.n * s))) (he : X.e J v ≠ 0) : AnalyticAt ℂ (X.lhs b J s) v :=
  ((X.w_an b hv h).sub (X.u_an J hv)).div (X.e_an hC hS J hv) he

/-- **Proposition 17.10**, first part. The cutoffs `k₀`, `K₀` depend on the class `𝓒`, on `K` and
on `δ` only: not on the component. -/
theorem prop_17_10' (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKD : K ⊆ Dm) {δ : ℝ} (hδ : 0 < δ) : ∃ (k₀ : ℕ) (K₀ : ℝ), ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤
        X.k → ∀ J : ℕ, K₀ * X.U ≤ J →
      ∀ (b : Bool) (s : ℝ) (v : ℂ), (s / J, J * v) ∈ K → ‖v‖ < rad Λ ∧ X.G v 0 < (2 : ℝ)
          ^ (-(X.n * s)) ∧ X.e J v ≠ 0 ∧
        ‖X.lhs b J s v - rhs b (s / J) (J * v)‖ ≤ δ := by
  have hpi := Real.pi_pos
  by_contra hcon
  push Not at hcon
  choose X hX hk J hJ b s v hK' hbad using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (X ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hJU : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop := by
    refine Tendsto.mono_left (tendsto_atTop_mono (fun ν => ?_) tendsto_natCast_atTop_atTop) hU
    rw [le_div_iff₀ (by linarith [(X ν).one_le])]; exact hJ ν
  have hJ' := tendsto_J hJU
  obtain ⟨⟨σ₀, a₀⟩, hσa, hl⟩ := Visits.exists_ulim_mem U hK (Eventually.of_forall hK')
  have hl1 : Tendsto (fun ν => s ν / J ν) U (𝓝 σ₀) := (continuous_fst.tendsto _).comp hl
  have hl2 : Tendsto (fun ν => (J ν : ℂ) * v ν) U (𝓝 a₀) := (continuous_snd.tendsto _).comp hl
  obtain ⟨hσ₀, ha₀⟩ := hKD hσa
  change ‖a₀‖ * max 1 σ₀ < 2 * π at ha₀
  change 0 < σ₀ at hσ₀
  have hm : 0 < max 1 σ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨R₁, h1, h2⟩ : ∃ R₁, ‖a₀‖ < R₁ ∧ R₁ * max 1 σ₀ < 2 * π := by
    have h1 : ‖a₀‖ < 2 * π / max 1 σ₀ := by rwa [lt_div_iff₀ hm]
    obtain ⟨R₀, h2, h3⟩ := exists_between h1
    exact ⟨R₀, h2, by rwa [lt_div_iff₀ hm] at h3⟩
  have hR₁ : 0 < R₁ := (norm_nonneg _).trans_lt h1
  obtain ⟨M, hM1, hM2⟩ : ∃ M, max 1 σ₀ < M ∧ R₁ * M < 2 * π := by
    have h1 : max 1 σ₀ < 2 * π / R₁ := by rw [lt_div_iff₀ hR₁]; linarith
    obtain ⟨M, h2, h3⟩ := exists_between h1
    exact ⟨M, h2, by rw [lt_div_iff₀ hR₁] at h3; linarith⟩
  have hM0 : 1 ≤ M := (le_max_left _ _).trans hM1.le
  have hR2 : R₁ < 2 * π := by nlinarith
  obtain ⟨k₀, J₀, hJ₀, hG⟩ := green_lt (C := C) (Λ := Λ) hC hS hR₁ hM0 hM2
  obtain ⟨k₁, J₁, he⟩ := (phyp (C := C) (Λ := Λ) hC hS).lemma_16_4 (2 * π - R₁) (by linarith)
      (by linarith)
  -- the signs
  have hbs : ∃ b₀, ∀ᶠ ν in U, b ν = b₀ := by
    by_cases h : ∀ᶠ ν in U, b ν = true
    · exact ⟨true, h⟩
    · rw [← Ultrafilter.eventually_not] at h
      exact ⟨false, h.mono fun ν h => by simpa using h⟩
  obtain ⟨b₀, hb₀⟩ := hbs
  -- the bound on the circle
  have hcirc : ∀ᶠ ν in U, ∀ a : ℂ, ‖a‖ = R₁ → ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν)
      - rhs b₀ (s ν / J ν) a‖ ≤ δ := by
    by_contra hns
    rw [← Ultrafilter.eventually_not] at hns
    push Not at hns
    have h4 : ∀ ν, ∃ a : ℂ, ‖a‖ = R₁ ∧ ((∃ a : ℂ, ‖a‖ = R₁ ∧
        δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖) →
        δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖) := fun ν => by
      by_cases h : ∃ a : ℂ, ‖a‖ = R₁ ∧ δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν)
          - rhs b₀ (s ν / J ν) a‖
      · obtain ⟨a, ha, h'⟩ := h; exact ⟨a, ha, fun _ => h'⟩
      · exact ⟨R₁, by rw [norm_real, Real.norm_of_nonneg hR₁.le], fun h' => absurd h' h⟩
    choose a ha ha' using h4
    have h5 := (circle_lim hC hS hE U hX hk' hJU hl1 hσ₀ b₀ hR₁ h2 ha).norm
    rw [norm_zero] at h5
    obtain ⟨ν, h6, h7⟩ := ((h5.eventually_lt_const hδ).and hns).exists
    exact absurd h6 (not_lt.2 (ha' ν h7).le)
  have hσM := hl1.eventually_lt_const ((le_max_right _ _).trans_lt hM1)
  obtain ⟨ν, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := (hcirc.and (hσM.and (hb₀.and
      ((hk'.eventually_ge_atTop k₀).and
    ((hk'.eventually_ge_atTop k₁).and ((hJ'.eventually_ge_atTop J₀).and ((hJ'.eventually_ge_atTop
        J₁).and
      ((hl2.norm.eventually_lt_const h1).and (hl1.eventually_const_lt hσ₀))))))))).exists
  have hJ1 : 0 < J ν := hJ₀.trans h8
  have hJ0 : (0 : ℝ) < J ν := by exact_mod_cast hJ1
  have hJc : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
  have hs : s ν / J ν * J ν = s ν := by field_simp
  have hsM : s ν ≤ M * J ν := by rw [div_lt_iff₀ hJ0] at h4; exact h4.le
  have all : ∀ v' : ℂ, ‖(J ν : ℂ) * v'‖ ≤ R₁ → ‖v'‖ < rad Λ ∧ (X ν).G v' 0 < (2 : ℝ)
      ^ (-((X ν).n * s ν)) ∧ (X ν).e (J ν) v' ≠ 0 :=
    fun v' hv' => by
      obtain ⟨g1, g2⟩ := hG (X ν) h6 (J ν) h8 v' hv'
      exact ⟨g1, g2 _ hsM, he (X ν).Y h7 (J ν) h9 v' (by linarith)⟩
  obtain ⟨g1, g2, g3⟩ := all (v ν) h10.le
  refine absurd ?_ (not_le.2 (hbad ν g1 g2 g3))
  rw [h5]
  rw [hs] at h3
  have hmx := Visits.maxp (G := fun a => (X ν).lhs b₀ (J ν) (s ν) (a / J ν) - rhs b₀ (s ν / J ν)
      a) (δ := δ) hR₁ (fun a ha => ?_)
    (fun a ha => h3 a ha) (v := (J ν : ℂ) * v ν) h10.le
  · simpa only [mul_div_cancel_left₀ _ hJc] using hmx
  · obtain ⟨g1, g2, g3⟩ := all (a / J ν) (by rwa [mul_div_cancel₀ _ hJc])
    refine DifferentiableAt.sub (DifferentiableAt.comp (g := (X ν).lhs b₀ (J ν) (s ν)) (f :=
        fun a : ℂ => a / J ν) a
      ((X ν).lhs_an hC hS b₀ g1 g2 g3).differentiableAt (by fun_prop)) (rhs_diff b₀ (Dm_iff.2
          ⟨h11, by linarith, ?_⟩))
    calc s ν / J ν * ‖a‖ ≤ M * R₁ := by gcongr
      _ < _ := by linarith

/-- **Proposition 17.10**, with the derivatives in `a = Jv`. The class of components is `𝓒`; "`k →
∞`, `J/U → ∞`, uniformly on `K`" is
the pair of cutoffs `k ≥ k₀`, `J ≥ K₀ U`, chosen before the component. Stronger than the paper in
one respect: the derivatives converge
uniformly on every compact subset of the domain, and not only in the interior of `K`. -/
theorem prop_17_10 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKD : K ⊆ Dm) {δ : ℝ} (hδ : 0 < δ) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ,
        X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J →
      ∀ (b : Bool) (s : ℝ) (v : ℂ), (s / J, J * v) ∈ K → ‖v‖ < rad Λ ∧ X.G v 0 < (2 : ℝ)
          ^ (-(X.n * s)) ∧ X.e J v ≠ 0 ∧
        ‖X.lhs b J s v - rhs b (s / J) (J * v)‖ ≤ δ ∧
        DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) (J * v) ∧
        ‖deriv (fun a : ℂ => X.lhs b J s (a / J)) (J * v) - deriv (rhs b (s / J)) (J * v)‖ ≤ δ := by
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open isOpen_Dm hKD
  have hK2 : IsCompact (cthickening r K) := hK.cthickening
  obtain ⟨k₀, K₀, H⟩ := prop_17_10' hC hS hE hK2 hrD (δ := min δ (r * δ)) (by positivity)
  refine ⟨k₀, max 1 K₀, le_max_left _ _, fun X hX hk J hJ b s v hv => ?_⟩
  have hU : 0 < X.U := by linarith [X.one_le]
  have hJ2 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) hU.le).trans hJ
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by have := le_max_left 1 K₀; positivity) hJ
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have near : ∀ a ∈ closedBall ((J : ℂ) * v) r, (s / J, (J : ℂ) * (a / J)) ∈ cthickening r K :=
      fun a ha => by
    rw [mul_div_cancel₀ _ hJc]
    refine mem_cthickening_of_dist_le _ _ _ _ hv ?_
    rw [Prod.dist_eq, dist_self]; exact max_le hr.le ha
  have h1 := fun a ha => H X hX hk J hJ2 b s (a / J) (near a ha)
  have hd : ∀ a ∈ closedBall ((J : ℂ) * v) r, DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a /
      J)) a := fun a ha => by
    obtain ⟨g1, g2, g3, -⟩ := h1 a ha
    exact DifferentiableAt.comp (g := X.lhs b J s) (f := fun a : ℂ => a / J) a (X.lhs_an hC hS b
        g1 g2 g3).differentiableAt (by fun_prop)
  have hd2 : ∀ a ∈ closedBall ((J : ℂ) * v) r, DifferentiableAt ℂ (rhs b (s / J)) a :=
      fun a ha => by
    have := hrD (near a ha)
    rw [mul_div_cancel₀ _ hJc] at this
    exact rhs_diff b this
  have hself := mem_closedBall_self (x := (J : ℂ) * v) hr.le
  obtain ⟨g1, g2, g3, g4⟩ := h1 _ hself
  rw [mul_div_cancel_left₀ _ hJc] at g1 g2 g3 g4
  refine ⟨g1, g2, g3, g4.trans (min_le_left _ _), hd _ hself, ?_⟩
  rw [← deriv_fun_sub (hd _ hself) (hd2 _ hself)]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := r * δ) hr
      (DifferentiableOn.diffContOnCl ?_) fun a ha => ?_).trans ?_
  · rw [closure_ball _ hr.ne']
    exact fun a ha => ((hd a ha).fun_sub (hd2 a ha)).differentiableWithinAt
  · have h2 := (h1 a (sphere_subset_closedBall ha)).2.2.2.trans (min_le_right _ _)
    rwa [mul_div_cancel₀ _ hJc] at h2
  · rw [mul_div_cancel_left₀ _ hr.ne']

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (cover ell hq PassageHyp)

/-- `±iπ` -/
noncomputable def pm (b : Bool) : ℂ := if b then π * I else -(π * I)

lemma norm_pm (b : Bool) : ‖pm b‖ = π := by cases b <;> simp [pm, abs_of_pos Real.pi_pos]

lemma norm_tpi : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
  rw [norm_div, norm_one]; simp [abs_of_pos Real.pi_pos]

/-- at the time ratio `1` the right side of (17.2) is `∓1/2 + a/(2πi)` -/
lemma rhs_one (b : Bool) {a : ℂ} (ha : ‖a‖ < 2 * π) : rhs b 1 a = 1 / (2 * π * I) * (a - pm b) := by
  have h : ell (-((1 : ℝ) : ℂ) * a) - ell a = -a := by
    rw [ell_neg ha, ofReal_one, neg_one_mul]; ring
  have h2 : rhs b 1 a = sg b - 1 / (2 * π * I) * (ell (-((1 : ℝ) : ℂ) * a) - ell a) := by
    rw [rhs, Real.log_one]; push_cast; ring
  rw [h2, h]
  have h3 := I_ne_zero
  have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  cases b <;> simp only [sg, pm, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring

namespace Full
variable {C Λ : ℝ}

lemma near_aff₀ (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ,
        K₀ * X.U ≤ J → ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b,
      ∀ a ∈ closedBall (pm b) (9 / 8), ‖a / J‖ < rad Λ ∧ X.G (a / J) 0 < (2 : ℝ) ^ (-(X.n * s))
          ∧ X.e J (a / J) ≠ 0 ∧
        ‖X.lhs b J s (a / J) - 1 / (2 * π * I) * (a - pm b)‖ ≤ κ := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  set K : Set (ℝ × ℂ) := Icc 1 (5 / 4) ×ˢ (closedBall (pm true) (9 / 8) ∪ closedBall (pm false)
      (9 / 8)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).union
      (isCompact_closedBall _ _))
  have hnorm : ∀ b, ∀ a ∈ closedBall (pm b) (9 / 8), ‖a‖ ≤ π + 9 / 8 := fun b a ha => by
    rw [mem_closedBall_iff_norm] at ha
    have := norm_le_norm_add_norm_sub' a (pm b)
    rw [norm_pm] at this; linarith
  have hKn : ∀ t ∈ K, ‖t.2‖ ≤ π + 9 / 8 := fun t ht => ht.2.elim (hnorm true t.2) (hnorm false t.2)
  have hKD : K ⊆ Dm := fun t ht => by
    refine ⟨by linarith [ht.1.1], ?_⟩
    have h1 := hKn t ht
    have h2 : max 1 t.1 ≤ 5 / 4 := max_le (by norm_num) ht.1.2
    calc ‖t.2‖ * max 1 t.1 ≤ (π + 9 / 8) * (5 / 4) := mul_le_mul h1 h2 (by
        positivity) (by positivity)
      _ < 2 * π := by linarith
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_10 hC hS hE hKc hKD (half_pos hκ)
  -- `σ → 1`
  have huc : ∀ b, ∃ η > 0, ∀ σ a, (σ, a) ∈ K → |σ - 1| < η → ‖rhs b σ a - rhs b 1 a‖ < κ / 2 :=
      fun b => by
    have h1 := hKc.uniformContinuousOn_of_continuous ((rhs_cont b).mono hKD)
    obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 (κ / 2) (half_pos hκ)
    refine ⟨η, hη, fun σ a h h3 => ?_⟩
    have := h2 (σ, a) h (1, a) ⟨⟨le_rfl, by norm_num⟩, h.2⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h3)
    rwa [dist_eq_norm] at this
  obtain ⟨η₁, hη₁, u1⟩ := huc true
  obtain ⟨η₂, hη₂, u2⟩ := huc false
  refine ⟨k₀, max K₀ (max 8 (4 / min η₁ η₂)), hK₀.trans (le_max_left _ _), fun X hX hk J hJ s hs b
      a ha => ?_⟩
  have hU := X.one_le
  have hm : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have j1 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hJ
  have j2 : max 8 (4 / min η₁ η₂) ≤ J := by
    refine le_trans ?_ hJ
    have h1 := le_max_right K₀ (max 8 (4 / min η₁ η₂))
    have h2 : (8 : ℝ) ≤ max 8 (4 / min η₁ η₂) := le_max_left _ _
    nlinarith
  have j3 : (8 : ℝ) ≤ J := (le_max_left _ _).trans j2
  have j4 := (le_max_right _ _).trans j2
  rw [div_le_iff₀ hm] at j4
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hσ1 : 1 ≤ s / J := by rw [le_div_iff₀ hJ0]; linarith [hs.1]
  have hσ2 : s / J ≤ 5 / 4 := by rw [div_le_iff₀ hJ0]; linarith [hs.2]
  have hσ3 : |s / J - 1| < min η₁ η₂ := by
    rw [abs_of_nonneg (by linarith), sub_lt_iff_lt_add, div_lt_iff₀ hJ0]; nlinarith [hs.2]
  have hmem : (s / J, (J : ℂ) * (a / J)) ∈ K := by
    rw [mul_div_cancel₀ _ hJc]
    exact ⟨⟨hσ1, hσ2⟩, by cases b; exacts [Or.inr ha, Or.inl ha]⟩
  obtain ⟨g1, g2, g3, g4, -, -⟩ := H X hX hk J j1 b s (a / J) hmem
  rw [mul_div_cancel₀ _ hJc] at g4 hmem
  have g5 : ‖rhs b (s / J) a - rhs b 1 a‖ < κ / 2 := by
    cases b
    exacts [u2 _ _ hmem (hσ3.trans_le (min_le_right _ _)), u1 _ _ hmem (hσ3.trans_le (min_le_left
        _ _))]
  rw [rhs_one b ((hKn _ hmem).trans_lt (by linarith))] at g5
  refine ⟨g1, g2, g3, ?_⟩
  have := norm_add_le (X.lhs b J s (a / J) - rhs b (s / J) a) (rhs b (s / J) a - 1 / (2 * π * I)
      * (a - pm b))
  rw [sub_add_sub_cancel] at this
  linarith

/-- (17.2) at time ratios in `[1, 1 + 2/J]`, near `a = ±iπ`: the left side is close to `(a ∓
iπ)/(2πi)`, with the derivative -/
lemma near_aff (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ,
        K₀ * X.U ≤ J → ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b,
      ∀ a ∈ closedBall (pm b) 1, ‖a / J‖ < rad Λ ∧ X.G (a / J) 0 < (2 : ℝ) ^ (-(X.n * s))
          ∧ X.e J (a / J) ≠ 0 ∧
        ‖X.lhs b J s (a / J) - 1 / (2 * π * I) * (a - pm b)‖ ≤ κ ∧
        DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a ∧
        ‖deriv (fun a : ℂ => X.lhs b J s (a / J)) a - 1 / (2 * π * I)‖ ≤ κ := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := near_aff₀ hC hS hE (κ := κ / 8) (by positivity)
  refine ⟨k₀, K₀, hK₀, fun X hX hk J hJ s hs b a ha => ?_⟩
  have hsub : closedBall a (1 / 8) ⊆ closedBall (pm b) (9 / 8) := closedBall_subset_closedBall' (by
    rw [mem_closedBall] at ha; linarith)
  have hd : ∀ a ∈ closedBall (pm b) (9 / 8), DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J))
      a := fun a ha => by
    obtain ⟨g1, g2, g3, -⟩ := H X hX hk J hJ s hs b a ha
    exact DifferentiableAt.comp (g := X.lhs b J s) (f := fun a : ℂ => a / J) a (X.lhs_an hC hS b
        g1 g2 g3).differentiableAt (by fun_prop)
  have hself := hsub (mem_closedBall_self (by norm_num))
  obtain ⟨g1, g2, g3, g4⟩ := H X hX hk J hJ s hs b a hself
  refine ⟨g1, g2, g3, by linarith, hd _ hself, ?_⟩
  have h1 : HasDerivAt (fun a : ℂ => 1 / (2 * π * I) * (a - pm b)) (1 / (2 * π * I)) a := by
    simpa using ((hasDerivAt_id a).sub_const (pm b)).const_mul (1 / (2 * π * I) : ℂ)
  have h2 := ((hd _ hself).hasDerivAt.fun_sub h1).deriv
  rw [← h2]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := κ / 8) (by norm_num : (0 : ℝ)
      < 1 / 8)
    (DifferentiableOn.diffContOnCl ?_) fun a ha => ?_).trans (by linarith)
  · rw [closure_ball _ (by norm_num)]
    exact fun a ha => ((hd a (hsub ha)).fun_sub (by fun_prop)).differentiableWithinAt
  · exact (H X hX hk J hJ s hs b a (hsub (sphere_subset_closedBall ha))).2.2.2

/-- `a` solves the equation of 17.11 with the index `J` and `d = J + s` -/
def IsZ (X : Full C Λ) (b : Bool) (J : ℕ) (s : ℝ) (a : ℂ) : Prop := ‖a - pm b‖ < 1 ∧ X.u J (a / J)
    = X.w b (a / J) s

/-- what is used of the equation at one index `J` -/
structure Eqn (X : Full C Λ) (J : ℕ) : Prop where
  pos : 8 ≤ J
  dom : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ‖a / J‖ < rad Λ ∧ X.G (a / J)
      0 < (2 : ℝ) ^ (-(X.n * s)) ∧
    X.e J (a / J) ≠ 0 ∧ DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a ∧ deriv (fun a : ℂ
        => X.lhs b J s (a / J)) a ≠ 0
  low : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ∀ a' ∈ closedBall (pm b) 1,
    1 / (4 * π) * ‖a - a'‖ ≤ ‖X.lhs b J s (a / J) - X.lhs b J s (a' / J)‖
  ex : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∃ a, X.IsZ b J s a

lemma lhs_zero {X : Full C Λ} {b : Bool} {J : ℕ} {s : ℝ} {v : ℂ} (he : X.e J v ≠ 0)
    : X.lhs b J s v = 0 ↔ X.u J v = X.w b v s := by
  rw [lhs, div_eq_zero_iff, or_iff_left he, sub_eq_zero, eq_comm]

/-- the contraction principle replaces Rouché's theorem -/
lemma exists_eqn (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ,
        K₀ * X.U ≤ J → X.Eqn J ∧
      ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a, X.IsZ b J s a → ‖a - pm b‖ < δ := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hn := norm_tpi
  have hm0 : (0 : ℝ) < 1 / (4 * π) := by positivity
  have hmm : 1 / (2 * π) = 2 * (1 / (4 * π)) := by field_simp; ring
  set κ := min (1 / (4 * π) / 2) (δ * (1 / (4 * π))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / (4 * π) / 2 := min_le_left _ _
  have hκ2 : κ ≤ δ * (1 / (4 * π)) := min_le_right _ _
  have hmne : (1 / (2 * π * I) : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
  obtain ⟨k₀, K₀, hK₀, H⟩ := near_aff hC hS hE hκ0
  refine ⟨k₀, max K₀ 8, hK₀.trans (le_max_left _ _), fun X hX hk J hJ => ?_⟩
  have hU := X.one_le
  have j1 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hJ
  have j2 : (8 : ℝ) ≤ J := by nlinarith [le_max_right K₀ 8]
  have H := H X hX hk J j1
  have hinc : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ∀ a' ∈ closedBall (pm b) 1,
      ‖X.lhs b J s (a / J) - X.lhs b J s (a' / J) - 1 / (2 * π * I) * (a - a')‖ ≤ ‖(1 / (2 * π *
          I) : ℂ)‖ / 2 * ‖a - a'‖ :=
    fun s hs b a ha a' ha' => by
      refine (Passage.incr (convex_closedBall _ _) (fun a ha => (H s hs b a
          ha).2.2.2.2.1.hasDerivAt)
        (fun a ha => (H s hs b a ha).2.2.2.2.2) ha ha').trans (mul_le_mul_of_nonneg_right ?_
            (norm_nonneg _))
      rw [hn, hmm]; linarith
  refine ⟨⟨by exact_mod_cast j2, fun s hs b a ha => ?_, fun s hs b a ha a' ha' => ?_,
      fun s hs b => ?_⟩, fun s hs b a ha => ?_⟩
  · obtain ⟨g1, g2, g3, -, g5, g6⟩ := H s hs b a ha
    refine ⟨g1, g2, g3, g5, fun h => ?_⟩
    rw [h, zero_sub, norm_neg, hn] at g6; linarith
  · have := (Passage.lips (hinc s hs b a ha a' ha')).1
    rw [hn, hmm] at this; linarith
  · obtain ⟨a, ha, h0⟩ := Passage.solve (f := fun a => X.lhs b J s (a / J)) (c := pm b) (m :=
      1 / (2 * π * I)) (β := 0) (r := 1 / 2)
      (by norm_num) hmne (fun x hx y hy => hinc s hs b x (closedBall_subset_closedBall (by
          norm_num) hx) y
        (closedBall_subset_closedBall (by norm_num) hy)) (by
        have := (H s hs b (pm b) (mem_closedBall_self zero_le_one)).2.2.2.1
        rw [sub_self, mul_zero] at this
        rw [hn, hmm]; linarith)
    have ha1 : a ∈ closedBall (pm b) 1 := closedBall_subset_closedBall (by norm_num) ha
    rw [mem_closedBall_iff_norm] at ha
    exact ⟨a, by linarith, (lhs_zero (H s hs b a ha1).2.2.1).1 h0⟩
  · obtain ⟨-, -, g3, g4, -⟩ := H s hs b a (by rw [mem_closedBall_iff_norm]; exact ha.1.le)
    rw [(lhs_zero g3).2 ha.2, zero_sub, norm_neg, norm_mul, hn, hmm] at g4
    by_contra! h
    nlinarith

namespace Eqn
variable {X : Full C Λ} {J : ℕ} (Q : X.Eqn J)
include Q

lemma uniq {b : Bool} {s : ℝ} (hs : s ∈ Icc (J : ℝ) (J + 2)) {a a' : ℂ} (h : X.IsZ b J s a)
    (h' : X.IsZ b J s a') : a = a' := by
  have m1 : a ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact h.1.le
  have m2 : a' ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact h'.1.le
  have h1 := Q.low s hs b a m1 a' m2
  rw [(lhs_zero (Q.dom s hs b a m1).2.2.1).2 h.2, (lhs_zero (Q.dom s hs b a' m2).2.2.1).2 h'.2,
      sub_zero, norm_zero] at h1
  have h2 : (0 : ℝ) < 1 / (4 * π) := by have := Real.pi_pos; positivity
  have h3 : ‖a - a'‖ ≤ 0 := by nlinarith [norm_nonneg (a - a')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

lemma J_pos : (0 : ℝ) < J := by have := Q.pos; exact_mod_cast (by omega : 0 < J)

end Eqn

open Classical in
/-- the parameter `v = log μ` of the point `c^±(d)`: `v = a / J` with `J = ⌊d/2⌋` and the solution
`a` in `|a ∓ iπ| < 1` of
`u_J = w^±(d - J)` -/
noncomputable def vp (X : Full C Λ) (b : Bool) (d : ℝ) : ℂ :=
  if h : ∃ a, X.IsZ b ⌊d / 2⌋₊ (d - ⌊d / 2⌋₊) a then h.choose / ⌊d / 2⌋₊ else 0

/-- the parameter `c^±(d)` -/
noncomputable def cpt (X : Full C Λ) (b : Bool) (d : ℝ) : ℂ := X.Y.ψ (exp (X.vp b d))

lemma floor_half {d : ℝ} (hd : 0 ≤ d) : d - ⌊d / 2⌋₊ ∈ Icc (⌊d / 2⌋₊ : ℝ) (⌊d / 2⌋₊ + 2) := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ d / 2)
  have h2 := Nat.lt_floor_add_one (d / 2)
  constructor <;> linarith

lemma floor_eq {J : ℕ} {d : ℝ} (h1 : 2 * (J : ℝ) ≤ d) (h2 : d < 2 * J + 2) : ⌊d / 2⌋₊ = J := by
  rw [Nat.floor_eq_iff (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
                           linarith)]
  constructor <;> linarith

lemma vp_spec {X : Full C Λ} {b : Bool} {d : ℝ} (hd : 0 ≤ d) (Q : X.Eqn ⌊d / 2⌋₊) :
    X.IsZ b ⌊d / 2⌋₊ (d - ⌊d / 2⌋₊) (⌊d / 2⌋₊ * X.vp b d) := by
  have h := Q.ex _ (floor_half hd) b
  have h1 : X.vp b d = h.choose / ⌊d / 2⌋₊ := by unfold vp; exact dite_eq_left h
  have h2 : (⌊d / 2⌋₊ : ℂ) ≠ 0 := by exact_mod_cast Q.J_pos.ne'
  rw [h1, mul_div_cancel₀ _ h2]
  exact h.choose_spec

/-- depth of the critical point at a solution -/
lemma depth {X : Full C Λ} {b : Bool} {J : ℕ} {s : ℝ} {v : ℂ} (hv : ‖v‖ < rad Λ) (hG : X.G v 0 <
    (2 : ℝ) ^ (-(X.n * s)))
    (h : X.u J v = X.w b v s) : X.G v 0 = (2 : ℝ) ^ (-(X.n * (J + s))) := by
  have T := X.bot v hv
  have h1 := T.G_iter 0 (J * X.n)
  rw [← u_eq, h, w, T.green _ (by rwa [dp_re]), dp_re] at h1
  have h2 : (2 : ℝ) ^ (-(X.n * s)) = 2 ^ (J * X.n) * (2 : ℝ) ^ (-(X.n * (J + s))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  rw [h2] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

/-- **Proposition 17.11(a), (b)**. (b) is the case `δ = 1/4`; as `δ > 0` is arbitrary, `a = ±iπ +
o(1)`. `k₀` and `K₀` depend on the
class and on `δ` only. The solution is `v = vp b d`, with `a = Jv`, `J = ⌊d/2⌋`. "Simple" is said
for the equation itself. -/
theorem prop_17_11_ab (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ,
        K₀ * X.U ≤ d → ∀ b, ∀ J : ℕ, J = ⌊d / 2⌋₊ →
      (∀ v : ℂ, ‖J * v - pm b‖ < 1 → (X.G v 0 < (2 : ℝ) ^ (-(X.n * (d - J))) ∧ (X.u J v =
          X.w b v (d - J) ↔ v = X.vp b d))) ∧
      ‖J * X.vp b d - pm b‖ < min 1 δ ∧ ‖X.vp b d‖ < rad Λ ∧ ‖X.vp b d‖ ≤ (π + δ) / J ∧
      X.u J (X.vp b d) = X.w b (X.vp b d) (d - J) ∧
      deriv (fun a : ℂ => X.w b (a / J) (d - J) - X.u J (a / J)) (J * X.vp b d) ≠ 0 ∧
      X.G (X.vp b d) 0 = (2 : ℝ) ^ (-(X.n * d)) := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_eqn hC hS hE hδ
  refine ⟨k₀, 2 * K₀ + 2, by linarith, fun X hX hk d hd b J hJd => ?_⟩
  have hU := X.one_le
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hJ : K₀ * X.U ≤ J := by
    have := Nat.lt_floor_add_one (d / 2)
    rw [← hJd] at this; nlinarith
  obtain ⟨Q, hQ⟩ := H X hX hk J hJ
  have hJ0 := Q.J_pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hs : d - J ∈ Icc (J : ℝ) (J + 2) := by rw [hJd]; exact floor_half hd0
  have hz : X.IsZ b J (d - J) (J * X.vp b d) := by subst hJd; exact vp_spec hd0 Q
  have hzm : (J : ℂ) * X.vp b d ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact
      hz.1.le
  have hz2 := hz.2
  obtain ⟨g1, g2, g3, g4, g5⟩ := Q.dom _ hs b _ hzm
  have hw := hQ _ hs b _ hz
  have e1 : (J : ℂ) * X.vp b d / J = X.vp b d := mul_div_cancel_left₀ _ hJc
  have g3' := g3
  rw [e1] at g1 g2 g3 hz2
  refine ⟨fun v hv => ⟨?_, fun h => ?_, fun h => h ▸ hz2⟩, lt_min hz.1 hw, g1, ?_, hz2, ?_, ?_⟩
  · have := (Q.dom _ hs b (J * v) (by rw [mem_closedBall_iff_norm]; exact hv.le)).2.1
    rwa [mul_div_cancel_left₀ _ hJc] at this
  · exact mul_left_cancel₀ hJc (Q.uniq hs ⟨hv, by rwa [mul_div_cancel_left₀ _ hJc]⟩ hz)
  · have := norm_le_norm_add_norm_sub' ((J : ℂ) * X.vp b d) (pm b)
    rw [norm_pm, norm_mul, norm_natCast] at this
    rw [le_div_iff₀ hJ0]; linarith
  · set A := (J : ℂ) * X.vp b d with hA
    have he : DifferentiableAt ℂ (fun a : ℂ => X.e J (a / J)) A :=
      DifferentiableAt.comp (g := X.e J) (f := fun a : ℂ => a / J) A (X.e_an hC hS J (by rwa
          [e1])).differentiableAt (by fun_prop)
    have h1 := (g4.hasDerivAt.mul he.hasDerivAt).congr_of_eventuallyEq (f₁ := fun a : ℂ => X.w b
        (a / J) (d - J) - X.u J (a / J)) (by
      filter_upwards [he.continuousAt.eventually_ne g3'] with a ha
      simp only [Pi.mul_apply, lhs]; rw [div_mul_cancel₀ _ ha])
    rw [h1.deriv, (lhs_zero g3').2 hz.2, zero_mul, add_zero]
    exact mul_ne_zero g5 g3'
  · rw [depth g1 g2 hz2]; congr 3; ring

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (cover ell hq PassageHyp)
open MLC.Crossing (rayG rayPt ExtMap IsGreen)

/-- **The parameter plane at the root of `H`.** `Φ` is the inverse of the Böttcher coordinate of
the parameter plane, `ψ_H(1)` is the
root, `ϑ₀ < ϑ₁` are the angles of the two parameter rays that land at the root. -/
structure Par {C Λ : ℝ} (X : Full C Λ) (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) : Prop where
  /-- ACCEPTED (Douady-Hubbard) -/
  ext : ExtMap Φ
  /-- NEW [Jas26b, Theorem 2.1]: the extension of `ψ_H` is injective near `1` -/
  inj : InjOn X.Y.ψ (ball 1 (Real.exp Λ))
  /-- ACCEPTED (Douady-Hubbard): the Böttcher coordinate of the parameter `c` is the one of the
  critical value `c` of `f_c` -/
  crit : ∀ v L : ℂ, ‖v‖ < rad Λ → 0 < L.re → X.Y.ψ (exp v) = Φ (exp L) → X.B v L = X.Y.ψ (exp v)
  /-- ACCEPTED ([Mil00b, Theorem 1.2]; [Jas26b, Proposition 14.1(a)]) -/
  nonneg : 0 ≤ ϑ₀
  lt : ϑ₀ < ϑ₁
  lt_one : ϑ₁ < 1
  /-- ACCEPTED (as before): the two angles have period dividing `n` -/
  per₀ : ∃ A : ℤ, (2 ^ X.n - 1) * ϑ₀ = A
  per₁ : ∃ A : ℤ, (2 ^ X.n - 1) * ϑ₁ = A
  /-- ACCEPTED ([Mil00b, Theorem 1.2]): the two rays land at the root -/
  land₀ : Tendsto (rayG Φ ϑ₀) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))
  land₁ : Tendsto (rayG Φ ϑ₁) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))
  /-- ACCEPTED ([Mil00b, Theorem 1.2 and Remark 9.4]): no other ray lands at the root; here for
  the angles that are periodic or preperiodic under doubling -/
  only : ∀ x : ℝ, (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) → Tendsto (rayG Φ
      x) (𝓝[>] 0) (𝓝 (X.Y.ψ 1)) → ∃ m : ℤ, x = ϑ₀ + m ∨ x = ϑ₁ + m

lemma dp_im (ϑ d : ℝ) : (dp ϑ d).im = 2 * π * ϑ := by
  have : dp ϑ d = (((2 : ℝ) ^ (-d) : ℝ) : ℂ) + ((2 * π * ϑ : ℝ) : ℂ) * I :=
      by rw [dp]; push_cast; ring
  rw [this, add_im, ofReal_im, im_ofReal_mul, I_im]; ring

lemma dp_shift {x x' d d' : ℝ} {m : ℤ} (h : dp x' d' = dp x d + m * (2 * π * I)) : x' = x + m := by
  rw [← dp_add_int] at h
  have h1 := congrArg im h
  rw [dp_im, dp_im] at h1
  exact mul_left_cancel₀ (by positivity) h1

namespace Full
variable {C Λ : ℝ}

/-- the angles of the portrait rays follow the dynamics -/
lemma angle_dyn (X : Full C Λ) (j i : ℤ) (N : ℕ) (hN : X.R.pt (j + N) = X.R.pt i) : ∃ m : ℤ,
    2 ^ N * X.θ j = X.θ i + m := by
  have hr := Visits.rad_pos (Λ := Λ)
  set v : ℂ := ((-(rad Λ / 2) : ℝ) : ℂ) with hv
  have hvn : ‖v‖ < rad Λ := by rw [hv, norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]; linarith
  have hvr : v.re < 0 := by rw [hv, ofReal_re]; linarith
  have T := X.bot v hvn
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_re] at hvr; exact lt_irrefl _ hvr
  have e0 : exp (Complex.log v) = v := exp_log hv0
  have hvn' : ‖exp (Complex.log v)‖ < rad Λ := by rwa [e0]
  have hs := Visits.br_lt hvn'
  have e1 : 1 + exp (br (Complex.log v)) = exp v := by
    rw [Visits.one_add_exp_br ((hvn'.trans_le (min_le_left _ _)).trans Visits.one_lt_two_pi), e0]
  have hn1 : ‖1 + exp (br (Complex.log v))‖ < 1 := by rw [e1, norm_exp, Real.exp_lt_one_iff]; exact
    hvr
  have hdyn : ∀ (N : ℕ) (i : ℤ) (d : ℝ), (f (X.Y.ψ (exp v)))^[N] (X.R.pt i d (exp v)) =
      X.R.pt (i + N) (d - N) (exp v) := fun N => by
    induction N with
    | zero => intro i d; simp
    | succ N ih =>
      intro i d
      have := X.R.dyn i d (br (Complex.log v)) hs hn1
      rw [Visits.c_br _ hvn', e1, e0] at this
      rw [Function.iterate_succ_apply, this, ih]
      congr 1
      · push_cast; ring
      · push_cast; ring
  obtain ⟨d, hd⟩ : ∃ d : ℝ, X.G v 0 < (2 : ℝ) ^ (-d) := by
    have h1 : 0 < X.G v 0 + 1 := by linarith [T.G_nonneg 0]
    exact ⟨-Real.logb 2 (X.G v 0 + 1), by rw [neg_neg,
      Real.rpow_logb two_pos (by norm_num) h1]; linarith⟩
  have h1 := hdyn N j d
  rw [hN, X.pt_eq _ _ _ hvn hvr, X.pt_eq _ _ _ hvn hvr, T.iter (by rwa [dp_re])] at h1
  have h2 := T.dom_mul (ζ := dp (X.θ j) d) (by rwa [dp_re]) N
  rw [dp_mul] at h1 h2
  obtain ⟨m, hm⟩ := T.inj _ _ h2 (by rw [dp_re] at h2 ⊢; exact h2) h1
  exact ⟨-m, by push_cast; linarith [dp_shift hm]⟩

/-- the portrait rays are fixed by `f^n` -/
lemma angle_per (X : Full C Λ) (j : ℤ) : ∃ m : ℤ, 2 ^ X.n * X.θ j = X.θ j + m := X.angle_dyn j j
    X.n (X.R.per j)

/-- `f` doubles the angles -/
lemma angle_succ (X : Full C Λ) (j : ℤ) : ∃ m : ℤ, X.θ (j + 1) = 2 * X.θ j + m := by
  obtain ⟨m, hm⟩ := X.angle_dyn j (j + 1) 1 (by simp)
  exact ⟨-m, by push_cast; linarith⟩

/-- `F(w^±(s)) = w^±(s - 1)` -/
lemma w_step (X : Full C Λ) (b : Bool) {v : ℂ} {s : ℝ} (hv : ‖v‖ < rad Λ) (h : X.G v 0 < (2 : ℝ)
    ^ (-(X.n * s))) :
    (f (X.Y.ψ (exp v)))^[X.n] (X.w b v s) = X.w b v (s - 1) := by
  have T := X.bot v hv
  have h2 := T.dom_mul (ζ := dp (X.θ (X.ix b)) (X.n * s)) (by rwa [dp_re]) X.n
  rw [dp_mul, dp_re] at h2
  rw [w, T.iter (by rwa [dp_re]), dp_mul]
  exact T.congr (by ring) h2 (X.angle_per _)

/-- `u_{J+1} = F(u_J)` -/
lemma u_step (X : Full C Λ) (J : ℕ) (v : ℂ) : X.u (J + 1) v = (f (X.Y.ψ (exp v)))^[X.n] (X.u J v)
    := by
  rw [u_eq, u_eq, ← Function.iterate_add_apply]; congr 2; ring

/-- the overlap at `d = 2J + 2` -/
lemma overlap {X : Full C Λ} {J : ℕ} (Q : X.Eqn J) {b : Bool} {a : ℂ} (h : X.IsZ b J (J + 2) a)
    (ha : ‖a - pm b‖ < 1 / 8) :
    X.IsZ b (J + 1) (J + 1) ((J + 1 : ℕ) * (a / J)) := by
  have hJ0 := Q.J_pos
  have hJ8 : (8 : ℝ) ≤ J := by exact_mod_cast Q.pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hJc1 : ((J + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast J.succ_ne_zero
  have hpi := Real.pi_lt_d2
  obtain ⟨g1, g2, -⟩ := Q.dom (J + 2) ⟨by linarith, le_rfl⟩
    b a (by rw [mem_closedBall_iff_norm]; exact h.1.le)
  refine ⟨?_, ?_⟩
  · have e : ((J + 1 : ℕ) : ℂ) * (a / J) - pm b = (a - pm b) + (a - pm b) / J + pm b / J :=
      by push_cast; field_simp; ring
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_div, norm_div, norm_pm, norm_natCast]
    have h1 : ‖a - pm b‖ / J ≤ 1 / 8 := by rw [div_le_iff₀ hJ0]; linarith
    have h2 : π / J ≤ 1 / 2 := by rw [div_le_iff₀ hJ0]; linarith
    linarith
  · rw [mul_div_cancel_left₀ _ hJc1, u_step, h.2, X.w_step b g1 g2]; congr 1; ring

/-- what Proposition 17.11 gives, for one component, from the index `J₀` on -/
def Good (X : Full C Λ) (J₀ : ℕ) : Prop :=
  ∀ J, J₀ ≤ J → X.Eqn J ∧ ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a, X.IsZ b J s a → ‖a - pm b‖ < 1 / 8

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀)
include Q

omit Q in
lemma floor_le {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : J₀ ≤ ⌊d / 2⌋₊ := Nat.le_floor (by linarith)

/-- on the closed interval `[2J, 2J+2]` the parameter solves the equation of index `J` -/
lemma isZ {J : ℕ} (hJ : J₀ ≤ J) {d : ℝ} (hd : d ∈ Icc (2 * (J : ℝ)) (2 * J + 2)) (b : Bool)
    : X.IsZ b J (d - J) (J * X.vp b d) := by
  have hJ0 := (Q J hJ).1.J_pos
  rcases hd.2.lt_or_eq with h | h
  · have h1 := floor_eq hd.1 h
    have h2 := vp_spec (X := X) (b := b) (d := d) (by linarith [hd.1]) (by rw [h1]; exact (Q J
        hJ).1)
    rwa [h1] at h2
  · have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
    have hJc1 : ((J + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast J.succ_ne_zero
    have hs : ((J : ℝ) + 2) ∈ Icc (J : ℝ) (J + 2) := ⟨by linarith, le_rfl⟩
    obtain ⟨a, ha⟩ := (Q J hJ).1.ex _ hs b
    have h1 := overlap (Q J hJ).1 ha ((Q J hJ).2 _ hs b a ha)
    have h3 : ⌊d / 2⌋₊ = J + 1 := floor_eq (by push_cast; linarith) (by push_cast; linarith)
    have h2 := vp_spec (X := X) (b := b) (d := d) (by linarith [hd.1]) (by rw [h3]; exact (Q _
        (hJ.trans J.le_succ)).1)
    rw [h3] at h2
    have h4 : d - ((J + 1 : ℕ) : ℝ) = J + 1 := by push_cast; linarith
    rw [h4] at h2
    have h5 := (Q _ (hJ.trans J.le_succ)).1.uniq (s := J + 1) ⟨by push_cast; linarith,
        by push_cast; linarith⟩ h2 h1
    have h6 := mul_left_cancel₀ hJc1 h5
    rw [h6, mul_div_cancel₀ _ hJc, show d - J = (J : ℝ) + 2 by linarith]
    exact ha

lemma cont_piece {J : ℕ} (hJ : J₀ ≤ J) (b : Bool) : ContinuousOn (X.vp b) (Icc (2 * (J : ℝ))
    (2 * J + 2)) := by
  intro d' hd'
  have hJ0 := (Q J hJ).1.J_pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hpi := Real.pi_pos
  have hsd : ∀ d ∈ Icc (2 * (J : ℝ)) (2 * J + 2), d - J ∈ Icc (J : ℝ) (J + 2) := fun d hd =>
    ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hz := Q.isZ hJ hd' b
  have hm : ∀ d ∈ Icc (2 * (J : ℝ)) (2 * J + 2), (J : ℂ) * X.vp b d ∈ closedBall (pm b) 1 :=
      fun d hd => by
    rw [mem_closedBall_iff_norm]; exact (Q.isZ hJ hd b).1.le
  obtain ⟨g1, g2, g3, -⟩ := (Q J hJ).1.dom _ (hsd d' hd') b _ (hm d' hd')
  have e1 : ∀ d, (J : ℂ) * X.vp b d / J = X.vp b d := fun d => mul_div_cancel_left₀ _ hJc
  rw [e1] at g1 g2 g3
  -- the left side at the fixed parameter is continuous in `d`
  have hc : ContinuousAt (fun d : ℝ => X.lhs b J (d - J) (X.vp b d')) d' := by
    unfold lhs w
    refine ContinuousAt.div_const (ContinuousAt.sub ?_ continuousAt_const) _
    have h1 := (X.bot _ g1).diff.differentiableAt (x := dp (X.θ (X.ix b)) (X.n * (d' - J)))
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa [dp_re] using g2))
    exact ContinuousAt.comp (f := fun d : ℝ => dp (X.θ (X.ix b)) (X.n * (d - J))) h1.continuousAt
      ((dp_cont _).comp (by fun_prop)).continuousAt
  have h0 : X.lhs b J (d' - J) (X.vp b d') = 0 := (lhs_zero g3).2 (by simpa only [e1] using hz.2)
  have h1 : Tendsto (fun d : ℝ => 4 * π / J * ‖X.lhs b J (d - J) (X.vp b d')‖) (𝓝[Icc (2 * (J :
      ℝ)) (2 * J + 2)] d') (𝓝 0) := by
    have := (hc.tendsto.norm.const_mul (4 * π / J)).mono_left (nhdsWithin_le_nhds (s :=
        Icc (2 * (J : ℝ)) (2 * J + 2)))
    simpa only [h0, norm_zero, mul_zero] using this
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with d hd
  have h2 := (Q J hJ).1.low _ (hsd d hd) b _ (hm d hd) _ (hm d' hd')
  have h3 := (Q J hJ).1.dom _ (hsd d hd) b _ (hm d hd)
  rw [(lhs_zero h3.2.2.1).2 (by simpa only [e1] using (Q.isZ hJ hd b).2), zero_sub, norm_neg, e1,
      ← mul_sub, norm_mul, norm_natCast] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h2
  linarith

lemma cont (b : Bool) : ContinuousOn (X.vp b) (Ici (2 * (J₀ : ℝ))) := by
  have h : ∀ N : ℕ, ContinuousOn (X.vp b) (Icc (2 * (J₀ : ℝ)) (2 * (J₀ + N : ℕ) + 2)) := fun N => by
    induction N with
    | zero => exact Q.cont_piece le_rfl b
    | succ N ih =>
      have h1 := ih.union_of_isClosed (Q.cont_piece (J := J₀ + N + 1) (by omega) b)
          isClosed_Icc isClosed_Icc
      have e : (2 * ((J₀ + N + 1 : ℕ) : ℝ)) = 2 * (J₀ + N : ℕ) + 2 := by push_cast; ring
      rw [e, Icc_union_Icc_eq_Icc (by push_cast; linarith [N.cast_nonneg (α := ℝ)]) (by linarith)]
          at h1
      convert h1 using 2
      push_cast; ring
  intro d hd
  obtain ⟨N, hN⟩ := exists_nat_gt d
  refine (h N d ⟨hd, by push_cast; linarith [J₀.cast_nonneg (α := ℝ), N.cast_nonneg (α :=
      ℝ)]⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  refine inter_mem_nhdsWithin _ (Iic_mem_nhds ?_)
  push_cast; linarith [J₀.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]

/-- all facts at one depth -/
lemma facts {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ‖X.vp b d‖ < rad Λ ∧
    X.G (X.vp b d) 0 < (2 : ℝ) ^ (-(X.n * (d - ⌊d / 2⌋₊))) ∧
    X.u ⌊d / 2⌋₊ (X.vp b d) = X.w b (X.vp b d) (d - ⌊d / 2⌋₊) ∧ X.G (X.vp b d) 0 = (2 : ℝ)
        ^ (-(X.n * d)) ∧
    ‖⌊d / 2⌋₊ * X.vp b d - pm b‖ < 1 / 8 := by
  have hJ := floor_le hd
  have hJ0 := (Q _ hJ).1.J_pos
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hJc : (⌊d / 2⌋₊ : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hz := vp_spec (X := X) (b := b) hd0 (Q _ hJ).1
  obtain ⟨g1, g2, -⟩ := (Q _ hJ).1.dom _ (floor_half hd0)
    b _ (by rw [mem_closedBall_iff_norm]; exact hz.1.le)
  have h2 := hz.2
  rw [mul_div_cancel_left₀ _ hJc] at g1 g2 h2
  refine ⟨g1, g2, h2, ?_, (Q _ hJ).2 _ (floor_half hd0) b _ hz⟩
  rw [depth g1 g2 h2]; congr 3; ring

lemma vp_le {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ‖X.vp b d‖ ≤ (π + 1 / 8) / ⌊d / 2⌋₊ := by
  have hJ0 := (Q _ (floor_le hd)).1.J_pos
  have h1 := (Q.facts hd b).2.2.2.2
  have := norm_le_norm_add_norm_sub' ((⌊d / 2⌋₊ : ℂ) * X.vp b d) (pm b)
  rw [norm_pm, norm_mul, norm_natCast] at this
  rw [le_div_iff₀ hJ0]; linarith

lemma vp_zero (b : Bool) : Tendsto (X.vp b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => (⌊d / 2⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const
        two_pos))
  refine squeeze_zero_norm' ?_ (h1.const_div_atTop (π + 1 / 8))
  filter_upwards [eventually_ge_atTop (2 * (J₀ : ℝ))] with d hd using Q.vp_le hd b

end Good

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Crossing (rayG rayPt ExtMap IsGreen)

/-! ### Parameter rays -/

lemma exp_dp (x G : ℝ) : exp (G + 2 * π * I * x) = exp G * exp (2 * π * I * x) := exp_add _ _

lemma exp_two_pi_int (x : ℝ) (m : ℤ) : exp (2 * π * I * ((x + m : ℝ) : ℂ)) = exp (2 * π * I * x)
    := by
  rw [show 2 * π * I * ((x + m : ℝ) : ℂ) = 2 * π * I * x + m * (2 * π * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma rayG_int (Φ : ℂ → ℂ) (x G : ℝ) (m : ℤ) : rayG Φ (x + m) G = rayG Φ x G := by
  rw [rayG, rayG, exp_dp, exp_dp, exp_two_pi_int]

lemma rayPt_int (Φ : ℂ → ℂ) (n : ℕ) (x d : ℝ) (m : ℤ) : rayPt Φ n (x + m) d = rayPt Φ n x d :=
    rayG_int _ _ _ _

lemma rayPt_eq (Φ : ℂ → ℂ) (n : ℕ) (x d : ℝ) : rayPt Φ n x d = Φ (exp (dp x (n * d - 1))) := by
  rw [rayPt, rayG, dp, show -((n : ℝ) * d - 1) = 1 - n * d by ring]

/-- the inverse of `Φ` is continuous on the complement of `M` -/
lemma inv_cont {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) {w : ℂ} (hw : 1 < ‖w‖) :
    ContinuousAt (Function.invFunOn Φ {w | 1 < ‖w‖}) (Φ w) := by
  have hS : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have h1 := (hΦ.diff.analyticAt (hS.mem_nhds hw)).hasStrictDerivAt
  have h2 := h1.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn hS hΦ.diff hΦ.inj hw)
  have h3 : Function.invFunOn Φ {w | 1 < ‖w‖} (Φ w) = w := hΦ.inj.leftInvOn_invFunOn hw
  rw [ContinuousAt, h3, ← h2, tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [hS.mem_nhds hw] with w' hw' using (hΦ.inj.leftInvOn_invFunOn hw').symm

namespace Full
variable {C Λ : ℝ}

/-- from index `j` on, the angle of a parameter satisfies one equation -/
lemma angle_up {X : Full C Λ} {i : ℤ} {t : ℝ} {j : ℕ} (hj : 1 ≤ j) (h : ∃ m : ℤ, X.θ i =
    2 ^ (j * X.n - 1) * t + m) {N : ℕ} (hN : j ≤ N) :
    ∃ m : ℤ, X.θ i = 2 ^ (N * X.n - 1) * t + m := by
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ N hN ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := X.angle_per i
    have hn := X.Y.n_pos
    have h1 : 1 ≤ N * X.n := Nat.mul_pos (by omega) hn
    have e : (N + 1) * X.n - 1 = X.n + (N * X.n - 1) := by rw [Nat.add_mul, one_mul]; omega
    refine ⟨2 ^ X.n * m - m', ?_⟩
    rw [e, pow_add]; push_cast
    linear_combination (2 : ℝ) ^ X.n * hm - hm'

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀) {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} (P : Par X Φ ϑ₀ ϑ₁)
include Q P

/-- the parameter `c^±(d)` in the Böttcher coordinate: depth `nd`, and an equation for the angle -/
lemma angle_at {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ∃ t : ℝ, X.cpt b d = rayPt Φ X.n t d ∧
    ∀ N, ⌊d / 2⌋₊ ≤ N → ∃ m : ℤ, X.θ (X.ix b) = 2 ^ (N * X.n - 1) * t + m := by
  obtain ⟨g1, g2, g3, g4, -⟩ := Q.facts hd b
  have T := X.bot _ g1
  have hG : 0 < X.G (X.vp b d) 0 := by rw [g4]; positivity
  have hM : X.cpt b d ∈ M ᶜ := fun h => hG.ne' ((T.lim 0).eq_zero h)
  rw [← P.ext.image] at hM
  obtain ⟨w, hw, hwc⟩ := hM
  have hw : 1 < ‖w‖ := hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : Real.log ‖w‖ / 2 = X.G (X.vp b d) 0 := by
    have h2 := P.ext.green w hw
    rw [hwc] at h2
    exact tendsto_nhds_unique h2 (T.lim 0)
  have h3 : Real.log ‖w‖ = (2 : ℝ) ^ (-(X.n * d - 1)) := by
    rw [show -(X.n * d - 1) = -(X.n * d) + 1 by ring, Real.rpow_add_one two_ne_zero, ← g4,
        ← h1]; ring
  set t := Complex.arg w / (2 * π) with ht
  have hL : Complex.log w = dp t (X.n * d - 1) := by
    rw [Complex.log, h3, dp, ht]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hwe : w = exp (dp t (X.n * d - 1)) := by rw [← hL, exp_log hw0]
  refine ⟨t, by rw [rayPt_eq, ← hwe, hwc], fun N hN => ?_⟩
  have hj8 := (Q _ (floor_le hd)).1.pos
  refine angle_up (by omega) ?_ hN
  set j := ⌊d / 2⌋₊
  have hn := X.Y.n_pos
  have hjn : 1 ≤ j * X.n := Nat.mul_pos (by omega) hn
  have hLre : 0 < (dp t (X.n * d - 1)).re := by rw [dp_re]; positivity
  have hcrit := P.crit _ (dp t (X.n * d - 1)) g1 hLre (by rw [← hwe, hwc]; rfl)
  have hdom : X.G (X.vp b d) 0 < (dp t (X.n * d - 1)).re := by
    rw [dp_re, ← h3, ← h1]
    have : 0 < Real.log ‖w‖ := Real.log_pos hw
    linarith
  have h5 : X.u j (X.vp b d) = X.B (X.vp b d) (dp (2 ^ (j * X.n - 1) * t) (X.n * (d - j))) := by
    have e1 : (f (X.Y.ψ (exp (X.vp b d))))^[1] 0 = X.Y.ψ (exp (X.vp b d)) := by simp [f]
    rw [u_eq, show j * X.n = (j * X.n - 1) + 1 by omega, Function.iterate_add_apply, e1]
    nth_rw 2 [← hcrit]
    rw [T.iter hdom, dp_mul, Nat.add_sub_cancel]
    congr 2
    push_cast [Nat.cast_sub hjn]; ring
  rw [g3, Full.w] at h5
  obtain ⟨m, hm⟩ := T.inj _ _ (by rwa [dp_re]) (by rwa [dp_re]) h5
  exact ⟨-m, by push_cast; linarith [dp_shift hm]⟩

/-- **the arc lies on one ray** -/
lemma one_ray (b : Bool) : ∃ t : ℝ, (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n t d) ∧
    ∃ N, 1 ≤ N ∧ ∃ m : ℤ, X.θ (X.ix b) = 2 ^ (N * X.n - 1) * t + m := by
  choose! t h1 h2 using fun (d : ℝ) (hd : 2 * (J₀ : ℝ) ≤ d) => Q.angle_at P hd b
  -- the direction is continuous
  set Ψ := Function.invFunOn Φ {w | 1 < ‖w‖} with hΨ
  have hΨe : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → Ψ (X.cpt b d) = exp (dp (t d) (X.n * d - 1)) :=
      fun d hd => by
    rw [h1 d hd, rayPt_eq]
    exact P.ext.inj.leftInvOn_invFunOn (by
      rw [mem_ofPred_eq, norm_exp, dp_re, Real.one_lt_exp_iff]; positivity)
  have hE : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → Ψ (X.cpt b d) / ‖Ψ (X.cpt b d)‖ = exp (2 * π * I * t d) :=
      fun d hd => by
    rw [hΨe d hd, norm_exp, dp_re, dp, exp_add, ← ofReal_exp, mul_div_cancel_left₀]
    exact_mod_cast (Real.exp_pos _).ne'
  have hcc : ContinuousOn (X.cpt b) (Ici (2 * (J₀ : ℝ))) := fun d hd => by
    have h3 := (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds (Visits.exp_mem (Q.facts hd
        b).1))).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := X.Y.ψ) (f := fun d => exp (X.vp b d)) h3
      (continuous_exp.continuousAt.comp_continuousWithinAt (Q.cont b d hd))
  have hEc : ContinuousOn (fun d : ℝ => exp (2 * π * I * t d)) (Ici (2 * (J₀ : ℝ))) := by
    refine ContinuousOn.congr (f := fun d => Ψ (X.cpt b d) / ‖Ψ (X.cpt b d)‖) (fun d hd => ?_)
        fun d hd => (hE d hd).symm
    have h4 : ContinuousWithinAt (fun d => Ψ (X.cpt b d)) (Ici (2 * (J₀ : ℝ))) d := by
      refine ContinuousAt.comp_continuousWithinAt (g := Ψ) ?_ (hcc d hd)
      rw [h1 d hd, rayPt_eq]
      exact inv_cont P.ext (by rw [norm_exp, dp_re, Real.one_lt_exp_iff]; positivity)
    refine h4.div (continuous_ofReal.continuousAt.comp_continuousWithinAt h4.norm) ?_
    rw [hΨe d hd]; exact_mod_cast (norm_pos_iff.2 (exp_ne_zero _)).ne'
  -- it is constant
  have hconst : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → exp (2 * π * I * t d) = exp (2 * π * I * t (2 * J₀))
      := fun d hd => by
    have hN8 := (Q _ (floor_le hd)).1.pos
    set N := ⌊d / 2⌋₊ with hN
    have hfin : {z : ℂ | z ^ (2 ^ (N * X.n - 1)) = exp (2 * π * I * X.θ (X.ix b))}.Finite := by
      refine (Polynomial.nthRoots (2 ^ (N * X.n - 1)) (exp (2 * π * I * X.θ (X.ix
          b)))).toFinset.finite_toSet.subset fun z hz => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]; exact hz
    refine (isPreconnected_Icc (a := 2 * (J₀ : ℝ)) (b := d)).constant_of_mapsTo
      (T := {z : ℂ | z ^ (2 ^ (N * X.n - 1)) = exp (2 * π * I * X.θ (X.ix b))}) hfin.isDiscrete
          (hEc.mono Icc_subset_Ici_self) (fun d' hd' => ?_) ⟨hd, le_rfl⟩ ⟨le_rfl, hd⟩
    obtain ⟨m, hm⟩ := h2 d' hd'.1 N (Nat.floor_le_floor (by linarith [hd'.2]))
    change _ ^ _ = _
    rw [hm, exp_two_pi_int, ← exp_natCast_mul]
    congr 1; push_cast; ring
  refine ⟨t (2 * J₀), fun d hd => ?_, ?_⟩
  · rw [h1 d hd, rayPt, rayPt, rayG, rayG, exp_dp, exp_dp, hconst d hd]
  · have h3 := (Q _ (floor_le (le_refl (2 * (J₀ : ℝ))))).1.pos
    exact ⟨_, by omega, h2 _ le_rfl _ le_rfl⟩

omit P in
lemma lands {b : Bool} {t : ℝ} (ht : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n t d) :
    Tendsto (rayG Φ t) (𝓝[>] 0) (𝓝 (X.Y.ψ 1)) := by
  have hn : (0 : ℝ) < X.n := by exact_mod_cast X.Y.n_pos
  have h1 : Tendsto (X.cpt b) atTop (𝓝 (X.Y.ψ 1)) := by
    have h2 : ContinuousAt X.Y.ψ (exp 0) :=
      (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds (Visits.exp_mem (by rw [norm_zero]; exact
          Visits.rad_pos)))).continuousAt
    have h3 := h2.tendsto.comp ((continuous_exp.tendsto 0).comp (Q.vp_zero b))
    rwa [exp_zero] at h3
  have h2 : Tendsto (fun G : ℝ => (1 - Real.logb 2 G) / X.n) (𝓝[>] 0) atTop := by
    refine Tendsto.atTop_div_const hn ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
        (Real.tendsto_logb_nhdsGT_zero one_lt_two))
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h2.eventually_ge_atTop (2 * (J₀ : ℝ))] with G hG h3
  have hG : 0 < G := hG
  simp only [Function.comp_apply]
  rw [ht _ h3, rayPt, mul_div_cancel₀ _ hn.ne', sub_sub_cancel, Real.rpow_logb two_pos (by
      norm_num) hG]

lemma cpt_ne {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : X.cpt true d ≠ X.cpt false d := fun h => by
  obtain ⟨g1, -, -, -, g5⟩ := Q.facts hd true
  obtain ⟨k1, -, -, -, k5⟩ := Q.facts hd false
  have hpi := Real.pi_gt_three
  have h1 := P.inj (Visits.exp_mem g1) (Visits.exp_mem k1) h
  have r1 : rad Λ ≤ 1 := min_le_left _ _
  have i1 := abs_le.1 (abs_im_le_norm (X.vp true d))
  have i2 := abs_le.1 (abs_im_le_norm (X.vp false d))
  have h2 := exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith)
      h1
  rw [h2] at g5
  have h3 : pm true - pm false = ((2 * π : ℝ) : ℂ) * I :=
    by simp only [pm, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring
  have h4 := norm_sub_le_norm_sub_add_norm_sub (pm true) (⌊d / 2⌋₊ * X.vp false d) (pm false)
  rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity),
      norm_sub_rev (pm true)] at h4
  linarith

/-- **Proposition 17.11(c)**, for one component. -/
theorem arcs : ∃ ang : Bool → ℝ, (ang true = ϑ₀ ∧ ang false = ϑ₁ ∨ ang true = ϑ₁ ∧ ang false = ϑ₀) ∧
    ∀ b, (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n (ang b) d) ∧
      ∃ m : ℤ, X.θ (X.ix b) = 2 ^ (X.n - 1) * ang b + m := by
  have key : ∀ b, ∃ x, (x = ϑ₀ ∨ x = ϑ₁) ∧ (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d =
      rayPt Φ X.n x d) ∧
      ∃ m : ℤ, X.θ (X.ix b) = 2 ^ (X.n - 1) * x + m := fun b => by
    obtain ⟨t, h1, N, hN, m, hm⟩ := Q.one_ray P b
    have h3 : ∃ x, (x = ϑ₀ ∨ x = ϑ₁) ∧ (∃ m : ℤ, t = x + m) ∧ ∃ A : ℤ, (2 ^ X.n - 1) * x = A := by
      obtain ⟨m', hm'⟩ := X.angle_per (X.ix b)
      have ht : (2 : ℝ) ^ (N * X.n - 1 + X.n) * t = 2 ^ (N * X.n - 1) * t + (m' - 2 ^ X.n * m + m
          : ℤ) := by
        rw [pow_add]; push_cast; rw [hm] at hm'; linear_combination hm'
      obtain ⟨m, h | h⟩ := P.only t ⟨N * X.n - 1, X.n, X.Y.n_pos, _, ht⟩ (Q.lands h1)
      exacts [⟨ϑ₀, Or.inl rfl, ⟨m, h⟩, P.per₀⟩, ⟨ϑ₁, Or.inr rfl, ⟨m, h⟩, P.per₁⟩]
    obtain ⟨x, hx, ⟨m', rfl⟩, A, hA⟩ := h3
    refine ⟨x, hx, fun d hd => by rw [h1 d hd, rayPt_int], ?_⟩
    have hp : ∀ k : ℕ, ∃ m : ℤ, 2 ^ (k * X.n) * x = x + m := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨A + 2 ^ X.n * l, ?_⟩
        rw [Nat.add_mul, one_mul, pow_add]; push_cast; linear_combination (2 : ℝ) ^ X.n * hl + hA
    obtain ⟨l, hl⟩ := hp (N - 1)
    have hn : 1 ≤ X.n := X.Y.n_pos
    have e : N * X.n - 1 = (X.n - 1) + (N - 1) * X.n := by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [Nat.add_sub_cancel_left, Nat.add_mul, one_mul]; omega
    refine ⟨2 ^ (N * X.n - 1) * m' + 2 ^ (X.n - 1) * l + m, ?_⟩
    rw [hm, mul_add, e, pow_add]; push_cast
    linear_combination (2 : ℝ) ^ (X.n - 1) * hl
  choose x hx h1 h2 using key
  refine ⟨x, ?_, fun b => ⟨h1 b, h2 b⟩⟩
  have hne : x true ≠ x false := fun h => Q.cpt_ne P (le_refl (2 * (J₀ : ℝ))) (by rw [h1 _ _
      le_rfl, h1 _ _ le_rfl, h])
  rcases hx true with h | h <;> rcases hx false with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) hne

end Good

lemma exists_good (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∃ J₀ : ℕ,
        X.Good J₀ ∧ 1 ≤ J₀ ∧ 2 * (J₀ : ℝ) ≤ K₀ * X.U := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_eqn hC hS hE (δ := 1 / 8) (by norm_num)
  refine ⟨k₀, 2 * K₀ + 2, by linarith, fun X hX hk => ⟨⌈K₀ * X.U⌉₊, fun J hJ => H X hX hk J
      (Nat.ceil_le.1 hJ), ?_, ?_⟩⟩
  · have := X.one_le
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  · have h1 := X.one_le
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀ * X.U)).le
    nlinarith

/-- **Proposition 17.11(c)**: for `d ≥ K₀U` the two arcs `c^±(d)` are continuous and lie on the
two parameter rays that land at the root,
`c^±(d)` is the point of depth `nd`, and the angle of `w^±` is `2^{n-1}` times the angle of the
ray of `c^±`. -/
theorem prop_17_11_c (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ)
        (ϑ₀ ϑ₁ : ℝ), Par X Φ ϑ₀ ϑ₁ →
      (∀ b, ContinuousOn (X.vp b) (Ici (K₀ * X.U))) ∧
      ∃ ang : Bool → ℝ, (ang true = ϑ₀ ∧ ang false = ϑ₁ ∨ ang true = ϑ₁ ∧ ang false = ϑ₀) ∧
        ∀ b, (∀ d : ℝ, K₀ * X.U ≤ d → X.cpt b d = rayPt Φ X.n (ang b) d) ∧ ∃ m : ℤ, X.θ (X.ix b) =
            2 ^ (X.n - 1) * ang b + m := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_good hC hS hE
  refine ⟨k₀, K₀, hK₀, fun X hX hk Φ ϑ₀ ϑ₁ P => ?_⟩
  obtain ⟨J₀, Q, -, hJ₀⟩ := H X hX hk
  refine ⟨fun b => (Q.cont b).mono (Ici_subset_Ici.2 hJ₀), ?_⟩
  obtain ⟨ang, h1, h2⟩ := Q.arcs P
  exact ⟨ang, h1, fun b => ⟨fun d hd => (h2 b).1 d (hJ₀.trans hd), (h2 b).2⟩⟩

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

/-! ## The side of a curve: an elementary substitute for transversal crossings

`V` is holomorphic and injective near the real segment `[g₀, g₁]`; a horizontal segment starts on
the left of the curve `V [g₀, g₁]`, which
goes upwards across it. Near the first hit the horizontal segment is on the side `Im L > 0` of the
curve. (The paper: Section 17.6 uses a
regular value of a Green function and counts transversal crossings with signs.) -/

namespace MLC.ParamRays.Side

lemma exists_lift {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {F : Y → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (x₀ : Y) : ∃ q : Y → ℂ, Continuous q ∧ ∀ x, exp (q x) = F x := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨F, hF⟩ : C(Y, ℂ))
    (a₀ := x₀) (e₀ := log (F x₀)) (exp_log (h0 _)) (fun x => h0 x)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

/-- `w/|w|` -/
noncomputable def un (w : ℂ) : ℂ := w / ‖w‖

lemma un_exp (z : ℂ) : exp (z.im * I) = un (exp z) := by
  have h : exp z = exp z.re * exp (z.im * I) := by rw [← exp_add, re_add_im]
  have h2 : (exp z.re : ℂ) ≠ 0 := exp_ne_zero _
  rw [un, norm_exp, ofReal_exp, eq_div_iff h2, h]; ring

lemma un_arg {w : ℂ} (h : w ≠ 0) : exp (arg w * I) = un w := by
  have := un_exp (log w)
  rwa [log_im, exp_log h] at this

lemma un_ne {w : ℂ} (h : w ≠ 0) : un w ≠ 0 := div_ne_zero h (by exact_mod_cast (norm_pos_iff.2
    h).ne')

lemma un_conj {w : ℂ} (h : w ≠ 0) : un w * un (conj w) = 1 := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h).ne'
  rw [un, un, norm_conj, div_mul_div_comm, mul_conj, normSq_eq_norm_sq, div_eq_one_iff_eq
      (mul_ne_zero h1 h1)]
  push_cast; ring

lemma un_mul (a b : ℂ) : un (a * b) = un a * un b := by
  rw [un, un, un, norm_mul]; push_cast; exact mul_div_mul_comm _ _ _ _

lemma un_pos {r : ℝ} (h : 0 < r) : un r = 1 := by
  rw [un, norm_real, Real.norm_of_nonneg h.le]; exact div_self (by exact_mod_cast h.ne')

lemma un_neg {r : ℝ} (h : r < 0) : un r = -1 := by
  rw [un, norm_real, Real.norm_of_nonpos h.le]; push_cast; rw [div_neg, div_self (by
      exact_mod_cast h.ne)]

/-- a continuous argument of a constant is constant -/
lemma const_arg {S : Set ℝ} (hS : IsPreconnected S) {N : ℝ → ℝ} (hN : ContinuousOn N S) {c : ℂ}
    (h : ∀ x ∈ S, exp (N x * I) = c) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : N a = N b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ N a < N b := fun a ha b hb hlt => by
    have h1 : exp (N b * I) = exp (N a * I) := (h b hb).trans (h a ha).symm
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : N b = N a + k * (2 * π) := by
      have h3 : ((N b : ℝ) : ℂ) * I = ((N a + k * (2 * π) : ℝ) : ℂ) * I :=
          by rw [hk]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero h3
    have hpi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by by_contra! h0; nlinarith
      exact_mod_cast this
    obtain ⟨x, hx, hxN⟩ := hS.intermediate_value ha hb hN (show N a + π ∈ Icc (N a) (N b)
        from ⟨by linarith, by nlinarith⟩)
    have h4 := h x hx
    rw [hxN, ← h a ha, ofReal_add, add_mul, exp_add, exp_pi_mul_I] at h4
    have h5 := exp_ne_zero (N a * I)
    have h6 : (2 : ℂ) * exp (N a * I) = 0 := by linear_combination -h4
    simp [h5] at h6
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- divided differences of an injective function -/
lemma divdiff {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U)
    (hi : InjOn V U) {g₀ g₁ η : ℝ} (hg : g₀ ≤ g₁)
    (hη : 0 ≤ η) (hR : Icc g₀ g₁ ×ℂ Icc (-η) η ⊆ U) : ∃ q : ℝ × ℂ → ℂ, Continuous q ∧ ∀ s ∈ Icc g₀
        g₁, ∀ L ∈ Icc g₀ g₁ ×ℂ Icc (-η) η,
      V s - V L = (s - L) * exp (q (s, L)) := by
  classical
  set R := Icc g₀ g₁ ×ℂ Icc (-η) η with hRd
  set Q : ℂ × ℂ → ℂ := fun x => if x.1 = x.2 then deriv V x.1 else (V x.1 - V x.2) / (x.1 - x.2)
      with hQ
  have hQc : ∀ a ∈ U, ∀ b ∈ U, ContinuousAt Q (a, b) := fun a ha b hb => by
    have ca : ContinuousAt V a := (hV.differentiableAt (hU.mem_nhds ha)).continuousAt
    have cb : ContinuousAt V b := (hV.differentiableAt (hU.mem_nhds hb)).continuousAt
    rcases eq_or_ne a b with rfl | hab
    · have h1 := (hV.analyticAt (hU.mem_nhds ha)).hasStrictDerivAt
      have h2 : ContinuousAt (deriv V) a := (hV.analyticAt (hU.mem_nhds ha)).deriv.continuousAt
      have h3 : ContinuousAt (fun x : ℂ × ℂ => deriv V x.1) (a, a) := ContinuousAt.comp (g :=
          deriv V) h2 continuousAt_fst
      have h4 := h1.isLittleO
      rw [Metric.continuousAt_iff']
      intro ε hε
      have e0 : Q (a, a) = deriv V a := by simp only [hQ, ite_true]
      filter_upwards [Metric.continuousAt_iff'.1 h3 ε hε, h4.def (half_pos hε)] with x h5 h6
      rw [e0]
      by_cases hx : x.1 = x.2
      · simp only [hQ, hx, ite_true] at h5 ⊢; exact h5
      · have hx' : x.1 - x.2 ≠ 0 := sub_ne_zero.2 hx
        have e1 : Q x - deriv V a = (V x.1 - V x.2 - (x.1 - x.2) • deriv V a) / (x.1 - x.2) := by
          simp only [hQ, hx, ite_false, smul_eq_mul]; field_simp
        rw [dist_eq_norm, e1, norm_div, div_lt_iff₀ (norm_pos_iff.2 hx')]
        have := norm_pos_iff.2 hx'
        rw [ContinuousLinearMap.toSpanSingleton_apply] at h6
        nlinarith
    · have h1 : ContinuousAt (fun x : ℂ × ℂ => (V x.1 - V x.2) / (x.1 - x.2)) (a, b) :=
        ((ContinuousAt.comp (g := V) (f := fun x : ℂ × ℂ => x.1) ca continuousAt_fst).sub
          (ContinuousAt.comp (g := V) (f := fun x : ℂ × ℂ => x.2) cb continuousAt_snd)).div (by
              fun_prop) (sub_ne_zero.2 hab)
      refine h1.congr ?_
      have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (a, b), x.1 ≠ x.2 := (isOpen_ne_fun continuous_fst
          continuous_snd).mem_nhds hab
      filter_upwards [h2] with x hx
      simp only [hQ, hx, ite_false]
  have hQ0 : ∀ a ∈ U, ∀ b ∈ U, Q (a, b) ≠ 0 := fun a ha b hb => by
    by_cases hab : a = b
    · simp only [hQ, hab, ite_true]; exact Koebe.deriv_ne_zero_of_injOn hU hV hi hb
    · simp only [hQ, hab, ite_false]
      exact div_ne_zero (sub_ne_zero.2 fun h => hab (hi ha hb h)) (sub_ne_zero.2 hab)
  have hcl : ∀ z, Crossing.clamp g₀ g₁ (-η) η z ∈ R := fun z => Crossing.clamp_mem hg (by
      linarith) z
  have hcc := Crossing.continuous_clamp g₀ g₁ (-η) η
  obtain ⟨q, hq, hqe⟩ := exists_lift (Y := ℝ × ℂ) (F := fun x => Q (Crossing.clamp g₀ g₁ (-η)
      η x.1, Crossing.clamp g₀ g₁ (-η) η x.2))
    (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Q)
      (f := fun x : ℝ × ℂ => (Crossing.clamp g₀ g₁ (-η) η x.1, Crossing.clamp g₀ g₁ (-η) η x.2))
          (hQc _ (hR (hcl _)) _ (hR (hcl _)))
      (by fun_prop)) (fun x => hQ0 _ (hR (hcl _)) _ (hR (hcl _))) (0, 0)
  refine ⟨q, hq, fun s hs L hL => ?_⟩
  have hsR : (s : ℂ) ∈ R := ⟨by simpa using hs, by simpa using hη⟩
  rw [hqe]
  simp only
  rw [Crossing.clamp_of_mem hsR, Crossing.clamp_of_mem hL]
  by_cases h : (s : ℂ) = L
  · rw [h]; ring
  · simp only [hQ, h, ite_false]; rw [mul_div_cancel₀ _ (sub_ne_zero.2 h)]

lemma arg_cont : ContinuousOn arg {w | 0 ≤ w.im ∧ w ≠ 0} := by
  rintro w ⟨h1, h2⟩
  by_cases h : w ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h3 : w.re < 0 := h.1.lt_of_ne fun h4 => h2 (Complex.ext h4 h.2)
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero h3 h.2).mono fun z hz => hz.1

lemma arg_lim_neg {g G : ℝ} (h : g < G) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝[{L | L.im < 0}]
    (G : ℂ)) (𝓝 π) := by
  have h1 : ((g : ℂ) - G).re < 0 := by simpa using h
  have h2 : ((g : ℂ) - G).im = 0 := by simp
  have h3 := (continuousWithinAt_arg_of_re_neg_of_im_zero h1 h2).tendsto
  rw [arg_eq_pi_iff.2 ⟨h1, h2⟩] at h3
  refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun L : ℂ => (g : ℂ)
      - L).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with L hL
  have : L.im < 0 := hL
  change 0 ≤ ((g : ℂ) - L).im
  simp; linarith

lemma arg_lim_pos {g G : ℝ} (h : g < G) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝[{L | 0 < L.im}]
    (G : ℂ)) (𝓝 (-π)) := by
  have h1 : ((g : ℂ) - G).re < 0 := by simpa using h
  have h2 : ((g : ℂ) - G).im = 0 := by simp
  refine (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h1 h2).comp
    (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun L : ℂ => (g : ℂ) - L).tendsto
        _).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with L hL
  have : 0 < L.im := hL
  change ((g : ℂ) - L).im < 0
  simp; linarith

lemma arg_lim_zero {g G : ℝ} (h : G < g) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝 (G : ℂ)) (𝓝 0) :=
    by
  have h1 : (g : ℂ) - G ∈ slitPlane := Or.inl (by simpa using h)
  have h2 : arg ((g : ℂ) - G) = 0 := by rw [← ofReal_sub]; exact arg_ofReal_of_nonneg (by linarith)
  have h3 := (continuousAt_arg h1).tendsto
  rw [h2] at h3
  exact h3.comp ((by fun_prop : Continuous fun L : ℂ => (g : ℂ) - L).tendsto _)

/-- the difference of the arguments of `P₁ - z`, in `[0, π]`, and of `P₂ - z`, in `[-π, 0]` -/
noncomputable def AA (P₁ P₂ z : ℂ) : ℝ := arg (P₁ - z) + arg (conj (P₂ - z))

lemma AA_un {P₁ P₂ z : ℂ} (h1 : P₁ - z ≠ 0) (h2 : P₂ - z ≠ 0) : exp (AA P₁ P₂ z * I) * un (P₂ - z)
    = un (P₁ - z) := by
  have h3 : conj (P₂ - z) ≠ 0 := (map_ne_zero _).2 h2
  rw [AA, ofReal_add, add_mul, exp_add, un_arg h1, un_arg h3]
  linear_combination un (P₁ - z) * un_conj h2

lemma AA_cont (P₁ P₂ : ℂ) : ContinuousOn (AA P₁ P₂) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z ≠ 0
    ∧ P₂ - z ≠ 0} := by
  have h1 : ContinuousOn (fun z => arg (P₁ - z)) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z ≠ 0 ∧
      P₂ - z ≠ 0} :=
    arg_cont.comp (by fun_prop) fun z hz => ⟨by rw [sub_im]; linarith [hz.2.1], hz.2.2.1⟩
  have h2 : ContinuousOn (fun z => arg (conj (P₂ - z))) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z
      ≠ 0 ∧ P₂ - z ≠ 0} :=
    arg_cont.comp (continuous_conj.comp (by fun_prop)).continuousOn fun z hz =>
      ⟨by rw [conj_im, sub_im]; linarith [hz.1], (map_ne_zero _).2 hz.2.2.2⟩
  exact h1.add h2

/-- two continuous logarithms have the same variation -/
lemma var_uniq {g₀ g₁ : ℝ} (hg : g₀ ≤ g₁) {l l' : ℝ → ℂ} (h : ContinuousOn l (Icc g₀ g₁))
    (h' : ContinuousOn l' (Icc g₀ g₁))
    (he : ∀ s ∈ Icc g₀ g₁, exp (l s) = exp (l' s)) : (l g₁).im - (l g₀).im = (l' g₁).im - (l'
        g₀).im := by
  have := const_arg (S := Icc g₀ g₁) isPreconnected_Icc (N := fun s => (l s - l' s).im) (c := 1)
    (continuous_im.comp_continuousOn (h.sub h')) (fun s hs => by
      rw [un_exp, exp_sub, he s hs, div_self (exp_ne_zero _)]; simp [un]) (left_mem_Icc.2 hg)
          (right_mem_Icc.2 hg)
  simp only [sub_im] at this
  linarith

/-- **Constancy of the variation** along a horizontal segment that misses the curve. -/
lemma var_const {γ : ℝ → ℂ} {g₀ g₁ y : ℝ} (hg : g₀ ≤ g₁) (hγ : ContinuousOn γ (Icc g₀ g₁))
    (h0 : (γ g₀).im < y) (h1 : y < (γ g₁).im)
    {a b : ℝ} (hab : a ≤ b) (hne : ∀ x ∈ Icc a b, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I) {la lb : ℝ → ℂ}
    (ha : ContinuousOn la (Icc g₀ g₁)) (hb : ContinuousOn lb (Icc g₀ g₁)) (hae : ∀ s ∈ Icc g₀ g₁,
        exp (la s) = γ s - (a + y * I))
    (hbe : ∀ s ∈ Icc g₀ g₁, exp (lb s) = γ s - (b + y * I)) :
    (la g₁).im - (la g₀).im - AA (γ g₁) (γ g₀) (a + y * I) = (lb g₁).im - (lb g₀).im - AA (γ g₁)
        (γ g₀) (b + y * I) := by
  have hF : Continuous fun x : ℝ × ℝ => γ (projIcc g₀ g₁ hg x.1) - ((projIcc a b hab x.2 : ℝ)
      + y * I) := by
    have h2 : Continuous fun x : ℝ => γ (projIcc g₀ g₁ hg x) :=
      (continuousOn_iff_continuous_domRestrict.1 hγ).comp continuous_projIcc
    have h3 : Continuous fun x : ℝ => ((projIcc a b hab x : ℝ) : ℂ) := continuous_ofReal.comp
        (continuous_subtypeVal.comp continuous_projIcc)
    exact (h2.comp continuous_fst).sub ((h3.comp continuous_snd).add continuous_const)
  obtain ⟨q, hq, hqe⟩ :=
      exists_lift hF (fun x => sub_ne_zero.2 (hne _ (projIcc a b hab x.2).property _
      (projIcc g₀ g₁ hg x.1).property)) (0, 0)
  have hqe' : ∀ s ∈ Icc g₀ g₁, ∀ x ∈ Icc a b, exp (q (s, x)) = γ s - (x + y * I) :=
      fun s hs x hx => by
    rw [hqe]; simp only [projIcc_of_mem hg hs, projIcc_of_mem hab hx]
  have m0 := left_mem_Icc.2 hg
  have m1 := right_mem_Icc.2 hg
  have hac : ContinuousOn (fun x : ℝ => AA (γ g₁) (γ g₀) (x + y * I)) (Icc a b) := by
    refine (AA_cont _ _).comp (by fun_prop) fun x hx => ?_
    have : ((x : ℂ) + y * I).im = y := by simp
    refine ⟨by rw [this]; exact h0.le, by rw [this]; exact h1.le, sub_ne_zero.2 (hne x hx _ m1),
        sub_ne_zero.2 (hne x hx _ m0)⟩
  have h2 := const_arg (S := Icc a b) isPreconnected_Icc (N := fun x => (q (g₁, x)).im - (q (g₀,
      x)).im - AA (γ g₁) (γ g₀) (x + y * I)) (c := 1)
    (((continuous_im.comp (hq.comp (by fun_prop))).sub (continuous_im.comp (hq.comp (by
        fun_prop)))).continuousOn.sub hac) (fun x hx => by
      have n1 := sub_ne_zero.2 (hne x hx _ m1)
      have n0 := sub_ne_zero.2 (hne x hx _ m0)
      push_cast
      rw [sub_mul, sub_mul, exp_sub, exp_sub, un_exp, un_exp, hqe' _ m1 x hx, hqe' _ m0 x hx,
          div_div,
        mul_comm (un _), AA_un n1 n0, div_self (un_ne n1)]) (left_mem_Icc.2 hab) (right_mem_Icc.2
            hab)
  have h3 := var_uniq hg ha (l' := fun s => q (s, a)) (by fun_prop) (fun s hs => by rw [hae s hs,
      hqe' s hs a (left_mem_Icc.2 hab)])
  have h4 := var_uniq hg hb (l' := fun s => q (s, b)) (by fun_prop) (fun s hs => by rw [hbe s hs,
      hqe' s hs b (right_mem_Icc.2 hab)])
  rw [h3, h4]; exact h2

lemma inv_at {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U)
    (hi : InjOn V U) {a : ℂ} (ha : a ∈ U) :
    ContinuousAt (Function.invFunOn V U) (V a) ∧ ∀ᶠ z in 𝓝 (V a), Function.invFunOn V U z ∈ U ∧ V
        (Function.invFunOn V U z) = z := by
  have h1 := (hV.analyticAt (hU.mem_nhds ha)).hasStrictDerivAt
  have h2 := h1.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn hU hV hi ha)
  have h3 : ∀ w ∈ U, Function.invFunOn V U (V w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  constructor
  · rw [ContinuousAt, h3 a ha, ← h2, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hU.mem_nhds ha] with w hw using (h3 w hw).symm
  · rw [← h2, eventually_map]
    filter_upwards [hU.mem_nhds ha] with w hw
    rw [h3 w hw]; exact ⟨hw, rfl⟩

private lemma horizontal_hits_extremes {γ : ℝ → ℂ} {g₀ g₁ y xp xq : ℝ}
    (hg : g₀ < g₁) (hγ : ContinuousOn γ (Icc g₀ g₁))
    (h0 : (γ g₀).im < y) (h1 : y < (γ g₁).im)
    (hp : ∀ s ∈ Icc g₀ g₁, 0 < ((γ s).re - xp) + ((γ s).im - y))
    (hq : ∀ s ∈ Icc g₀ g₁, 0 < (xq - (γ s).re) + ((γ s).im - y)) :
    ∃ x₁ x₂ G₁ G₂ : ℝ, x₁ ∈ Ioo xp xq ∧ x₂ ∈ Ioo xp xq ∧
      G₁ ∈ Ioo g₀ g₁ ∧ G₂ ∈ Ioo g₀ g₁ ∧ γ G₁ = x₁ + y * I ∧ γ G₂ = x₂ + y * I ∧
      (∀ x < x₁, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I) ∧
      (∀ x, x₂ < x → ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I) := by
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun _ => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun _ => by simp
  set K : Set ℝ := re '' (γ '' {s ∈ Icc g₀ g₁ | (γ s).im = y}) with hK
  have hKc : IsCompact K := by
    refine IsCompact.image (IsCompact.image_of_continuousOn ?_ (hγ.mono fun s hs => hs.1))
        continuous_re
    refine isCompact_Icc.of_isClosed_subset ?_ fun s hs => hs.1
    exact (continuous_im.comp_continuousOn hγ).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := y))
  have hKiff : ∀ x, x ∈ K ↔ ∃ s ∈ Icc g₀ g₁, γ s = x + y * I := fun x => by
    constructor
    · rintro ⟨-, ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, by conv_lhs => rw [← re_add_im (γ s), h]⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨γ s, ⟨s, ⟨hs, by rw [h, hzim]⟩, rfl⟩, by rw [h, hzre]⟩
  have hKn : K.Nonempty := by
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc hg.le (continuous_im.comp_continuousOn hγ) ⟨h0.le,
        h1.le⟩
    exact ⟨_, _, ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
  have hKI : ∀ x ∈ K, x ∈ Ioo xp xq := fun x hx => by
    obtain ⟨s, hs, h⟩ := (hKiff x).1 hx
    have e1 := hp s hs
    have e2 := hq s hs
    change 0 < ((γ s).re - _) + ((γ s).im - _) at e1
    change 0 < (_ - (γ s).re) + ((γ s).im - _) at e2
    rw [h, hzim, hzre] at e1 e2
    constructor <;> linarith
  have hhit : ∀ x ∈ K, ∃ G ∈ Ioo g₀ g₁, γ G = x + y * I := fun x hx => by
    obtain ⟨s, hs, h⟩ := (hKiff x).1 hx
    have e : (γ s).im = y := by rw [h, hzim]
    refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, h⟩
    · rintro rfl; exact h0.ne e
    · rintro rfl; exact h1.ne' e
  set x₁ := sInf K
  set x₂ := sSup K
  have hx₁ : x₁ ∈ K := hKc.sInf_mem hKn
  have hx₂ : x₂ ∈ K := hKc.sSup_mem hKn
  have b1 : ∀ x < x₁, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I := fun x hx s hs h =>
    absurd (csInf_le hKc.bddBelow ((hKiff x).2 ⟨s, hs, h⟩)) (not_le.2 hx)
  have b2 : ∀ x, x₂ < x → ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I := fun x hx s hs h =>
    absurd (le_csSup hKc.bddAbove ((hKiff x).2 ⟨s, hs, h⟩)) (not_le.2 hx)
  obtain ⟨G₁, hG₁, hγ₁⟩ := hhit x₁ hx₁
  obtain ⟨G₂, hG₂, hγ₂⟩ := hhit x₂ hx₂
  exact ⟨x₁, x₂, G₁, G₂, hKI _ hx₁, hKI _ hx₂, hG₁, hG₂, hγ₁, hγ₂, b1, b2⟩

private lemma segment_rectangle_in_open {U : Set ℂ} (hU : IsOpen U) {g₀ g₁ : ℝ}
    (hJ : ∀ s ∈ Icc g₀ g₁, (s : ℂ) ∈ U) :
    ∃ η > 0, Icc g₀ g₁ ×ℂ Icc (-η) η ⊆ U := by
  have hS : IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc g₀ g₁) := isCompact_Icc.image
      continuous_ofReal
  obtain ⟨η, hη, h⟩ := hS.exists_cthickening_subset_open hU (image_subset_iff.2 fun s hs => hJ s
      hs)
  refine ⟨η, hη, fun z hz => h (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz.1) ?_)⟩
  have e : z - (z.re : ℂ) = z.im * I := by linear_combination -(re_add_im z)
  rw [dist_eq_norm, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
  exact hz.2

private lemma argument_at_left_of_first_hit {γ : ℝ → ℂ} {g₀ g₁ y xp x₁ : ℝ}
    (hg : g₀ ≤ g₁) (hγ : ContinuousOn γ (Icc g₀ g₁)) (h0 : (γ g₀).im < y) (h1 : y < (γ g₁).im)
    (hp : ∀ s ∈ Icc g₀ g₁, 0 < ((γ s).re - xp) + ((γ s).im - y))
    (b1 : ∀ x < x₁, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I) :
    ∀ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) → ∀ x ∈ Ico xp x₁, (∀ s ∈ Icc g₀ g₁,
      exp (l s) = γ s - (x + y * I)) →
      (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = 0 := by
  intro l hl x hx hle
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun _ => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun _ => by simp
  have hs : ∀ s ∈ Icc g₀ g₁, γ s - (xp + y * I) ∈ slitPlane := fun s hs => by
    have e1 := hp s hs
    change 0 < ((γ s).re - _) + ((γ s).im - _) at e1
    rw [mem_slitPlane_iff, sub_re, sub_im, hzre, hzim]
    by_cases h : (γ s).im - y = 0
    · left; linarith
    · exact Or.inr h
  rw [← var_const (la := fun s => log (γ s - (xp + y * I))) hg hγ h0 h1 hx.1 (fun x' hx' =>
      b1 x' (hx'.2.trans_lt hx.2))
    ((hγ.sub continuousOn_const).clog hs) hl (fun s hs' => exp_log (slitPlane_ne_zero (hs s
        hs'))) hle]
  have e2 : arg (conj (γ g₀ - (xp + y * I))) = -arg (γ g₀ - (xp + y * I)) := by
    rw [arg_conj, ite_eq_right]
    intro h
    have := (arg_eq_pi_iff.1 h).2
    rw [sub_im, hzim] at this; linarith
  rw [AA, e2, log_im, log_im]; ring

/-- **The side of the first hit.** The horizontal segment at height `y` starts at `xp`, on the
left of the curve `V [g₀, g₁]`, and ends at
`xq`, on its right; the curve goes from below the height `y` to above. Arbitrarily close to its
first hit `x₁` with the curve, before it,
the segment contains points `V L` with `Im L > 0`. -/
theorem first_hit {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U)
    (hi : InjOn V U) {g₀ g₁ : ℝ} (hg : g₀ < g₁)
    (hJ : ∀ s ∈ Icc g₀ g₁, (s : ℂ) ∈ U) {y xp xq : ℝ} (hlo : ∀ s ∈ Icc g₀ g₁, (V g₀).im ≤ (V s).im)
    (hhi : ∀ s ∈ Icc g₀ g₁, (V s).im ≤ (V g₁).im) (h0 : (V g₀).im < y) (h1 : y < (V g₁).im)
    (hp : ∀ s ∈ Icc g₀ g₁, 0 < ((V s).re - xp) + ((V s).im - y)) (hq : ∀ s ∈ Icc g₀ g₁,
        0 < (xq - (V s).re) + ((V s).im - y)) :
    ∃ x₁ ∈ Ioo xp xq, ∃ G ∈ Ioo g₀ g₁, V G = x₁ + y * I ∧ (∀ x ∈ Ico xp x₁, ∀ s ∈ Icc g₀ g₁,
        V s ≠ x + y * I) ∧
      ∀ ε > 0, ∃ x ∈ Ico xp x₁, ∃ L : ℂ, ‖L - G‖ < ε ∧ 0 < L.im ∧ V L = x + y * I := by
  have hpi := Real.pi_pos
  set γ : ℝ → ℂ := fun s => V s with hγd
  have m0 := left_mem_Icc.2 hg.le
  have m1 := right_mem_Icc.2 hg.le
  have hγ : ContinuousOn γ (Icc g₀ g₁) := fun s hs =>
    (ContinuousAt.comp (g := V) (f := fun s : ℝ => (s : ℂ)) (hV.differentiableAt (hU.mem_nhds (hJ
        s hs))).continuousAt
      continuous_ofReal.continuousAt).continuousWithinAt
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun x => by simp
  obtain ⟨x₁, x₂, G₁, G₂, hx₁, hx₂, hG₁, hG₂, hγ₁, hγ₂, b1, b2⟩ :=
    horizontal_hits_extremes hg hγ h0 h1 hp hq
  refine ⟨x₁, hx₁, G₁, hG₁, hγ₁, fun x hx => b1 x hx.2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hcon⟩ := hcon
  obtain ⟨η, hη, hηU⟩ := segment_rectangle_in_open hU hJ
  obtain ⟨q, hqc, hqe⟩ := divdiff hU hV hi hg.le hη.le hηU
  have hreal : ∀ s ∈ Icc g₀ g₁, (s : ℂ) ∈ Icc g₀ g₁ ×ℂ Icc (-η) η := fun s hs => ⟨by simpa using
      hs, by simpa using hη.le⟩
  -- the constant along the curve
  set B : ℂ → ℝ := fun L => (q (g₁, L)).im - (q (g₀, L)).im - AA (γ g₁) (γ g₀) (V L) with hB
  have hE : B G₁ = B G₂ := by
    refine const_arg (S := Ioo g₀ g₁) isPreconnected_Ioo (N := fun G : ℝ => B G) (c := -1)
        ?_ (fun G hG => ?_) hG₁ hG₂
    · have h2 : ContinuousOn (fun G : ℝ => AA (γ g₁) (γ g₀) (γ G)) (Ioo g₀ g₁) :=
        (AA_cont _ _).comp (hγ.mono Ioo_subset_Icc_self) fun G hG => by
          have hG' := Ioo_subset_Icc_self hG
          refine ⟨hlo G hG', hhi G hG', sub_ne_zero.2 fun h => hG.2.ne' ?_, sub_ne_zero.2 fun h =>
              hG.1.ne ?_⟩
          · exact_mod_cast hi (hJ _ m1) (hJ _ hG') h
          · exact_mod_cast hi (hJ _ m0) (hJ _ hG') h
      exact ((continuous_im.comp (hqc.comp (by fun_prop))).sub (continuous_im.comp (hqc.comp (by
          fun_prop)))).continuousOn.sub h2
    · have hG' := Ioo_subset_Icc_self hG
      have n1 : γ g₁ - V G ≠ 0 := sub_ne_zero.2 fun h => hG.2.ne' (by
          exact_mod_cast hi (hJ _ m1) (hJ _ hG') h)
      have n0 : γ g₀ - V G ≠ 0 := sub_ne_zero.2 fun h => hG.1.ne (by
          exact_mod_cast hi (hJ _ m0) (hJ _ hG') h)
      have k1 : un (γ g₁ - V G) = exp ((q (g₁, G)).im * I) := by
        rw [un_exp]
        change un (V g₁ - V G) = _
        rw [hqe _ m1 _ (hreal G hG'), un_mul, ← ofReal_sub, un_pos (sub_pos.2 hG.2), one_mul]
      have k0 : un (γ g₀ - V G) = -exp ((q (g₀, G)).im * I) := by
        rw [un_exp]
        change un (V g₀ - V G) = _
        rw [hqe _ m0 _ (hreal G hG'), un_mul, ← ofReal_sub, un_neg (sub_neg.2 hG.1), neg_one_mul]
      have k := AA_un n1 n0
      rw [k1, k0] at k
      simp only [hB]
      push_cast
      rw [sub_mul, sub_mul, exp_sub, exp_sub, ← k]
      have := exp_ne_zero ((q (g₀, G)).im * I)
      have := exp_ne_zero (AA (γ g₁) (γ g₀) (V G) * I)
      field_simp
  -- the left and the right end
  have hEp := argument_at_left_of_first_hit hg.le hγ h0 h1 hp b1
  have hEq : ∀ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) → ∀ x ∈ Ioc x₂ xq, (∀ s ∈ Icc g₀ g₁,
      exp (l s) = γ s - (x + y * I)) →
      (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = -(2 * π) := fun l hl x hx hle => by
    have hs : ∀ s ∈ Icc g₀ g₁, -(γ s - (xq + y * I)) ∈ slitPlane := fun s hs => by
      have e1 := hq s hs
      change 0 < (_ - (γ s).re) + ((γ s).im - _) at e1
      rw [mem_slitPlane_iff, neg_re, neg_im, sub_re, sub_im, hzre, hzim]
      by_cases h : (γ s).im - y = 0
      · left; linarith
      · exact Or.inr (neg_ne_zero.2 h)
    rw [var_const (lb := fun s => log (-(γ s - (xq + y * I))) + π * I) hg.le hγ h0 h1 hx.2 (fun x'
        hx' => b2 x' (hx.1.trans_le hx'.1))
      hl (((hγ.sub continuousOn_const).neg.clog hs).add continuousOn_const) hle (fun s hs' => by
        rw [exp_add, exp_log (slitPlane_ne_zero (hs s hs')), exp_pi_mul_I]; ring)]
    have i0 : (γ g₀ - (xq + y * I)).im < 0 := by rw [sub_im, hzim]; exact sub_neg.2 h0
    have i1 : 0 < (γ g₁ - (xq + y * I)).im := by rw [sub_im, hzim]; exact sub_pos.2 h1
    have e2 : arg (conj (γ g₀ - (xq + y * I))) = -arg (γ g₀ - (xq + y * I)) := by
      rw [arg_conj, ite_eq_right]
      intro h
      exact i0.ne (arg_eq_pi_iff.1 h).2
    rw [AA, e2, add_im, add_im, log_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos i1,
        arg_neg_eq_arg_add_pi_of_im_neg i0]; ring
  -- near a hit
  set W := Function.invFunOn V U
  have near : ∀ (x' G : ℝ) (_ : G ∈ Ioo g₀ g₁) (_ : γ G = x' + y * I) (l : Filter ℝ) (_ : l ≤ 𝓝 x'),
      Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝 (G : ℂ)) ∧ Tendsto (fun x : ℝ => B (W (x + y *
          I))) l (𝓝 (B G)) ∧
        ∀ᶠ x : ℝ in l, V (W (x + y * I)) = x + y * I ∧ W (x + y * I) ∈ Icc g₀ g₁ ×ℂ Icc (-η) η :=
            fun x' G hG hγG l hl => by
    have hG' := Ioo_subset_Icc_self hG
    obtain ⟨c1, c2⟩ := inv_at hU hV hi (hJ G hG')
    have c3 : W (V G) = G := hi.leftInvOn_invFunOn (hJ G hG')
    have c4 : V G = x' + y * I := hγG
    have t1 : Tendsto (fun x : ℝ => (x : ℂ) + y * I) l (𝓝 (V G)) := by
      rw [c4]; exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).tendsto
          x').mono_left hl
    have t2 : Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝 (G : ℂ)) := by
      have := c1.tendsto.comp t1
      change Tendsto _ l (𝓝 (W (V G))) at this
      rw [c3] at this; exact this
    refine ⟨t2, ?_, ?_⟩
    · have hBc : ContinuousAt B G := by
        have k1 : ContinuousAt (fun L : ℂ => AA (γ g₁) (γ g₀) (V L)) G := by
          have h3 : ContinuousAt (AA (γ g₁) (γ g₀)) (V G) := by
            refine (AA_cont _ _).continuousAt (mem_of_superset ((isOpen_Ioo.preimage
                continuous_im).mem_nhds
              (show (V G).im ∈ Ioo (γ g₀).im (γ g₁).im from by rw [c4, hzim]; exact ⟨h0, h1⟩))
                  fun z hz => ?_)
            refine ⟨hz.1.le, hz.2.le, sub_ne_zero.2 fun h => ?_, sub_ne_zero.2 fun h => ?_⟩
            · exact hz.2.ne' (congrArg im h)
            · exact hz.1.ne (congrArg im h)
          exact ContinuousAt.comp (g := AA (γ g₁) (γ g₀)) h3 (hV.differentiableAt (hU.mem_nhds (hJ
              G hG'))).continuousAt
        exact (((continuous_im.comp (hqc.comp (by fun_prop))).sub (continuous_im.comp (hqc.comp
            (by fun_prop)))).continuousAt).sub k1
      exact hBc.tendsto.comp t2
    · have k1 : Icc g₀ g₁ ×ℂ Icc (-η) η ∈ 𝓝 (G : ℂ) :=
        inter_mem (continuous_re.continuousAt.preimage_mem_nhds (by
          simpa using Icc_mem_nhds hG.1 hG.2))
          (continuous_im.continuousAt.preimage_mem_nhds (by
            simpa using Icc_mem_nhds (neg_lt_zero.2 hη) hη))
      filter_upwards [t1.eventually c2, t2 k1] with x k2 k3 using ⟨k2.2, k3⟩
  have value : ∀ x : ℝ, ∀ L : ℂ, V L = x + y * I → L ∈ Icc g₀ g₁ ×ℂ Icc (-η) η → L.im ≠ 0 →
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) ∧ (∀ s ∈ Icc g₀ g₁, exp (l s) = γ s - (x + y * I)) ∧
        (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = B L + (arg (g₁ - L) - arg (g₀ - L))
            := fun x L hL hLR hLi => by
    have hs : ∀ s : ℝ, (s : ℂ) - L ∈ slitPlane := fun s => Or.inr (by simpa using hLi)
    refine ⟨fun s => q (s, L) + log (s - L), ?_, fun s hs' => ?_, ?_⟩
    · exact Continuous.continuousOn ((hqc.comp (by fun_prop)).add (Continuous.clog (by fun_prop)
        hs))
    · rw [exp_add, exp_log (slitPlane_ne_zero (hs s)), mul_comm, ← hqe s hs' L hLR, hL]
    · simp only [hB, add_im, log_im]; rw [hL]; ring
  -- the first hit
  have f1 : B G₁ - π = 0 := by
    obtain ⟨t1, t2, t3⟩ := near x₁ G₁ hG₁ hγ₁ (𝓝[<] x₁) nhdsWithin_le_nhds
    have k0 : ∀ᶠ x : ℝ in 𝓝[<] x₁, x ∈ Ico xp x₁ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (hx₁).1)]
          with x k1 k2 using ⟨k2.le, k1⟩
    have k1 : ∀ᶠ x : ℝ in 𝓝[<] x₁, (W (x + y * I)).im < 0 := by
      filter_upwards [k0, t3, t1 (ball_mem_nhds _ hε)] with x k2 k3 k4
      refine lt_of_le_of_ne (not_lt.1 fun k5 => hcon x k2 _ (by simpa [dist_eq_norm] using k4)
          k5 k3.1) fun k5 => ?_
      have k6 : W (x + y * I) = ((W (x + y * I)).re : ℂ) := Complex.ext rfl (by simpa using k5)
      refine b1 x k2.2 _ k3.2.1 ?_
      change V _ = _
      rw [← k6, k3.1]
    have t4 : Tendsto (fun x : ℝ => W (x + y * I)) (𝓝[<] x₁) (𝓝[{L | L.im < 0}] (G₁ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
    have t5 := t2.add (((arg_lim_zero hG₁.2).comp t1).sub ((arg_lim_neg hG₁.1).comp t4))
    have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => (0 : ℝ)) (by
      filter_upwards [k0, k1, t3] with x k2 k3 k4
      obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne
      rw [hEp l l1 x k2 l2] at l3
      exact l3.symm)) tendsto_const_nhds
    linarith
  -- the last hit
  have f2 : B G₂ - π = -(2 * π) ∨ B G₂ + π = -(2 * π) := by
    have k0 : ∀ᶠ x : ℝ in 𝓝[>] x₂, x ∈ Ioc x₂ xq := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (hx₂).2)]
          with x k1 k2 using ⟨k1, k2.le⟩
    by_cases hf : ∃ᶠ x : ℝ in 𝓝[>] x₂, 0 < (W (x + y * I)).im
    · right
      set l := 𝓝[>] x₂ ⊓ 𝓟 {x : ℝ | 0 < (W (x + y * I)).im}
      have : l.NeBot := frequently_mem_iff_neBot.1 hf
      obtain ⟨t1, t2, t3⟩ := near x₂ G₂ hG₂ hγ₂ l (inf_le_left.trans nhdsWithin_le_nhds)
      have k1 : ∀ᶠ x : ℝ in l, 0 < (W (x + y * I)).im := mem_inf_of_right (mem_principal_self _)
      have t4 : Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝[{L | 0 < L.im}] (G₂ : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
      have t5 := t2.add (((arg_lim_zero hG₂.2).comp t1).sub ((arg_lim_pos hG₂.1).comp t4))
      have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => -(2 * π)) (by
        filter_upwards [k0.filter_mono inf_le_left, k1, t3] with x k2 k3 k4
        obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne'
        rw [hEq l l1 x k2 l2] at l3
        exact l3.symm)) tendsto_const_nhds
      linarith
    · left
      obtain ⟨t1, t2, t3⟩ := near x₂ G₂ hG₂ hγ₂ (𝓝[>] x₂) nhdsWithin_le_nhds
      have k1 : ∀ᶠ x : ℝ in 𝓝[>] x₂, (W (x + y * I)).im < 0 := by
        filter_upwards [k0, t3, not_frequently.1 hf] with x k2 k3 k4
        refine lt_of_le_of_ne (not_lt.1 k4) fun k5 => ?_
        have k6 : W (x + y * I) = ((W (x + y * I)).re : ℂ) := Complex.ext rfl (by simpa using k5)
        refine b2 x k2.1 _ k3.2.1 ?_
        change V _ = _
        rw [← k6, k3.1]
      have t4 : Tendsto (fun x : ℝ => W (x + y * I)) (𝓝[>] x₂) (𝓝[{L | L.im < 0}] (G₂ : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
      have t5 := t2.add (((arg_lim_zero hG₂.2).comp t1).sub ((arg_lim_neg hG₂.1).comp t4))
      have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => -(2 * π)) (by
        filter_upwards [k0, k1, t3] with x k2 k3 k4
        obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne
        rw [hEq l l1 x k2 l2] at l3
        exact l3.symm)) tendsto_const_nhds
      linarith
  rw [hE] at f1
  rcases f2 with f2 | f2 <;> linarith

end MLC.ParamRays.Side

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Crossing (rayG rayPt ExtMap IsGreen wake cut)

/-- **The component and its wake.** `H = ψ_H(D)`, `a ∈ H` is the center. All fields PROVED where
used (`RecordWire.wk_of`). -/
structure Wk {C Λ : ℝ} (X : Full C Λ) (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ) : Prop where
  /-- ACCEPTED (Douady-Hubbard): `ψ_H` is continuous on the unit disk, with values in `H ⊆ M` -/
  cont : ContinuousOn X.Y.ψ (ball 0 1)
  sub : X.Y.ψ '' ball 0 1 ⊆ M
  mem : a ∈ X.Y.ψ '' ball 0 1
  /-- ACCEPTED: the root is on the boundary of the open set `H` -/
  root : X.Y.ψ 1 ∉ X.Y.ψ '' ball 0 1
  /-- ACCEPTED ([Mil00b, Theorem 1.2]): the rays with angles outside `[ϑ₀, ϑ₁]` are not in the
  wake -/
  out : ∀ x ∈ Ioo ϑ₁ (ϑ₀ + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ wake Φ ϑ₀ ϑ₁ (X.Y.ψ 1) a

namespace Full
variable {C Λ : ℝ}

/-- the critical point has small potential near the root -/
lemma small_green (hC : 0 < C) (hS : Schottky) : ∃ k₀ : ℕ, ∀ X : Full C Λ, k₀ ≤ X.k → ∀ D : ℝ,
    ∃ r > 0, ∀ v : ℂ, ‖v‖ < r →
    ‖v‖ < rad Λ ∧ X.G v 0 < (2 : ℝ) ^ (-D) := by
  obtain ⟨k₀, J₀, hJ₀, H⟩ := green_lt (C := C) (Λ := Λ) hC hS (R₀ := 1) (M := 1) one_pos le_rfl
      (by linarith [Real.pi_gt_three])
  refine ⟨k₀, fun X hk D => ?_⟩
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt D
  set J := max J₀ J₁
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ₀.trans (le_max_left J₀ J₁)
  refine ⟨1 / J, by positivity, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := H X hk J (le_max_left _ _) v (by
    rw [norm_mul, norm_natCast]; rw [lt_div_iff₀ hJ0] at hv; linarith)
  refine ⟨h1, (h2 J (by linarith)).trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)⟩
  have h3 : (J₁ : ℝ) ≤ J := by exact_mod_cast le_max_right J₀ J₁
  have h4 : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  nlinarith

/-- `v ↦ ψ_H(e^v)` near the root -/
noncomputable def Th (X : Full C Λ) (v : ℂ) : ℂ := X.Y.ψ (exp v)

lemma Th_diff (X : Full C Λ) : DifferentiableOn ℂ X.Th (ball 0 (rad Λ)) := fun v hv =>
  (DifferentiableAt.comp (g := X.Y.ψ) v (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds
      (Visits.exp_mem (by simpa using hv))))
    differentiableAt_exp).differentiableWithinAt

lemma Th_inj {X : Full C Λ} (hi : InjOn X.Y.ψ (ball 1 (Real.exp Λ))) : InjOn X.Th (ball 0 (rad Λ))
    := fun v hv v' hv' h => by
  have g1 : ‖v‖ < rad Λ := by simpa using hv
  have k1 : ‖v'‖ < rad Λ := by simpa using hv'
  have h1 := hi (Visits.exp_mem g1) (Visits.exp_mem k1) h
  have r1 : rad Λ ≤ 1 := min_le_left _ _
  have hpi := Real.pi_gt_three
  have i1 := abs_le.1 (abs_im_le_norm v)
  have i2 := abs_le.1 (abs_im_le_norm v')
  exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) h1

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀)
include Q

lemma sector {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : 0 < (X.vp true d).im ∧ |(X.vp true d).re| < (X.vp
    true d).im ∧ (X.vp false d).im < 0 := by
  have hJ0 := (Q _ (floor_le hd)).1.J_pos
  have hpi := Real.pi_gt_three
  have h1 := (Q.facts hd true).2.2.2.2
  have h2 := (Q.facts hd false).2.2.2.2
  set J := ⌊d / 2⌋₊
  have e : ∀ v : ℂ, ((J : ℂ) * v).re = J * v.re ∧ ((J : ℂ) * v).im = J * v.im := fun v => by
    rw [← ofReal_natCast, re_ofReal_mul, im_ofReal_mul]; exact ⟨rfl, rfl⟩
  have pt : (pm true).re = 0 ∧ (pm true).im = π := by simp [pm]
  have pf : (pm false).im = -π := by simp [pm]
  have a1 := (abs_re_le_norm _).trans_lt h1
  have a2 := abs_lt.1 ((abs_im_le_norm _).trans_lt h1)
  have a3 := abs_lt.1 ((abs_im_le_norm _).trans_lt h2)
  rw [sub_re, (e _).1, pt.1, sub_zero, abs_mul, abs_of_pos hJ0] at a1
  rw [sub_im, (e _).2, pt.2] at a2
  rw [sub_im, (e _).2, pf] at a3
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h; nlinarith
  · by_contra! h
    have := mul_le_mul_of_nonneg_left h hJ0.le
    linarith [a2.1]
  · by_contra! h; nlinarith [a3.2]

/-- a stretch of the arc `c⁺` that crosses a low horizontal line, and is met by the line only
there -/
lemma stretch {r : ℝ → ℝ} (hr : ∀ d, 0 < r d) : ∃ d₁ d₂ y : ℝ, 2 * (J₀ : ℝ) ≤ d₁ ∧ d₁ < d₂ ∧ 0 < y
    ∧ 2 * y < r d₁ ∧
    (∀ d ∈ Icc d₁ d₂, (X.vp true d₂).im ≤ (X.vp true d).im ∧ (X.vp true d).im ≤ (X.vp true d₁).im) ∧
    y < (X.vp true d₁).im ∧ ∀ d, d₂ ≤ d → (X.vp true d).im < y := by
  have hc : ContinuousOn (fun d => (X.vp true d).im) (Ici (2 * (J₀ : ℝ))) :=
      continuous_im.comp_continuousOn (Q.cont true)
  have hl : Tendsto (fun d => (X.vp true d).im) atTop (𝓝 0) := (continuous_im.tendsto 0).comp
      (Q.vp_zero true)
  have below : ∀ t : ℝ, 0 < t → ∀ D, ∃ D' ≥ D, ∀ d, D' ≤ d → (X.vp true d).im < t :=
      fun t ht D => by
    obtain ⟨E, hE⟩ := eventually_atTop.1 (hl.eventually_lt_const ht)
    exact ⟨max D E, le_max_left _ _, fun d hd => hE d ((le_max_right _ _).trans hd)⟩
  -- the maximum
  obtain ⟨d₁, h1, h2⟩ : ∃ d₁, 2 * (J₀ : ℝ) ≤ d₁ ∧ ∀ d, 2 * (J₀ : ℝ) ≤ d → (X.vp true d).im ≤ (X.vp
      true d₁).im := by
    obtain ⟨D, hD, hD'⟩ := below _ (Q.sector le_rfl).1 (2 * J₀)
    obtain ⟨d₁, h1, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hD) (hc.mono
        Icc_subset_Ici_self)
    refine ⟨d₁, h1.1, fun d hd => ?_⟩
    rcases le_total d D with h | h
    · exact h2 ⟨hd, h⟩
    · exact (hD' d h).le.trans (h2 ⟨le_rfl, hD⟩)
  have p1 := (Q.sector h1).1
  set y := min (r d₁ / 4) ((X.vp true d₁).im / 2) with hy
  have hr1 := hr d₁
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ r d₁ / 4 := min_le_left _ _
  have hy2 : y ≤ (X.vp true d₁).im / 2 := min_le_right _ _
  obtain ⟨D₀, hD₀, hD₀'⟩ := below y hy0 d₁
  obtain ⟨e, he, he'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hD₀) (hc.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h1)))
  obtain ⟨D₂, hD₂, hD₂'⟩ := below _ (Q.sector (h1.trans he.1)).1 D₀
  obtain ⟨d₂, hd₂, hd₂'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hD₀.trans hD₂))
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h1)))
  have hlt : (X.vp true d₂).im < (X.vp true e).im := (hd₂' ⟨hD₀.trans hD₂, le_rfl⟩
      : (X.vp true d₂).im ≤ (X.vp true D₂).im).trans_lt (hD₂' _ le_rfl)
  have hDd : D₀ < d₂ := by
    by_contra! h
    exact absurd (he' ⟨hd₂.1, h⟩ : (X.vp true e).im ≤ (X.vp true d₂).im) (not_le.2 hlt)
  exact ⟨d₁, d₂, y, h1, hD₀.trans_lt hDd, hy0, by linarith, fun d hd => ⟨hd₂' ⟨hd.1,
      hd.2.trans hd₂.2⟩, h2 d (h1.trans hd.1)⟩, by linarith,
    fun d hd => hD₀' d (hDd.le.trans hd)⟩

variable {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} {a : ℂ} (P : Par X Φ ϑ₀ ϑ₁) (Wa : Wk X Φ ϑ₀ ϑ₁ a)
  (hsm : ∀ D : ℝ, ∃ r > 0, ∀ v : ℂ, ‖v‖ < r → ‖v‖ < rad Λ ∧ X.G v 0 < (2 : ℝ) ^ (-D))
include P Wa hsm

/-- **Proposition 17.12**, for one component: `c⁺` does not lie on the ray of the larger angle. -/
theorem not_large (hp : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt true d = rayPt Φ X.n ϑ₁ d)
    (hm : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt false d = rayPt Φ X.n ϑ₀ d) : False := by
  have hpi := Real.pi_gt_three
  have hn : (0 : ℝ) < X.n := by exact_mod_cast X.Y.n_pos
  choose r hr hr' using fun d : ℝ => hsm (X.n * d)
  obtain ⟨d₁, d₂, y, h1, h12, hy, hyr, hmono, hy1, hy2⟩ := Q.stretch hr
  -- depth and potential
  set dep : ℝ → ℝ := fun G => (1 - Real.logb 2 G) / X.n with hdep
  have hdepG : ∀ G : ℝ, 0 < G → (2 : ℝ) ^ (1 - X.n * dep G) = G := fun G hG => by
    rw [hdep]; simp only; rw [mul_div_cancel₀ _ hn.ne', sub_sub_cancel, Real.rpow_logb two_pos (by
        norm_num) hG]
  have hray : ∀ x G : ℝ, 0 < G → rayG Φ x G = rayPt Φ X.n x (dep G) := fun x G hG => by rw [rayPt,
      hdepG G hG]
  have hvp : ∀ b d, 2 * (J₀ : ℝ) ≤ d → X.vp b d ∈ ball (0 : ℂ) (rad Λ) := fun b d hd => by simpa
      using (Q.facts hd b).1
  set g : ℝ → ℝ := fun d => (2 : ℝ) ^ (1 - X.n * d) with hg
  have hg0 : ∀ d, 0 < g d := fun d => by simp only [hg]; positivity
  have hglt : ∀ {d d' : ℝ}, g d ≤ g d' ↔ d' ≤ d := fun {d d'} => by
    simp only [hg]; rw [Real.rpow_le_rpow_left_iff one_lt_two, sub_le_sub_iff_left,
        mul_le_mul_iff_right₀ hn]
  have hgdep : ∀ G : ℝ, 0 < G → g (dep G) = G := hdepG
  -- the conformal map `V`
  set Θ := X.Th
  set Bl := ball (0 : ℂ) (rad Λ) with hBl
  have hΘd : DifferentiableOn ℂ Θ Bl := X.Th_diff
  have hΘi : InjOn Θ Bl := Th_inj P.inj
  set W := Function.invFunOn Θ Bl
  have hΩ : IsOpen (Θ '' Bl) := by
    rw [isOpen_iff_mem_nhds]
    rintro - ⟨v, hv, rfl⟩
    filter_upwards [(Side.inv_at isOpen_ball hΘd hΘi hv).2] with z hz using ⟨_, hz.1, hz.2⟩
  set pr : ℂ → ℂ := fun L => Φ (exp (L + 2 * π * I * ϑ₁)) with hpr
  have hexp1 : ∀ L : ℂ, 0 < L.re → 1 < ‖exp (L + 2 * π * I * ϑ₁)‖ := fun L hL => by
    rw [norm_exp, Real.one_lt_exp_iff]
    have : (2 * π * I * ϑ₁ : ℂ).re = 0 := by simp
    rw [add_re, this, add_zero]; exact hL
  have hprd : DifferentiableOn ℂ pr {L | 0 < L.re} := fun L hL =>
    (DifferentiableAt.comp (g := Φ) (f := fun L : ℂ => exp (L + 2 * π * I * ϑ₁)) L
      (P.ext.diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hexp1 L
          hL))) (by fun_prop)).differentiableWithinAt
  have hre : IsOpen {L : ℂ | 0 < L.re} := isOpen_lt continuous_const continuous_re
  set U : Set ℂ := ({L : ℂ | 0 < L.re} ∩ pr ⁻¹' (Θ '' Bl)) ∩ {L | |L.im| < 1} with hU
  have hUo : IsOpen U := (hprd.continuousOn.isOpen_inter_preimage hre hΩ).inter (isOpen_lt (by
      fun_prop) continuous_const)
  set V : ℂ → ℂ := fun L => W (pr L) with hV
  have hΘV : ∀ L ∈ U, V L ∈ Bl ∧ Θ (V L) = pr L := fun L hL => by
    have h : pr L ∈ Θ '' Bl := hL.1.2
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hVd : DifferentiableOn ℂ V U := fun L hL => by
    obtain ⟨v, hv, hvL⟩ : pr L ∈ Θ '' Bl := hL.1.2
    obtain ⟨c1, c2⟩ := Side.inv_at isOpen_ball hΘd hΘi hv
    have c3 : W (Θ v) = v := hΘi.leftInvOn_invFunOn hv
    have c4 : HasDerivAt W (deriv Θ v)⁻¹ (Θ v) := HasDerivAt.of_local_left_inverse c1
      (by change HasDerivAt Θ _ (W (Θ v)); rw [c3]; exact (hΘd.differentiableAt
          (isOpen_ball.mem_nhds hv)).hasDerivAt)
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball hΘd hΘi hv) (c2.mono fun z hz => hz.2)
    rw [hvL] at c4
    exact (DifferentiableAt.comp (g := W) (f := pr) L c4.differentiableAt (hprd.differentiableAt
        (hre.mem_nhds hL.1.1))).differentiableWithinAt
  have hVi : InjOn V U := fun L hL L' hL' h => by
    have e1 : pr L = pr L' := by rw [← (hΘV L hL).2, ← (hΘV L' hL').2, h]
    have e2 := P.ext.inj (hexp1 L hL.1.1) (hexp1 L' hL'.1.1) e1
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 e2
    have e3 : L = L' + ((m * (2 * π) : ℝ) : ℂ) * I := by push_cast; linear_combination hm
    have e4 := congrArg im e3
    rw [add_im, im_ofReal_mul, I_im, mul_one] at e4
    have i1 := abs_lt.1 (show |L.im| < 1 from hL.2)
    have i2 := abs_lt.1 (show |L'.im| < 1 from hL'.2)
    have e5 : m = 0 := by
      have u1 : (m : ℝ) < 1 := by by_contra! h; nlinarith
      have u2 : (-1 : ℝ) < m := by by_contra! h; nlinarith
      have u1' : m < 1 := by exact_mod_cast u1
      have u2' : -1 < m := by exact_mod_cast u2
      omega
    rw [e3, e5]; simp
  have hreal : ∀ d, 2 * (J₀ : ℝ) ≤ d → pr (g d) = Θ (X.vp true d) := fun d hd => (hp d hd).symm
  have hVg : ∀ d, 2 * (J₀ : ℝ) ≤ d → V (g d) = X.vp true d := fun d hd => by
    rw [hV]; simp only; rw [hreal d hd]; exact hΘi.leftInvOn_invFunOn (hvp true d hd)
  have hgU : ∀ d, 2 * (J₀ : ℝ) ≤ d → ((g d : ℝ) : ℂ) ∈ U := fun d hd =>
    ⟨⟨by simpa using hg0 d, by rw [mem_preimage, hreal d hd]; exact mem_image_of_mem _ (hvp true d
        hd)⟩, by simp⟩
  have hs : ∀ s ∈ Icc (g d₂) (g d₁), dep s ∈ Icc d₁ d₂ ∧ g (dep s) = s := fun s hs => by
    have hs0 := (hg0 _).trans_le hs.1
    have e := hgdep s hs0
    rw [← e] at hs
    exact ⟨⟨hglt.1 hs.2, hglt.1 hs.1⟩, e⟩
  have h2 : 2 * (J₀ : ℝ) ≤ d₂ := h1.trans h12.le
  obtain ⟨x₁, hx₁, G₁, hG₁, hVG₁, hno, hnear⟩ := Side.first_hit (V := V) (U := U)
      hUo hVd hVi (g₀ := g d₂) (g₁ := g d₁) (y := y) (xp := -y) (xq := y)
    (lt_of_not_ge fun h => absurd (hglt.1 h) (not_le.2 h12))
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2]; exact hgU _ (h1.trans k1.1))
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans
        k1.1), hVg _ h2]; exact (hmono _ k1).1)
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans
        k1.1), hVg _ h1]; exact (hmono _ k1).2)
    (by rw [hVg _ h2]; exact hy2 _ le_rfl) (by rw [hVg _ h1]; exact hy1)
    (fun s hs' => by
      obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1)]
      have := abs_lt.1 (Q.sector (h1.trans k1.1)).2.1; linarith [this.1])
    (fun s hs' => by
      obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1)]
      have := abs_lt.1 (Q.sector (h1.trans k1.1)).2.1; linarith [this.2])
  -- the horizontal segment
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun x => by simp
  have hzn : ∀ x ∈ Ico (-y) x₁, ‖(x : ℂ) + y * I‖ < r d₁ := fun x hx => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg
        hy.le]
    have : |x| ≤ y := abs_le.2 ⟨hx.1, (hx.2.trans hx₁.2).le⟩
    linarith
  have hzB : ∀ x ∈ Ico (-y) x₁, (x : ℂ) + y * I ∈ Bl := fun x hx => by simpa [hBl]
      using (hr' d₁ _ (hzn x hx)).1
  have offray : ∀ x ∈ Ico (-y) x₁, ∀ G : ℝ, 0 < G → ∀ b : Bool, ∀ t : ℝ, (∀ d : ℝ, 2 * (J₀ : ℝ)
      ≤ d → X.cpt b d = rayPt Φ X.n t d) →
      Θ (x + y * I) ≠ rayG Φ t G := fun x hx G hG b t ht h => by
    have k1 : G / 2 = X.G (x + y * I) 0 := by
      have k2 := Crossing.isGreen_rayG P.ext t hG
      rw [← h] at k2
      exact tendsto_nhds_unique k2 ((X.bot _ (by simpa [hBl] using hzB x hx)).lim 0)
    have k3 := (hr' d₁ _ (hzn x hx)).2
    rw [← k1] at k3
    have k4 : G < g d₁ := by
      have : g d₁ = 2 * (2 : ℝ) ^ (-(X.n * d₁)) := by
        simp only [hg]; rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      rw [this]; linarith
    have k5 : d₁ ≤ dep G := by rw [← hglt, hgdep G hG]; exact k4.le
    rw [hray t G hG, ← ht _ (h1.trans k5)] at h
    have k6 : (x : ℂ) + y * I = X.vp b (dep G) := hΘi (hzB x hx) (hvp b _ (h1.trans k5)) h
    cases b with
    | false =>
      have k7 := (Q.sector (h1.trans k5)).2.2
      rw [← k6, hzim] at k7; linarith
    | true =>
      rcases le_total (dep G) d₂ with k8 | k8
      · refine hno x hx (g (dep G)) ⟨hglt.2 k8, hglt.2 k5⟩ ?_
        rw [hVg _ (h1.trans k5), k6]
      · have k7 := hy2 _ k8
        rw [← k6, hzim] at k7; linarith
  have hH : IsPreconnected (X.Y.ψ '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _
      Wa.cont
  have hwake : ∀ x ∈ Ico (-y) x₁, Θ (x + y * I) ∈ wake Φ ϑ₀ ϑ₁ (X.Y.ψ 1) a := fun x hx => by
    set S : Set ℂ := (fun x' : ℝ => Θ (x' + y * I)) '' Icc (-y) x with hSd
    have hsub : ∀ x' ∈ Icc (-y) x, x' ∈ Ico (-y) x₁ := fun x' hx' => ⟨hx'.1, hx'.2.trans_lt hx.2⟩
    have hSc : IsPreconnected S := by
      refine isPreconnected_Icc.image _ fun x' hx' => ?_
      exact (ContinuousAt.comp (g := Θ) (f := fun x' : ℝ => (x' : ℂ) + y * I)
        (hΘd.differentiableAt (isOpen_ball.mem_nhds (hzB x' (hsub x' hx')))).continuousAt (by
            fun_prop)).continuousWithinAt
    have hmem0 : Θ ((-y : ℝ) + y * I) ∈ X.Y.ψ '' ball 0 1 := ⟨_, by
      rw [mem_ball_zero_iff, norm_exp, hzre, Real.exp_lt_one_iff]; linarith, rfl⟩
    have hun : IsPreconnected (X.Y.ψ '' ball 0 1 ∪ S) := hH.union _ hmem0 (mem_image_of_mem (fun
        x' : ℝ => Θ (x' + y * I)) ⟨le_rfl, hx.1⟩) hSc
    refine hun.subset_connectedComponentIn (Or.inl Wa.mem) ?_ (Or.inr (mem_image_of_mem (fun x' :
        ℝ => Θ (x' + y * I)) ⟨hx.1, le_rfl⟩))
    rintro z (hz | ⟨x', hx', rfl⟩) hzc
    · rcases hzc with (⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) | h
      · exact Crossing.rayG_notMem P.ext _ hG (Wa.sub hz)
      · exact Crossing.rayG_notMem P.ext _ hG (Wa.sub hz)
      · rw [mem_singleton_iff] at h; exact Wa.root (h ▸ hz)
    · rcases hzc with (⟨G, hG, h⟩ | ⟨G, hG, h⟩) | h
      · exact offray x' (hsub x' hx') G hG false ϑ₀ hm h.symm
      · exact offray x' (hsub x' hx') G hG true ϑ₁ hp h.symm
      · rw [mem_singleton_iff] at h
        have k0 : Θ 0 = X.Y.ψ 1 := by change X.Y.ψ (exp 0) = _; rw [exp_zero]
        have k1 := hΘi (hzB x' (hsub x' hx')) (mem_ball_self Visits.rad_pos) (h.trans k0.symm)
        have k2 := congrArg im k1
        rw [hzim, zero_im] at k2; linarith
  -- near the first hit
  obtain ⟨k1, k2⟩ := hs G₁ (Ioo_subset_Icc_self hG₁)
  have hG₁U : (G₁ : ℂ) ∈ U := by rw [← k2]; exact hgU _ (h1.trans k1.1)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo _ hG₁U
  have hgap : 0 < ϑ₀ + 1 - ϑ₁ := by linarith [P.nonneg, P.lt_one]
  obtain ⟨x, hx, L, hL1, hL2, hL3⟩ := hnear (min ε (2 * π * (ϑ₀ + 1 - ϑ₁))) (by positivity)
  have hLU : L ∈ U := hεU (by rw [mem_ball_iff_norm]; exact hL1.trans_le (min_le_left _ _))
  have hLi : L.im < 2 * π * (ϑ₀ + 1 - ϑ₁) := by
    have := (le_abs_self _).trans_lt ((abs_im_le_norm (L - G₁)).trans_lt (hL1.trans_le
        (min_le_right _ _)))
    simpa using this
  have e1 := (hΘV L hLU).2
  rw [hL3] at e1
  have e2 : pr L = rayG Φ (ϑ₁ + L.im / (2 * π)) L.re := by
    rw [hpr, rayG]; simp only
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    conv_lhs => rw [← re_add_im L]
    push_cast; field_simp; ring
  have := hwake x hx
  rw [e1, e2] at this
  refine Wa.out _ ⟨by linarith [div_pos hL2 (by positivity : 0 < 2 * π)], ?_⟩ _ hLU.1.1 this
  have : L.im / (2 * π) < ϑ₀ + 1 - ϑ₁ := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

end Good

/-- **Proposition 17.12**, with 17.11(c). For `k ≥ k₀` and `d ≥ K₀U`, `c⁺(d)` is the point of
depth `nd` on the parameter ray of the
smaller angle `ϑ₀`, and `c⁻(d)` the one on the ray of `ϑ₁`. `w⁺` is the portrait ray of angle
`2^{n-1}ϑ₀`, `w⁻` the one of angle
`2^{n-1}ϑ₁`; `f(w⁺)` has the angle `ϑ₀` and the edge `(w_{1-h}, w_1)` (the edge of the ray `j`
starts at `edge + j`). -/
theorem prop_17_12 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ)
        (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a →
      (∀ d : ℝ, K₀ * X.U ≤ d → X.cpt true d = rayPt Φ X.n ϑ₀ d ∧ X.cpt false d = rayPt Φ X.n ϑ₁ d) ∧
      (∃ m : ℤ, X.θ (X.ix true) = 2 ^ (X.n - 1) * ϑ₀ + m) ∧ (∃ m : ℤ, X.θ (X.ix false) =
          2 ^ (X.n - 1) * ϑ₁ + m) ∧
      (∃ m : ℤ, X.θ (X.ix true + 1) = ϑ₀ + m) ∧ X.sat.edge + (X.ix true + 1) = 1 - X.Y.h := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_good hC hS hE
  obtain ⟨k₁, H1⟩ := small_green (C := C) (Λ := Λ) hC hS
  refine ⟨max k₀ k₁, K₀, hK₀, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa => ?_⟩
  obtain ⟨J₀, Q, -, hJ₀⟩ := H X hX ((le_max_left _ _).trans hk)
  obtain ⟨ang, h1, h2⟩ := Q.arcs P
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have ht := h2 true
    have hf := h2 false
    rw [e1] at ht
    rw [e2] at hf
    refine ⟨fun d hd => ⟨ht.1 d (hJ₀.trans hd), hf.1 d (hJ₀.trans hd)⟩, ht.2, hf.2, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := ht.2
      obtain ⟨m', hm'⟩ := X.angle_succ (X.ix true)
      obtain ⟨A, hA⟩ := P.per₀
      have hn : 1 ≤ X.n := X.Y.n_pos
      have e : (2 : ℝ) ^ X.n = 2 * 2 ^ (X.n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      refine ⟨A + 2 * m + m', ?_⟩
      rw [hm', hm]; push_cast; linear_combination hA - ϑ₀ * e
    · have := X.ix_edge true
      simp only [ite_true] at this
      linarith
  · refine (Q.not_large P Wa (H1 X ((le_max_right _ _).trans hk)) ?_ ?_).elim
    · have := (h2 true).1; rwa [e1] at this
    · have := (h2 false).1; rwa [e2] at this

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Crossing (rayG rayPt ExtMap IsGreen wake cut)

namespace Full
variable {C Λ : ℝ}

/-- `T = 2πi/v` at `c^±(d)` is `±d(1 + o(1))` -/
lemma T_near (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ,
        K₀ * X.U ≤ d → ∀ b,
      X.vp b d ≠ 0 ∧ ‖2 * π * I / X.vp b d - (if b then (d : ℂ) else -d)‖ ≤ δ * d := by
  have hpi := Real.pi_gt_three
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_11_ab hC hS hE (δ := min 1 δ) (by positivity)
  refine ⟨k₀, max K₀ (4 + 4 / δ), hK₀.trans (le_max_left _ _), fun X hX hk d hd b => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hd1 : K₀ * X.U ≤ d := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0.le).trans hd
  have hd2 : 4 + 4 / δ ≤ d := by
    have h1 := le_max_right K₀ (4 + 4 / δ)
    have h2 : 0 < 4 + 4 / δ := by positivity
    nlinarith
  have hd3 : 4 / δ ≤ d := by linarith
  rw [div_le_iff₀ hδ] at hd3
  have hd4 : 4 ≤ d := by have : 0 < 4 / δ := by positivity
                         linarith
  obtain ⟨-, h2, -⟩ := H X hX hk d hd1 b _ rfl
  set J := ⌊d / 2⌋₊
  set v := X.vp b d
  have j1 : (J : ℝ) ≤ d / 2 := Nat.floor_le (by linarith)
  have j2 : d / 2 < J + 1 := Nat.lt_floor_add_one _
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have e1 : ‖(J : ℂ) * v - pm b‖ < 1 := h2.trans_le (min_le_left _ _)
  have e2 : ‖(J : ℂ) * v - pm b‖ < δ := h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have e3 : 2 ≤ ‖(J : ℂ) * v‖ := by
    have := norm_sub_norm_le (pm b) (pm b - J * v)
    rw [sub_sub_cancel, norm_pm, norm_sub_rev] at this; linarith
  have hJv : (J : ℂ) * v ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv : v ≠ 0 := right_ne_zero_of_mul hJv
  refine ⟨hv, ?_⟩
  have e4 : 2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J)) = (if b then -(2 * J : ℂ)
      else 2 * J) * ((J * v - pm b) / (J * v)) := by
    cases b <;> simp only [pm, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  have e5 : ‖2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J))‖ ≤ J * δ := by
    rw [e4, norm_mul, norm_div]
    have e6 : ‖(if b then -(2 * J : ℂ) else 2 * J)‖ = 2 * J := by cases b <;> simp
    rw [e6]
    have e7 : ‖(J : ℂ) * v - pm b‖ / ‖(J : ℂ) * v‖ ≤ δ / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ 2 * J * (δ / 2) := by gcongr
      _ = _ := by ring
  have e8 : ‖(if b then (2 * J : ℂ) else -(2 * J)) - (if b then (d : ℂ) else -d)‖ ≤ 2 := by
    have e9 : ‖(2 * J - d : ℂ)‖ ≤ 2 := by
      rw [show (2 * J - d : ℂ) = ((2 * J - d : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [← norm_neg]; convert e9 using 2; ring
    · simpa using e9
  have := norm_add_le (2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J))) ((if b then (2 * J :
      ℂ) else -(2 * J)) - (if b then (d : ℂ) else -d))
  rw [sub_add_sub_cancel] at this
  nlinarith

/-- (17.2) at the scale `r`, with `r v` small: `w⁺(r + s)` is near the position `-1/2` in the
chart at `r` -/
lemma near_half (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ r : ℕ,
        K₀ * X.U ≤ r → ∀ s ∈ Icc (r : ℝ) (r + 1),
      ∀ v : ℂ, ‖r * v‖ ≤ 1 / 200 → X.e r v ≠ 0 ∧ X.lhs true r s v ∈ ball (-1 / 2 : ℂ) (1 / 200) :=
          by
  have hpi := Real.pi_gt_three
  set K : Set (ℝ × ℂ) := Icc 1 (5 / 4) ×ˢ closedBall 0 (1 / 200) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKn : ∀ t ∈ K, ‖t.2‖ ≤ 1 / 200 := fun t ht => by simpa using ht.2
  have hKD : K ⊆ Dm := fun t ht => by
    refine ⟨by linarith [ht.1.1], ?_⟩
    have h2 : max 1 t.1 ≤ 5 / 4 := max_le (by norm_num) ht.1.2
    calc ‖t.2‖ * max 1 t.1 ≤ 1 / 200 * (5 / 4) := mul_le_mul (hKn t
      ht) h2 (by positivity) (by positivity)
      _ < 2 * π := by linarith
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_10 hC hS hE hKc hKD (δ := 1 / 1000) (by norm_num)
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous
      ((rhs_cont true).mono hKD)) (1 / 1000) (by norm_num)
  refine ⟨k₀, max K₀ (4 + 2 / η), hK₀.trans (le_max_left _ _), fun X hX hk r hr s hs v hv => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have j1 : K₀ * X.U ≤ r := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0.le).trans hr
  have j2 : 4 + 2 / η ≤ r := by
    have h1 := le_max_right K₀ (4 + 2 / η)
    have h2 : 0 < 4 + 2 / η := by positivity
    nlinarith
  have hη' : 0 < 2 / η := by positivity
  have j3 : 2 / η ≤ r := by linarith
  rw [div_le_iff₀ hη] at j3
  have hr0 : (0 : ℝ) < r := by linarith
  have hmem : (s / r, (r : ℂ) * v) ∈ K := ⟨⟨by rw [le_div_iff₀ hr0]; linarith [hs.1],
      by rw [div_le_iff₀ hr0]; linarith [hs.2]⟩, by simpa using hv⟩
  obtain ⟨-, -, g3, g4, -⟩ := H X hX hk r j1 true s v hmem
  have g5 := h2 _ hmem (1, (r : ℂ) * v) ⟨⟨le_rfl, by norm_num⟩, hmem.2⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change |s / r - 1| < η
    rw [abs_of_nonneg (by linarith [hmem.1.1]), sub_lt_iff_lt_add, div_lt_iff₀ hr0]; nlinarith
        [hs.2])
  rw [dist_eq_norm] at g5
  simp only at g5
  have g6 : ‖rhs true 1 ((r : ℂ) * v) - (-1 / 2)‖ ≤ 1 / 1000 := by
    have e : rhs true 1 ((r : ℂ) * v) - (-1 / 2) = 1 / (2 * π * I) * (r * v) := by
      rw [rhs_one true (hv.trans_lt (by linarith)), pm, ite_eq_left rfl]
      have := I_ne_zero
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; ring
    rw [e, norm_mul, norm_tpi, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨g3, ?_⟩
  rw [mem_ball_iff_norm]
  have := norm_add₃_le (a := X.lhs true r s v - rhs true (s / r) (r * v)) (b := rhs true (s / r)
      (r * v) - rhs true 1 (r * v))
    (c := rhs true 1 ((r : ℂ) * v) - (-1 / 2))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at this
  linarith

/-- `u_j = w⁺(d - j)` for all later visits -/
lemma u_later {X : Full C Λ} {b : Bool} {v : ℂ} {d : ℝ} (hv : ‖v‖ < rad Λ) (hG : X.G v 0 = (2 : ℝ)
    ^ (-(X.n * d))) {J : ℕ} (hJ : 1 ≤ J)
    (h : X.u J v = X.w b v (d - J)) {j : ℕ} (hj : J ≤ j) : X.u j v = X.w b v (d - j) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hJ.trans hj
    rw [u_step, ih, X.w_step b hv]
    · congr 1; push_cast; ring
    · rw [hG]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)

lemma norm_three {a b t : ℂ} {x y z : ℝ} (h1 : ‖a - t‖ ≤ x) (h2 : ‖a - b‖ ≤ y) (h3 : ‖b‖ ≤ z)
    : ‖t‖ ≤ x + y + z := by
  have h4 := norm_sub_le ((a - b) + b) (a - t)
  have h5 := norm_add_le (a - b) b
  rw [show (a - b) + b - (a - t) = t by ring] at h4
  linarith

lemma norm_shift {T : ℂ} {Q d : ℝ} (h : |Q - d| ≤ 1) : ‖T - d‖ ≤ ‖T - Q‖ + 1 := by
  have h2 := norm_add_le (T - Q) ((Q - d : ℝ) : ℂ)
  rw [show T - Q + ((Q - d : ℝ) : ℂ) = T - d by push_cast; ring, norm_real, Real.norm_eq_abs] at h2
  linarith

/-- the outgoing coordinate changes by `O(1)` along the descent (the end of the proof of 17.13) -/
lemma descent {c : Passage.Comp} {v : ℂ} {P : ℕ → ℂ} {r₀ l : ℕ} {C₆ : ℝ} (hC₆ : 0 < C₆)
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
      DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
      ‖Passage.segInt (Passage.om F) x₀ (F x₀) - 1‖ ≤ C₆ * η ^ 2)
    (hr₀ : 2 ≤ r₀) (hr₀' : 2000 * Passage.C0 ≤ r₀) (hE : ∀ r, r₀ ≤ r → r ≤ l → Passage.Est c r v
        (1 / 400))
    (hP : ∀ r, r₀ ≤ r → r ≤ l → ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), P r = c.ch r v x)
    (hF : ∀ r, r₀ ≤ r → r + 1 ≤ l → c.F v (P (r + 1)) = P r) {r : ℕ} (hr : r₀ ≤ r) (hrl : r ≤ l) :
    ‖c.b r v (P r) - c.b r₀ v (P r₀)‖ ≤ 128 * C₆ * Passage.C0 ^ 2 * (1 / (r₀ - 1) - 1 / (r - 1))
        := by
  have hC0 := Passage.C0_pos
  have hr₀2 : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have ih := ih (by omega)
    have hr2 : (r₀ : ℝ) ≤ r := by exact_mod_cast hr
    obtain ⟨x, hx, hPx⟩ := hP (r + 1) (by omega) hrl
    have h1 := ((hE r hr (by omega)).step_out h6 (by linarith) (by linarith) hx).2
    rw [Passage.Comp.bx, ← hPx, hF r hr hrl] at h1
    have h2 := Passage.tele (C := 128 * C₆ * Passage.C0 ^ 2) (by positivity) (show (1 : ℝ)
        < r by linarith)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c.b (r + 1) v (P (r + 1))) (c.b r v (P r))
        (c.b r₀ v (P r₀))
    rw [norm_sub_rev (c.b (r + 1) v (P (r + 1))) (c.b r v (P r))] at h3
    push_cast
    rw [add_sub_cancel_right]
    have h4 := h3.trans (add_le_add (h1.trans h2) ih)
    refine h4.trans (le_of_eq ?_)
    generalize 128 * C₆ * Passage.C0 ^ 2 = C'
    ring

/-- the outgoing coordinate is `O(r)` in the chart at `r` -/
lemma b_le {c : Passage.Comp} {v : ℂ} {r : ℕ} (hr : 0 < r) (h : Passage.Est c r v (1 / 400))
    (hv : ‖r * v‖ ≤ 2 * Passage.cw) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 200)) :
    ‖c.b r v (c.ch r v x)‖ ≤ (Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 4) * r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [mem_ball_iff_norm] at hx
  have h1 := h.Ax_est (Passage.mem_half (x := x) (by linarith))
  have h2 : ‖Passage.E x‖ ≤ 1 + Real.exp (2 * π) := by
    rw [Passage.E]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))
    have h3 := norm_le_norm_add_norm_sub' x (-1 / 2)
    have h4 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    have h5 : ‖x‖ ≤ 1 := by linarith
    have h6 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_neg, norm_mul, h6]
    exact mul_le_of_le_one_right (by positivity) h5
  have h3 : ‖-c.Ax r v x / r‖ ≤ Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 2 := by
    have h4 := norm_le_norm_add_norm_sub' (-c.Ax r v x / r) (Passage.E x)
    have h5 := mul_le_mul_of_nonneg_left hv Passage.C2_pos.le
    linarith
  rw [norm_div, norm_natCast, div_le_iff₀ hr0] at h3
  have h4 : c.b r v (c.ch r v x) = -c.Ax r v x - 2 * r := rfl
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have : ‖(2 * r : ℂ)‖ = 2 * r := by simp
  rw [this]; linarith
private lemma parameter_norm_times_depth_le {T v : ℂ} {d c ε : ℝ}
    (hd : 0 < d) (hc : c ≤ 1 / 400) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hT : ‖T - d‖ ≤ c * ε / 8 * d) (hnorm : ‖T‖ * ‖v‖ = 2 * π) :
    ‖v‖ * d ≤ 13 := by
  have htriangle := norm_sub_norm_le (d : ℂ) (d - T)
  rw [sub_sub_cancel, norm_real, Real.norm_of_nonneg hd.le, norm_sub_rev] at htriangle
  have hsmall : c * ε ≤ (1 / 400 : ℝ) := by
    calc c * ε ≤ (1 / 400 : ℝ) * ε := mul_le_mul_of_nonneg_right hc hε
      _ ≤ 1 / 400 := mul_le_of_le_one_right (by norm_num) hε₁
  have herror : c * ε / 8 * d ≤ d / 100 := by
    have hcoefficient : c * ε / 8 ≤ 1 / 100 := by linarith only [hsmall]
    simpa only [div_mul_eq_mul_div, one_mul] using
      mul_le_mul_of_nonneg_right hcoefficient hd.le
  have hlower : 99 / 100 * d ≤ ‖T‖ := by linarith only [htriangle, hT, herror]
  have hproduct := mul_le_mul_of_nonneg_right hlower (norm_nonneg v)
  rw [hnorm] at hproduct
  linarith only [hproduct, Real.pi_lt_d2, mul_comm ‖v‖ d]

private lemma displacement_bound_of_rounded_depth {T : ℂ} {Q d U a b c : ℝ}
    (hround : |Q - d| ≤ 1) (hU : 1 ≤ U) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hbound : ‖T - Q‖ ≤ a + b * U) :
    ‖T - d‖ ≤ (c + (a + b + 1)) * U := by
  have hscale : a + 1 ≤ (a + 1) * U :=
    le_mul_of_one_le_right (by linarith only [ha]) hU
  have hmargin : 0 ≤ c * U := mul_nonneg hc (zero_le_one.trans hU)
  linarith only [norm_shift (T := T) hround, hbound, hscale, hmargin]

/-- **Proposition 17.13**, the arc `c⁺`. The constant is chosen before the component. -/
theorem displacement (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ, Cθ * X.U ≤ d →
      ‖2 * π * I / X.vp true d - d‖ ≤ Cθ * X.U := by
  have H := phyp (C := C) (Λ := Λ) hC hS
  obtain ⟨c₂, C₉, l₀, k₁, hc₂, hc₂', hC₉, h9⟩ := Passage.prop_16_9 H
  obtain ⟨C₆, hC₆, h6⟩ := Passage.lemma_16_6
  obtain ⟨k₂, J₁, hJ₁, hest⟩ := Passage.exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨k₃, K₃, hK₃, h10⟩ := near_half hC hS hE
  obtain ⟨k₅, K₅, hK₅, h11⟩ := prop_17_11_ab hC hS hE (δ := 1) one_pos
  have hcw := Passage.cw_pos
  have hC0 := Passage.C0_pos
  have hC2 := Passage.C2_pos
  set ε := min (c₂ / 4) (min (Passage.cw / 10) (1 / 2600)) with hε
  have hε0 : 0 < ε := by positivity
  have ε1 : ε ≤ c₂ / 4 := min_le_left _ _
  have ε2 : ε ≤ Passage.cw / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ 1 / 2600 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k₄, K₄, hK₄, h12⟩ := T_near hC hS hE (δ := c₂ * ε / 8) (by positivity)
  set K := K₃ + (2000 * Passage.C0 + J₁ + 2) with hK
  have hJ₁0 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hl₀0 : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg _
  have hK0 : 1 ≤ K := by simp only [hK]; linarith
  set M := Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 4 with hM
  have hM0 : 0 < M := by positivity
  set C' := 128 * C₆ * Passage.C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by positivity
  set A := (2 * K + 1) / ε + (l₀ + 1) / ε + 4 / (c₂ * ε) with hA
  have a1 : 0 < (2 * K + 1) / ε := by positivity
  have a2 : 0 < (l₀ + 1) / ε := by positivity
  have a3 : 0 < 4 / (c₂ * ε) := by positivity
  have hA0 : 0 < A := by positivity
  clear_value C' M K A ε
  refine ⟨max (max k₁ k₂) (max k₃ (max k₄ k₅)), K₄ + K₅ + A + 4 + (C₉ + C' + M * (2 * K) + 1), by
    have : 0 < M * (2 * K) := by positivity
    linarith,
    fun X hX hk d hd => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hMK : 0 < M * (2 * K) := by positivity
  have dm : ∀ t : ℝ, 0 ≤ t → t ≤ K₄ + K₅ + A + 4 + (C₉ + C' + M * (2 * K) + 1) → t * X.U ≤ d ∧ t ≤
      d := fun t ht0 ht => by
    have := (mul_le_mul_of_nonneg_right ht hU0.le).trans hd
    exact ⟨this, by nlinarith⟩
  have d4 : 4 ≤ d := (dm 4 (by norm_num) (by linarith)).2
  have hd0 : 0 < d := by linarith
  obtain ⟨hv0, hT⟩ := h12 X hX hk.2.2.1 d (dm K₄ (by linarith) (by linarith)).1 true
  obtain ⟨-, -, hvr, -, huJ, -, hG⟩ := h11 X hX hk.2.2.2 d (dm K₅ (by linarith) (by linarith)).1
      true _ rfl
  set v := X.vp true d
  simp only [ite_true] at hT
  set T := 2 * π * I / v with hTd
  have hvd : ‖v‖ * d ≤ 13 := by
    have hnorm : ‖T‖ * ‖v‖ = 2 * π := by
      rw [← norm_mul, hTd, div_mul_cancel₀ _ hv0]
      simp [abs_of_pos Real.pi_pos]
    exact parameter_norm_times_depth_le hd0 (by linarith only [hc₂']) hε0.le
      (by linarith only [ε3]) hT hnorm
  -- the integers
  set Q := ⌊d⌋₊
  have q1 : (Q : ℝ) ≤ d := Nat.floor_le hd0.le
  have q2 : d < Q + 1 := Nat.lt_floor_add_one _
  set l := ⌊ε * d⌋₊
  have l1 : (l : ℝ) ≤ ε * d := Nat.floor_le (by positivity)
  have l2 : ε * d < l + 1 := Nat.lt_floor_add_one _
  set r₀ := ⌈K * X.U⌉₊
  have r1 : K * X.U ≤ r₀ := Nat.le_ceil _
  have r2 : (r₀ : ℝ) < K * X.U + 1 := Nat.ceil_lt_add_one (by positivity)
  have r3 : (r₀ : ℝ) ≤ 2 * K * X.U := by
    have hKU : 1 ≤ K * X.U := one_le_mul_of_one_le_of_one_le hK0 hU
    linarith only [r2, hKU]
  have b1 : (2 * K + 1) * X.U ≤ ε * d := by
    have := (dm ((2 * K + 1) / ε) a1.le (by linarith)).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hε0] at this; linarith
  have b2 : l₀ + 1 ≤ ε * d := by
    have := (dm ((l₀ + 1) / ε) a2.le (by linarith)).2
    rw [div_le_iff₀ hε0] at this; linarith
  have b3 : 4 ≤ c₂ * (ε * d) := by
    have := (dm (4 / (c₂ * ε)) a3.le (by linarith)).2
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hr₀l : r₀ ≤ l := by
    have hb : 2 * K * X.U ≤ (2 * K + 1) * X.U :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hU)
    exact Nat.lt_succ_iff.1 (by exact_mod_cast ((r3.trans (hb.trans b1)).trans_lt l2))
  have hl₀l : l₀ ≤ l := by
    have : (l₀ : ℝ) < l + 1 := by linarith only [b2, l2]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hKU : K ≤ r₀ := (le_mul_of_one_le_right (zero_le_one.trans hK0) hU).trans r1
  have hr₀J : J₁ ≤ r₀ := by
    have : (J₁ : ℝ) ≤ r₀ := by simp only [hK] at hKU; linarith
    exact_mod_cast this
  have hr₀2 : 2 ≤ r₀ := by
    have : (2 : ℝ) ≤ r₀ := by simp only [hK] at hKU; linarith
    exact_mod_cast this
  have hr₀C : 2000 * Passage.C0 ≤ r₀ := by simp only [hK] at hKU; linarith
  have hld : (l : ℝ) ≤ d / 2600 :=
    l1.trans (by
      calc ε * d ≤ (1 / 2600) * d := mul_le_mul_of_nonneg_right ε3 hd0.le
        _ = d / 2600 := by ring)
  have hlQ : 2 * l ≤ Q := by
    have : (2 * l : ℝ) < Q + 1 := by linarith only [hld, q2, hd0]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  -- small `r v`
  have hrv : ∀ r : ℕ, r ≤ l → ‖(r : ℂ) * v‖ ≤ 2 * Passage.cw ∧ ‖(r : ℂ) * v‖ ≤ 1 / 200 :=
      fun r hr => by
    have h1 : (r : ℝ) ≤ l := by exact_mod_cast hr
    have h2 : ‖(r : ℂ) * v‖ ≤ 13 * ε := by
      rw [norm_mul, Complex.norm_natCast]
      calc (r : ℝ) * ‖v‖ ≤ ε * d * ‖v‖ := mul_le_mul_of_nonneg_right (h1.trans l1) (norm_nonneg _)
        _ = ε * (‖v‖ * d) := by ring
        _ ≤ ε * 13 := mul_le_mul_of_nonneg_left hvd hε0.le
        _ = _ := by ring
    constructor <;> linarith
  -- the visits
  have hJ1 : 1 ≤ ⌊d / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hP : ∀ r : ℕ, r ≤ l → X.u (Q - r) v = X.w true v (r + (d - Q)) := fun r hr => by
    have h1 : r ≤ Q := by omega
    have h2 : (r : ℝ) ≤ l := by exact_mod_cast hr
    have h3 : ⌊d / 2⌋₊ ≤ Q - r := by
      have h4 : (⌊d / 2⌋₊ : ℝ) ≤ d / 2 := Nat.floor_le (by linarith)
      have h5 : ((⌊d / 2⌋₊ + r : ℕ) : ℝ) < Q + 1 := by push_cast; linarith
      have h6 : ⌊d / 2⌋₊ + r ≤ Q := Nat.lt_succ_iff.1 (by exact_mod_cast h5)
      omega
    rw [u_later hvr hG hJ1 huJ h3]; congr 1; push_cast [Nat.cast_sub h1]; ring
  have hEr : ∀ r, r₀ ≤ r → r ≤ l → Passage.Est (cp X.Y) r v (1 / 400) := fun r h1 h2 =>
    (hest X.Y hk.1.2 r (hr₀J.trans h1) v (hrv r h2).1).2
  have hPr : ∀ r, r₀ ≤ r → r ≤ l → ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), X.u (Q - r) v =
      (cp X.Y).ch r v x := fun r h1 h2 => by
    have h3 : K₃ * X.U ≤ r := by
      have h4 : (r₀ : ℝ) ≤ r := by exact_mod_cast h1
      have h5 : K₃ * X.U ≤ K * X.U := mul_le_mul_of_nonneg_right (by simp only [hK]; linarith)
          hU0.le
      linarith
    obtain ⟨g1, g2⟩ := h10 X hX hk.2.1 r h3 (r + (d - Q)) ⟨by linarith, by linarith⟩ v (hrv r h2).2
    refine ⟨_, g2, ?_⟩
    rw [hP r h2, lhs, Passage.Comp.ch]
    change _ = X.u r v + X.e r v * _
    rw [mul_div_cancel₀ _ g1]; ring
  have hFr : ∀ r, r₀ ≤ r → r + 1 ≤ l → (cp X.Y).F v (X.u (Q - (r + 1)) v) = X.u (Q - r) v :=
      fun r h1 h2 => by
    rw [show Q - r = (Q - (r + 1)) + 1 by omega, u_step]; rfl
  have hdes := descent hC₆ h6 hr₀2 hr₀C hEr hPr hFr hr₀l le_rfl
  rw [← hC'] at hdes
  obtain ⟨x₀, hx₀, hx₀'⟩ := hPr r₀ le_rfl hr₀l
  have hbr := b_le (by omega) (hEr r₀ le_rfl hr₀l) (hrv r₀ hr₀l).1 hx₀
  rw [← hx₀', ← hM] at hbr
  -- the passage
  have hl0 : (0 : ℝ) < l := by have : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀2
                               have : (r₀ : ℝ) ≤ l := by exact_mod_cast hr₀l
                               linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  have hτ : ‖T - Q‖ ≤ c₂ * l := by
    have h1 : ‖((d - Q : ℝ) : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor
        <;> linarith
    have h2 := norm_add_le (T - d) ((d - Q : ℝ) : ℂ)
    rw [show T - d + ((d - Q : ℝ) : ℂ) = T - Q by push_cast; ring] at h2
    have h3 := mul_le_mul_of_nonneg_left l2.le hc₂.le
    linarith
  have hlQ' : (l : ℝ) ≤ c₂ * Q := by
    have h3 := mul_le_mul_of_nonneg_right ε1 hd0.le
    have h4 : c₂ * d ≤ c₂ * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) hc₂.le
    have h5 : 0 ≤ c₂ * (Q : ℝ) := by positivity
    linarith
  obtain ⟨ha, -⟩ := h9 X.Y hk.1.1 Q l l hl₀l le_rfl hlQ' v (T - Q) (by rw [add_sub_cancel]) hτ
  obtain ⟨x, ⟨⟨hx1, hx2⟩, -, hx3⟩, -⟩ := ha 0 (by rw [norm_zero]; positivity) (by rwa [sub_zero])
  have hx0 : x = 0 := by
    refine (hEr l hr₀l le_rfl).Ax_inj hl0 (hrv l le_rfl).1 (ball_subset_ball (by norm_num) hx1)
        (mem_ball_self (by norm_num)) ?_
    rw [Passage.Est.Ax_zero]; exact hx2
  have hit : ((cp X.Y).F v)^[Q - l - l] ((cp X.Y).ch l v x) = X.u (Q - l) v := by
    rw [hx0, Passage.Est.ch_zero, Passage.Comp.u, ← Function.iterate_add_apply]
    have : Q - l - l + l = Q - l := by omega
    rw [this]; rfl
  rw [hit, sub_zero] at hx3
  -- together
  have t1 : C₉ / l ≤ C₉ := div_le_self hC₉.le hl1
  have t2 : C' * (1 / ((r₀ : ℝ) - 1) - 1 / (l - 1)) ≤ C' := by
    have h1 : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀2
    have h2 : (r₀ : ℝ) ≤ l := by exact_mod_cast hr₀l
    have h3 : 1 / ((r₀ : ℝ) - 1) ≤ 1 := by
      exact (div_le_one (by linarith only [h1])).2 (by linarith only [h1])
    have h4 : 0 ≤ 1 / ((l : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h1, h2])
    exact mul_le_of_le_one_right hC'0.le (by linarith only [h3, h4])
  have t3 : M * r₀ ≤ M * (2 * K) * X.U := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left r3 hM0.le
  have t4 : ‖T - Q‖ ≤ C₉ + C' + M * (2 * K) * X.U := by
    have h1 := norm_three hx3 hdes hbr
    linarith only [h1, t1, t2, t3]
  have hdiff : |(Q : ℝ) - d| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [q2], by linarith only [q1]⟩
  exact displacement_bound_of_rounded_depth (a := C₉ + C') (b := M * (2 * K))
    (c := K₄ + K₅ + A + 4) hdiff hU (by positivity)
    (by linarith only [hK₄, hK₅, hA0]) t4

/-- **Proposition 17.13.** For `k ≥ k_ϑ`, `d ≥ C_ϑ U`, the point `c⁺(d)`, which is the point of
depth `nd` on the ray of angle `ϑ₀`, has
`|T - d| ≤ C_ϑ U`, `T = 2πi/log μ`. On the ray of angle `ϑ₁` the point `c⁻(d)` has `T = -d(1 +
o(1))`: for every `δ > 0`,
`|T + d| ≤ δ d` from cutoffs on. -/
theorem prop_17_13 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    (∃ (k₀ : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ)
        (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a → ∀ d : ℝ, Cθ * X.U ≤ d →
        X.cpt true d = rayPt Φ X.n ϑ₀ d ∧ ‖2 * π * I / X.vp true d - d‖ ≤ Cθ * X.U) ∧
    ∀ δ > 0, ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ)
        (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a → ∀ d : ℝ, K₀ * X.U ≤ d →
        X.cpt false d = rayPt Φ X.n ϑ₁ d ∧ ‖2 * π * I / X.vp false d + d‖ ≤ δ * d := by
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hC hS hE
  constructor
  · obtain ⟨k₂, K₂, hK₂, h2⟩ := displacement hC hS hE
    refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ ϑ₀ ϑ₁ a P Wa d hd =>
        ?_⟩
    have hU : 0 ≤ X.U := by linarith [X.one_le]
    have m1 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU
    have m2 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU
    exact ⟨((h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).1 d (m1.trans hd)).1,
      (h2 X hX ((le_max_right _ _).trans hk) d (m2.trans hd)).trans m2⟩
  · intro δ hδ
    obtain ⟨k₂, K₂, hK₂, h2⟩ := T_near hC hS hE hδ
    refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ ϑ₀ ϑ₁ a P Wa d hd =>
        ?_⟩
    have hU : 0 ≤ X.U := by linarith [X.one_le]
    have m1 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU
    have m2 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU
    refine ⟨((h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).1 d (m1.trans hd)).2, ?_⟩
    have := (h2 X hX ((le_max_right _ _).trans hk) d (m2.trans hd) false).2
    simpa using this

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (ell)
open MLC.Crossing (rayG rayPt ExtMap IsGreen wake cut coord)

/-- What the proof of Lemma 17.14 uses of the chart `ψ_H` near the root, with the size `s = s_H`.
The constants `C₂`, `C₀`, `R_T` do not
depend on the component. -/
structure Lem2 {C Λ : ℝ} (X : Full C Λ) (s C₂ C₀ RT : ℝ) : Prop where
  pos : 0 < s
  /-- NEW [Jas26b, Lemma 2.2(a)] -/
  lower : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), s / C₂ ≤ ‖deriv X.Y.ψ μ‖
  /-- NEW [Jas26b, Lemma 2.2(a)] -/
  upper : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), ‖deriv X.Y.ψ μ‖ ≤ C₂ * s
  /-- NEW [Jas26b, Lemma 2.3(b)], second half: `Im T > C₀` lies in the parent component, so in `M`
  -/
  up : ∀ T : ℂ, RT < ‖T‖ → C₀ < T.im → coord X.Y.ψ T ∈ M

lemma koebe' : Chart.Koebe := fun _ hf hi _ hz => ⟨Koebe.growth hf hi hz, Koebe.distortion hf hi hz⟩

/-- Koebe's theorems for the inverse Böttcher coordinate of the parameter plane: at angular
distance `t` from the point `c₀` of potential
`G₀`, with `2πt ≤ G₀/2`, the distance to `c₀` is at most `16 (2πt/G₀) dist(c₀, M)`. -/
lemma koebe_ray {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) {G₀ : ℝ} (hG : 0 < G₀) (hG1 : G₀ ≤ 1) {x₀ x : ℝ}
    (hx : 2 * π * |x - x₀| ≤ G₀ / 2)
    {m : ℂ} (hm : m ∈ M) : ‖rayG Φ x G₀ - rayG Φ x₀ G₀‖ ≤ 16 * (2 * π * |x - x₀| / G₀)
        * ‖m - rayG Φ x₀ G₀‖ := by
  have hpi := Real.pi_gt_three
  set L₀ : ℂ := G₀ + 2 * π * I * x₀ with hL₀
  have hre : ∀ w ∈ ball L₀ G₀, 0 < w.re := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := abs_lt.1 ((abs_re_le_norm (w - L₀)).trans_lt hw)
    have h2 : L₀.re = G₀ := by simp [hL₀]
    rw [sub_re, h2] at h1; linarith [h1.1]
  have h1w : ∀ w ∈ ball L₀ G₀, 1 < ‖exp w‖ := fun w hw => by
    rw [norm_exp, Real.one_lt_exp_iff]
    exact hre w hw
  set f : ℂ → ℂ := fun w => Φ (exp w) with hf
  have hfd : DifferentiableOn ℂ f (ball L₀ G₀) := fun w hw =>
    (DifferentiableAt.comp (g := Φ) w (hΦ.diff.differentiableAt ((isOpen_lt continuous_const
        continuous_norm).mem_nhds (h1w w hw)))
      differentiableAt_exp).differentiableWithinAt
  have hfi : InjOn f (ball L₀ G₀) := fun w hw w' hw' h => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hΦ.inj (h1w w hw) (h1w w' hw') h)
    rw [mem_ball_iff_norm] at hw hw'
    have h2 : ‖w - w'‖ < 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub w L₀ w'
      rw [norm_sub_rev L₀] at this; linarith
    have h3 : w - w' = ((k * (2 * π) : ℝ) : ℂ) * I := by rw [hk]; push_cast; ring
    rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by
        positivity : 0 < 2 * π)] at h2
    have h4 : |(k : ℝ)| < 1 := by by_contra! h; nlinarith
    have h5 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 this
    rw [hk, h5]; simp
  have hf0 : f L₀ = rayG Φ x₀ G₀ := rfl
  -- the quarter theorem
  have hq := koebe'.quarter hG hfd hfi
  have h2 : G₀ * ‖deriv f L₀‖ / 4 ≤ ‖m - f L₀‖ := by
    by_contra! h
    obtain ⟨w, hw, hwm⟩ := hq (mem_ball_iff_norm.2 h)
    have h3 : f w ∈ M ᶜ := by rw [← hΦ.image]; exact mem_image_of_mem _ (h1w w hw)
    exact h3 (hwm ▸ hm)
  -- growth
  have hGc : (G₀ : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  set z : ℂ := 2 * π * I * (x - x₀) / G₀ with hz
  have hzn : ‖z‖ = 2 * π * |x - x₀| / G₀ := by
    rw [hz, norm_div, norm_real, Real.norm_of_nonneg hG.le, norm_mul, ← ofReal_sub, norm_real,
        Real.norm_eq_abs]
    congr 2; simp [abs_of_pos Real.pi_pos]
  have hz2 : ‖z‖ ≤ 1 / 2 := by rw [hzn, div_le_iff₀ hG]; linarith
  have h3 := (koebe' _ (Chart.scale_diff hG hfd) (Chart.scale_inj hG hfi) z (by linarith)).1
  rw [Chart.scale_deriv hG hfd (mem_ball_self one_pos)] at h3
  simp only [mul_zero, add_zero, norm_mul, norm_real, Real.norm_of_nonneg hG.le] at h3
  have e1 : f (L₀ + G₀ * z) = rayG Φ x G₀ := by
    rw [hf, rayG]; simp only
    congr 2
    rw [hz, hL₀]; field_simp; ring
  rw [e1, hf0] at h3
  rw [hf0] at h2
  rw [← hzn]
  have h4 : 1 / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  refine h3.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h5 := norm_nonneg z
  have h6 : G₀ * ‖deriv f L₀‖ * ‖z‖ ≤ 4 * ‖m - rayG Φ x₀ G₀‖ * ‖z‖ := mul_le_mul_of_nonneg_right
      (by linarith) h5
  have h7 : 0 ≤ 16 * ‖z‖ * ‖m - rayG Φ x₀ G₀‖ := by positivity
  nlinarith

namespace Full
variable {C Λ : ℝ}

lemma vp_small (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ,
        K₀ * X.U ≤ d → ∀ b, ‖X.vp b d‖ < κ := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_11_ab hC hS hE (δ := 1) one_pos
  have h0 : 0 < (π + 1) / κ := by positivity
  refine ⟨k₀, K₀ + (2 + 2 * ((π + 1) / κ + 1)), by linarith, fun X hX hk d hd b => ?_⟩
  have hU := X.one_le
  have h1 : K₀ * X.U ≤ d := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hd
  have h2 : 2 + 2 * ((π + 1) / κ + 1) ≤ d := by nlinarith
  obtain ⟨-, -, -, h3, -⟩ := H X hX hk d h1 b _ rfl
  have h4 := Nat.lt_floor_add_one (d / 2)
  have h5 : (π + 1) / κ < ⌊d / 2⌋₊ := by linarith
  refine h3.trans_lt ?_
  rw [div_lt_iff₀ hκ] at h5
  rw [div_lt_iff₀ (by by_contra! h; nlinarith)]; linarith

/-- `ψ_H` near the root: `M` comes within `O(s |v|²)` of a parameter outside `M` -/
lemma near_M {X : Full C Λ} {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} {a : ℂ} (Wa : Wk X Φ ϑ₀ ϑ₁ a) {s C₂ C₀ RT : ℝ}
    (L : Lem2 X s C₂ C₀ RT) (hC₂ : 1 ≤ C₂)
    (hC₀ : 0 < C₀) {v : ℂ} (hv : ‖v‖ < rad Λ) (hv0 : v ≠ 0) (hRT : RT < ‖2 * π * I / v‖)
        (hv1 : C₀ * ‖v‖ ≤ 1) (hM : X.Y.ψ (exp v) ∉ M) :
    ∃ m ∈ M, ‖m - X.Y.ψ (exp v)‖ ≤ C₂ * s * (C₀ * ‖v‖ ^ 2) := by
  have hpi := Real.pi_gt_three
  have hvn := norm_pos_iff.2 hv0
  have hvr := hv.trans_le (min_le_left _ _)
  have e0 : 2 * π * I / (2 * π * I / v) = v := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  -- `Re v ≥ 0`
  have r0 : 0 ≤ v.re := by
    by_contra! h
    exact hM (Wa.sub (mem_image_of_mem _ (by rw
      [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact h)))
  have r1 : v.re ≤ C₀ * ‖v‖ ^ 2 / (2 * π) := by
    have h1 : (2 * π * I / v).im ≤ C₀ := by
      by_contra! h
      have := L.up _ hRT h
      rw [coord, e0] at this; exact hM this
    have h2 := Crossing.re_v (2 * π * I / v)
    have h3 : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
    rw [e0, h3] at h2
    rw [h2, div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 2 * π * ‖v‖ ^ 2 * (2 * π) := by positivity
    nlinarith
  have r2 : v.re ≤ 1 / 6 := by
    refine r1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the point of the circle
  set v₁ : ℂ := v.im * I with hv₁
  have n1 : ‖v₁‖ < rad Λ := by
    rw [hv₁, norm_mul, norm_I, mul_one, norm_real]; exact (abs_im_le_norm v).trans_lt hv
  have c1 : exp v₁ ∈ ball (1 : ℂ) (Real.exp Λ) := Visits.exp_mem n1
  have c0 : exp v ∈ ball (1 : ℂ) (Real.exp Λ) := Visits.exp_mem hv
  refine ⟨X.Y.ψ (exp v₁), ?_, ?_⟩
  · have h1 : ContinuousAt X.Y.ψ (exp v₁) := (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds
      c1)).continuousAt
    have h2 : Tendsto (fun t : ℝ => exp (-(t : ℂ) + v₁)) (𝓝[>] 0) (𝓝 (exp v₁)) := by
      have : Tendsto (fun t : ℝ => exp (-(t : ℂ) + v₁)) (𝓝 0) (𝓝 (exp (-((0 : ℝ) : ℂ) + v₁))) :=
        (by fun_prop : Continuous fun t : ℝ => exp (-(t : ℂ) + v₁)).tendsto 0
      rw [ofReal_zero, neg_zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine isClosed_M.mem_of_tendsto (h1.tendsto.comp h2) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine Wa.sub (mem_image_of_mem _ ?_)
    have ht : 0 < t := ht
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    have hre : v₁.re = 0 := by simp [hv₁]
    simp only [add_re, neg_re, ofReal_re, hre, add_zero, neg_lt_zero]
    exact ht
  · have h1 := (convex_ball (1 : ℂ) (Real.exp Λ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun μ hμ => X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds hμ)) L.upper c0 c1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by have := L.pos; positivity))
    have h2 : exp v₁ - exp v = -(exp v₁ * (exp (v.re : ℂ) - 1)) := by
      rw [mul_sub, ← exp_add, hv₁, add_comm, re_add_im]; ring
    have h3 : ‖exp v₁‖ = 1 := by rw [hv₁]; exact norm_exp_ofReal_mul_I _
    rw [h2, norm_neg, norm_mul, h3, one_mul]
    have h4 := norm_exp_sub_one_le (x := (v.re : ℂ))
      (by rw [norm_real, Real.norm_of_nonneg r0]; linarith)
    rw [norm_real, Real.norm_of_nonneg r0] at h4
    have h5 : C₀ * ‖v‖ ^ 2 / (2 * π) ≤ C₀ * ‖v‖ ^ 2 / 2 := by gcongr; linarith
    linarith

/-- the last step of the proof of 17.14: from a displacement of `c` to one of `T` -/
lemma move_T {X : Full C Λ} (hi : InjOn X.Y.ψ (ball 1 (Real.exp Λ))) {s C₂ C₀ RT : ℝ}
    (L : Lem2 X s C₂ C₀ RT) (hC₂ : 1 ≤ C₂) (hRT0 : 0 < RT)
    {v : ℂ} (hv0 : v ≠ 0) (hre : 0 ≤ v.re) (hRT : 2 * RT * ‖v‖ ≤ 1) {K : ℝ} (hK : 0 < K)
        (hKv : K * ‖v‖ ≤ 1 / 32)
    (hvΛ : ‖v‖ ≤ Real.exp Λ / 8) (hv1 : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {c : ℂ}
        (hc : ‖c - X.Y.ψ (exp v)‖ * (8 * C₂) ≤ K * ‖v‖ ^ 2 * t * s) :
    ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = c ∧ ‖T - 2 * π * I / v‖ ≤ 8 * π * K * t := by
  have hpi := Real.pi_gt_three
  have hvn := norm_pos_iff.2 hv0
  have hs := L.pos
  set ρ := K * ‖v‖ ^ 2 * t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ‖v‖ / 32 := by
    have h1 : K * ‖v‖ ^ 2 * t ≤ K * ‖v‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
    nlinarith
  have hsub : ball (exp v) ρ ⊆ ball 1 (Real.exp Λ) := by
    refine ball_subset_ball' ?_
    have := norm_exp_sub_one_le (x := v) hv1
    rw [dist_eq_norm]; linarith [Real.exp_pos Λ]
  have hmem := hsub (mem_ball_self hρ0)
  have hlow := L.lower _ hmem
  obtain ⟨μ, hμ, hμc⟩ := koebe'.quarter hρ0 (X.Y.ψ_diff.mono hsub) (hi.mono hsub)
      (show c ∈ _ from by
    rw [mem_ball_iff_norm, lt_div_iff₀ (by norm_num)]
    have h1 : ρ * s ≤ ρ * (C₂ * ‖deriv X.Y.ψ (exp v)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      rwa [div_le_iff₀ (by linarith), mul_comm] at hlow
    have h2 : 0 < ρ * s := by positivity
    have h3 : 0 < C₂ := by linarith
    refine lt_of_mul_lt_mul_right (a := C₂) ?_ h3.le
    nlinarith)
  -- the logarithm
  rw [mem_ball_iff_norm] at hμ
  have hev : 1 ≤ ‖exp v‖ := by rw [norm_exp, Real.one_le_exp_iff]; exact hre
  have hz : ‖μ / exp v - 1‖ ≤ ρ := by
    rw [div_sub_one (exp_ne_zero _), norm_div]
    exact (div_le_self (norm_nonneg _) hev).trans hμ.le
  have hz2 : ‖μ / exp v - 1‖ ≤ 1 / 2 := by linarith
  have hl := norm_log_one_add_half_le_self hz2
  rw [add_sub_cancel] at hl
  set l := log (μ / exp v)
  have hμ0 : μ / exp v ≠ 0 := fun h => by rw [h] at hz2; norm_num at hz2
  have hel : exp (v + l) = μ := by rw [exp_add, exp_log hμ0, mul_div_cancel₀ _ (exp_ne_zero _)]
  have hl2 : ‖l‖ ≤ 2 * ρ := by linarith
  have hw : ‖v‖ / 2 ≤ ‖v + l‖ := by
    have := norm_sub_le (v + l) l
    rw [add_sub_cancel_right] at this; linarith
  have hw' : ‖v + l‖ ≤ 2 * ‖v‖ := (norm_add_le _ _).trans (by linarith)
  have hw0 : v + l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have e0 : 2 * π * I / (2 * π * I / (v + l)) = v + l := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  refine ⟨2 * π * I / (v + l), ?_, by rw [coord, e0, hel, hμc], ?_⟩
  · rw [norm_div, hn2, lt_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hw' hRT0.le
    nlinarith
  · have e1 : 2 * π * I / (v + l) - 2 * π * I / v = -(2 * π * I) * l / ((v + l) * v) :=
      by field_simp; ring
    rw [e1, norm_div, norm_mul, norm_neg, hn2, norm_mul, div_le_iff₀ (by positivity)]
    have h1 : ‖v‖ / 2 * ‖v‖ ≤ ‖v + l‖ * ‖v‖ := mul_le_mul_of_nonneg_right hw hvn.le
    calc 2 * π * ‖l‖ ≤ 2 * π * (2 * ρ) := mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = 8 * π * K * t * (‖v‖ / 2 * ‖v‖) := by rw [hρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Full
end MLC.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParamRays

open MLC.Near (Cyc Schottky X₀)
open MLC.Near.Cyc (Vert Rays Entry HasGreen sJ)
open MLC.Visits (rad br uu ann)
open MLC.Passage (ell)
open MLC.Crossing (rayG rayPt ExtMap IsGreen wake cut coord)

namespace Full
variable {C Λ : ℝ}

/-- **Lemma 17.14 (the connector).** `n = X.n` is the period of `H`, `q` the number of Section 14,
`γ` the smaller of the two angles of
the parameter rays that land at the root of `S`; of `γ` only (14.1) is used (`Sib.gam_bounds`,
proved from the formula for `γ`). "For large
`p`" is: `k ≥ k₀` and `q ≥ K₀ U`, which holds for large `p` as `k ≥ q²`, `q → ∞` and `U = o(q)`.
`T₀` is the coordinate of `c₀`; every
point `c` of the arc of the equipotential of depth `n(q-4)` through the angles in `[ϑ₀, γ]` has a
coordinate `T` with
`|T - T₀| ≤ K₀ 2^{-3n}`. The constants depend on the class and on `C₂`, `C₀`, `R_T` only. -/
theorem lemma_17_14 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ
        → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a → ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K₀ * X.U ≤ q → ∀ γ :
          ℝ, ϑ₀ < γ →
      γ - ϑ₀ < (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
      ∃ T₀ : ℂ, RT < ‖T₀‖ ∧ coord X.Y.ψ T₀ = rayPt Φ X.n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ K₀ * X.U ∧
        ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n x (q - 4)
            ∧ ‖T - T₀‖ ≤ K₀ * (2 : ℝ) ^ (-(3 * X.n : ℝ)) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hr := Visits.rad_pos (Λ := Λ)
  set K := 128 * π * C₂ ^ 2 * C₀ with hK
  have hK0 : 0 < K := by positivity
  set κ := min (rad Λ) (min (1 / C₀) (min (1 / (2 * RT)) (min (1 / (32 * K)) (Real.exp Λ / 8))))
      with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨k₁, K₁, hK₁, h1⟩ := (prop_17_13 hC hS hE).1
  obtain ⟨k₂, K₂, hK₂, h2⟩ := vp_small hC hS hE hκ0
  have hKp : 0 < 8 * π * K := by positivity
  refine ⟨max k₁ k₂, K₁ + K₂ + 5 + 8 * π * K, by linarith, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q hq γ
      hγ hγ1 => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hKU : 0 ≤ 8 * π * K * X.U := by positivity
  have hq' : K₁ * X.U + K₂ * X.U + 5 ≤ q := by nlinarith
  have hK₁U : 0 ≤ K₁ * X.U := by positivity
  have hK₂U : 0 ≤ K₂ * X.U := by positivity
  obtain ⟨g1, g2⟩ := h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa (q - 4) (by linarith)
  have g3 := h2 X hX ((le_max_right _ _).trans hk) (q - 4) (by linarith) true
  set v := X.vp true ((q : ℝ) - 4) with hv
  simp only [hκ, lt_min_iff] at g3
  obtain ⟨v1, v2, v3, v4, v5⟩ := g3
  rw [lt_div_iff₀ hC₀] at v2
  rw [lt_div_iff₀ (by positivity)] at v3
  rw [lt_div_iff₀ (by positivity)] at v4
  have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  have hq1 : 1 ≤ (q : ℝ) - 4 := by linarith
  have hnq : 1 ≤ X.n * ((q : ℝ) - 4) := by nlinarith
  -- the potential
  set G₀ : ℝ := (2 : ℝ) ^ (1 - X.n * ((q : ℝ) - 4)) with hG₀
  have hG0 : 0 < G₀ := by positivity
  have hG1 : G₀ ≤ 1 := by rw [hG₀]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
      linarith)
  have hc0 : X.Y.ψ (exp v) = rayG Φ ϑ₀ G₀ := g1
  have hM : X.Y.ψ (exp v) ∉ M := by rw [hc0]; exact Crossing.rayG_notMem P.ext _ hG0
  have hv0 : v ≠ 0 := fun h => by
    rw [h, div_zero, zero_sub, norm_neg] at g2
    have : ‖(((q : ℝ) - 4 : ℝ) : ℂ)‖ = q - 4 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    rw [this] at g2; linarith
  have hvn := norm_pos_iff.2 hv0
  have hT0n : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
  have hT0 : RT < ‖2 * π * I / v‖ := by rw [hT0n, lt_div_iff₀ hvn]; nlinarith
  have e0 : 2 * π * I / (2 * π * I / v) = v := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  obtain ⟨m, hm, hmc⟩ := near_M Wa L hC₂ hC₀ v1 hv0 hT0 (by linarith) hM
  have hre : 0 ≤ v.re := by
    by_contra! h
    exact hM (Wa.sub (mem_image_of_mem _ (by rw
      [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact h)))
  set t : ℝ := (2 : ℝ) ^ (-(3 * X.n : ℝ)) with ht
  have ht0 : 0 < t := by positivity
  have ht8 : t ≤ 1 / 8 := by
    have : t ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hGt : 2 * (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ)) = t * G₀ := by
    have : (2 : ℝ) * 2 ^ (-(X.n * (q - 1) : ℝ)) = 2 ^ (1 : ℝ) * 2 ^ (-(X.n * (q - 1) : ℝ)) :=
        by rw [Real.rpow_one]
    rw [this, ht, hG₀, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  refine ⟨2 * π * I / v, hT0, by rw [coord, e0]; exact g1, ?_, fun x hx => ?_⟩
  · have h3 : ‖(((q : ℝ) - 4 : ℝ) : ℂ) - q‖ = 4 := by
      rw [show (((q : ℝ) - 4 : ℝ) : ℂ) - q = -4 by push_cast; ring]; norm_num
    have h4 := norm_sub_le_norm_sub_add_norm_sub (2 * π * I / v) (((q : ℝ) - 4 : ℝ) : ℂ) q
    rw [h3] at h4
    have h5 : K₁ * X.U + 4 ≤ (K₁ + K₂ + 5 + 8 * π * K) * X.U := by nlinarith
    linarith
  · have hx0 : |x - ϑ₀| ≤ (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ)) := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h3 : 2 * π * |x - ϑ₀| ≤ π * t * G₀ := by
      have := mul_le_mul_of_nonneg_left hx0 (by positivity : (0 : ℝ) ≤ 2 * π)
      calc _ ≤ _ := this
        _ = π * (2 * (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ))) := by ring
        _ = _ := by rw [hGt]; ring
    have h4 : π * t ≤ 1 / 2 := (mul_le_mul hpi4.le ht8 ht0.le (by norm_num)).trans (by norm_num)
    have h5 := koebe_ray P.ext hG0 hG1 (x₀ := ϑ₀) (x := x) (h3.trans (by
        linarith [mul_le_mul_of_nonneg_right h4 hG0.le])) hm
    have h6 : 2 * π * |x - ϑ₀| / G₀ ≤ π * t := by rw [div_le_iff₀ hG0]; exact h3
    rw [← hc0] at h5
    have h7 : ‖rayG Φ x G₀ - X.Y.ψ (exp v)‖ ≤ 16 * (π * t) * (C₂ * s * (C₀ * ‖v‖ ^ 2)) :=
      h5.trans (mul_le_mul (mul_le_mul_of_nonneg_left h6 (by norm_num)) hmc (norm_nonneg _)
          (by positivity))
    obtain ⟨T, t1, t2, t3⟩ := move_T P.inj L hC₂ hRT hv0 hre (by linarith) hK0 (by linarith) v5.le
      (v1.le.trans (min_le_left _ _)) ht0 (by linarith) (c := rayG Φ x G₀) (by
        have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ 8 * C₂)
        refine h8.trans (le_of_eq ?_)
        rw [hK]; ring)
    refine ⟨T, t1, t2, t3.trans (mul_le_mul_of_nonneg_right (by linarith) ht0.le)⟩

/-! ## Bridges: the forms in which the results are consumed -/

/-- **The fields `ray₀`, `ray₁`, `connector` of `Crossing.Inputs`** (`MLC/Crossing.lean`), from
17.13 and 17.14, with one constant `K₀`, which
may be replaced by any larger one. `ψ = ψ_H`, `n` the period, `U = 1 + log²(2p)`. -/
theorem crossing_fields (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤
        X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a →
      (∀ d : ℝ, K * X.U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₀ d ∧ ‖T - d‖ ≤ K *
          X.U) ∧
      (∀ d : ℝ, K * X.U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₁ d ∧ ‖T + d‖ ≤ d /
          2) ∧
      ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K * X.U ≤ q → ∀ γ : ℝ, ϑ₀ < γ → γ - ϑ₀ < (2 : ℝ)
          ^ (-(X.n * (q - 1) : ℝ)) →
        ∃ T₀ : ℂ, RT < ‖T₀‖ ∧ coord X.Y.ψ T₀ = rayPt Φ X.n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ K * X.U ∧
          ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n x (q - 4)
              ∧ ‖T - T₀‖ ≤ K * (2 : ℝ) ^ (-(3 * X.n : ℝ)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨k₁, K₁, hK₁, h1⟩ := (prop_17_13 hC hS hE).1
  obtain ⟨k₂, K₂, hK₂, h2⟩ := (prop_17_13 hC hS hE).2 (1 / 2) (by norm_num)
  obtain ⟨k₃, K₃, hK₃, h3⟩ := lemma_17_14 hC hS hE hC₂ hC₀ hRT
  obtain ⟨k₄, K₄, hK₄, h4⟩ := vp_small hC hS hE (κ := 1 / RT) (by positivity)
  refine ⟨max (max k₁ k₂) (max k₃ k₄), K₁ + K₂ + K₃ + K₄, by linarith, fun K hK X hX hk Φ ϑ₀ ϑ₁ a
      P Wa => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have mul : ∀ t, t ≤ K → t * X.U ≤ K * X.U := fun t ht => mul_le_mul_of_nonneg_right ht hU0.le
  have big : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 / RT → RT < ‖2 * π * I / v‖ ∧ 2 * π * I / (2 * π * I / v) =
      v := fun v hv h => by
    have hvn := norm_pos_iff.2 hv
    constructor
    · have : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
      rw [this, lt_div_iff₀ hvn]
      rw [lt_div_iff₀ hRT] at h
      nlinarith
    · have h1 := I_ne_zero
      have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun s L q hq γ hγ hγ1 => ?_⟩
  · obtain ⟨g1, g2⟩ := h1 X hX hk.1.1 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₁ (by linarith)).trans hd)
    have g3 := h4 X hX hk.2.2 d ((mul K₄ (by linarith)).trans hd) true
    have hv0 : X.vp true d ≠ 0 := fun h => by
      have h5 := (h2 X hX hk.1.2 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₂ (by linarith)).trans hd)).2
      have hd1 : (K₁ + K₂ + K₃ + K₄) * X.U ≤ d := (mul _ hK).trans hd
      have h6 : 0 < d := lt_of_lt_of_le (by positivity) hd1
      rw [h, div_zero, zero_sub, norm_neg, norm_real, Real.norm_of_nonneg h6.le] at g2
      nlinarith [mul_pos (by linarith : 0 < K₂ + K₃ + K₄) hU0]
    obtain ⟨b1, b2⟩ := big _ hv0 g3
    exact ⟨_, b1, by rw [coord, b2]; exact g1, g2.trans (mul K₁ (by linarith))⟩
  · obtain ⟨g1, g2⟩ := h2 X hX hk.1.2 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₂ (by linarith)).trans hd)
    have g3 := h4 X hX hk.2.2 d ((mul K₄ (by linarith)).trans hd) false
    have hv0 : X.vp false d ≠ 0 := fun h => by
      have hd1 : (K₁ + K₂ + K₃ + K₄) * X.U ≤ d := (mul _ hK).trans hd
      have h6 : 0 < d := lt_of_lt_of_le (by positivity) hd1
      rw [h, div_zero, zero_add, norm_real, Real.norm_of_nonneg h6.le] at g2
      linarith
    obtain ⟨b1, b2⟩ := big _ hv0 g3
    exact ⟨_, b1, by rw [coord, b2]; exact g1, by linarith⟩
  · obtain ⟨T₀, a1, a2, a3, a4⟩ := h3 X hX hk.2.1 Φ ϑ₀ ϑ₁ a P Wa s L q ((mul K₃ (by
      linarith)).trans hq) γ hγ hγ1
    refine ⟨T₀, a1, a2, a3.trans (mul K₃ (by linarith)), fun x hx => ?_⟩
    obtain ⟨T, b1, b2, b3⟩ := a4 x hx
    exact ⟨T, b1, b2, b3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- **The field `start` of `Chains.Ray`** (`MLC/Chains.lean`): the start `d = q - 4` of the ray of
angle `γ` has the coordinate `q + τ` with
`|τ| ≤ K₀ U`. (`Chains.At R_T q (coord ψ_H) c (q-4) τ` is the first two conjuncts, with `c d =
rayPt Φ n γ d`.) -/
theorem ray_start (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒)
    {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ
        → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a → ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K₀ * X.U ≤ q → ∀ γ :
          ℝ, ϑ₀ < γ →
      γ - ϑ₀ < (2 : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
      ∃ τ : ℂ, (RT < ‖(q : ℂ) + τ‖ ∧ rayPt Φ X.n γ (q - 4) = coord X.Y.ψ (q + τ))
          ∧ ‖τ‖ ≤ K₀ * X.U := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := lemma_17_14 hC hS hE hC₂ hC₀ hRT
  refine ⟨k₀, 2 * K₀, by linarith, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q hq γ hγ hγ1 => ?_⟩
  have hU := X.one_le
  have hKU : 0 ≤ K₀ * X.U := by positivity
  obtain ⟨T₀, -, -, h3, h4⟩ := H X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q (by linarith) γ hγ hγ1
  obtain ⟨T, h5, h6, h7⟩ := h4 γ ⟨hγ.le, le_rfl⟩
  have h8 : (2 : ℝ) ^ (-(3 * X.n : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
    have : (0 : ℝ) ≤ X.n := Nat.cast_nonneg _
    linarith)
  refine ⟨T - q, ⟨by rwa [add_sub_cancel], by rw [add_sub_cancel, h6]⟩, ?_⟩
  have h9 := norm_sub_le_norm_sub_add_norm_sub T T₀ q
  have h10 : K₀ * (2 : ℝ) ^ (-(3 * X.n : ℝ)) ≤ K₀ * X.U := mul_le_mul_of_nonneg_left (h8.trans hU)
      (by linarith)
  linarith

/-- **The field `tail` of `Chains.Ray`**: Proposition 17.11(b), (c) (with 17.12) applied to the
satellite component `S = X`, of period `nq`.
`γ` is the smaller angle of `S`; the point of depth `nd` on its ray is the one of depth
`(nq)(d/q)`. -/
theorem ray_tail (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (γ γ' : ℝ)
        (a : ℂ), Par X Φ γ γ' → Wk X Φ γ γ' a →
      ∀ n q : ℕ, X.n = n * q → 0 < q → ∀ d : ℝ, K₀ * X.U * q ≤ d →
        ∃ w : ℂ, ‖w‖ ≤ (π + 1 / 4) / ⌊d / q / 2⌋₊ ∧ rayPt Φ n γ d = X.Y.ψ (exp w) := by
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hC hS hE
  obtain ⟨k₂, K₂, hK₂, h2⟩ := prop_17_11_ab hC hS hE (δ := 1 / 4) (by norm_num)
  refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ γ γ' a P Wa n q hn hq d
      hd => ?_⟩
  have hU : 0 ≤ X.U := by linarith [X.one_le]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : max K₁ K₂ * X.U ≤ d / q := by rwa [le_div_iff₀ hq0]
  have m1 := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU).trans hd'
  have m2 := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU).trans hd'
  refine ⟨X.vp true (d / q), (h2 X hX ((le_max_right _ _).trans hk) _ m2 true _ rfl).2.2.2.1, ?_⟩
  have h3 := ((h1 X hX ((le_max_left _ _).trans hk) Φ γ γ' a P Wa).1 _ m1).1
  rw [← show X.cpt true (d / q) = X.Y.ψ (exp (X.vp true (d / q))) from rfl, h3, rayPt, rayPt, hn]
  congr 2
  push_cast; field_simp

/-- `SiblingPassage.posW` -/
noncomputable def posW (σ : ℝ) (a : ℂ) : ℂ := -(1 / 2) - 1 / (2 * π * I) * (Real.log σ + ell (-σ *
    a) - ell a)

/-- **The field `h1710` of `SiblingPassage.Fam`**: (17.2) for the point of depth `ns` on the
external ray of angle `2^{n-1}ϑ₀`, which is `w⁺`
by 17.12. -/
theorem h1710 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∀ K : Set (ℝ × ℂ), IsCompact K → K ⊆ {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π} → ∀ δ : ℝ,
        0 < δ →
    ∃ k₀ : ℕ, ∃ K₀ : ℝ, ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
        Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a →
      ∀ J : ℕ, K₀ * X.U ≤ J → ∀ (s : ℝ) (v : ℂ), (s / J, (J : ℂ) * v) ∈ K → X.G v 0 < (2 : ℝ)
          ^ (-(X.n * s)) ∧
        ‖(X.B v (dp (2 ^ (X.n - 1) * ϑ₀) (X.n * s)) - (cp X.Y).u J v) / (cp X.Y).e J v - posW (s /
            J) (J * v)‖ ≤ δ := by
  intro K hK hKD δ hδ
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hC hS hE
  obtain ⟨k₂, K₂, hK₂, h2⟩ := prop_17_10 hC hS hE hK hKD hδ
  refine ⟨max k₁ k₂, K₂, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa J hJ s v hv => ?_⟩
  obtain ⟨m, hm⟩ := (h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).2.1
  obtain ⟨g1, g2, -, g4, -⟩ := h2 X hX ((le_max_right _ _).trans hk) J hJ true s v hv
  refine ⟨g2, ?_⟩
  have e : X.B v (dp (2 ^ (X.n - 1) * ϑ₀) (X.n * s)) = X.w true v s :=
    (X.bot v g1).congr rfl g2 ⟨-m, by rw [hm]; push_cast; ring⟩
  rw [e]
  exact g4

end Full
end MLC.ParamRays

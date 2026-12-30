/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmLoop
public import LeanPool.MandelbrotLocalConnectivity.SiblingRays
public import LeanPool.MandelbrotLocalConnectivity.ParamRays
public import LeanPool.MandelbrotLocalConnectivity.Chains
public import LeanPool.MandelbrotLocalConnectivity.SiblingPassage

/-!
# Section 19 of [Jas26b]: the points at the angles of the sibling

The points `y_d(s)` of depth `n(d+s) - 1` on the external rays of angle `γ_d = Sib.gam n A B q d`,
for the actual components: `Sb X D Cc` is a
component `X : ParamRays.Full` with its coverings over the unit disk (`D`), the center with the
rays of Section 11 (`ArmLoop.Rays`), and the
angles of the sibling. The labels of its fields are in its docstring.

* `lemma_19_1`: Lemma 19.1. `Lim.lemma_19_2`: Lemma 19.2, along a filter (structure `Lim`).
  `lemma_19_3`: Lemma 19.3, with `ε = 1`.
* `fam`: the hypotheses `SibP.Fam` of `MLC/SiblingPassage.lean` hold for the records `Sb.toRec` of
  actual components.
* `h193`, `lemma_19_4`: Lemma 19.4 without the hypothesis `h193` of `SibP.lemma_19_4`.

Differences from the paper: at `s = -4` in Lemma 19.2 Koebe's theorem (`SibP.Bot.koebe_pt`)
replaces the hyperbolic density of `ℂ \ {0, 1}`; the
position on the real segment in Lemma 19.3 is computed in the chart of the edge `(w_{1-h}, w_1)`
itself, without the phases `0` and `1`.

Hypotheses: `Near.Schottky`, `Moving.Slodkowski`, `Cusp.Uniformization` (ACCEPTED, textbook);
`Near.Cyc.Entry` is Proposition 17.7, proved for
the actual components in `MLC/RecordWire.lean`; `InjDisks` as in `Near.Cyc.prop_17_7`.
-/

@[expose] public section

/-! ### part A -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ArmLoop MLC.Cusp MLC.Center MLC.LoopLength

/-! ## The center: the lifts of the rays at the angles `γ_d` -/

section
variable {C p : ℝ} (G : Rays C p)

/-- the inverse lift `I` halves the logarithm of the internal coordinate along the arm -/
lemma R_A (hU : Uniformization) {y : ℂ} (hy : y ∈ Hr) : G.D.R 1 (G.A y) = G.A (y / 2) :=
  by
  have hhalf : ∀ y ∈ Hr, y / 2 ∈ Hr := fun y hy =>
    by
    have : (y / 2).re = y.re / 2 := by
      rw [show y / 2 = ((1 / 2 : ℝ) : ℂ) * y by push_cast; ring, re_ofReal_mul]; ring
    rw [Hr, mem_ofPred_eq, this]; exact div_nonneg hy (by norm_num)
  obtain ⟨P, hPY⟩ := Rays.exists_Y G hU G.n
  have hc : ContinuousOn (fun y => G.D.R 1 (G.A y)) Hr :=
    (Rays.R_cont (G := G) 1).comp G.A_cont fun y hy => mem_ball1.2 (G.A_lt hy)
  have hlt : ∀ y ∈ Hr, ‖G.D.R 1 (G.A y)‖ < 1 := fun y hy => Rays.R_lt 1 (G.A_lt hy)
  have hF : ∀ y ∈ Hr, (ArmLoop.f G.c)^[G.n] (G.pr (G.D.R 1 (G.A y))) = G.β 1 (exp (-y)) :=
    fun y hy => by rw [G.pr_R _ (G.A_lt hy), G.A_pr hy]
  have hexp : ∀ y : ℂ, exp (-(y / 2)) ^ 2 = exp (-y) := fun y => by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have key :=
    lift_eq Hr_convex.isPreconnected (q := (ArmLoop.f G.c)^[G.n]) (f := fun y =>
      G.pr (G.D.R 1 (G.A y))) (g := fun y => G.pr (G.A (y / 2)))
      (G.pr_univ.diff.continuousOn.comp hc fun y hy => mem_ball1.2 (hlt y hy))
      (G.pr_univ.diff.continuousOn.comp (G.A_cont.comp (by fun_prop) hhalf) fun y hy =>
        mem_ball1.2 (G.A_lt (hhalf y hy)))
      (fun y hy =>
        G.iter_inj_near _ hPY
          (fun hm => by
            rw [Dyn.Wm, mem_ofPred_eq, hF y hy] at hm
            exact G.β_w 1 _ (exp_Hr hy) (exp_ne_zero _) hm))
      (fun y hy => by
        rw [hF y hy, G.A_pr (hhalf y hy), G.β_F 1 _ (exp_Hr (hhalf y hy)), hexp])
      zero_Hr (by simp only [zero_div, G.A_zero, Rays.R_zero])
  exact
    lift_eq Hr_convex.isPreconnected (q := G.pr) hc (G.A_cont.comp (by fun_prop) hhalf)
      (fun y hy => G.pr_univ.inj_near (hlt y hy)) key zero_Hr
      (by simp only [Function.comp_apply, zero_div, G.A_zero, Rays.R_zero]) y hy

/--
**`yHat_{d+1}(s) = I(yHat_d(s))`**, [Jas26b, proof of Lemma 19.1]: the inverse lift takes the end
of the lifted path of the pair
`(1, φ, γ)` at the height `s` to the one of `(1, φ/2, γ')`, `2^n γ' ≡ γ`, at the height `s / 2^n`.
-/
lemma end_step (hU : Uniformization) {φ γ γ' s : ℝ} {m : ℤ} (hγ : 2 ^ G.n * γ' = γ + m)
    (hl' : G.ψ (ex γ') = G.β 1 (ex (φ / 2))) {u : ℂ} (hu : G.IsEnd φ γ s u) :
    G.IsEnd (φ / 2) γ' (s / 2 ^ G.n) (G.D.R 1 u) :=
  by
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hu
  have hmc : (2 : ℂ) ^ G.n * γ' = γ + m := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hγ
  set g : ℂ → ℂ := fun y => 2 ^ G.n * y - m * (2 * π * I) with hg
  have hgH : MapsTo g Hr Hr := fun y hy =>
    by
    have e1 : (g y).re = 2 ^ G.n * y.re := by
      rw [hg]; simp only
      rw [show
          (2 ^ G.n * y - m * (2 * π * I) : ℂ) =
            ((2 ^ G.n : ℝ) : ℂ) * y - ((m * (2 * π) : ℝ) : ℂ) * I
          by push_cast; ring,
        sub_re, re_ofReal_mul, mul_I_re, ofReal_im];
      ring
    rw [Hr, mem_ofPred_eq, e1]; exact mul_nonneg (by positivity) hy
  have hgc : Continuous g := by fun_prop
  have hge : ∀ y, exp (g y) = exp y ^ 2 ^ G.n := fun y => by
    rw [hg]; simp only
    rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one, ← exp_natCast_mul]; push_cast; rfl
  have hg0 : ∀ t : ℂ, g (t / 2 ^ G.n + 2 * π * γ' * I) = t + 2 * π * γ * I := fun t =>
    by
    rw [hg]; simp only
    have : (2 : ℂ) ^ G.n * (t / 2 ^ G.n) = t := by field_simp
    linear_combination this + 2 * π * I * hmc
  have hlt : ∀ y ∈ Hr, ‖B (g y)‖ < 1 := fun y hy => b2 _ (hgH hy)
  have hc : ContinuousOn (fun y => G.D.R 1 (B (g y))) Hr :=
    (Rays.R_cont (G := G) 1).comp (b1.comp hgc.continuousOn hgH) fun y hy =>
      mem_ball1.2 (hlt y hy)
  have hbase : G.D.R 1 (B (g (2 * π * γ' * I))) = G.A (-(2 * π * (φ / 2 : ℝ) * I)) :=
    by
    have h3 : g (2 * π * γ' * I) = 2 * π * γ * I := by have := hg0 0; simpa using this
    rw [h3, b4, R_A G hU (Rays.A_ray φ).1]; congr 1; push_cast; ring
  obtain ⟨P, hPY⟩ := Rays.exists_Y G hU G.n
  have hFpr :
    ∀ y ∈ Hr, (ArmLoop.f G.c)^[G.n] (G.pr (G.D.R 1 (B (g y)))) = G.ψ (exp y ^ 2 ^ G.n) :=
    fun y hy => by rw [← hge, ← b3 _ (hgH hy)]; exact G.pr_R _ (hlt y hy)
  have key :=
    lift_eq Hr_convex.isPreconnected (q := (ArmLoop.f G.c)^[G.n]) (f := fun y =>
      G.pr (G.D.R 1 (B (g y)))) (g := fun y => G.ψ (exp y))
      (G.pr_univ.diff.continuousOn.comp hc fun y hy => mem_ball1.2 (Rays.R_lt 1 (hlt y hy)))
      (Rays.ψ_exp_cont G)
      (fun y hy =>
        G.iter_inj_near _ hPY
          (fun hm => by
            rw [Dyn.Wm, mem_ofPred_eq, hFpr y hy] at hm
            exact Rays.ψ_W G (by rw [norm_pow]; exact one_le_pow₀ (Rays.one_le_exp hy)) hm))
      (fun y hy => by rw [hFpr y hy, Rays.ψ_iter G _ (Rays.one_le_exp hy)])
      (Rays.ray0_Hr γ')
      (by rw [hbase, G.A_pr (Rays.A_ray _).1, (Rays.A_ray _).2, ← hl']; rfl)
  refine
    ⟨fun y => G.D.R 1 (B (g y)), hc, fun y hy => Rays.R_lt 1 (hlt y hy), key, hbase, ?_⟩
  have := hg0 s
  simp only
  rw [show ((s / 2 ^ G.n : ℝ) : ℂ) = (s : ℂ) / 2 ^ G.n by push_cast; ring, this]

/-- the internal angle `φ_d = 2^{q-d}/(2^q - 1)` of the landing point of the ray of angle `γ_d` -/
noncomputable def phd (q d : ℕ) : ℝ := 2 ^ (q - d) / (2 ^ q - 1)

lemma phd_succ {q d : ℕ} (hd : d < q) : phd q (d + 1) = phd q d / 2 := by
  rw [phd, phd, show q - d = q - (d + 1) + 1 by omega, pow_succ]; field_simp

lemma phd_mem {q d : ℕ} (h1 : 2 ≤ d) (hd : d ≤ q) : phd q d ∈ Ioo (0 : ℝ) (1 / 2) := by
  have k1 : (2 : ℝ) ^ q = 2 ^ (q - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
  have k2 : (4 : ℝ) ≤ 2 ^ d := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two h1
  have k3 : (1 : ℝ) ≤ 2 ^ (q - d) := one_le_pow₀ one_le_two
  have k4 : (0 : ℝ) < 2 ^ q - 1 := by rw [k1]; nlinarith
  exact ⟨by unfold phd; positivity, by rw [phd, div_lt_div_iff₀ k4 two_pos, k1]; nlinarith⟩

/--
the landing point of a ray in the sense of `SiblingRays` is the value of `ψ` on the circle
-/
lemma of_lands {x : ℝ} {z : ℂ} (h : SibRays.Lands G.ψ x z) : G.ψ (ex x) = z :=
  by
  have h1 :
    Tendsto (fun s : ℝ => G.ψ (s * SibRays.e x)) (𝓝[>] 1)
      (𝓝 (G.ψ (((1 : ℝ) : ℂ) * SibRays.e x))) :=
    by
    have h2 : ContinuousOn (fun s : ℝ => G.ψ (s * SibRays.e x)) (Ici 1) :=
      G.ψ_cont.comp (by fun_prop) fun s hs =>
        by
        have h3 : ‖SibRays.e x‖ = 1 := by
          rw [SibRays.e,
            show (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring];
          exact norm_exp_ofReal_mul_I _
        rw [mem_ofPred_eq, norm_mul, h3, mul_one, norm_real];
        exact (le_abs_self _).trans' hs
    exact (h2 1 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h3 := tendsto_nhds_unique h1 h
  rw [← h3]; congr 1
  rw [ofReal_one, one_mul, ex, SibRays.e]; congr 1; ring

/--
The landing points, as in the last assertion of [Jas26b, Lemma 14.2]: the ray of angle `γ_d` and
the internal ray of angle `φ_d` of
`D₁` land at the same point. -/
def LandGam (A B q : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ q → G.ψ (ex (Sib.gam G.n A B q d)) = G.β 1 (ex (phd q d))

/--
`LandGam` from `SibRays.lemma_14_2` at the same center, with the same rays and the same internal
coordinate of `D₁`.
-/
lemma landGam_of {A B q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : G.n = n) {b : ℂ → ℂ}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → b z = G.β 1 z)
    (h :
      ∀ q,
        2 ≤ q →
          ∀ j,
            1 ≤ j →
              j ≤ q →
                SibRays.Lands G.ψ (Sib.gam n A B q j)
                  (b (SibRays.e (2 ^ (q - j) / (2 ^ q - 1))))) :
    LandGam G A B q := fun d h1 hd => by
  subst hn
  have e1 : ∀ x : ℝ, SibRays.e x = ex x := fun x => by rw [ex, SibRays.e]; congr 1; ring
  rw [of_lands G (h q hq d h1 hd), e1, hb _ (norm_ex _), phd]

/--
**the ends of the lifted paths are deep in `D₁`-coordinates after `O(log p)` turns**: (19.3), (19.4)
-/
lemma turns_in (hC : 1 ≤ C) {a : ℝ} (ha : 1 ≤ a) :
    ∃ K₄ : ℝ,
      1 ≤ K₄ ∧
        ∀ (p : ℝ) (G : Rays C p) (u : ℂ) (X : ℝ),
          2 * a ≤ G.D.k →
            ‖u‖ < 1 →
              0 ≤ X →
                dd 0 u ≤ X →
                  ∀ j : ℕ, K₄ * (X + 1) ≤ j → ‖(G.D.R 1)^[j] u‖ < 1 - a / G.D.k :=
  by
  obtain ⟨q, hq0, hq1, h67a⟩ := Data.lemma_6_7a hC ha
  have hl : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  refine ⟨max 1 (1 / -Real.log q), le_max_left _ _, fun p G u X hak hu hX hd j hj => ?_⟩
  set us : ℕ → ℂ := fun j => (G.D.R 1)^[j] u with hus
  have hsucc : ∀ j, us (j + 1) = G.D.R 1 (us j) := fun j =>
    Function.iterate_succ_apply' _ _ _
  have hlt : ∀ j, ‖us j‖ < 1 := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih => rw [hsucc]; exact Rays.R_lt 1 ih
  have hdec : ∀ j, ‖us (j + 1)‖ ≤ ‖us j‖ := fun j =>
    by
    rw [hsucc]
    exact
      Complex.norm_le_norm_of_mapsTo_ball (f := G.D.R 1) (R := 1) (G.D.diff 1 _)
        (fun z hz =>
          mem_closedBall_zero_iff.2 (Rays.R_lt (G := G) 1 (mem_ball_zero_iff.1 hz)).le)
        (Rays.R_zero 1) (hlt j)
  have hanti : Antitone fun j => ‖us j‖ := antitone_nat_of_succ_le hdec
  change ‖us j‖ < _
  by_contra! hcon
  have hall : ∀ i ≤ j, 1 - a / G.D.k ≤ ‖us i‖ := fun i hi => hcon.trans (hanti hi)
  have hE : ∀ i ≤ j, Pick.E (us i) ≤ q ^ i * Pick.E u := fun i hi => by
    induction i with
    | zero => simp [hus]
    | succ i ih =>
      rw [hsucc]
      refine (h67a G.D 1 hak _ (hlt i) (hall i (by omega))).trans ?_
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih (by omega)) hq0.le
  have h3 := hE j le_rfl
  have h4 : Pick.E u ≤ Real.exp X := by rw [← exp_dd_zero hu]; exact Real.exp_le_exp.2 hd
  have h5 : q ^ j * Real.exp X < 1 :=
    by
    rw [show q ^ j = Real.exp (j * Real.log q) by rw [Real.exp_natCast_mul, Real.exp_log hq0], ←
      Real.exp_add, Real.exp_lt_one_iff]
    have h6 : 1 / -Real.log q * (X + 1) ≤ j :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hj
    rw [one_div, inv_mul_le_iff₀ hl] at h6
    linarith
  have h6 : 1 ≤ Pick.E (us j) := by
    rw [Pick.E, le_div_iff₀ (by linarith [hlt j])]; linarith [norm_nonneg (us j)]
  have h7 : q ^ j * Pick.E u ≤ q ^ j * Real.exp X := by gcongr
  linarith

end
end MLC.Sib19

/-! ### part B -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ArmLoop (ex dd)
open MLC.LoopLength (Lp)
open MLC.ParamRays (Full dp Par Wk)
open MLC.Near (Schottky)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad)

/-! ## The setting -/

/--
**A component with the binary words of its angles and the rays at the angles of the sibling**,
[Jas26b, Section 14 and the start of
Section 19]. `X` is the component near its root (Sections 15 to 17), `D` its cycles over the unit
disk and the coverings at the center.
`γ_d = Sib.gam n A B q d` is the angle of Proposition 14.1(c).

ACCEPTED: `P μ` is the inverse of the logarithm of the Böttcher coordinate at `ψ_H(μ)`, on the
right half-plane, for `|μ| < 1` (Böttcher,
Douady-Hubbard: `ψ_H(μ) ∈ M`), holomorphic in `μ`; its points escape, so they are not on the two
cycles. `G` is the center `μ = 0` with the
rays and the lifts of Section 11 (`ArmLoop.Rays`, see the labels there). That `D` and `G` describe
the same center is the content of `k_eq`,
`n_eq`, `cov_eq`, `P_zero`.
NEW: `inp`, the inputs of Section 11 (Propositions 10.7, 9.5(a), Lemma 9.3(a)); `land`, the last
assertion of Lemma 14.2, which is
proved in `MLC/SiblingRays.lean` (`landGam_of` gives the form used here). -/
structure Sb {C Λ : ℝ} (X : Full C Λ) (D : Disks X.sat) (Cc : ℝ) where
  /-- The size parameter in the uniform logarithmic bound for the chain. -/
  p : ℕ
  /-- The denominator of the sibling orbit portrait. -/
  q : ℕ
  /-- The smaller numerator in the sibling ray-angle construction. -/
  A : ℕ
  /-- The larger numerator in the sibling ray-angle construction. -/
  B : ℕ
  q2 : 2 ≤ q
  AB : A < B
  B_lt : B < 2 ^ X.n - 1
  U_eq : X.U = Chains.UU p
  /-- The inverse logarithmic Böttcher coordinate over the multiplier disk. -/
  P : ℂ → ℂ → ℂ
  P_diff : ∀ ζ : ℂ, 0 < ζ.re → DifferentiableOn ℂ (fun μ => P μ ζ) (ball 0 1)
  P_eq : ∀ v ζ : ℂ, ‖v‖ < rad Λ → v.re < 0 → 0 < ζ.re → P (exp v) ζ = X.B v ζ
  P_dyn :
    ∀ ζ : ℂ,
      0 < ζ.re →
        ∀ s : ℂ,
          s.re < Λ → ‖1 + exp s‖ < 1 → f (X.Y.c s) (P (1 + exp s) ζ) = P (1 + exp s) (2 * ζ)
  P_green :
    ∀ ζ : ℂ,
      0 < ζ.re →
        ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → HasGreen (X.Y.c s) (P (1 + exp s) ζ) ζ.re
  P_esc : ∀ ζ : ℂ, 0 < ζ.re → ∀ i, ∀ μ ∈ ball (0 : ℂ) 1, P μ ζ ≠ D.W i μ ∧ P μ ζ ≠ D.B i μ
  /-- The dynamical ray data at the center. -/
  G : ArmLoop.Rays Cc p
  inp : G.Input
  k_eq : G.D.k = X.k
  n_eq : G.n = X.n
  cov_eq : ∀ u : ℂ, ‖u‖ < 1 → D.cov 1 u = G.pr u
  P_zero : ∀ ζ : ℂ, 0 < ζ.re → P 0 ζ = G.ψ (exp ζ)
  land : LandGam G A B q
  /--
  the parameter plane at the root, with `ϑ₀ = A/(2^n - 1)`, `ϑ₁ = B/(2^n - 1)`: the labels are
  those of `ParamRays.Par` (ACCEPTED, but its
    field `inj`, which is NEW, Theorem 2.1) and `ParamRays.Wk` (ACCEPTED) -/
  wake :
    ∃ (Φ : ℂ → ℂ) (a : ℂ),
      Par X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) ∧
        Wk X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) a
  /-- the choice of `q`, Section 14.1: `k ≥ p^θ ≥ q²` -/
  kq : q ^ 2 ≤ X.k
  /--
  ACCEPTED [Mil00b, Lemma 2.6]: the characteristic arc is the shortest complementary arc (as in
  `Sib.odd_sub`)
  -/
  short :
    ∀ m : ℤ,
      (2 : ℝ) ^ (X.n - 1) * (B / (2 ^ X.n - 1)) - 2 ^ (X.n - 1) * (A / (2 ^ X.n - 1)) ≠ m →
        ((B : ℝ) - A) / (2 ^ X.n - 1) ≤
          |(2 : ℝ) ^ (X.n - 1) * (B / (2 ^ X.n - 1)) - 2 ^ (X.n - 1) * (A / (2 ^ X.n - 1)) -
              m|

namespace Sb
variable {C Λ Cc : ℝ} {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc)

/-- the angle `γ_d` -/
noncomputable def ga (d : ℕ) : ℝ := Sib.gam X.n W.A W.B W.q d

/--
the logarithm of the Böttcher coordinate of the point `y_d(s)`: depth `n(d + s) - 1`, angle `γ_d`
-/
noncomputable def yz (d : ℕ) (s : ℝ) : ℂ :=
  dp (W.ga d) (X.n * (d + s) - 1)

/-- the point `y_d(s)` over the unit disk -/
noncomputable def y (d : ℕ) (s : ℝ) (μ : ℂ) : ℂ := W.P μ (W.yz d s)

lemma yz_re (d : ℕ) (s : ℝ) : 0 < (W.yz d s).re := by rw [yz, ParamRays.dp_re]; positivity

end Sb

/-- `L² = log²(10p)` is at most `8 U` -/
lemma L_le {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ Lp p ∧ Lp p ^ 2 ≤ 8 * Chains.UU p ∧ Lp p ≤ 8 * Chains.UU p :=
  by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 ≤ Lp p := by
    change 1 ≤ Real.log (10 * p)
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have h2 : Lp p = Real.log 5 + Real.log (2 * p) :=
    by
    change Real.log (10 * p) = _
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h3 : Real.log 5 ≤ 2 :=
    by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_gt_d9]
  have h4 : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by linarith)
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h6 : Lp p ^ 2 ≤ 8 * Chains.UU p := by
    rw [Chains.UU, h2]; nlinarith [sq_nonneg (Real.log (2 * p) - 2)]
  exact ⟨h1, h6, by nlinarith⟩
/-- **the points `y_d(s)` at the center**: they lie in `π(D_a)`, in the based disk at `α_1`, for
`d ≥ K U` and `s ≥ -4`; this is (19.4) -/
theorem center_19_1 (hU : Cusp.Uniformization) {Cc : ℝ} (hCc : 1 ≤ Cc) {a : ℝ} (ha : 1 ≤ a)
    : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧ ∀ {C Λ : ℝ} {X : Full C Λ}
    {D : Disks X.sat} (W : Sb X D Cc), N ≤ X.k → ∀ d : ℕ, K * X.U ≤ d → d ≤ W.q → ∀ s : ℝ, -4 ≤ s →
      W.y d s 0 ∈ D.cov 1 '' ball 0 (1 - a / X.k) := by
  obtain ⟨K₃, ps, hK₃, hps, h11⟩ := ArmLoop.Rays.lemma_11_1 hCc
  obtain ⟨K₄, hK₄, ht⟩ := turns_in hCc ha
  refine ⟨23 + K₄ * (8 * (1 + K₃) + 1), max ⌈ps⌉₊ ⌈2 * a⌉₊, by nlinarith, fun {C Λ X D}
      W hk d hd hdq s hs => ?_⟩
  set G := W.G
  have hkp : (X.k : ℝ) ≤ W.p := by rw [← W.k_eq]; exact G.k_le
  have hk1 : ps ≤ X.k := (Nat.ceil_le.1 ((le_max_left _ _).trans hk))
  have hk2 : 2 * a ≤ X.k := (Nat.ceil_le.1 ((le_max_right _ _).trans hk))
  have hp1 : 1 ≤ W.p := by exact_mod_cast (hps.trans hk1).trans hkp
  have hp0 : (0 : ℝ) < W.p := by exact_mod_cast hp1
  obtain ⟨l1, l2, l3⟩ := L_le hp1
  have hU1 : 1 ≤ Chains.UU W.p := by rw [← W.U_eq]; exact X.one_le
  rw [W.U_eq] at hd
  set L := Lp W.p
  set U := Chains.UU W.p
  -- the first index
  set d₀ := ⌈2 * L ^ 2⌉₊ + 6 with hd₀
  have hd₀1 : 2 * L ^ 2 + 6 ≤ d₀ := by rw [hd₀]; push_cast; linarith [Nat.le_ceil (2 * L ^ 2)]
  have hd₀2 : (d₀ : ℝ) ≤ 2 * L ^ 2 + 7 := by
    rw [hd₀]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * L ^ 2 by positivity)]
  set Y := (1 + K₃) * L with hY
  have hY1 : K₄ * (Y + 1) ≤ K₄ * (8 * (1 + K₃) + 1) * U := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [hY]; nlinarith
  have hdd : (d₀ : ℝ) + K₄ * (Y + 1) ≤ d := by
    refine le_trans ?_ hd; rw [add_mul]; nlinarith
  have hY0 : 0 ≤ Y := by positivity
  have hd0d : d₀ ≤ d := by
    have : 0 ≤ K₄ * (Y + 1) := by positivity
    exact_mod_cast (by linarith : (d₀ : ℝ) ≤ d)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd0d
  have hj : K₄ * (Y + 1) ≤ j := by push_cast at hdd; linarith
  have hn : 1 ≤ G.n := G.n_pos
  have hn' : (1 : ℝ) ≤ G.n := by exact_mod_cast hn
  -- the end of the lifted path at the first index
  set γ := fun d => Sib.gam G.n W.A W.B W.q d with hγ
  obtain ⟨u, hu⟩ := G.exists_end (W.land d₀ (by omega) (by omega)) ((2 : ℝ) ^ (-(G.n * (d₀ + s)
      - 1)))
  have hpair : G.IsPair 1 (phd W.q d₀) (γ d₀) := by
    have h3 := phd_mem (q := W.q) (d := d₀) (by omega) (by omega)
    refine ⟨⟨W.q, by have := W.q2; omega, 2 ^ (W.q - d₀), ?_⟩, fun m hm => ?_, W.land d₀ (by
        omega) (by omega)⟩
    · have : (0 : ℝ) < 2 ^ W.q - 1 := by
        have : (1 : ℝ) < 2 ^ W.q := one_lt_pow₀ (by norm_num) (by have := W.q2; omega)
        linarith
      rw [phd]; push_cast; field_simp
    · rw [hm] at h3
      have h4 : (0 : ℤ) < m := by exact_mod_cast h3.1
      have h5 : (m : ℝ) < 1 := by linarith [h3.2]
      have h6 : m < 1 := by exact_mod_cast h5
      omega
  have h193 : dd 0 u ≤ Y := by
    have h3 := phd_mem (q := W.q) (d := d₀) (by omega) (by omega)
    have h4 := (h11 W.p (hk1.trans hkp) G W.inp _ _ hpair ⟨by linarith [h3.1], h3.2⟩
        (G.n * (d₀ + s) - 1) (by nlinarith) u hu).1
    have h5 : Real.log G.D.k ≤ L := by
      have hk0 : (0 : ℝ) < G.D.k := by have := G.D.two_le; exact_mod_cast (by omega : 0 < G.D.k)
      exact Real.log_le_log hk0 (by have := G.k_le; linarith)
    have h6 : √L ≤ L := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [hY]; nlinarith
  -- the turns
  have hstep : ∀ i, i ≤ j → G.IsEnd (phd W.q (d₀ + i)) (γ (d₀ + i)) ((2 : ℝ) ^ (-(G.n * ((d₀ + i :
      ℕ) + s) - 1))) ((G.D.R 1)^[i] u) := fun i => by
    induction i with
    | zero => intro _; simpa using hu
    | succ i ih =>
      intro hi
      have h3 := ih (by omega)
      have h4 : phd W.q (d₀ + (i + 1)) = phd W.q (d₀ + i) / 2 := phd_succ (show d₀ + i < W.q by
          omega)
      have h5 : 2 ^ G.n * γ (d₀ + (i + 1)) = γ (d₀ + i) + ((W.A : ℤ) : ℝ) := by
        simp only [hγ]
        rw [show d₀ + (i + 1) = d₀ + i + 1 by ring, Sib.gam_succ hn (show d₀ + i < W.q by omega)];
            push_cast; field_simp; ring
      have h6 := end_step G hU h5 (by rw [← h4]; exact W.land _ (by omega) (by omega)) h3
      rw [Function.iterate_succ_apply', h4]
      convert h6 using 1
      rw [eq_div_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
  have hul : ‖u‖ < 1 := hu.lt (by positivity)
  have h7 := ht W.p G u Y (by rw [W.k_eq]; exact hk2) hul hY0 h193 j hj
  obtain ⟨B, -, -, b3, -, b5⟩ := hstep j le_rfl
  rw [W.k_eq] at h7
  have ha0 : 0 < a / X.k := div_pos (by linarith) (by linarith)
  refine ⟨_, mem_ball_zero_iff.2 h7, ?_⟩
  rw [W.cov_eq _ (by linarith), b5, b3 _ (ArmLoop.Rays.ray_Hr (by positivity) _), Sb.y,
      W.P_zero _ (W.yz_re _ _)]
  congr 2
  rw [Sb.yz, Sb.ga, dp, ← W.n_eq]
  simp only [hγ]; push_cast; ring

/--
**[Jas26b, Lemma 19.1]**, with `λ = log R`. The number `J₁` depends on `λ`; `K` and the cutoff `N`
for `k` (`k ≤ p`, so `p` is large with `k`)
depend on `λ` and `J₀` only: not on the component. `X.Y.inside 1 (sJ J) λ` is `ΔBar_R` at the
vertex `α_1` at `μ = e^{-1/J}`.
-/
theorem lemma_19_1 {C Λ Cc : ℝ} (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) {𝓒 : Set (Near.Cyc.Sat C Λ)}
    {D : ∀ X ∈ 𝓒, Disks X} (hI : InjDisks 𝓒 D) {lam : ℝ} (hl : 0 < lam) :
    ∃ J₁ : ℝ,
      1 ≤ J₁ ∧
        ∀ J₀,
          J₁ ≤ J₀ →
            ∃ (K : ℝ) (N : ℕ),
              ∀ (X : Full C Λ) (hX : X.sat ∈ 𝓒) (W : Sb X (D _ hX) Cc),
                N ≤ X.k →
                  ∀ J ∈ Icc J₀ (2 * J₀),
                    ∀ d : ℕ,
                      K * X.U ≤ d →
                        d ≤ W.q →
                          ∀ s : ℝ,
                            -4 ≤ s →
                              W.y d s (Real.exp (-1 / J)) ∈ X.Y.inside 1 (sJ J) lam :=
  by
  obtain ⟨J₁, h1, H1⟩ := Near.Cyc.lemma_17_6 hC hS hSl hI hl
  refine ⟨J₁, h1, fun J₀ hJ₀ => ?_⟩
  obtain ⟨a, ha, N, H⟩ := H1 J₀ hJ₀
  obtain ⟨K, N', -, H'⟩ := center_19_1 hU hCc ha
  refine ⟨K, max N N', fun X hX W hk J hJ d hd hdq s hs => ?_⟩
  exact
    H _ hX ((le_max_left _ _).trans hk) J hJ 1 (W.y d s) (W.P_diff _ (W.yz_re d s))
      (fun i μ hμ => (W.P_esc _ (W.yz_re d s) i μ hμ).1)
      (fun i μ hμ => (W.P_esc _ (W.yz_re d s) i μ hμ).2)
      (H' W ((le_max_right _ _).trans hk) d hd hdq s hs)

end MLC.Sib19

/-! ### part C -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full dp Par Wk)
open MLC.Near (Schottky X₀)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad)

/-! ## The points at real multipliers -/

section
variable {C Λ Cc : ℝ}

/-- the Böttcher data of `ParamRays` in the form of `SiblingPassage` -/
lemma bot_sib {c : ℂ} {B : ℂ → ℂ} {G : ℂ → ℝ} (T : ParamRays.Bot c B G) : SibP.Bot c B G where
  diff := T.diff
  sq := T.sq
  per := T.per
  inj := T.inj
  green := T.green
  G_f := fun z => by simpa using T.G_iter z 1
  G_nonneg := T.G_nonneg

lemma k_le_n (Z : Near.Cyc C Λ) : Z.k ≤ Z.n := by
  by_contra! h
  exact Z.ord Z.n Z.n_pos h (Dvd.intro _ rfl)

namespace Sb
variable {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc)

/-- the angle `ϑ₀` -/
noncomputable def th0 : ℝ := W.A / ((2 : ℝ) ^ X.n - 1)

include W in
/-- at the parameters of `H` near the root the critical orbit is bounded -/
lemma G_zero {v : ℂ} (hv : ‖v‖ < rad Λ) (hre : v.re < 0) : X.G v 0 = 0 :=
  by
  obtain ⟨Φ, a, -, hw⟩ := W.wake
  have h1 : X.Y.ψ (exp v) ∈ M :=
    hw.sub ⟨exp v, by rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact hre, rfl⟩
  exact ((X.bot v hv).lim 0).eq_zero h1

/-- `2^{nm} γ_d ≡ γ_{d-m}` -/
lemma ga_shift {d m : ℕ} (hm : m ≤ d) (hd : d ≤ W.q) :
    ∃ l : ℤ, 2 ^ (X.n * m) * W.ga d = W.ga (d - m) + l := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih (by omega)
    have h1 :=
      Sib.gam_succ (A := W.A) (B := W.B) (n := X.n) (q := W.q) (j := d - (m + 1)) X.Y.n_pos
        (by omega)
    rw [show d - (m + 1) + 1 = d - m by omega] at h1
    have h2 : 2 ^ X.n * W.ga (d - m) = W.ga (d - (m + 1)) + W.A := by
      rw [ga, h1, ga]; field_simp; ring
    refine ⟨W.A + 2 ^ X.n * l, ?_⟩
    rw [Nat.mul_succ, pow_add, mul_right_comm, hl]; push_cast; linear_combination h2

/-- the images of `y_d(s)` under the return, as moving points -/
lemma movseq (d : ℕ) (s : ℝ) :
    Near.Cyc.MovSeq X.Y.toCyc fun m μ => W.P μ ((2 : ℂ) ^ (X.n * m) * W.yz d s) :=
  by
  have hre : ∀ N : ℕ, ∀ ζ : ℂ, 0 < ζ.re → 0 < ((2 : ℂ) ^ N * ζ).re := fun N ζ h => by
    rw [show ((2 : ℂ) ^ N) = (((2 : ℝ) ^ N : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul];
    positivity
  have hit :
    ∀ s : ℂ,
      s.re < Λ →
        ‖1 + exp s‖ < 1 →
          ∀ N : ℕ,
            ∀ ζ : ℂ,
              0 < ζ.re →
                (f (X.Y.c s))^[N] (W.P (1 + exp s) ζ) = W.P (1 + exp s) ((2 : ℂ) ^ N * ζ) :=
    by
    intro s hs hs' N ζ hζ
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih, W.P_dyn _ (hre N ζ hζ) s hs hs']
      congr 1
      ring
  refine ⟨fun m => ⟨fun μ hμ => ?_, fun s' hs hs' hb => ?_⟩, fun m s' hs hs' => ?_⟩
  · exact
      (W.P_diff _ (hre _ _ (W.yz_re d s))).differentiableAt
        (isOpen_ball.mem_nhds (by simpa using hμ))
  · have := (W.P_green _ (hre (X.n * m) _ (W.yz_re d s)) s' hs hs').eq_zero hb
    exact (hre (X.n * m) _ (W.yz_re d s)).ne' this
  · rw [Near.Cyc.F, hit s' hs hs' _ _ (hre _ _ (W.yz_re d s))]
    congr 1
    rw [Nat.mul_succ, pow_add]
    ring

/-- `-1/J` as a parameter -/
lemma small {J : ℝ} (hJ : 1 / rad Λ < J) :
    0 < J ∧
      ‖((-1 / J : ℝ) : ℂ)‖ < rad Λ ∧
        ((-1 / J : ℝ) : ℂ).re < 0 ∧ exp ((-1 / J : ℝ) : ℂ) = (Real.exp (-1 / J) : ℂ) :=
  by
  have hr := Visits.rad_pos (Λ := Λ)
  have h0 : 0 < J := lt_trans (by positivity) hJ
  refine ⟨h0, ?_, ?_, (ofReal_exp _).symm⟩
  · rw [norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (by positivity),
      div_lt_iff₀ h0]
    rwa [div_lt_iff₀ hr, mul_comm] at hJ
  · rw [ofReal_re, neg_div]; have := one_div_pos.2 h0; linarith

/-- `y_d(s)` at a real multiplier, in terms of `B` -/
lemma y_eq {J : ℝ} (hJ : 1 / rad Λ < J) (d : ℕ) (s : ℝ) :
    W.y d s (Real.exp (-1 / J)) = X.B ((-1 / J : ℝ) : ℂ) (W.yz d s) :=
  by
  obtain ⟨-, h1, h2, h3⟩ := small hJ
  rw [y, ← h3, W.P_eq _ _ h1 h2 (W.yz_re d s)]

/-- `F^m(y_d(s)) = y_{d-m}(s)` at real multipliers -/
lemma y_shift {J : ℝ} (hJ : 1 / rad Λ < J) {d m : ℕ} (hm : m ≤ d) (hd : d ≤ W.q) (s : ℝ) :
    W.P (Real.exp (-1 / J)) ((2 : ℂ) ^ (X.n * m) * W.yz d s) =
      W.y (d - m) s (Real.exp (-1 / J)) :=
  by
  obtain ⟨-, h1, h2, h3⟩ := small hJ
  have e :
    (2 : ℂ) ^ (X.n * m) * W.yz d s =
      dp (2 ^ (X.n * m) * W.ga d) (X.n * (d + s) - 1 - (X.n * m : ℕ)) :=
    ParamRays.dp_mul _ _ _
  rw [W.y_eq hJ, e, ← h3, W.P_eq _ _ h1 h2 (by rw [ParamRays.dp_re]; positivity)]
  exact
    (X.bot _ h1).congr (by push_cast [Nat.cast_sub hm]; ring)
      (by rw [W.G_zero h1 h2]; positivity) (W.ga_shift hm hd)

/-- `s ↦ y_d(s)` is continuous at a real multiplier -/
lemma y_cont {J : ℝ} (hJ : 1 / rad Λ < J) (d : ℕ) :
    Continuous fun s : ℝ => W.y d s (Real.exp (-1 / J)) :=
  by
  obtain ⟨-, h1, h2, -⟩ := small hJ
  simp only [W.y_eq hJ]
  refine (X.bot _ h1).diff.continuousOn.comp_continuous ?_ fun s => ?_
  · exact (ParamRays.dp_cont _).comp (by fun_prop)
  · rw [mem_ofPred_eq, W.G_zero h1 h2]; exact W.yz_re d s

/-- the potential of `y_d(s)` -/
lemma y_green {J : ℝ} (hJ : 1 / rad Λ < J) (hs : (sJ J).re < Λ) (d : ℕ) (s : ℝ) :
    HasGreen (X.Y.c (sJ J)) (W.y d s (Real.exp (-1 / J))) (2 ^ (-(X.n * (d + s) - 1))) := by
  obtain ⟨h0, -, -, -⟩ := small hJ
  have h1 := Near.Cyc.one_add_exp_sJ h0
  have := W.P_green _ (W.yz_re d s) (sJ J) hs h1.2
  rw [h1.1] at this
  rw [yz, ParamRays.dp_re] at this
  exact this

end Sb

/-! ## The limit setting of Lemma 19.2 -/

/--
"Consider records `p → ∞`, real numbers `J → ∞`, integers `d` and real numbers `s` with `1 ≤ d ≤
q`, `s ≥ -4` and `d/J → σ`,
`U = o(d)`, `s = o(d)`": the family is indexed by `ι`, and `M` bounds `s`. -/
structure Lim {ι : Type*} (F : Filter ι) {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X}
    (X : ι → Full C Λ) (hX : ∀ ν, (X ν).sat ∈ 𝓒) (W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc)
    (J : ι → ℝ) (d : ι → ℕ) (M : ι → ℝ) (σ : ℝ) : Prop where
  σ_pos : 0 < σ
  k_top : Tendsto (fun ν => (X ν).k) F atTop
  J_top : Tendsto J F atTop
  dU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) F atTop
  dJ : Tendsto (fun ν => (d ν : ℝ) / J ν) F (𝓝 σ)
  Md : Tendsto (fun ν => M ν / d ν) F (𝓝 0)
  dq : ∀ ν, d ν ≤ (W ν).q

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X}
  {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc}
  {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

lemma ev_real {P : Near.Cyc C Λ → ℝ → Prop}
    (h : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ Z : Near.Cyc C Λ, N ≤ Z.k → ∀ J, J₀ ≤ J → P Z J) :
    ∀ᶠ ν in F, P (X ν).Y.toCyc (J ν) :=
  by
  obtain ⟨N, J₀, -, h⟩ := h
  filter_upwards [H.k_top.eventually_ge_atTop N, H.J_top.eventually_ge_atTop J₀] with ν h1
    h2 using h _ h1 _ h2

lemma JU : Tendsto (fun ν => J ν / (X ν).U) F atTop :=
  by
  have h1 := H.dU.atTop_mul_const (inv_pos.2 (show 0 < σ + 1 by linarith [H.σ_pos]))
  refine tendsto_atTop_mono' F ?_ h1
  filter_upwards [H.dJ.eventually_lt_const (show σ < σ + 1 by linarith),
    H.J_top.eventually_gt_atTop 0] with ν h2 h3
  have hU : 0 < (X ν).U := by linarith [(X ν).one_le]
  rw [div_lt_iff₀ h3] at h2
  have hσ : 0 < σ + 1 := by linarith [H.σ_pos]
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hU]
  nlinarith

lemma ev_sat {P : ∀ X ∈ 𝓒, ℝ → Prop}
    (h : ∃ (N : ℕ) (K : ℝ), ∀ X, ∀ hX : X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → P X hX J) :
    ∀ᶠ ν in F, P _ (hX ν) (J ν) := by
  obtain ⟨N, K, h⟩ := h
  filter_upwards [H.k_top.eventually_ge_atTop N, H.JU.eventually_ge_atTop K] with ν h1 h2
  exact h _ (hX ν) h1 _ ((le_div_iff₀ (show 0 < (X ν).U by linarith [(X ν).one_le])).1 h2)

lemma ev_small : ∀ᶠ ν in F, 1 / rad Λ < J ν ∧ (sJ (J ν)).re < Λ := by
  refine (H.J_top.eventually_gt_atTop _).and (H.ev_real (P := fun _ J => (sJ J).re < Λ) ?_)
  obtain ⟨N, J₀, h1, h⟩ := Near.Cyc.real_cutoff (Near.Cyc.lim_s (C := C) Λ)
  exact ⟨N, J₀, h1, fun Z hk J hJ => h Z hk J hJ 0⟩

lemma d_top : Tendsto (fun ν => (d ν : ℝ)) F atTop :=
  tendsto_atTop_mono (fun ν => div_le_self (Nat.cast_nonneg _) (X ν).one_le) H.dU

lemma n_top : Tendsto (fun ν => ((X ν).n : ℝ)) F atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun ν => k_le_n (X ν).Y.toCyc) H.k_top)

/-- **no point of level close to `λ`** -/
lemma no_level (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) {lam δ : ℝ} (hδ : 0 < δ)
    (h1 : 10 * δ < lam) (h2 : 10 * δ < σ - lam) :
    ∀ᶠ ν in F,
      ∀ s : ℝ,
        -4 ≤ s →
          ∀ ω : ℂ,
            ω.im ∈ Icc (lam - δ) (lam + δ) →
              (W ν).y (d ν) s (Real.exp (-1 / J ν)) ≠ (X ν).Y.par 1 (sJ (J ν)) ω :=
  by
  obtain ⟨N₁, J₁, hJ₁, H1⟩ := Near.Cyc.lemma_17_8 (C := C) (Λ := Λ) hC hS hδ h1
  obtain ⟨J₂, hJ₂, H2⟩ := lemma_19_1 hC hS hSl hU hCc hI (lam := lam + 2 * δ) (by linarith)
  obtain ⟨N₃, J₃, hJ₃, H3⟩ :=
    Near.Cyc.good_real (C := C) (Λ := Λ) hC hS (a := lam / 4) (c := lam / 2) (b := 2 * lam)
      (by linarith) (by linarith) (by linarith)
  set J₀ := max (max J₁ J₂) (max J₃ (2 / rad Λ)) with hJ₀
  have hr := Visits.rad_pos (Λ := Λ)
  have k1 : J₁ ≤ J₀ := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : J₂ ≤ J₀ := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : J₃ ≤ J₀ := (le_max_left _ _).trans (le_max_right _ _)
  have k4 : 1 / rad Λ < J₀ :=
    lt_of_lt_of_le (div_lt_div_of_pos_right one_lt_two hr)
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨K, N₂, H2⟩ := H2 J₀ k2
  filter_upwards [H.k_top.eventually_ge_atTop (max N₁ (max N₂ N₃)),
    H.J_top.eventually_ge_atTop J₀, H.dJ.eventually_const_lt (show σ - δ < σ by linarith),
    H.JU.eventually_ge_atTop (K / (4 * δ))] with ν a1 a2 a3 a4 s hs ω hω he
  simp only [max_le_iff] at a1
  have hJ0 : 0 < J ν := by linarith
  have hU0 : 0 < (X ν).U := by linarith [(X ν).one_le]
  rw [lt_div_iff₀ hJ0] at a3
  obtain ⟨L', hL', m, hm, ω', h5, h6⟩ :=
    H1 (X ν).Y.toCyc a1.1 J₀ k1 (J ν) a2 _ ((W ν).movseq (d ν) s) 1 ω hω
      (by simp only [mul_zero, pow_zero, one_mul]; exact he)
  have h7 : 4 * δ * J ν ≤ (d ν : ℝ) - m := by nlinarith
  have hmd : m ≤ d ν := by
    have : (m : ℝ) ≤ d ν := by nlinarith
    exact_mod_cast this
  have h8 :=
    H2 (X ν) (hX ν) (W ν) a1.2.1 L' ⟨hL'.1, hL'.2.le⟩ (d ν - m)
      (by
        rw [Nat.cast_sub hmd]
        rw [div_le_div_iff₀ (by positivity) hU0] at a4
        linarith)
      ((Nat.sub_le _ _).trans (H.dq ν)) s hs
  rw [(W ν).y_shift (k4.trans_le hL'.1) hmd (H.dq ν)] at h5
  rw [h5] at h8
  have G := H3 (X ν).Y.toCyc a1.2.2 L' (k3.trans hL'.1)
  exact
    Set.disjoint_left.1
      (G.lower 1 (lam := lam + 2 * δ) (lam' := ω'.im) ⟨by linarith, by linarith⟩
        (by linarith [h6.2]) (by linarith [h6.1]))
      ⟨ω', rfl, rfl⟩ h8

/-- **upper bound** (the depth test) -/
lemma upper (hC : 0 < C) (hS : Schottky) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν in F,
      ∀ s : ℝ,
        s ≤ M ν →
          (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + δ) :=
  by
  have hσ := H.σ_pos
  have hMJ : Tendsto (fun ν => ((d ν : ℝ) + M ν) / J ν) F (𝓝 σ) :=
    by
    have h1 := H.dJ.mul (H.Md.const_add 1)
    rw [add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [H.d_top.eventually_gt_atTop 0] with ν h2
    field_simp
  filter_upwards [H.ev_real
      (Near.Cyc.lemma_17_2_d (C := C) (Λ := Λ) hC hS (lam := σ + δ) (ε := δ / 2)
        (by linarith) (by positivity)),
    H.ev_small, hMJ.eventually_lt_const (show σ < σ + δ / 2 by linarith)] with ν a1 a2 a3 s
    hs hin
  obtain ⟨hJ0, -, -, -⟩ := Sb.small a2.1
  have h1 := (X ν).R.c_le _ a2.2 (Near.Cyc.one_add_exp_sJ hJ0).2
  have h2 := a1 h1 1 _ hin _ ((W ν).y_green a2.1 a2.2 (d ν) s)
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at h2
  rw [div_lt_iff₀ hJ0] at a3
  have hn : (1 : ℝ) ≤ (X ν).n := by exact_mod_cast (X ν).Y.n_pos
  have h3 : ((X ν).n : ℝ) * (d ν + s) < (X ν).n * ((σ + δ - δ / 2) * J ν) :=
    by
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    calc
      (d ν : ℝ) + s ≤ d ν + M ν := by linarith
      _ < (σ + δ / 2) * J ν := a3
      _ = _ := by ring
  change -(((X ν).n : ℝ) * (d ν + s) - 1) ≤ -((X ν).n * ((σ + δ - δ / 2) * J ν)) at h2
  linarith

end Lim
end
end MLC.Sib19

/-! ### part D -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full dp Par Wk)
open MLC.Near (Schottky X₀)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad)

variable {C Λ Cc : ℝ}

lemma chart_congr {Z : Near.Cyc C Λ} {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.chart j = Z.chart i := by
  funext s z
  rw [Near.Cyc.chart, Near.Cyc.chart, Near.Cyc.w_congr h, Near.Cyc.δ_congr h]

/-- the middle at level `σ`, in the chart of the edge, in the limit -/
noncomputable def mid (σ : ℝ) : ℂ := X₀ (π + σ * I)

/-- the point of depth `nx - 1` on the external ray of angle `ϑ₀` -/
noncomputable def Sb.w1 {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc) (v : ℂ) (x : ℝ) :
    ℂ :=
  X.B v (dp W.th0 (X.n * x - 1))

lemma im_mid (σ : ℝ) : ((π : ℂ) + σ * I).im = σ ∧ ((π : ℂ) + σ * I).re = π := by simp

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X}
  {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc}
  {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

/--
points near the middle of an edge, in its chart, are points of the collar with parameters near the
middle
-/
lemma near_mid (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0,
      ∀ᶠ ν in F,
        ∀ (i : ℤ) (z : ℂ),
          ‖(X ν).Y.chart i (sJ (J ν)) z - mid σ‖ ≤ η →
            ∃ ω, (X ν).Y.par i (sJ (J ν)) ω = z ∧ ‖ω - (π + σ * I)‖ ≤ ε :=
  by
  have hσ := H.σ_pos
  have hpi := Real.pi_pos
  obtain ⟨e, he, h1⟩ :=
    Near.Cyc.par_near (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := ε)
      (by positivity) hε
  have h2 :=
    H.ev_real (P := fun Z J => ∀ i : ℤ, _)
      (Near.Cyc.real_cutoff
        (h1.and
          (Near.Cyc.par_close (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := e / 2)
            (by positivity) (by positivity) 1)))
  refine ⟨e / 2, by positivity, ?_⟩
  filter_upwards [h2] with ν h2 i z hz
  obtain ⟨h3, h4, -⟩ := h2 i
  obtain ⟨e1, e2⟩ := im_mid σ
  have h5 :=
    h4 (π + σ * I) (by rw [e2, abs_of_pos hpi]; push_cast; linarith)
      (by rw [e1]; constructor <;> linarith)
  exact
    h3 (π + σ * I) (by rw [e2]; constructor <;> linarith)
      (by rw [e1]; constructor <;> linarith) z
      (by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
        rw [norm_sub_rev (mid σ)]; rw [mid] at hz ⊢; linarith)

/-- points of the collar with parameters near the middle are near the middle in the chart -/
lemma mid_near (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0,
      ∀ᶠ ν in F,
        ∀ (i : ℤ) (ω : ℂ),
          ‖ω - (π + σ * I)‖ ≤ η →
            ‖(X ν).Y.chart i (sJ (J ν)) ((X ν).Y.par i (sJ (J ν)) ω) - mid σ‖ ≤ ε :=
  by
  have hσ := H.σ_pos
  have hpi := Real.pi_pos
  have h2 :=
    H.ev_real (P := fun Z J => ∀ i : ℤ, _)
      (Near.Cyc.real_cutoff
        (Near.Cyc.par_close (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := ε / 2)
          (by positivity) (by positivity) 1))
  have h3 : ContinuousAt X₀ (π + σ * I) :=
    (Near.hasDerivAt_X₀ (by simpa using hσ)).continuousAt
  obtain ⟨η, hη, h4⟩ := Metric.continuousAt_iff.1 h3 (ε / 2) (by positivity)
  refine ⟨min (η / 2) (min (π / 2) (σ / 2)), by positivity, ?_⟩
  filter_upwards [h2] with ν h2 i ω hω
  simp only [le_min_iff] at hω
  obtain ⟨e1, e2⟩ := im_mid σ
  have h5 := abs_le.1 ((abs_re_le_norm _).trans hω.2.1)
  have h6 := abs_le.1 ((abs_im_le_norm _).trans hω.2.2)
  rw [sub_re, e2] at h5
  rw [sub_im, e1] at h6
  have h7 :=
    (h2 i).1 ω (by rw [abs_le]; push_cast; constructor <;> linarith)
      ⟨by linarith, by linarith⟩
  have h8 := h4 (x := ω) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm] at h8
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X₀ ω) _).trans ?_
  rw [mid]; linarith

/--
**the ray of angle `ϑ₀`**: by Propositions 17.9(a) and 17.12 the point of depth `nx - 1`, `x/J →
σ`, tends to the middle of the edge
`(w_{1-h}, w_1)` -/
lemma ray_pos (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒) {x : ι → ℝ}
    (hx : Tendsto (fun ν => x ν / J ν) F (𝓝 σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in F,
      ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 ((-1 / J ν : ℝ) : ℂ) (x ν)) -
            mid σ‖ ≤
        ε :=
  by
  have hσ := H.σ_pos
  obtain ⟨η, hη, h1⟩ := H.mid_near hC hS (half_pos hε)
  obtain ⟨k₁, K₁, -, h12⟩ := Full.prop_17_12 hC hS hE
  have h9 :=
    H.ev_sat (D := D) (P := fun X _ J => ∀ t ∈ Icc (σ / 2) (2 * σ), ∀ j : ℤ, _)
      (Near.Cyc.prop_17_9 hC hS hE (a := σ / 2) (b := 2 * σ) (ε := η / 2) (by positivity)
        (by positivity))
  set t : ι → ℝ := fun ν => x ν / J ν - 1 / ((X ν).n * J ν) with ht
  have htl : Tendsto t F (𝓝 σ) :=
    by
    have h2 : Tendsto (fun ν => 1 / ((X ν).n * J ν)) F (𝓝 0) := by
      simp only [one_div]; exact (H.n_top.atTop_mul_atTop₀ H.J_top).inv_tendsto_atTop
    simpa only [sub_zero] using hx.sub h2
  filter_upwards [h1, h9,
    htl.eventually (Icc_mem_nhds (by linarith : σ / 2 < σ) (by linarith : σ < 2 * σ)),
    Metric.tendsto_nhds.1 htl (η / 2) (by positivity), H.ev_small,
    H.k_top.eventually_ge_atTop k₁] with ν a1 a2 a3 a4 a5 a6
  obtain ⟨Φ, a, P, Wa⟩ := (W ν).wake
  obtain ⟨-, -, -, ⟨m, hm⟩, h3⟩ := h12 (X ν) (hX ν) a6 Φ _ _ a P Wa
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a5.1
  obtain ⟨-, ⟨ω, h4, h5⟩, -⟩ := a2 (t ν) a3 ((X ν).ix true + 1)
  have hn : (0 : ℝ) < (X ν).n := by exact_mod_cast (X ν).Y.n_pos
  have e1 :
    (X ν).sat.p (J ν) (t ν) ((X ν).ix true + 1) = (W ν).w1 ((-1 / J ν : ℝ) : ℂ) (x ν) :=
    by
    rw [Near.Cyc.Sat.p, ← hv3]
    refine ((X ν).pt_eq _ _ _ hv1 hv2).trans ?_
    refine ((X ν).bot _ hv1).congr ?_ (by rw [(W ν).G_zero hv1 hv2]; positivity) ⟨m, hm⟩
    change ((X ν).n : ℝ) * t ν * J ν = _
    simp only [ht]; field_simp
  rw [h3] at h5
  rw [← e1, h5]
  refine (a1 _ ω ?_).trans (by linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((π : ℂ) + t ν * I) _).trans ?_
  have : ‖((π : ℂ) + t ν * I) - (π + σ * I)‖ ≤ η / 2 :=
    by
    rw [show ((π : ℂ) + t ν * I) - (π + σ * I) = ((t ν - σ : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, norm_I, mul_one, norm_real]
    rw [Real.dist_eq] at a4; exact a4.le
  linarith

/--
**the point at `s = -4`**, [Jas26b, proof of Lemma 19.2], with Koebe's theorem in place of the
hyperbolic density of `ℂ \ {0, 1}`
-/
lemma start (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in F,
      ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (-4) (Real.exp (-1 / J ν))) -
            mid σ‖ ≤
        ε :=
  by
  have hpi := Real.pi_pos
  have hx : Tendsto (fun ν => ((d ν : ℝ) - 4) / J ν) F (𝓝 σ) :=
    by
    have h1 : Tendsto (fun ν => 4 / J ν) F (𝓝 0) := H.J_top.const_div_atTop 4
    simpa [sub_div] using H.dJ.sub h1
  set A := ‖mid σ‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  have hsm : Tendsto (fun ν => 32 * A * (π * (2 : ℝ) ^ (-(3 * (X ν).n : ℝ)))) F (𝓝 0) :=
    by
    have h1 : Tendsto (fun ν => (2 : ℝ) ^ (-(3 * (X ν).n : ℝ))) F (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
        (tendsto_neg_atTop_atBot.comp (H.n_top.const_mul_atTop (by norm_num)))
    simpa using (h1.const_mul π).const_mul (32 * A)
  filter_upwards [H.ray_pos hC hS hE hx (lt_min (half_pos hε) one_pos), H.ev_small,
    hsm.eventually_lt_const (half_pos hε), H.d_top.eventually_ge_atTop 5,
    H.n_top.eventually_ge_atTop 2] with ν a1 a2 a3 a4 a5
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a2.1
  have T := bot_sib ((X ν).bot _ hv1)
  have hG0 := (W ν).G_zero hv1 hv2
  set v : ℂ := ((-1 / J ν : ℝ) : ℂ)
  set n : ℝ := ((X ν).n : ℝ) with hn
  set ω := dp (W ν).th0 (n * ((d ν : ℝ) - 4) - 1) with hω
  have hd4 : (4 : ℕ) ≤ d ν := by exact_mod_cast (by linarith : (4 : ℝ) ≤ d ν)
  have hωre : ω.re = 2 ^ (-(n * ((d ν : ℝ) - 4) - 1)) := ParamRays.dp_re _ _
  have hω0 : 0 < ω.re := by rw [hωre]; positivity
  have hzeq : (W ν).yz (d ν) (-4) = dp ((W ν).ga (d ν)) (n * ((d ν : ℝ) - 4) - 1) := by
    rw [Sb.yz]; congr 1
  have hgb :=
    Sib.gam_bounds (n := (X ν).n) (X ν).Y.n_pos (W ν).AB (W ν).B_lt (W ν).q2
      (show 1 ≤ d ν by omega) (H.dq ν)
  have hgb0 : 0 ≤ (W ν).ga (d ν) - (W ν).th0 := hgb.1.le
  have hdif : ‖(W ν).yz (d ν) (-4) - ω‖ ≤ 2 * π * 2 ^ (-(n * ((d ν : ℝ) - 1))) :=
    by
    rw [hzeq, hω, dp, dp,
      show
        ((((2 : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) : ℝ) : ℂ) +
              2 * π * I * ((W ν).ga (d ν) : ℝ)) -
            ((((2 : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) : ℝ) : ℂ) +
              2 * π * I * ((W ν).th0 : ℝ)) =
          ((2 * π * ((W ν).ga (d ν) - (W ν).th0) : ℝ) : ℂ) * I
        by push_cast; ring,
      norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) hgb0)]
    refine mul_le_mul_of_nonneg_left (hgb.2.1.le.trans ?_) (by positivity)
    rw [Real.rpow_neg two_pos.le, ← Real.rpow_natCast, one_div, hn]
    refine le_of_eq ?_
    congr 2; push_cast [Nat.cast_sub (show 1 ≤ d ν by omega)]; ring
  have hrat : ‖(W ν).yz (d ν) (-4) - ω‖ / ω.re ≤ π * 2 ^ (-(3 * n)) :=
    by
    rw [div_le_iff₀ hω0]
    refine hdif.trans (le_of_eq ?_)
    rw [hωre, mul_assoc π, ← Real.rpow_add two_pos,
      show -(3 * n) + -(n * ((d ν : ℝ) - 4) - 1) = -(n * ((d ν : ℝ) - 1)) + 1 by ring,
      Real.rpow_add two_pos, Real.rpow_one];
    ring
  set Pt := (X ν).Y.w (1 - (X ν).Y.h) (sJ (J ν)) with hPt
  have hcs : (X ν).Y.c (sJ (J ν)) = (X ν).Y.ψ (exp v) := by
    rw [(X ν).Y.c_eq _ a2.2, (Near.Cyc.one_add_exp_sJ hJ0).1, hv3]
  have hGP : (X ν).G v Pt = 0 :=
    by
    have h1 := Near.Cyc.w_bdd (Z := (X ν).Y.toCyc) a2.2 (1 - (X ν).Y.h)
    rw [hcs] at h1
    exact (((X ν).bot _ hv1).lim Pt).eq_zero h1
  have h8 : (2 : ℝ) ^ (-(3 * n)) ≤ 1 / 16 := by
    calc
      (2 : ℝ) ^ (-(3 * n)) ≤ 2 ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = _ := by rw [Real.rpow_neg two_pos.le]; norm_num
  have hkb :=
    T.koebe_pt (ω := ω) (ζ := (W ν).yz (d ν) (-4)) (P := Pt) hω0
      (by
        rw [hωre]
        calc
          (2 : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
          _ = 2 := Real.rpow_one 2)
      (by rw [hG0]; positivity) (by rw [hGP]; positivity)
      (by
        rw [div_le_iff₀ hω0] at hrat
        refine hrat.trans ?_
        have : π * 2 ^ (-(3 * n)) ≤ 1 / 4 := by nlinarith [Real.pi_lt_four]
        nlinarith)
        -- in the chart
  have hδ : (X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν)) ≠ 0 := Near.Cyc.δ_ne a2.2 _
  have hw1 : (X ν).B v ω = (W ν).w1 v ((d ν : ℝ) - 4) := rfl
  have hch :
    ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (-4) (Real.exp (-1 / J ν))) -
          (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))‖ ≤
      ε / 2 :=
    by
    rw [(W ν).y_eq a2.1, Near.Cyc.chart, Near.Cyc.chart, ← sub_div,
      sub_sub_sub_cancel_right, norm_div, div_le_iff₀ (norm_pos_iff.2 hδ), ← hw1]
    refine hkb.trans ?_
    have h9 : ‖(X ν).B v ω - Pt‖ ≤ A * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖ :=
      by
      have h10 :
        ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))‖ ≤ A :=
        by
        have :=
          norm_le_norm_add_norm_sub'
            ((X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))) (mid σ)
        have := a1.trans (min_le_right _ _)
        linarith
      rwa [Near.Cyc.chart, norm_div, div_le_iff₀ (norm_pos_iff.2 hδ)] at h10
    calc
      32 * ‖(X ν).B v ω - Pt‖ * (‖(W ν).yz (d ν) (-4) - ω‖ / ω.re) ≤
          32 * (A * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖) * (π * 2 ^ (-(3 * n))) :=
        by gcongr
      _ = 32 * A * (π * 2 ^ (-(3 * n))) * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖ := by ring
      _ ≤ _ := by gcongr
  refine
    (norm_sub_le_norm_sub_add_norm_sub _
          ((X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))) _).trans
      ?_
  have := a1.trans (min_le_left _ _)
  linarith

end Lim
end MLC.Sib19

/-! ### part E -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full dp Par Wk)
open MLC.Near (Schottky X₀)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad)

variable {C Λ Cc : ℝ}

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X}
  {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc}
  {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

lemma good {a c b : ℝ} (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∀ᶠ ν in F, Near.Cyc.Good (X ν).Y.toCyc (sJ (J ν)) a c b :=
  H.ev_real (P := fun Z J => Near.Cyc.Good Z (sJ J) a c b) (Near.Cyc.good_real hC hS ha hac hcb)

omit H in
lemma same_edge (Z : Near.Cyc C Λ) : Z.Same 1 (1 - Z.h) :=
  ⟨-1, by rw [show (1 : ℤ) - Z.h - (1 + -1 * Z.h) = 0 by ring]; exact dvd_zero _⟩

/--
**Lemma 19.2, the level**: for every `η` the points `y_d(s)`, `-4 ≤ s ≤ M`, lie in
`ΔBar_{e^{σ-η}}` and not in `ΔBar_{e^{σ+η}}`
-/
lemma level (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {η : ℝ}
    (hη : 0 < η) (hησ : 4 * η ≤ σ) :
    ∀ᶠ ν in F,
      ∀ s ∈ Icc (-4) (M ν),
        (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - η) ∧
          (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + η) :=
  by
  have hσ := H.σ_pos
  obtain ⟨e, he, h1⟩ := H.near_mid hC hS (half_pos hη)
  filter_upwards [h1, H.start hC hS hE he,
    H.no_level hC hS hSl hU hCc hI (lam := σ - η) (δ := η / 20) (by positivity)
      (by linarith) (by linarith),
    H.upper hC hS hη, H.ev_small,
    H.good hC hS (a := σ / 4) (c := σ / 2) (b := 2 * σ) (by linarith) (by linarith)
      (by linarith)] with
    ν a1 a2 a3 a4 a5 G s hs
  refine ⟨?_, a4 s hs.2⟩
  obtain ⟨ω, h2, h3⟩ := a1 _ _ a2
  have h4 := abs_le.1 ((abs_im_le_norm _).trans h3)
  rw [sub_im, (im_mid σ).1] at h4
  have h5 :
    (W ν).y (d ν) (-4) (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - η) :=
    by
    rw [← Near.Cyc.inside_same (same_edge (X ν).Y.toCyc), ← h2]
    exact G.up_in _ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩
  refine
    Near.Cyc.Collars.conn_inside (S :=
      (fun s : ℝ => (W ν).y (d ν) s (Real.exp (-1 / J ν))) '' Icc (-4) (M ν))
      (isPreconnected_Icc.image _ ((W ν).y_cont a5.1 (d ν)).continuousOn) ?_
      ⟨-4, ⟨le_rfl, hs.1.trans hs.2⟩, rfl⟩ h5 ⟨s, hs, rfl⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s', hs', rfl⟩ ⟨ω', h6, h7⟩
  exact a3 s' hs'.1 ω' (by rw [h6]; constructor <;> linarith) h7

/-- each `y_d(s)` is near the middle of some edge at `α_1` -/
lemma some_edge (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ν in F,
      ∀ s ∈ Icc (-4) (M ν),
        ∃ i : ℤ,
          ‖(X ν).Y.chart i (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) - mid σ‖ ≤
            ε :=
  by
  have hσ := H.σ_pos
  obtain ⟨e, he, h1⟩ := H.mid_near hC hS hε
  set η := min (e / 2) (σ / 4) with hη
  have hη0 : 0 < η := by positivity
  have e1 : η ≤ e / 2 := min_le_left _ _
  have e2 : η ≤ σ / 4 := min_le_right _ _
  filter_upwards [h1, H.level hC hS hSl hU hCc hI hE hη0 (by linarith),
    H.ev_real
      (Near.Cyc.lemma_17_3 (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := e / 2)
        (by positivity) (by positivity)),
    H.good hC hS (a := σ / 4) (c := σ / 2) (b := 2 * σ) (by linarith) (by linarith)
      (by linarith)] with
    ν a1 a2 a3 G s hs
  obtain ⟨b1, b2⟩ := a2 s hs
  obtain ⟨lam, hl, ω, hω, h2⟩ :=
    G.between 1 (l₁ := σ - η) (l₂ := σ + η) ⟨by linarith, by linarith⟩ (by linarith)
      (by linarith) b1 b2
  obtain ⟨m, ω₁, rfl, hre, him⟩ := Near.Cyc.re_red ω
  rw [Near.Cyc.par_shift] at h2
  have hlam : ω₁.im = lam := by rw [him, hω]
  have hmov : Near.Cyc.Mov (X ν).Y.toCyc ((W ν).y (d ν) s) :=
    by
    have := ((W ν).movseq (d ν) s).mov 0
    simp only [mul_zero, pow_zero, one_mul] at this; exact this
  have h3 :=
    (a3 _ hmov _ ω₁.re hre ω₁.im ⟨by linarith [hl.1], by linarith [hl.2]⟩
          (by rw [re_add_im]; exact h2)).1.1
  refine ⟨1 + m * (X ν).Y.h, ?_⟩
  rw [h2]
  refine a1 _ ω₁ ((norm_le_abs_re_add_abs_im _).trans ?_)
  rw [sub_re, sub_im, (im_mid σ).1, (im_mid σ).2]
  have : |ω₁.im - σ| ≤ e / 2 := by rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  linarith

/-- **Lemma 19.2, the position**: the edge is `(w_{1-h}, w_1)` for all `s`, by continuity -/
lemma edge (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ν in F,
      ∀ s ∈ Icc (-4) (M ν),
        ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) -
              mid σ‖ ≤
          ε :=
  by
  have hσ := H.σ_pos
  set e := min ε (1 / 64) with he
  have he0 : 0 < e := by positivity
  have e1 : e ≤ ε := min_le_left _ _
  have e2 : e ≤ 1 / 64 := min_le_right _ _
  obtain ⟨r, hr, h1⟩ := H.mid_near hC hS (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [h1, H.some_edge hC hS hSl hU hCc hI hE he0, H.start hC hS hE he0,
    H.ev_small,
    H.ev_real (Near.Cyc.prop_17_9_c (C := C) (Λ := Λ) hC hS (a := σ) (b := σ) hσ)] with ν a1
    a2 a3 a4 a5 s hs
  set g : ℝ → ℝ := fun s =>
    ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) -
        mid σ‖ with
    hg
  have hgc : Continuous g := by
    have := (W ν).y_cont a4.1 (d ν)
    simp only [hg, Near.Cyc.chart]
    fun_prop
  have key : ∀ s ∈ Icc (-4) (M ν), g s ≤ e ∨ 1 / 16 ≤ g s := fun s hs =>
    by
    obtain ⟨i, hi⟩ := a2 s hs
    by_cases hd : ((X ν).Y.n : ℤ) ∣ (1 - (X ν).Y.h) - i
    · left; simp only [hg]; rwa [chart_congr hd]
    right
    by_contra! hlt
    have c1 := a1 i (π + σ * I) (by simpa using hr.le)
    have c2 := a1 (1 - (X ν).Y.h) (π + σ * I) (by simpa using hr.le)
    have b1 :
      ‖(X ν).Y.chart i (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) -
            (X ν).Y.chart i (sJ (J ν)) ((X ν).Y.par i (sJ (J ν)) (π + σ * I))‖ ≤
        1 / 8 :=
      by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
      rw [norm_sub_rev (mid σ)]; linarith
    have b2 :
      ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) -
            (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν))
              ((X ν).Y.par (1 - (X ν).Y.h) (sJ (J ν)) (π + σ * I))‖ ≤
        1 / 8 :=
      by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
      rw [norm_sub_rev (mid σ)]; simp only [hg] at hlt; linarith
    exact (Set.disjoint_left.1 (a5 σ ⟨le_rfl, le_rfl⟩ σ ⟨le_rfl, le_rfl⟩ i _ hd) b1) b2
  rcases key s hs with h | h
  · exact h.trans e1
  exfalso
  have h0 : g (-4) ≤ 1 / 32 := a3.trans (by linarith)
  obtain ⟨s', hs', h2⟩ :=
    intermediate_value_Icc hs.1 hgc.continuousOn
      (show (1 / 32 : ℝ) ∈ Icc (g (-4)) (g s) from ⟨h0, by linarith⟩)
  rcases key s' ⟨hs'.1, hs'.2.trans hs.2⟩ with h3 | h3 <;> linarith

/--
**[Jas26b, Lemma 19.2]**, in the limit setting `Lim`: `y_d(s)` has level `σ + o(1)`, and in the
chart of the edge `(w_{1-h}, w_1)` it is
within `o(1)` of the point of depth `nd - 1` on the external ray of angle `ϑ₀`; both uniformly for
`-4 ≤ s ≤ M`, `M = o(d)`.
-/
theorem lemma_19_2 (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ε : ℝ}
    (hε : 0 < ε) (hεσ : 4 * ε ≤ σ) :
    ∀ᶠ ν in F,
      ∀ s ∈ Icc (-4) (M ν),
        ((W ν).y (d ν) s (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - ε) ∧
            (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + ε)) ∧
          ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν))
                  ((W ν).y (d ν) s (Real.exp (-1 / J ν))) -
                (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν))
                  ((W ν).w1 ((-1 / J ν : ℝ) : ℂ) (d ν))‖ ≤
            ε :=
  by
  filter_upwards [H.level hC hS hSl hU hCc hI hE hε hεσ,
    H.edge hC hS hSl hU hCc hI hE (half_pos hε), H.ray_pos hC hS hE H.dJ (half_pos hε)] with
    ν a1 a2 a3 s hs
  refine ⟨a1 s hs, (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_⟩
  rw [norm_sub_rev (mid σ)]
  linarith [a2 s hs]

end Lim
end MLC.Sib19

/-! ### part G -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full dp Par Wk Pw rhs sg)
open MLC.Near (Schottky X₀)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad br uu ee nx)

variable {C Λ Cc : ℝ}

/-- the limit in (19.5) -/
noncomputable def lim5 (a : ℂ) : ℂ := -(1 / 2) + a / (2 * π * I)

/-- the left side of (19.5) as a function of `a = dv` -/
noncomputable def Sb.g5 {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc) (d : ℕ) (s : ℝ)
    (a : ℂ) : ℂ :=
  (X.B (a / d) (W.yz d s) - uu X.Y d 1 (a / d)) / ee X.Y d 1 (a / d)

/-- **the left side of (19.5) is defined, holomorphic and omits `0` and `1`** on `|a| ≤ 1`
-/
lemma omits (hC : 0 < C) (hS : Schottky) :
    ∃ k₀ J₀ : ℕ,
      1 ≤ J₀ ∧
        ∀ (X : Full C Λ) (D : Disks X.sat) (W : Sb X D Cc),
          k₀ ≤ X.k →
            ∀ d : ℕ,
              J₀ ≤ d →
                ∀ s : ℝ,
                  s ≤ d - 1 →
                    ∀ a : ℂ,
                      ‖a‖ ≤ 1 →
                        ‖a / d‖ < rad Λ ∧
                          X.G (a / d) 0 < (2 : ℝ) ^ (-(X.n * (d + s) - 1)) ∧
                            X.G (a / d) 0 < (2 : ℝ) ^ (-(X.n * (3 * d) : ℝ)) ∧
                              ee X.Y d 1 (a / d) ≠ 0 ∧
                                DifferentiableAt ℂ (W.g5 d s) a ∧
                                  W.g5 d s a ≠ 0 ∧ W.g5 d s a ≠ 1 :=
  by
  have hpi := Real.pi_gt_three
  obtain ⟨k₁, J₁, h1, H1⟩ :=
    ParamRays.Full.green_lt (C := C) (Λ := Λ) hC hS (R₀ := 1) (M := 3) one_pos (by norm_num)
      (by linarith)
  obtain ⟨k₂, J₂, h2, H2⟩ :=
    Visits.prop_16_5_a (C := C) (Λ := Λ) hC hS (ε := 1) one_pos (by linarith) 1 one_pos
  refine
    ⟨max k₁ k₂, max J₁ J₂, h1.trans (le_max_left _ _), fun X D W hk d hd s hs a ha => ?_⟩
  simp only [max_le_iff] at hk hd
  have hd1 : 1 ≤ d := h1.trans hd.1
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hJv : (d : ℂ) * (a / d) = a := mul_div_cancel₀ _ hdc
  have hn2 : 2 ≤ X.n := X.Y.two_le.trans (k_le_n X.Y.toCyc)
  have hn : (2 : ℝ) ≤ X.n := by exact_mod_cast hn2
  obtain ⟨hv, hG⟩ := H1 X hk.1 d hd.1 (a / d) (by rwa [hJv])
  have hG3 := hG (3 * d) le_rfl
  obtain ⟨-, he, -⟩ :=
    H2 X.Y hk.2 d hd.2 (a / d) (by rw [hJv]; linarith) 1 (by change 1 < X.n; omega)
  have hG1 : X.G (a / d) 0 < (2 : ℝ) ^ (-(X.n * (d + s) - 1)) :=
    hG3.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  have hre : (W.yz d s).re = (2 : ℝ) ^ (-(X.n * (d + s) - 1)) := ParamRays.dp_re _ _
  have T := X.bot _ hv
  have hgy : X.G (a / d) (X.B (a / d) (W.yz d s)) = (2 : ℝ) ^ (-(X.n * (d + s) - 1)) := by
    rw [T.green _ (by rwa [hre]), hre]
  have hne : ∀ i, i ≤ X.n → X.B (a / d) (W.yz d s) ≠ uu X.Y d i (a / d) := fun i hi h =>
    by
    have h3 := T.G_iter 0 (d * X.n + i)
    change X.G (a / d) (uu X.Y d i (a / d)) = _ at h3
    rw [← h, hgy] at h3
    have h4 : (2 : ℝ) ^ (d * X.n + i) * X.G (a / d) 0 < (2 : ℝ) ^ (-(X.n * (d + s) - 1)) :=
      by
      calc
        (2 : ℝ) ^ (d * X.n + i) * X.G (a / d) 0 <
            (2 : ℝ) ^ (d * X.n + i) * (2 : ℝ) ^ (-(X.n * (3 * d) : ℝ)) :=
          by gcongr
        _ = (2 : ℝ) ^ ((d * X.n + i : ℝ) + -(X.n * (3 * d) : ℝ)) := by
          rw [Real.rpow_add two_pos, ← Real.rpow_natCast]; push_cast; ring
        _ ≤ _ :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (by
              have : (i : ℝ) ≤ X.n := by exact_mod_cast hi
              nlinarith)
    linarith
  have hB : DifferentiableAt ℂ (fun a : ℂ => X.B (a / d) (W.yz d s)) a :=
    by
    have h5 : AnalyticAt ℂ (fun v => X.B v (W.yz d s)) (a / d) :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ => X.B p.1 p.2) (f := fun v => (v, W.yz d s))
        (X.joint _ _ hv (by rwa [hre])) (analyticAt_id.prod analyticAt_const)
    exact
      DifferentiableAt.comp (g := fun v => X.B v (W.yz d s)) (f := fun a : ℂ => a / d) a
        h5.differentiableAt (by fun_prop)
  have hu : ∀ i, DifferentiableAt ℂ (fun a : ℂ => uu X.Y d i (a / d)) a := fun i =>
    DifferentiableAt.comp (g := uu X.Y d i) (f := fun a : ℂ => a / d) a
      (Visits.uu_an X.Y d i hv).differentiableAt (by fun_prop)
  refine
    ⟨hv, hG1, hG3, he, (hB.sub (hu 1)).div ((hu _).sub (hu 1)) he,
      div_ne_zero (sub_ne_zero.2 (hne 1 (by omega))) he, fun h => ?_⟩
  rw [Sb.g5, div_eq_one_iff_eq he, ee, sub_left_inj] at h
  exact hne _ (Nat.mod_lt _ X.Y.n_pos).le h

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X}
  {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc}
  {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

/-- **(19.5) on the negative axis** -/
lemma line5 (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski) (hU : Cusp.Uniformization)
    (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) (hσ1 : σ < 1) (hJd : ∀ ν, J ν = d ν / σ) (hM : ∀ ν, -4 ≤ M ν) :
    Tendsto (fun ν => (W ν).g5 (d ν) (M ν) ((-σ : ℝ) : ℂ)) F (𝓝 (lim5 ((-σ : ℝ) : ℂ))) := by
  have hpi := Real.pi_gt_three
  have hσ := H.σ_pos
  set ξ : ℂ := Real.log σ + π * I with hξ
  have hd := tendsto_natCast_atTop_iff.1 H.d_top
  -- the visits
  have key : ∀ δ > 0, ∀ᶠ ν in F, ‖ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) / (X ν).Y.δ 1 (sJ (J ν))
      - 1‖ ≤ δ ∧
      ‖(uu (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) - (X ν).Y.w 1 (sJ (J ν))) / (X ν).Y.δ 1 (sJ (J ν))
          - Passage.X ξ‖ ≤ δ := fun δ hδ => by
    obtain ⟨k₀, J₀, h⟩ := Passage.e_div_d0 (Visits.passageHyp (C := C) (Λ := Λ) hC hS)
        (Visits.ann_compact σ σ)
      (Visits.ann_cover hσ (by linarith)) one_pos le_rfl hδ
    filter_upwards [H.k_top.eventually_ge_atTop k₀, hd.eventually_ge_atTop (max J₀ 1), H.ev_small]
        with ν h1 h2 h3
    simp only [max_le_iff] at h2
    obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small h3.1
    have hn2 : 2 ≤ (X ν).Y.n := (X ν).Y.two_le.trans (k_le_n (X ν).Y.toCyc)
    have hd0 : (0 : ℝ) < d ν := by exact_mod_cast h2.2
    set s : ℂ := ((Real.log σ - Real.log (d ν) : ℝ) : ℂ) + π * I with hs
    have e0 : Real.exp (Real.log σ - Real.log (d ν)) = 1 / J ν := by
      rw [Real.exp_sub, Real.exp_log hσ, Real.exp_log hd0, hJd ν, one_div_div]
    have e1 : exp s = ((-1 / J ν : ℝ) : ℂ) := by
      rw [hs, exp_add, exp_pi_mul_I, ← ofReal_exp, e0]; push_cast; ring
    have e2 : br s = sJ (J ν) := by
      rw [hs, Visits.br_real (by
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity), e0]
        have : 1 / J ν < rad Λ := by
          have := h3.1; rw [div_lt_iff₀ Visits.rad_pos] at this; rw [div_lt_iff₀ hJ0]; linarith
        have := this.trans_le (min_le_left _ _); linarith), e0, sJ, neg_div]
    have e3 : s + Real.log (d ν) = ξ := by rw [hs, hξ]; push_cast; ring
    have e4 : ξ ∈ Visits.ann σ σ := by
      refine ⟨?_, ?_⟩ <;> simp [hξ]
      linarith
    have h5 := h ⟨(X ν).Y, 1, by omega⟩ h1 (d ν) h2.1 s (by rw [e3]; exact e4) (d ν) (by linarith)
        le_rfl
    rw [Visits.comp_e, Visits.comp_u, e1, e3, Visits.comp_d0, e2] at h5
    refine ⟨by have h7 := h5.1; simp only [Nat.cast_one] at h7; exact h7, ?_⟩
    have h6 : (Visits.comp ⟨(X ν).Y, 1, by omega⟩).w0 s = (X ν).Y.w 1 (sJ (J ν)) := by
      change (X ν).Y.w ((1 : ℕ) : ℤ) (br s) = _
      rw [e2]; norm_num
    rw [h6] at h5
    simpa using h5.2
  have tE : Tendsto (fun ν => ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) / (X ν).Y.δ 1 (sJ (J ν)))
      F (𝓝 1) :=
    Metric.tendsto_nhds.2 fun ε hε => (key (ε / 2) (half_pos hε)).mono fun ν h =>
        by rw [dist_eq_norm]; linarith [h.1]
  have tV : Tendsto (fun ν => (uu (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) - (X ν).Y.w 1 (sJ (J ν)))
      / (X ν).Y.δ 1 (sJ (J ν))) F
      (𝓝 (Passage.X ξ)) :=
    Metric.tendsto_nhds.2 fun ε hε => (key (ε / 2) (half_pos hε)).mono fun ν h =>
        by rw [dist_eq_norm]; linarith [h.2]
  have tY : Tendsto (fun ν => (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (M ν)
      (Real.exp (-1 / J ν)))) F (𝓝 (mid σ)) :=
    Metric.tendsto_nhds.2 fun ε hε => (H.edge hC hS hSl hU hCc hI hE (half_pos hε)).mono fun ν h
        => by
      rw [dist_eq_norm]; linarith [h (M ν) ⟨hM ν, le_rfl⟩]
  have tR : Tendsto (fun ν => (X ν).Y.δ 1 (sJ (J ν)) / (X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν)))
      F (𝓝 1) := by
    have h2 : Tendsto (fun ν => (sJ (J ν)).re) F atBot := by
      refine tendsto_atBot.2 fun r => ?_
      have h4 : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ Z : Near.Cyc C Λ, N ≤ Z.k → ∀ J, J₀ ≤ J → (sJ J).re
          ≤ r := by
        obtain ⟨N, J₀, h1, h⟩ := Near.Cyc.real_cutoff (Near.Cyc.lim_s (C := C) (Λ := Λ) r)
        exact ⟨N, J₀, h1, fun Z hk J hJ => (h Z hk J hJ 0).le⟩
      exact H.ev_real (P := fun _ J => (sJ J).re ≤ r) h4
    have h5 := (Near.Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS).comp (Visits.tendsto_lim (Z :=
        fun ν => (X ν).Y.toCyc)
      (s := fun ν => sJ (J ν)) (fun ν => 1 - ((X ν).Y.h : ℤ)) H.k_top h2)
    refine h5.congr fun ν => ?_
    simp only [Function.comp_apply, sub_add_cancel]
  have hfin := (((tY.sub_const 1).div tR one_ne_zero).sub tV).div tE one_ne_zero
  have hval : ((mid σ - 1) / 1 - Passage.X ξ) / 1 = lim5 ((-σ : ℝ) : ℂ) := by
    have h1 := ParamRays.Pw_line true (σ := 1) (x := Real.log σ)
        one_pos (by rw [Real.exp_log hσ]; linarith)
    have h2 := ParamRays.Pw_sub_X true 1 ξ
    rw [one_mul, Real.exp_log hσ] at h1
    rw [show exp ξ = ((-σ : ℝ) : ℂ) by rw [hξ, exp_add, exp_pi_mul_I,
        ← ofReal_exp, Real.exp_log hσ]; push_cast; ring] at h2
    have h3 : ‖((-σ : ℝ) : ℂ)‖ < 2 * π := by rw [norm_real,
        norm_neg, Real.norm_of_nonneg hσ.le]; linarith
    have h4 : rhs true 1 ((-σ : ℝ) : ℂ) = lim5 ((-σ : ℝ) : ℂ) := by
      rw [rhs, Real.log_one, ParamRays.ell_neg h3, lim5, sg]
      have := I_ne_zero
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [ofReal_one, neg_one_mul, ite_eq_left rfl]; push_cast; field_simp; ring
    rw [← h4, ← h2, hξ, h1, mid, sg, ite_eq_left rfl]; ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [H.ev_small, hd.eventually_ge_atTop 1] with ν a1 a2
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a1.1
  have hδ1 := Near.Cyc.δ_ne (Z := (X ν).Y.toCyc) a1.2 1
  have hδh := Near.Cyc.δ_ne (Z := (X ν).Y.toCyc) a1.2 (1 - (X ν).Y.h)
  have hdc : (d ν : ℝ) ≠ 0 := by have : 0 < d ν := a2; positivity
  have e1 : ((-σ : ℝ) : ℂ) / (d ν : ℂ) = ((-1 / J ν : ℝ) : ℂ) :=
    by rw [hJd ν, ← ofReal_natCast, ← ofReal_div]; congr 1; field_simp
  have e2 : (X ν).Y.w 1 (sJ (J ν)) = (X ν).Y.w (1 - (X ν).Y.h) (sJ (J ν)) + (X ν).Y.δ (1 - (X
      ν).Y.h) (sJ (J ν)) := by
    rw [Near.Cyc.δ, sub_add_cancel]; ring
  simp only [Pi.div_apply]
  rw [Sb.g5, e1, ← (W ν).y_eq a1.1, Near.Cyc.chart, e2]
  by_cases he : ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) = 0
  · rw [he, zero_div, div_zero, div_zero]
  field_simp; ring

end Lim
end MLC.Sib19

/-! ### part H -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full dp Par Wk Pw rhs sg)
open MLC.Near (Schottky X₀)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad br uu ee nx)

variable {C Λ Cc : ℝ}

lemma lim5_diff : Differentiable ℂ lim5 := by unfold lim5; fun_prop

/-- **Lemma 19.3 along sequences** -/
lemma lim_19_3 {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C)
    (hS : Schottky) (hSl : Slodkowski) (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν)) Cc} {d : ℕ → ℕ} {s : ℕ → ℝ}
    (hk : Tendsto (fun ν => (X ν).k) U atTop)
    (hdU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) U atTop)
    (hs : Tendsto (fun ν => s ν / d ν) U (𝓝 0)) (hs4 : ∀ ν, -4 ≤ s ν)
    (hdq : ∀ ν, d ν ≤ (W ν).q) {a : ℕ → ℂ} {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1)
    (ha : Tendsto a U (𝓝 a₀)) :
    Tendsto (fun ν => (W ν).g5 (d ν) (s ν) (a ν)) U (𝓝 (lim5 a₀)) :=
  by
  have hdr : Tendsto (fun ν => (d ν : ℝ)) U atTop :=
    tendsto_atTop_mono (fun ν => div_le_self (Nat.cast_nonneg _) (X ν).one_le) hdU
  have hd := tendsto_natCast_atTop_iff.1 hdr
  have hline :
    ∀ σ : ℝ,
      0 < σ →
        σ < 1 →
          Tendsto (fun ν => (W ν).g5 (d ν) (s ν) ((-σ : ℝ) : ℂ)) U
            (𝓝 (lim5 ((-σ : ℝ) : ℂ))) :=
    fun σ h0 h1 =>
    by
    have H : Lim (U : Filter ℕ) X hX W (fun ν => (d ν : ℝ) / σ) d s σ :=
      { σ_pos := h0
        k_top := hk
        J_top := hdr.atTop_div_const h0
        dU := hdU
        dJ := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hdr.eventually_gt_atTop 0] with ν h2
          field_simp
        Md := hs
        dq := hdq }
    exact H.line5 hC hS hSl hU hCc hI hE h1 (fun _ => rfl) hs4
  obtain ⟨k₀, J₀, hJ₀, hom⟩ := omits (C := C) (Λ := Λ) (Cc := Cc) hC hS
  have hgood :
    ∀ᶠ ν in U,
      ∀ z ∈ ball (0 : ℂ) 1,
        DifferentiableAt ℂ ((W ν).g5 (d ν) (s ν)) z ∧
          (W ν).g5 (d ν) (s ν) z ≠ 0 ∧ (W ν).g5 (d ν) (s ν) z ≠ 1 :=
    by
    filter_upwards [hk.eventually_ge_atTop k₀, hd.eventually_ge_atTop J₀,
      hs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hdr.eventually_ge_atTop 2] with ν h1 h2 h3 h4 z hz
    rw [div_lt_iff₀ (by linarith)] at h3
    obtain ⟨-, -, -, -, h5⟩ :=
      hom (X ν) _ (W ν) h1 (d ν) h2 (s ν) (by linarith) z
        (by rw [mem_ball_zero_iff] at hz; exact hz.le)
    exact h5
  set c : ℂ := ((-(1 / 2) : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = 1 / 2 := by rw [hc, norm_real]; norm_num
  have hcm : c ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hcn]; norm_num
  have hb :
    ∀ z ∈ ball (0 : ℂ) 1,
      ∃ r > 0,
        ball z r ⊆ ball 0 1 ∧
          ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖(W ν).g5 (d ν) (s ν) y‖ ≤ S :=
    by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    set m := max ‖z‖ (1 / 2) with hm
    have hm1 : m < 1 := max_lt hz (by norm_num)
    set r := (1 - m) / 3 with hr
    have hr0 : 0 < r := by simp only [hr]; linarith
    have hzm : ‖z‖ ≤ m := le_max_left _ _
    have hyc : ∀ y ∈ ball z r, ‖y‖ < m + r := fun y hy =>
      by
      rw [mem_ball_iff_norm] at hy
      have := norm_add_le (y - z) z
      rw [sub_add_cancel] at this; linarith
    have hmr : m + 3 * r = 1 := by simp only [hr]; ring
    obtain ⟨S, hS'⟩ := Near.Cyc.along' hS (‖lim5 c‖ + 1) r 2 hr0
    refine ⟨r, hr0, fun y hy => by rw [mem_ball_zero_iff]; linarith [hyc y hy], S, ?_⟩
    filter_upwards [hgood, Visits.ev_le (hline (1 / 2) (by norm_num) (by norm_num))] with ν
      h2 h3 y hy
    refine
      hS' _ c y ((norm_sub_le _ _).trans (by rw [hcn]; linarith [hyc y hy]))
        (fun x hx => ?_) h3
    have h4 : ball x r ⊆ ball 0 1 := fun t ht =>
      by
      have h5 : x ∈ closedBall (0 : ℂ) (m + r) :=
        (convex_closedBall _ _).segment_subset
          (by rw [mem_closedBall_zero_iff, hcn]; linarith [le_max_right ‖z‖ (1 / 2)])
          (by rw [mem_closedBall_zero_iff]; exact (hyc y hy).le) hx
      rw [mem_closedBall_zero_iff] at h5
      rw [mem_ball_iff_norm] at ht
      rw [mem_ball_zero_iff]
      have := norm_add_le (t - x) x
      rw [sub_add_cancel] at this; linarith
    exact
      ⟨fun t ht => (h2 t (h4 ht)).1.differentiableWithinAt, fun t ht => (h2 t (h4 ht)).2⟩
  obtain ⟨G, hGd, hG1, hG2, -⟩ :=
    Visits.holo_limit' U (hgood.mono fun ν h z hz => (h z hz).1.differentiableWithinAt) hb
  have heq : EqOn G lim5 (ball 0 1) :=
    by
    refine
      (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        (lim5_diff.differentiableOn.analyticOnNhd isOpen_ball)
        (convex_ball 0 1).isPreconnected hcm ?_
    have h1 : Tendsto (fun x : ℝ => ((-x : ℝ) : ℂ)) (𝓝[≠] (1 / 2)) (𝓝[≠] c) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact
          ((by fun_prop : Continuous fun x : ℝ => ((-x : ℝ) : ℂ)).tendsto _).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (neg_injective (ofReal_injective h))
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (1 / 2), x ∈ Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ ?_) (hline x hx.1 hx.2)
    rw [mem_ball_zero_iff, norm_real, norm_neg, Real.norm_of_nonneg hx.1.le]; exact hx.2
  have hm0 : a₀ ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff]
  have := hG2 a a₀ hm0 ha
  rwa [heq hm0] at this

/--
**[Jas26b, Lemma 19.3]** with `ε = 1` (the paper: `ε ≤ π/7`), on `|a| ≤ r < 1`, `a = dv`. "Records
`p → ∞`, `U = o(d)`, `s = o(d)`" are the
cutoffs `N ≤ k`, `K·U ≤ d`, `s ≤ κ d`, which depend on `r` and `δ` only. The point `y_d(s)` is
defined: `G_c(0) < 2^{1-n(d+s)}`.
-/
theorem lemma_19_3 {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C)
    (hS : Schottky) (hSl : Slodkowski) (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {r δ : ℝ} (hr : r < 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (K κ : ℝ),
      1 ≤ K ∧
        0 < κ ∧
          ∀ (X : Full C Λ) (hX : X.sat ∈ 𝓒) (W : Sb X (D _ hX) Cc),
            N ≤ X.k →
              ∀ d : ℕ,
                K * X.U ≤ d →
                  d ≤ W.q →
                    ∀ s : ℝ,
                      -4 ≤ s →
                        s ≤ κ * d →
                          ∀ v : ℂ,
                            ‖(d : ℂ) * v‖ ≤ r →
                              ‖v‖ < rad Λ ∧
                                X.G v 0 < (2 : ℝ) ^ (-(X.n * (d + s) - 1)) ∧
                                  ee X.Y d 1 v ≠ 0 ∧
                                    ‖(X.B v (W.yz d s) - uu X.Y d 1 v) / ee X.Y d 1 v -
                                          (-(1 / 2) + d * v / (2 * π * I))‖ ≤
                                      δ :=
  by
  obtain ⟨k₀, J₀, hJ₀, hom⟩ := omits (C := C) (Λ := Λ) (Cc := Cc) hC hS
  by_contra hcon
  push Not at hcon
  have hpos : ∀ ν : ℕ, (0 : ℝ) < 1 / (ν + 2) := fun ν => by positivity
  choose X hX W hk d hd hdq s hs hs' v hv hbad using fun ν : ℕ =>
    hcon (max ν k₀) (max (ν : ℝ) (max J₀ 4)) (1 / (ν + 2))
      (by
        have : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
        exact this.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (hpos ν)
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hUt : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hdge : ∀ ν : ℕ, max (ν : ℝ) (max J₀ 4) ≤ (d ν : ℝ) / (X ν).U := fun ν => by
    rw [le_div_iff₀ (by linarith [(X ν).one_le])]; exact hd ν
  have hdge' : ∀ ν : ℕ, max (ν : ℝ) (max J₀ 4) ≤ (d ν : ℝ) := fun ν =>
    (hdge ν).trans (div_le_self (Nat.cast_nonneg _) (X ν).one_le)
  have hd4 : ∀ ν, (4 : ℝ) ≤ d ν := fun ν =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hdge' ν)
  have hdJ : ∀ ν, J₀ ≤ d ν := fun ν => by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (hdge' ν)
  have hk' : Tendsto (fun ν => (X ν).k) U atTop :=
    (tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hk ν)) tendsto_id).mono_left hUt
  have hdU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) U atTop :=
    (tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hdge ν))
          tendsto_natCast_atTop_atTop).mono_left
      hUt
  have hsd : Tendsto (fun ν => s ν / d ν) U (𝓝 0) :=
    by
    have h1 : Tendsto (fun ν => -4 / (d ν : ℝ)) U (𝓝 0) :=
      Tendsto.const_div_atTop
        ((tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hdge' ν))
              tendsto_natCast_atTop_atTop).mono_left
          hUt)
        _
    have h2 : Tendsto (fun ν : ℕ => 1 / ((ν : ℝ) + 2)) U (𝓝 0) :=
      (Tendsto.const_div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _).mono_left
        hUt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun ν => ?_) fun ν => ?_
    · exact div_le_div_of_nonneg_right (hs ν) (Nat.cast_nonneg _)
    · exact (div_le_iff₀ (by linarith [hd4 ν])).2 (hs' ν)
  obtain ⟨a₀, ha₀, ha⟩ :=
    Visits.exists_ulim U (x := fun ν => (d ν : ℂ) * v ν) (Eventually.of_forall hv)
  have hfin :=
    lim_19_3 hC hS hSl hU hCc hI hE U (hX := hX) (W := W) hk' hdU hsd hs hdq
      (ha₀.trans_lt hr) ha
  have hl : Tendsto (fun ν => lim5 ((d ν : ℂ) * v ν)) U (𝓝 (lim5 a₀)) :=
    (lim5_diff.continuous.tendsto _).comp ha
  have h0 := (hfin.sub hl).norm
  rw [sub_self, norm_zero] at h0
  obtain ⟨ν, h1⟩ := (h0.eventually_lt_const hδ).exists
  have hdc : (d ν : ℂ) ≠ 0 :=
    by
    have : (d ν : ℝ) ≠ 0 := by linarith [hd4 ν]
    exact_mod_cast this
  have hdv : (d ν : ℂ) * v ν / d ν = v ν := by field_simp
  have hsν : s ν ≤ (d ν : ℝ) - 1 :=
    by
    have h2 : 1 / ((ν : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)])
    have h3 : 1 / ((ν : ℝ) + 2) * d ν ≤ 1 / 2 * d ν :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    linarith [hs' ν, hd4 ν]
  obtain ⟨b1, b2, -, b3, -⟩ :=
    hom (X ν) _ (W ν) ((le_max_right _ _).trans (hk ν)) (d ν) (hdJ ν) (s ν) hsν _
      ((hv ν).trans hr.le)
  rw [hdv] at b1 b2 b3
  have h4 := hbad ν b1 b2 b3
  rw [Sb.g5, hdv, lim5] at h1
  linarith

end MLC.Sib19

/-! ### part I -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full Par Wk)
open MLC.Near (Schottky)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad br uu ee nx)
open MLC.SibP (Rec Fam Lg Tq pos l1 ls)
open MLC.Chains (UU ll JJ)

variable {C Λ Cc : ℝ}

/-! ## The records of Sections 19 and 20 of an actual component -/

/-- the record of `SiblingPassage` of the component `X` with the data `W` -/
noncomputable def Sb.toRec {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc) : Rec where
  k := X.k
  n := X.n
  h := nx X.Y 0
  p := W.p
  q := W.q
  A := W.A
  B := W.B
  c := fun v => X.Y.ψ (exp v)
  w0 := fun s => X.Y.w ((0 : ℕ) : ℤ) (br s)
  wh := fun s => X.Y.w (((0 : ℕ) : ℤ) + X.Y.h) (br s)
  w2h := fun s => X.Y.w (((0 : ℕ) : ℤ) + X.Y.h + X.Y.h) (br s)
  Bo := X.B
  G := X.G

namespace Sb
variable {X : Full C Λ} {D : Disks X.sat} (W : Sb X D Cc)

lemma toRec_comp : W.toRec.comp = Visits.comp ⟨X.Y, 0, X.Y.n_pos⟩ := rfl

lemma toRec_u (j : ℕ) (v : ℂ) : W.toRec.comp.u j v = uu X.Y j 0 v := by
  rw [toRec_comp, Visits.comp_u]
lemma toRec_e (j : ℕ) (v : ℂ) : W.toRec.comp.e j v = ee X.Y j 0 v := by
  rw [toRec_comp, Visits.comp_e]; rfl
lemma toRec_y (v : ℂ) (d : ℕ) (s : ℝ) : W.toRec.y v d s = X.B v (W.yz d s) := rfl

end Sb

/-- the hypotheses of Section 16 for a subfamily -/
lemma pull {κ ι : Type*} {S : ι → Passage.Comp} {r : ℝ} (H : Passage.PassageHyp S r) (g : κ → ι) :
    Passage.PassageHyp (fun i => S (g i)) r where
  r_pos := H.r_pos
  analytic := fun i => H.analytic (g i)
  analytic_z0 := fun i => H.analytic_z0 (g i)
  analytic_zh := fun i => H.analytic_zh (g i)
  fixed := fun i => H.fixed (g i)
  mult := fun i => H.mult (g i)
  d0_ne := fun i => H.d0_ne (g i)
  lemma_16_4 := fun ε h h' => by
    obtain ⟨a, b, h1⟩ := H.lemma_16_4 ε h h'; exact ⟨a, b, fun i => h1 (g i)⟩
  prop_15_5b := fun δ h => by
    obtain ⟨a, b, h0, h1⟩ := H.prop_15_5b δ h; exact ⟨a, b, h0, fun i => h1 (g i)⟩
  prop_15_6a := fun A δ h => by
    obtain ⟨a, b, h0, h1⟩ := H.prop_15_6a A δ h; exact ⟨a, b, h0, fun i => h1 (g i)⟩
  prop_16_3 := fun K h h' r' h2 h3 δ h4 => by
    obtain ⟨a, b, h1⟩ := H.prop_16_3 K h h' r' h2 h3 δ h4; exact ⟨a, b, fun i => h1 (g i)⟩

/--
**The hypotheses `SibP.Fam` of Sections 19 and 20 hold for every family of components with the
data `Sb`**: they are Lemma 16.4,
Propositions 16.5(a), 17.10, 17.12 and 14.1(a), proved in `Visits`, `ParamRays`, `SiblingAngles`.
-/
theorem fam {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky)
    (hE : Entry 𝓒) {ι : Type*} {X : ι → Full C Λ} (hX : ∀ i, (X i).sat ∈ 𝓒)
    (W : ∀ i, Sb (X i) (D _ (hX i)) Cc) : Fam (fun i => (W i).toRec) (rad Λ)
    where
  pass :=
    pull (Visits.passageHyp (C := C) (Λ := Λ) hC hS) fun i => ⟨(X i).Y, 0, (X i).Y.n_pos⟩
  kn := fun i => k_le_n (X i).Y.toCyc
  hn := fun i => (X i).Y.n_pos
  hAB := fun i => (W i).AB
  hB := fun i => (W i).B_lt
  odd := fun i => Sib.odd_sub (X i).Y.n_pos (W i).AB (W i).short
  q2 := fun i => (W i).q2
  kq := fun i => (W i).kq
  bot := fun i v hv => bot_sib ((X i).bot v hv)
  h164 := fun ε h h' =>
    by
    obtain ⟨k₁, J₁, C₁, H⟩ := Visits.lemma_16_4 (C := C) (Λ := Λ) hC hS h h'
    obtain ⟨J₂, hJ₂, h2⟩ := Visits.small_v (Visits.rad_pos (Λ := Λ))
    refine ⟨k₁, max J₁ J₂, C₁, fun i hk J hJ v hv => ?_⟩
    obtain ⟨a1, a2⟩ := H (X i).Y hk J ((le_max_left _ _).trans hJ) v hv
    have hvr := h2 J ((le_max_right _ _).trans hJ) v (by linarith)
    exact ⟨fun a ha b hb hab => a1 ha hb hab, a2 _ (((X i).bot v hvr).lim 0)⟩
  h165 := fun ε h h' R δ hδ =>
    by
    obtain ⟨k₁, J₁, hJ₁, H⟩ := Visits.prop_16_5_a (C := C) (Λ := Λ) hC hS h h' R hδ
    refine ⟨k₁, J₁, fun i hk J hJ v hv i₀ hi => ?_⟩
    obtain ⟨-, a1, a2⟩ := H (X i).Y hk J hJ v hv i₀ hi
    have e1 : (W i).toRec.z v (J * (W i).toRec.n + i₀) = uu (X i).Y J i₀ v := rfl
    have e2 :
      (W i).toRec.z v (J * (W i).toRec.n + (i₀ + (W i).toRec.h) % (W i).toRec.n) =
        uu (X i).Y J (nx (X i).Y i₀) v :=
      by
      change
        (f _)^[J * (X i).Y.n + (i₀ + (0 + (X i).Y.h) % (X i).Y.n) % (X i).Y.n] 0 =
          (f _)^[J * (X i).Y.n + (i₀ + (X i).Y.h) % (X i).Y.n] 0
      rw [zero_add, Nat.add_mod_mod]; rfl
    simp only [e1, e2]
    refine ⟨a1, fun x hx => ?_⟩
    have h3 := (a2 x hx).1
    have e3 :
      ((W i).toRec.F v
              (uu (X i).Y J i₀ v +
                (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v) * x) -
            (uu (X i).Y J i₀ v +
              (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v) * x)) /
          (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v) =
        Visits.rc (X i).Y J i₀ v x - x :=
      by
      have a1' : uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v ≠ 0 := a1
      rw [Visits.rc, ee, eq_sub_iff_add_eq, div_add' _ _ _ a1']
      congr 1
      change (f ((X i).Y.ψ (exp v)))^[(X i).Y.n] _ - _ + _ = _
      ring
    rw [e3]; exact h3
  h1710 := fun K hK hKD δ hδ =>
    by
    obtain ⟨k₀, K₀, H⟩ := ParamRays.Full.h1710 hC hS hE K hK hKD δ hδ
    refine ⟨k₀, K₀, fun i hk J hJ s v hv => ?_⟩
    obtain ⟨Φ, a, P, Wa⟩ := (W i).wake
    exact H (X i) (hX i) hk Φ _ _ a P Wa J (by rw [(W i).U_eq]; exact hJ) s v hv

/-! ## The position of `ζ_j(s)` -/

/-- a map close to the identity on a disk takes values close to the center (Rouché) -/
lemma solve {φ : ℂ → ℂ} (hd : Differentiable ℂ φ) {z₀ t : ℂ} {r δ : ℝ} (hr : 0 < r)
    (hδ : 10 * δ ≤ r) (hδ1 : δ < 1) (h : ∀ x, ‖x - z₀‖ ≤ r → ‖φ x - x‖ ≤ δ)
    (h' : ‖deriv φ z₀ - 1‖ ≤ δ) (ht : ‖t - z₀‖ ≤ δ) : ∃ x, ‖x - z₀‖ ≤ r ∧ φ x = t :=
  by
  have h0 := h z₀ (by simpa using hr.le)
  have hne : deriv φ z₀ ≠ 0 := by
    intro h1; rw [h1, zero_sub, norm_neg, norm_one] at h'; linarith
  have h1 :=
    DiffContOnCl.ball_subset_image_closedBall (f := φ) (z₀ := z₀) (r := r) (ε := r - 2 * δ)
      hd.diffContOnCl hr
      (fun z hz => by
        rw [mem_sphere_iff_norm] at hz
        have a1 := h z hz.le
        have a2 : z - z₀ = (φ z - φ z₀) - (φ z - z) + (φ z₀ - z₀) := by ring
        have a3 := norm_add_le ((φ z - φ z₀) - (φ z - z)) (φ z₀ - z₀)
        have a4 := norm_sub_le (φ z - φ z₀) (φ z - z)
        rw [← a2, hz] at a3; linarith)
      (((hd z₀).hasDerivAt.eventually_ne hne).frequently.filter_mono nhdsWithin_le_nhds)
  obtain ⟨x, hx, hx'⟩ :=
    h1
      (show t ∈ ball (φ z₀) ((r - 2 * δ) / 2)
        by
        rw [mem_ball_iff_norm]
        have := norm_sub_le (t - z₀) (φ z₀ - z₀)
        rw [sub_sub_sub_cancel_right] at this
        have hδ0 := (norm_nonneg _).trans h0
        rcases hδ0.eq_or_lt with h2 | h2 <;> linarith)
  exact ⟨x, mem_closedBall_iff_norm.1 hx, hx'⟩
private lemma norm_le_one_of_near_negative_half {x : ℂ} {ε : ℝ}
    (hx : ‖x - -(1 / 2)‖ ≤ ε) (hε : ε ≤ 1 / 2) : ‖x‖ ≤ 1 := by
  have h := norm_le_norm_add_norm_sub' x (-(1 / 2))
  have hh : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh] at h
  linarith only [h, hx, hε]

private lemma small_scaled_displacement {j : ℕ} {p x a : ℂ} {e C : ℝ} (he : 0 < e)
    (hj : (C + 1) / e ≤ (j : ℝ))
    (h : ‖((j + 1 : ℕ) : ℂ) * (p - x) - a‖ ≤ 1) (ha : ‖a‖ ≤ C) :
    ‖p - x‖ ≤ e := by
  have ht := norm_le_norm_add_norm_sub' (((j + 1 : ℕ) : ℂ) * (p - x)) a
  rw [norm_mul, norm_natCast, Nat.cast_add, Nat.cast_one] at ht
  have hj' := (div_le_iff₀ he).1 hj
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  by_contra! hlt
  have hh := mul_lt_mul_of_pos_left hlt (show 0 < (j : ℝ) + 1 by positivity)
  linarith only [ht, h, ha, hh, hj', he]

/-- **The first half of the proof of [Jas26b, Lemma 19.4]**: `ζ_j(s)` is defined and lies at `-1/2
+ o(1)` in the chart at `j`, for `U = o(j)`,
`s = o(j)`, `jv → 0`; from Lemma 19.3, Proposition 16.5(b) with Rouché's theorem, (19.6), (16.2)
and Proposition 16.5(c). -/
theorem pos_ze {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky)
  (hSl : Slodkowski)
    (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {δ : ℝ}
      (hδ : 0 < δ) :
    ∃ (N : ℕ) (K κ : ℝ), 1 ≤ K ∧ 0 < κ ∧ ∀ (X : Full C Λ) (hX : X.sat ∈ 𝓒) (W : Sb X (D _ hX) Cc),
      N ≤ X.k → ∀ j : ℕ, K * X.U ≤ j → j < W.q →
      ∀ s : ℝ, -4 ≤ s → s ≤ κ * j → ∀ v : ℂ, ‖((j + 1 : ℕ) : ℂ) * v‖ ≤ κ → X.G v 0 < (2 : ℝ)
        ^ (-(X.n * ((j : ℝ) + s))) ∧
        ‖pos W.toRec.comp j v (W.toRec.ze v j s) + 1 / 2‖ ≤ δ := by
  have hpi := Real.pi_gt_three
  -- the errors
  set e := min 1 δ / 10 with he
  have hm : 0 < min 1 δ := lt_min one_pos hδ
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 10 := by simp only [he]; linarith [min_le_left 1 δ]
  have he2 : 10 * e ≤ δ := by simp only [he]; linarith [min_le_right 1 δ]
  obtain ⟨N₁, K₁, κ₁, hK₁, hκ₁, H1⟩ := lemma_19_3 hC hS hSl hU hCc hI hE (r := 1 / 2) (δ := e / 20)
    (by norm_num) (by positivity)
  obtain ⟨N₂, J₂, H2⟩ := Visits.prop_16_5_b (C := C) (Λ := Λ) hC hS (ε := 1) one_pos (by linarith)
    1 (δ := e / 10) (by positivity)
  obtain ⟨N₃, J₃, hJ₃, H3⟩ := Visits.prop_16_5_a (C := C) (Λ := Λ) hC hS (ε := 1) one_pos (by
    linarith) 1 one_pos
  obtain ⟨N₄, J₄, C₄, H4⟩ := Visits.prop_16_5_c (C := C) (Λ := Λ) hC hS (ε := 1) one_pos (by
    linarith)
  obtain ⟨Cg, hCg, hg⟩ := SibP.g_bdd (M := 1) (by linarith) 1
  set κ := min (1 / 2) (min κ₁ (e / 10)) with hκ
  have hκ0 : 0 < κ := by positivity
  have k1 : κ ≤ 1 / 2 := min_le_left _ _
  have k2 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ ≤ e / 10 := (min_le_right _ _).trans (min_le_right _ _)
  set K := K₁ + J₂ + J₃ + J₄ + (Cg + 1) / e + 4 * |C₄| / e + 1 with hK
  have p1 : 0 ≤ (Cg + 1) / e := by positivity
  have p2 : 0 ≤ 4 * |C₄| / e := by positivity
  have p3 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ J₃ := Nat.cast_nonneg _
  have p5 : (0 : ℝ) ≤ J₄ := Nat.cast_nonneg _
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), K, κ, by simp only [hK]; linarith, hκ0, fun X hX W hk j hj
    hjq s hs hs' v hv => ?_⟩
  simp only [max_le_iff] at hk
  have hU1 := X.one_le
  have hKge : 1 ≤ K := by rw [hK]; linarith only [hK₁, p1, p2, p3, p4, p5]
  have hK0 : 0 ≤ K := zero_le_one.trans hKge
  have hKj : K ≤ j := (le_mul_of_one_le_right hK0 hU1).trans hj
  have hj0 : (0 : ℝ) < j := zero_lt_one.trans_le (hKge.trans hKj)
  have hjJ : ∀ J : ℕ, (J : ℝ) ≤ K → J ≤ j := fun J h => by exact_mod_cast h.trans hKj
  have j2 : J₂ ≤ j := hjJ _ (by rw [hK]; linarith only [hK₁, p1, p2, p3, p4, p5])
  have j3 : J₃ ≤ j := hjJ _ (by rw [hK]; linarith only [hK₁, p1, p2, p3, p4, p5])
  have j4 : J₄ ≤ j := hjJ _ (by rw [hK]; linarith only [hK₁, p1, p2, p3, p4, p5])
  have hd1 : ((j + 1 : ℕ) : ℝ) = j + 1 := Nat.cast_succ j
  have hn2 : 2 ≤ X.n := X.Y.two_le.trans (k_le_n X.Y.toCyc)
  -- Lemma 19.3
  obtain ⟨hvr, hG, he1n, h193⟩ := H1 X hX W hk.1 (j + 1) (by
    rw [hd1]
    have : K₁ * X.U ≤ K * X.U := mul_le_mul_of_nonneg_right (by simp only [hK]; linarith)
      (by linarith)
    linarith) hjq s hs (by
      rw [hd1]
      have : κ * j ≤ κ₁ * j := mul_le_mul_of_nonneg_right k2 hj0.le
      nlinarith) v (hv.trans k1)
  have T := bot_sib (X.bot v hvr)
  set t := (X.B v (W.yz (j + 1) s) - uu X.Y (j + 1) 1 v) / ee X.Y (j + 1) 1 v with ht
  have ht1 : ‖t - (-(1 / 2))‖ ≤ e / 10 := by
    have h1 : ‖((j + 1 : ℕ) : ℂ) * v / (2 * π * I)‖ ≤ e / 20 := by
      rw [norm_div, Passage.norm_tpi, div_le_iff₀ (by positivity)]
      nlinarith
    have e1 : t - (-(1 / 2)) = (t - (-(1 / 2) + ((j + 1 : ℕ) : ℂ) * v / (2 * π * I))) + ((j + 1 : ℕ)
      : ℂ) * v / (2 * π * I) := by ring
    rw [e1]; exact (norm_add_le _ _).trans (by linarith)
  have hv1 : ‖((j + 1 : ℕ) : ℂ) * v‖ ≤ 2 * π - 1 := by linarith
  -- the phases `0` and `1`
  obtain ⟨x, hx, hx'⟩ := solve (φ := Visits.pc X.Y (j + 1) 0 1 v) (Visits.pc_entire _ _ _ _ _)
    (z₀ := -(1 / 2)) (t := t) (r := e) (δ := e / 10) he0
    (by linarith) (by linarith) (fun x hx => (H2 X.Y hk.2.1 (j + 1) (by omega) v hv1 0 1 one_pos (by
      change 1 < X.n; omega) x (by
      exact norm_le_one_of_near_negative_half hx
        (he1.trans (by norm_num)))).1)
    ((H2 X.Y hk.2.1 (j + 1) (by omega) v hv1 0 1 one_pos (by change 1 < X.n; omega)
      _ (by norm_num)).2) ht1
  have hxn := norm_le_one_of_near_negative_half hx (he1.trans (by norm_num))
  set P := uu X.Y (j + 1) 0 v + ee X.Y (j + 1) 0 v * x with hP
  have hfP : f (X.Y.ψ (exp v)) P = X.B v (W.yz (j + 1) s) := by
    rw [ht, Visits.pc, div_left_inj₀ he1n, sub_left_inj] at hx'
    simpa using hx'
  -- (19.6)
  have hze : W.toRec.ze v j s = (f (X.Y.ψ (exp v)))^[X.n] P := by
    have h1 := Rec.ze_eq_y (R := W.toRec) T X.Y.n_pos hjq hG
    rw [h1, W.toRec_y, ← hfP]
    change (f (X.Y.ψ (exp v)))^[X.n - 1] (f (X.Y.ψ (exp v)) P) = _
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  -- (16.2)
  obtain ⟨-, he0n, h165⟩ := H3 X.Y hk.2.2.1 (j + 1) (by omega) v hv1 0 X.Y.n_pos
  have h1 : ‖Visits.rc X.Y (j + 1) 0 v x - x‖ ≤ e := by
    have a1 := (h165 x hxn).1
    have a2 := hg (((j + 1 : ℕ) : ℂ) * v) x (by linarith only [hv, k1]) hxn
    have a4 : (Cg + 1) / e ≤ j := (by
      rw [hK]
      linarith only [hK₁, p2, p3, p4, p5] : (Cg + 1) / e ≤ K).trans hKj
    exact small_scaled_displacement he0 a4 a1 a2.1
  have hpos1 : (W.toRec.ze v j s - uu X.Y (j + 1) 0 v) / ee X.Y (j + 1) 0 v = Visits.rc X.Y (j + 1)
    0 v x := by rw [hze]; rfl
  -- Proposition 16.5(c)
  have hvj : ‖(j : ℂ) * v‖ ≤ 2 * π - 1 := by
    refine le_trans ?_ hv1
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hd1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v)
  obtain ⟨c1, c2⟩ := H4 X.Y hk.2.2.2 j j4 v hvj 0 X.Y.n_pos
  obtain ⟨-, hejn, -⟩ := H3 X.Y hk.2.2.1 j j3 v hvj 0 X.Y.n_pos
  have hC4 : C₄ / j ≤ e / 4 := by
    have a4 : 4 * |C₄| / e ≤ j := by simp only [hK] at hKj; linarith
    rw [div_le_iff₀ he0] at a4
    rw [div_le_iff₀ hj0]
    linarith only [a4, le_abs_self C₄]
  have hfin : pos W.toRec.comp j v (W.toRec.ze v j s) + 1 / 2 = (Visits.rc X.Y (j + 1) 0 v x - x)
    + (x - -(1 / 2))
      + Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1) + (uu X.Y (j + 1)
        0 v - uu X.Y j 0 v) / ee X.Y j 0 v := by
    rw [pos, W.toRec_u, W.toRec_e, ← hpos1]; field_simp; ring
  refine ⟨hG.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two ?_), ?_⟩
  · have hnr : (2 : ℝ) ≤ X.n := by exact_mod_cast hn2
    rw [hd1]
    nlinarith only [hnr]
  rw [hfin]
  have hrc : ‖Visits.rc X.Y (j + 1) 0 v x‖ ≤ 2 := by
    have := norm_add_le (Visits.rc X.Y (j + 1) 0 v x - x) x
    rw [sub_add_cancel] at this
    linarith only [this, h1, hxn, he1]
  have h5 : ‖Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1)‖ ≤ 2 * (e / 4) :=
    by
    rw [norm_mul]; exact mul_le_mul hrc (c2.trans hC4) (norm_nonneg _) (by norm_num)
  calc _ ≤ ‖Visits.rc X.Y (j + 1) 0 v x - x‖ + ‖x - -(1 / 2)‖ +
    ‖Visits.rc X.Y (j + 1) 0 v x * (ee X.Y (j + 1) 0 v / ee X.Y j 0 v - 1)‖
        + ‖(uu X.Y (j + 1) 0 v - uu X.Y j 0 v) / ee X.Y j 0 v‖ := norm_add₄_le
    _ ≤ e + e + 2 * (e / 4) + e / 4 := by linarith only [h1, hx, h5, c1.trans hC4]
    _ ≤ δ := by linarith only [he2, he0]

end MLC.Sib19

/-! ### part K -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Sib19
open MLC.ParamRays (Full Par Wk)
open MLC.Near (Schottky)
open MLC.Near.Cyc (Disks InjDisks HasGreen sJ Entry)
open MLC.Moving (Slodkowski)
open MLC.Visits (rad br uu ee nx)
open MLC.SibP (Rec Fam Lg Tq pos l1 ls)
open MLC.Chains (UU ll JJ)

variable {C Λ Cc : ℝ}

/-- **The hypothesis `h193` of `SibP.lemma_19_4`** for the records of actual components -/
theorem h193 {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C)
    (hS : Schottky) (hSl : Slodkowski) (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ι : Type*} {L : Filter ι} {X : ι → Full C Λ}
    (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i)) Cc)
    (hL : Lg (fun i => (W i).toRec) L) :
    ∀ δ > 0,
      ∀ᶠ i in L,
        ∀ v τ : ℂ,
          Tq (W i).toRec.q v τ →
            ‖τ‖ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
              ∀ j : ℕ,
                l1 (W i).toRec.q ≤ j →
                  j ≤ ll (W i).toRec.q →
                    ∀ s ∈ Icc (-4 : ℝ) (ls (W i).toRec.q),
                      (W i).toRec.G v 0 < (2 : ℝ) ^ (-((W i).toRec.n * ((j : ℝ) + s))) ∧
                        ‖pos (W i).toRec.comp j v ((W i).toRec.ze v j s) + 1 / 2‖ ≤ δ :=
  by
  intro δ hδ
  have hpi := Real.pi_gt_three
  have F := fam hC hS hE hX W
  obtain ⟨N, K, κ, hK, hκ, H⟩ := pos_ze hC hS hSl hU hCc hI hE hδ
  have hU3 :=
    (hL.U_small (3 / 50) (by norm_num)).eventually_lt_const
      (show (0 : ℝ) < 1 / K by positivity)
  filter_upwards [(hL.k_top F).eventually_ge_atTop N, hU3,
    hL.rpow_small (show (1 / 25 : ℝ) < 3 / 50 by norm_num) hκ,
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < κ / (8 * π) by positivity),
    hL.rpow_small (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < κ / (8 * π) by positivity),
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0,
    (hL.rpow_top (a := 1 / 10) (by norm_num)).eventually_ge_atTop 1,
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with
    i a1 a2 a3 a4 a5 a6 a7 a8 a9 v τ hT hτ j hj hj' s hs
  set q := (W i).toRec.q with hq
  rw [Real.rpow_one] at a4 a5 a6 a9
  rw [Real.rpow_zero] at a5
  have hq0 : (0 : ℝ) < q := by exact_mod_cast a7
  have hjl : (q : ℝ) ^ (3 / 50 : ℝ) ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hju : (j : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
    (show (j : ℝ) ≤ ll q by exact_mod_cast hj').trans (SibP.ll_le q)
  have hj0 : 0 < (q : ℝ) ^ (3 / 50 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hvq := (hT.bound (by linarith) a7).2.2.1
  refine H (X i) (hX i) (W i) a1 j ?_ ?_ s hs.1 ?_ v ?_
  · rw [(W i).U_eq]
    change UU (W i).p / _ < _ at a2
    rw [div_lt_div_iff₀ hj0 (by positivity), one_mul] at a2
    linarith
  · have : (j : ℝ) < q := by linarith
    exact_mod_cast this
  · refine hs.2.trans ((SibP.ls_le q).trans (a3.trans ?_)); gcongr
  · rw [norm_mul, norm_natCast]
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ κ / (4 * π) * q :=
      by
      push_cast
      have : κ / (4 * π) * q = κ / (8 * π) * q + κ / (8 * π) * q := by field_simp; ring
      linarith
    calc
      ((j + 1 : ℕ) : ℝ) * ‖v‖ ≤ κ / (4 * π) * q * ‖v‖ := by gcongr
      _ = κ / (4 * π) * (q * ‖v‖) := by ring
      _ ≤ κ / (4 * π) * (4 * π) := by gcongr
      _ = κ := by field_simp

/--
**[Jas26b, Lemma 19.4]** for the records of actual components, without the hypothesis `h193`
-/
theorem lemma_19_4 {𝓒 : Set (Near.Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C)
    (hS : Schottky) (hSl : Slodkowski) (hU : Cusp.Uniformization) (hCc : 1 ≤ Cc)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {ι : Type*} {L : Filter ι} {X : ι → Full C Λ}
    (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i)) Cc)
    (hL : Lg (fun i => (W i).toRec) L) :
    ∀ κ > 0,
      ∀ᶠ i in L,
        ∀ v τ : ℂ,
          Tq (W i).toRec.q v τ →
            ‖τ‖ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) →
              ∀ s ∈ Icc (-4 : ℝ) (ls (W i).toRec.q),
                (W i).toRec.G v 0 <
                    (2 : ℝ) ^ (-((W i).toRec.n * ((ll (W i).toRec.q : ℝ) + s))) ∧
                  pos (W i).toRec.comp (ll (W i).toRec.q) v
                        ((W i).toRec.ze v (ll (W i).toRec.q) s) ∈
                      ball (-1 / 2 : ℂ) (1 / 50) ∧
                    ‖(W i).toRec.comp.b (ll (W i).toRec.q) v
                          ((W i).toRec.ze v (ll (W i).toRec.q) s)‖ ≤
                      κ * l1 (W i).toRec.q :=
  SibP.lemma_19_4 (fam hC hS hE hX W) hL (h193 hC hS hSl hU hCc hI hE hX W hL)

end MLC.Sib19

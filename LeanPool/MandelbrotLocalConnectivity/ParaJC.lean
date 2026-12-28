/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import LeanPool.MandelbrotLocalConnectivity.HypJA
public import LeanPool.MandelbrotLocalConnectivity.RayLA

/-!
# Sizes of holomorphic disks outside a trap that touches the Julia set

`F = f_c^n`. A trap `L` (`Tr`) is closed, `F(L) ⊆ L`, contains `c, f(c), …, f^(n-1)(c)` and a
neighbourhood of `∞`. Points with image outside `L` have distance at least `η |G(y)|` from `L`,
where `G(y) = ∏ (y - a)^m` over a finite set `A`; so `L` may
touch the Julia set at the points of `A`. (In `MLC/HypJA.lean` the distance is bounded below.)
* `Sz L z`: the supremum of `|Q'(0)|` over the holomorphic maps `Q` of the disk into the
  complement of `L` with `Q(0) = z`;
* `Tr.size_step`: `Sz(F z) / |F'(z)| + η |G(z)| ≤ Sz(z)`;
* `Tr.size_small`: `Sz(z) → 0` as `z` tends to a point of `L`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ParaJ
open MLC.FinOrb MLC.CoverFacts MLC.HypJ MLC.RayL

variable {c : ℂ} {n m : ℕ} {L : Set ℂ} {A : Finset ℂ} {η R₀ : ℝ} {z : ℂ}

/-- the product that vanishes at the points of `A` -/
noncomputable def Gp (A : Finset ℂ) (m : ℕ) (y : ℂ) : ℂ := ∏ a ∈ A, (y - a) ^ m

lemma Gp_diff (A : Finset ℂ) (m : ℕ) : Differentiable ℂ (Gp A m) := by
  have : Gp A m = fun y => ∏ a ∈ A, (y - a) ^ m := rfl
  rw [this]; fun_prop

/-- the trap, without the condition on the critical values -/
structure Tr₀ (c : ℂ) (n : ℕ) (A : Finset ℂ) (m : ℕ) (R₀ η : ℝ) (L : Set ℂ) : Prop where
  pos : 0 < η
  cl : IsClosed L
  inv : ∀ z ∈ L, (f c)^[n] z ∈ L
  out : ∀ z, R₀ ≤ ‖z‖ → z ∈ L
  gap : ∀ y, (f c)^[n] y ∉ L → ∀ l ∈ L, η * ‖Gp A m y‖ ≤ ‖y - l‖

/-- a trap for `F = f_c^n` -/
structure Tr (c : ℂ) (n : ℕ) (A : Finset ℂ) (m : ℕ) (R₀ η : ℝ) (L : Set ℂ) : Prop extends
    Tr₀ c n A m R₀ η L where
  crit : ∀ i < n, (f c)^[i] c ∈ L

/-- lift of a holomorphic disk under an iterate of `f_c` -/
lemma lift_iter (n : ℕ) {z : ℂ} {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball 0 1))
    (h : ∀ i < n, ∀ u ∈ ball (0 : ℂ) 1, Q u ≠ (f c)^[i] c) (h0 : Q 0 = (f c)^[n] z) :
    ∃ Q' : ℂ → ℂ,
      DifferentiableOn ℂ Q' (ball 0 1) ∧
        (∀ u ∈ ball (0 : ℂ) 1, (f c)^[n] (Q' u) = Q u) ∧ Q' 0 = z :=
  by
  induction n generalizing z with
  | zero => exact ⟨Q, hQ, fun _ _ => rfl, h0⟩
  | succ n
    ih =>
    obtain ⟨P, h1, h2, h3⟩ :=
      ih (z := f c z) (fun i hi => h i (by omega)) (by rw [h0, Function.iterate_succ_apply])
    have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    obtain ⟨s, s1, s2⟩ :=
      Quad.NT.exists_sqrt one_pos (h1.sub_const c) fun u hu e =>
        h n (Nat.lt_succ_self n) u hu (by rw [← h2 u hu, sub_eq_zero.1 e])
    obtain ⟨Q', q1, q2, q3⟩ :
      ∃ Q : ℂ → ℂ,
        DifferentiableOn ℂ Q (Metric.ball 0 1) ∧
          (∀ u ∈ Metric.ball (0 : ℂ) 1, Q u ^ 2 = P u - c) ∧ Q 0 = z :=
      by
      have h5 : s 0 ^ 2 = z ^ 2 := by rw [s2 0 h00, h3, f, add_sub_cancel_right]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h | h
      · exact ⟨s, s1, s2, h⟩
      · exact ⟨fun u => -s u, s1.neg, fun u hu => by rw [neg_sq]; exact s2 u hu, by
          change -s 0 = z
          rw [h, neg_neg]⟩
    refine ⟨Q', q1, fun u hu => ?_, q3⟩
    rw [Function.iterate_succ_apply, ← h2 u hu]; congr 1
    rw [f, q2 u hu, sub_add_cancel]

/-- the critical values of `F` are in the trap -/
lemma Tr.deriv_ne (T : Tr c n A m R₀ η L) (hz : (f c)^[n] z ∉ L) : deriv (f c)^[n] z ≠ 0 :=
  fun h => by
  rw [(FinOrb.iter_deriv c z n).deriv, Finset.prod_eq_zero_iff] at h
  obtain ⟨j, hj, h⟩ := h
  have hj' := Finset.mem_range.1 hj
  have h1 : (f c)^[j] z = 0 := (mul_eq_zero.1 h).resolve_left two_ne_zero
  refine hz ?_
  have h2 : (f c)^[n] z = (f c)^[n - j - 1] c :=
    by
    conv_lhs =>
      rw [show n = (n - j - 1) + (1 + j) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, h1]
    simp [f]
  rw [h2]; exact T.crit _ (by omega)

/-- **A holomorphic disk at `F(z)` gives a larger one at `z`.** -/
lemma Tr.lift (T : Tr c n A m R₀ η L) (hz : (f c)^[n] z ∉ L) {p : ℝ}
    (h : Adm L ((f c)^[n] z) p) : Adm L z (p / ‖deriv (f c)^[n] z‖ + η * ‖Gp A m z‖) :=
  by
  obtain ⟨Q, h1, h2, h3, h4⟩ := h
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨Q', q1, q2, q3⟩ :=
    lift_iter n h1 (fun i hi u hu e => h2 u hu (e ▸ T.crit i hi)) h3
  have hQd := (q1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hd : deriv (f c)^[n] z * deriv Q' 0 = deriv Q 0 :=
    by
    have e1 :=
      ((iter_diff c n (Q' 0)).hasDerivAt.comp (0 : ℂ) hQd).congr_of_eventuallyEq (f₁ := Q)
        (eventually_of_mem (isOpen_ball.mem_nhds h00) fun u hu => (q2 u hu).symm)
    rw [q3] at e1; exact e1.deriv.symm
  have hn : ‖deriv Q' 0‖ = p / ‖deriv (f c)^[n] z‖ := by
    rw [← h4, ← hd, norm_mul, mul_div_cancel_left₀];
    exact
      norm_ne_zero_iff.2
        (T.deriv_ne hz)
          -- a direction in which the derivatives add
  obtain ⟨e, e1, e2⟩ :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ‖deriv Q' 0 + η * e * Gp A m z‖ = ‖deriv Q' 0‖ + η * ‖Gp A m z‖ :=
    by
    by_cases hG : Gp A m z = 0
    · exact ⟨1, norm_one, by simp [hG]⟩
    have hG0 := norm_pos_iff.2 hG
    obtain ⟨e, h5, h6⟩ := exists_dir (deriv Q' 0) (mul_pos T.pos hG0)
    have hη : (η : ℂ) ≠ 0 := by exact_mod_cast T.pos.ne'
    refine
      ⟨e / (η * Gp A m z), by
        rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg T.pos.le, h5,
          div_self (mul_pos T.pos hG0).ne'],
        ?_⟩
    rw [show (η : ℂ) * (e / (η * Gp A m z)) * Gp A m z = e by field_simp]; exact h6
  have hGd : DifferentiableOn ℂ (fun u => Gp A m (Q' u)) (Metric.ball 0 1) :=
    (Gp_diff A m).comp_differentiableOn q1
  refine
    ⟨fun u => Q' u + η * e * u * Gp A m (Q' u),
      q1.add ((by fun_prop : DifferentiableOn ℂ (fun u : ℂ => (η : ℂ) * e * u) _).mul hGd),
      fun u hu hcon => ?_, by simp [q3], ?_⟩
  · beta_reduce  at hcon
    have h5 : (f c)^[n] (Q' u) ∉ L := by rw [q2 u hu]; exact h2 u hu
    have h6 := T.gap _ h5 _ hcon
    rw [sub_add_cancel_left, norm_neg, norm_mul, norm_mul, norm_mul, e1, norm_real,
      Real.norm_of_nonneg T.pos.le, mul_one] at h6
    by_cases hG : Gp A m (Q' u) = 0
    · rw [hG, mul_zero, add_zero] at hcon; exact h5 (T.inv _ hcon)
    have hG0 := mul_pos T.pos (norm_pos_iff.2 hG)
    have h7 := mem_ball_zero_iff.1 hu
    nlinarith
  · have h6 :=
      hQd.add
        (((hasDerivAt_id (0 : ℂ)).const_mul ((η : ℂ) * e)).mul
          (hGd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt)
    have h7 :
      deriv (fun u => Q' u + η * e * u * Gp A m (Q' u)) 0 = deriv Q' 0 + η * e * Gp A m z :=
      by
      refine Eq.trans h6.deriv ?_
      simp [q3]
    rw [h7, e2, hn]

/-- the Schwarz lemma for maps of the disk into the right half-plane: `|F'(0)| ≤ 2 Re F(0)`
-/
lemma half_deriv {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hp : ∀ w ∈ ball (0 : ℂ) 1, 0 < (F w).re) : ‖deriv F 0‖ ≤ 2 * (F 0).re :=
  by
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := (hF.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have h1 : Tendsto (fun z => ‖F z + (starRingEnd ℂ) (F 0)‖) (𝓝[≠] 0) (𝓝 (2 * (F 0).re)) :=
    by
    have h2 :=
      ((hd.continuousAt.add
              (continuousAt_const (y := (starRingEnd ℂ) (F 0)))).norm.tendsto).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h2.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [add_conj, norm_real, Real.norm_of_nonneg (by linarith [hp 0 h00])]
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd).norm h1 ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00)] with z hz hzb
  have h3 := schwarz_half hF hp hzb
  have h4 : 0 < ‖z - 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ h4]
  rwa [div_one] at h3

/-! ## The size -/

/-- the size of the largest holomorphic disk with center `z` outside `L` -/
noncomputable def Sz (L : Set ℂ) (z : ℂ) : ℝ := sSup {p | Adm L z p}

lemma adm_le (h : ∀ z, R₀ ≤ ‖z‖ → z ∈ L) {p : ℝ} (hp : Adm L z p) : p ≤ 2 * R₀ :=
  by
  obtain ⟨Q, h1, h2, h3, rfl⟩ := hp
  have h4 : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖Q u‖ < R₀ := fun u hu =>
    not_le.1 fun e => h2 u hu (h _ e)
  have h5 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (f := Q) (c := 0) (R₁ := 1) (R₂ := 2 * R₀) h1
      (fun u hu => by
        rw [mem_closedBall, dist_eq_norm]
        have := norm_sub_le (Q u) (Q 0); have := h4 u hu;
        have := h4 0 (mem_ball_self one_pos); linarith)
      one_pos
  rwa [div_one] at h5

lemma adm_zero (h : z ∉ L) : Adm L z 0 := ⟨fun _ => z, by fun_prop, fun _ _ => h, rfl, by simp⟩

lemma adm_bdd (h : ∀ z, R₀ ≤ ‖z‖ → z ∈ L) (z : ℂ) : BddAbove {p | Adm L z p} :=
  ⟨2 * R₀, fun _ hp => adm_le h hp⟩

lemma size_le (h : ∀ z, R₀ ≤ ‖z‖ → z ∈ L) (hz : z ∉ L) : Sz L z ≤ 2 * R₀ :=
  csSup_le ⟨0, adm_zero hz⟩ fun _ hp => adm_le h hp

lemma le_size (h : ∀ z, R₀ ≤ ‖z‖ → z ∈ L) {d : ℝ} (hd : 0 < d)
    (hz : ∀ y ∈ ball z d, y ∉ L) : d ≤ Sz L z :=
  le_csSup (adm_bdd h z) (.of_ball hd hz)

/-- **The size grows backwards.** -/
theorem Tr.size_step (T : Tr c n A m R₀ η L) (hz : (f c)^[n] z ∉ L) :
    Sz L ((f c)^[n] z) / ‖deriv (f c)^[n] z‖ + η * ‖Gp A m z‖ ≤ Sz L z :=
  by
  have hd := norm_pos_iff.2 (T.deriv_ne hz)
  rw [← le_sub_iff_add_le, div_le_iff₀ hd]
  refine csSup_le ⟨0, adm_zero hz⟩ fun p hp => ?_
  rw [← div_le_iff₀ hd, le_sub_iff_add_le]
  exact le_csSup (adm_bdd T.out z) (T.lift hz hp)

/-- **The size is small near the points of the trap.** -/
theorem size_small (hL : ∀ z, R₀ ≤ ‖z‖ → z ∈ L) {a : ℂ} (ha : a ∈ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ z ∉ L, ‖z - a‖ < ρ → Sz L z ≤ ε :=
  by
  set D := |R₀| + ‖a‖ + 1 with hD
  have hD0 : 0 < D := by
    positivity
      -- `x (log D - log x) → 0`
  have h1 : Tendsto (fun x : ℝ => 2 * (x * Real.log D - x * Real.log x)) (𝓝 0) (𝓝 0) :=
    by
    have h2 : Continuous fun x : ℝ => 2 * (x * Real.log D - x * Real.log x) := by
      have := Real.continuous_mul_log; fun_prop
    have := h2.tendsto 0; simpa using this
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨ρ, hρ, fun z hz hza => csSup_le ⟨0, adm_zero hz⟩ ?_⟩
  rintro p ⟨Q, q1, q2, q3, rfl⟩
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ u ∈ Metric.ball (0 : ℂ) 1, Q u - a ≠ 0 := fun u hu e =>
    q2 u hu (by rw [sub_eq_zero.1 e]; exact ha)
  have hlt : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖Q u - a‖ < D := fun u hu =>
    by
    have h3 : ‖Q u‖ < R₀ := not_le.1 fun e => q2 u hu (hL _ e)
    have := norm_sub_le (Q u) a; have := le_abs_self R₀; linarith
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h00⟩
  obtain ⟨G, g1, g2⟩ :=
    exists_log isOpen_ball (inferInstance : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1))
      (q1.sub_const a) hne
  have hre : ∀ u ∈ Metric.ball (0 : ℂ) 1, (G u).re = Real.log ‖Q u - a‖ := fun u hu => by
    rw [← g2 u hu, norm_exp, Real.log_exp]
  have h3 :=
    half_deriv (F := fun u => (Real.log D : ℂ) - G u) (by fun_prop) fun u hu => by
      rw [sub_re, ofReal_re, hre u hu];
      exact sub_pos.2 (Real.log_lt_log (norm_pos_iff.2 (hne u hu)) (hlt u hu))
  have hGd := (g1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have h4 : exp (G 0) * deriv G 0 = deriv Q 0 :=
    by
    have e1 := hGd.cexp
    have e2 := (q1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.sub_const a
    exact
      e1.unique
        (e2.congr_of_eventuallyEq
          (by filter_upwards [isOpen_ball.mem_nhds h00] with u hu using g2 u hu))
  rw [(hGd.const_sub _).deriv, norm_neg, sub_re, ofReal_re, hre 0 h00, q3] at h3
  rw [g2 0 h00, q3] at h4
  rw [← h4, norm_mul]
  have h5 := h2 ‖z - a‖ (by rw [mem_ball_zero_iff, norm_norm]; exact hza)
  have h6 : ‖z - a‖ * ‖deriv G 0‖ ≤ ‖z - a‖ * (2 * (Real.log D - Real.log ‖z - a‖)) := by
    gcongr
  linarith

end MLC.ParaJ

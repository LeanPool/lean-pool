/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.MetricSpace.Contracting
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
# Abel's equation for maps that are nearly a translation

`F(Z) = Z + 1 + b(Z)` on `V R₀ = {Re Z + |Im Z| > R₀}`, a sector of opening `3π/2`, with `|b| ≤
1/4`, `b → 0` at infinity, and `|b'(Z)| ≤ C |Z|^(-p)` for some `p > 1` (`Abel b R₀ C p`).
**`Abel.exists_coord`**: for some `R` there is a holomorphic function `φ` on `V R` with `φ(F Z) =
φ(Z) + 1` (a Fatou coordinate) such that `φ - id` is `1/8`-Lipschitz on the convex subsets of `V
R`,
`φ` is injective if `F` is, and `φ(V R)` contains a right half-plane.

The function is `φ(Z) = lim F^k(Z) - F^k(R + 1)`. Only differences of orbits occur, so no
logarithmic correction is needed. The proof is written out in `notes-review/Flower-proof.md`,
section 3.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Flw

/-- a sector of opening `3π/2` -/
def V (R : ℝ) : Set ℂ := {Z | R < Z.re + |Z.im|}

lemma V_open (R : ℝ) : IsOpen (V R) :=
  isOpen_lt continuous_const (continuous_re.add (continuous_abs.comp continuous_im))

lemma V_mono {R R' : ℝ} (h : R ≤ R') : V R' ⊆ V R := fun _ hZ => lt_of_le_of_lt h hZ

lemma V_of_re {R : ℝ} {Z : ℂ} (h : R < Z.re) : Z ∈ V R := by
  have := abs_nonneg Z.im; change R < Z.re + |Z.im|; linarith

lemma ell_le (z w : ℂ) : z.re + |z.im| - 2 * ‖w - z‖ ≤ w.re + |w.im| := by
  have h1 := abs_re_le_norm (w - z); have h2 := abs_im_le_norm (w - z)
  rw [sub_re] at h1; rw [sub_im] at h2
  have h3 := (abs_le.1 h1).1
  have h4 := abs_sub_abs_le_abs_sub z.im w.im
  rw [abs_sub_comm] at h4; linarith

lemma V_norm {R : ℝ} {Z : ℂ} (h : Z ∈ V R) : R ≤ 2 * ‖Z‖ := by
  have h1 : R < Z.re + |Z.im| := h
  have := abs_re_le_norm Z; have := abs_im_le_norm Z; have := le_abs_self Z.re; linarith

/-- the map `Z + 1 + b(Z)` -/
def Fm (b : ℂ → ℂ) (Z : ℂ) : ℂ := Z + 1 + b Z

/-- the hypotheses on the error term -/
structure Abel (b : ℂ → ℂ) (R₀ C p : ℝ) : Prop where
  R0 : 0 < R₀
  C0 : 0 ≤ C
  p1 : 1 < p
  diff : DifferentiableOn ℂ b (V R₀)
  bd : ∀ Z ∈ V R₀, ‖b Z‖ ≤ 1 / 4
  der : ∀ Z ∈ V R₀, ‖deriv b Z‖ ≤ C * ‖Z‖ ^ (-p)
  lim : ∀ ε > 0, ∃ R, ∀ Z ∈ V R₀, R ≤ ‖Z‖ → ‖b Z‖ ≤ ε

variable {b : ℂ → ℂ} {R₀ C p R r : ℝ} {Z : ℂ}

namespace Abel
variable (E : Abel b R₀ C p)
include E

lemma step (hr : R₀ ≤ r) (h : Z ∈ V r) : Fm b Z ∈ V (r + 1 / 2) := by
  have h1 := ell_le (Z + 1) (Fm b Z)
  rw [show Fm b Z - (Z + 1) = b Z by rw [Fm]; ring, add_re, add_im, one_re, one_im, add_zero] at h1
  have h2 := E.bd Z (V_mono hr h)
  have h3 : r < Z.re + |Z.im| := h
  change r + 1 / 2 < (Fm b Z).re + |(Fm b Z).im|; linarith

lemma iter (hr : R₀ ≤ r) (h : Z ∈ V r) (j : ℕ) : (Fm b)^[j] Z ∈ V (r + j / 2) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := E.step (r := r + j / 2) (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith) ih
    push_cast; rwa [show r + ((j : ℝ) + 1) / 2 = r + j / 2 + 1 / 2 by ring]

lemma iter' (h : Z ∈ V R₀) (j : ℕ) : (Fm b)^[j] Z ∈ V R₀ :=
  V_mono (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith) (E.iter le_rfl h j)

lemma re_iter (h : Z ∈ V R₀) (j : ℕ) : Z.re + j / 2 ≤ ((Fm b)^[j] Z).re := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Fm, add_re, add_re, one_re]
    have := (abs_le.1 ((abs_re_le_norm _).trans (E.bd _ (E.iter' h j)))).1
    push_cast; linarith

lemma iter_deriv (h : Z ∈ V R₀) (k : ℕ) :
    HasDerivAt (Fm b)^[k] (∏ j ∈ Finset.range k, (1 + deriv b ((Fm b)^[j] Z))) Z := by
  induction k with
  | zero => simpa using hasDerivAt_id Z
  | succ k
    ih =>
    have h1 := (E.diff.differentiableAt ((V_open _).mem_nhds (E.iter' h k))).hasDerivAt
    have h2 : HasDerivAt (Fm b) (1 + deriv b ((Fm b)^[k] Z)) ((Fm b)^[k] Z) :=
      ((hasDerivAt_id _).add_const 1).add h1
    rw [Finset.prod_range_succ, mul_comm, Function.iterate_succ']
    exact h2.comp Z ih

lemma iter_lim (h : Z ∈ V R₀) : Tendsto (fun k => b ((Fm b)^[k] Z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := E.lim (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * R)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_zero_right]
  refine (hR _ (E.iter' h k) ?_).trans_lt (by linarith)
  have h1 := V_norm (E.iter le_rfl h k)
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  linarith [E.R0]

/-- the average speed is one -/
lemma speed (h : Z ∈ V R₀) : Tendsto (fun k : ℕ => (Fm b)^[k] Z / k) atTop (𝓝 1) :=
  by
  have h1 : ∀ k : ℕ, (Fm b)^[k] Z = Z + k + ∑ j ∈ Finset.range k, b ((Fm b)^[j] Z) :=
    fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Fm, Finset.sum_range_succ, Nat.cast_succ];
      nth_rewrite 1 [ih]; ring
  have h2 := (E.iter_lim h).cesaro_smul
  have h3 : Tendsto (fun k : ℕ => Z / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat Z
  have h4 := (h3.add_const 1).add h2
  rw [zero_add, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [h1 k, real_smul]; push_cast; field_simp

/-- the summable bound for the derivatives of the error term along the orbits -/
lemma exists_bound :
    ∃ (J : ℕ) (s : ℕ → ℝ),
      Summable s ∧
        (∀ k, 0 ≤ s k) ∧
          R₀ ≤ J ∧ ∑' k, s k ≤ 1 / 16 ∧ ∀ (k : ℕ), ∀ Z ∈ V (J + k / 2), ‖deriv b Z‖ ≤ s k :=
  by
  let a : ℕ → ℝ := fun k => C * ((k : ℝ) / 4) ^ (-p)
  have ha : Summable a :=
    by
    have h1 : Summable fun k : ℕ => (k : ℝ) ^ (-p) :=
      Real.summable_nat_rpow.2 (by linarith [E.p1])
    refine ((h1.mul_right ((4 : ℝ) ^ p)).mul_left C).congr fun k => ?_
    change _ = C * ((k : ℝ) / 4) ^ (-p)
    rw [Real.div_rpow k.cast_nonneg (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
  have h2 := tendsto_sum_nat_add a
  obtain ⟨J, h3, h4, h5⟩ :=
    ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))).and
        ((eventually_ge_atTop 1).and
          (tendsto_natCast_atTop_atTop.eventually_ge_atTop R₀))).exists
  have hC := E.C0
  refine
    ⟨J, fun k => a (k + J), (summable_nat_add_iff J).2 ha, fun k => by positivity, h5,
      h3.le, fun k Z hZ => ?_⟩
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast h4
  refine (E.der Z (V_mono (by linarith) hZ)).trans ?_
  have h6 := V_norm hZ
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine Real.rpow_le_rpow_of_nonpos (by push_cast; positivity) ?_ (by linarith [E.p1])
  push_cast; linarith

/-- **The Fatou coordinate.** -/
theorem exists_coord : ∃ R ≥ R₀, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (V R) ∧ (∀ Z ∈ V R, φ (Fm b Z)
    = φ Z + 1) ∧ (InjOn (Fm b) (V R) → InjOn φ (V R)) ∧
    ∃ R' ≥ R, ∀ w : ℂ, R' < w.re → ∃ Z ∈ V R, φ Z = w ∧ ‖w‖ / 2 ≤ Z.re + |Z.im| := by
  obtain ⟨J, s, hs, hs0, hJ, hs1, hsb⟩ := E.exists_bound
  set R : ℝ := (J : ℝ) with hR
  have hR0 : 0 < R := E.R0.trans_le hJ
  have hVV : V R ⊆ V R₀ := V_mono hJ
  -- the derivatives of the iterates are near one
  have d1 : ∀ k, ∀ Z ∈ V R, ‖deriv (fun Z => (Fm b)^[k] Z - Z) Z‖ ≤ 1 / 8 := fun k Z hZ => by
    have h1 := (E.iter_deriv (hVV hZ) k).sub (hasDerivAt_id Z)
    have h1' : deriv (fun Z => (Fm b)^[k] Z - Z) Z = _ := h1.deriv
    rw [h1']
    refine (Finset.norm_prod_one_add_sub_one_le _ _).trans ?_
    have h2 : ∑ j ∈ Finset.range k, ‖deriv b ((Fm b)^[j] Z)‖ ≤ 1 / 16 :=
      (Finset.sum_le_sum fun j _ => hsb j _ (E.iter hJ hZ j)).trans ((hs.sum_le_tsum _ fun j _ =>
          hs0 j).trans hs1)
    have h3 : 0 ≤ ∑ j ∈ Finset.range k, ‖deriv b ((Fm b)^[j] Z)‖ := Finset.sum_nonneg fun _ _ =>
        norm_nonneg _
    have h4 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := ∑ j ∈ Finset.range k,
        ‖deriv b ((Fm b)^[j] Z)‖) (by rw [abs_of_nonneg h3]; linarith))
    rw [abs_of_nonneg h3] at h4; linarith
  have lipk : ∀ k, ∀ S ⊆ V R, Convex ℝ S → ∀ Z ∈ S, ∀ Z' ∈ S, ‖((Fm b)^[k] Z - (Fm b)^[k] Z')
      - (Z - Z')‖ ≤ 1 / 8 * ‖Z - Z'‖ := fun k S hS hSc Z hZ Z' hZ' => by
    have h1 := hSc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun Z => (Fm b)^[k] Z - Z)
        (fun x hx => ((E.iter_deriv (hVV (hS hx)) k).differentiableAt).sub differentiableAt_id)
        (fun x hx => d1 k x (hS hx)) hZ' hZ
    rwa [show ((Fm b)^[k] Z - (Fm b)^[k] Z') - (Z - Z') = ((Fm b)^[k] Z - Z) - ((Fm b)^[k]
        Z' - Z') by ring]
  -- the half-plane
  let H : Set ℂ := {Z | R < Z.re}
  have hHV : H ⊆ V R := fun Z hZ => V_of_re hZ
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
  have hHc : ∀ r : ℝ, Convex ℝ {Z : ℂ | r < Z.re} := fun r => convex_halfSpace_re_gt r
  have hHi : ∀ Z ∈ H, ∀ k : ℕ, R + k / 2 < ((Fm b)^[k] Z).re := fun Z hZ k => by
    have := E.re_iter (hVV (hHV hZ)) k; have h2 : R < Z.re := hZ; linarith
  set Z₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hZ₀
  have hZ₀H : Z₀ ∈ H := by change R < Z₀.re; rw [hZ₀, ofReal_re]; linarith
  let t : ℕ → ℂ → ℂ := fun k Z => b ((Fm b)^[k] Z) - b ((Fm b)^[k] Z₀)
  have ht : ∀ k, ∀ Z ∈ H, ‖t k Z‖ ≤ s k * (2 * ‖Z - Z₀‖) := fun k Z hZ => by
    have h1 := (hHc (R + k / 2)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := b)
      (fun x hx => E.diff.differentiableAt ((V_open _).mem_nhds (V_mono (by
          have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith) (V_of_re (show R + k
          / 2 < x.re from hx)))))
      (fun x hx => hsb k x (V_of_re hx)) (hHi Z₀ hZ₀H k) (hHi Z hZ k)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hs0 k))
    have h2 := lipk k H hHV (hHc R) Z hZ Z₀ hZ₀H
    have h3 := norm_sub_norm_le ((Fm b)^[k] Z - (Fm b)^[k] Z₀) (Z - Z₀)
    linarith [norm_nonneg (Z - Z₀)]
  have hsum : ∀ k Z, (Fm b)^[k] Z - (Fm b)^[k] Z₀ = Z - Z₀ + ∑ j ∈ Finset.range k, t j Z :=
      fun k Z => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      simp only [Fm, t]; ring
  let φ₀ : ℂ → ℂ := fun Z => Z - Z₀ + ∑' k, t k Z
  have hφ₀l : ∀ Z ∈ H, Tendsto (fun k => (Fm b)^[k] Z - (Fm b)^[k] Z₀) atTop (𝓝 (φ₀ Z)) :=
      fun Z hZ => by
    have h1 : Summable fun k => t k Z := Summable.of_norm_bounded (hs.mul_right _)
        fun k => ht k Z hZ
    exact (h1.hasSum.tendsto_sum_nat.const_add (Z - Z₀)).congr fun k => (hsum k Z).symm
  have hitd : ∀ k, DifferentiableOn ℂ (Fm b)^[k] (V R) := fun k Z hZ => (E.iter_deriv (hVV hZ)
      k).differentiableAt.differentiableWithinAt
  have hφ₀d : DifferentiableOn ℂ φ₀ H := fun Z hZ => by
    set M := ‖Z - Z₀‖ + 1
    have hO : IsOpen (H ∩ ball Z₀ M) := hHo.inter isOpen_ball
    have h1 : DifferentiableOn ℂ (fun Z => ∑' k, t k Z) (H ∩ ball Z₀ M) := by
      refine differentiableOn_tsum_of_summable_norm (u := fun k => s k * (2 * M)) (hs.mul_right _)
          (fun k => ?_) hO fun k x hx => ?_
      · refine DifferentiableOn.sub_const ?_ _
        exact E.diff.comp ((hitd k).mono (inter_subset_left.trans hHV)) fun x hx => E.iter' (hVV
            (hHV hx.1)) k
      · refine (ht k x hx.1).trans (mul_le_mul_of_nonneg_left ?_ (hs0 k))
        have := mem_ball_iff_norm.1 hx.2; linarith
    have h2 := (h1.differentiableAt (hO.mem_nhds ⟨hZ, mem_ball_iff_norm.2 (by
        simp only [M]; linarith)⟩))
    exact ((differentiableAt_id.sub_const Z₀).add h2).differentiableWithinAt
  have hstep : Tendsto (fun k => (Fm b)^[k + 1] Z₀ - (Fm b)^[k] Z₀) atTop (𝓝 1) := by
    have h1 := (E.iter_lim (hVV (hHV hZ₀H))).const_add 1
    rw [add_zero] at h1
    refine h1.congr fun k => ?_
    rw [Function.iterate_succ_apply', Fm]; ring
  have hstepm : ∀ m : ℕ, Tendsto (fun k => (Fm b)^[k + m] Z₀ - (Fm b)^[k] Z₀) atTop (𝓝 m) :=
      fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := (hstep.comp (tendsto_add_atTop_nat m)).add ih
      push_cast; rw [add_comm (m : ℂ) 1]
      refine h1.congr fun k => ?_
      simp only [Function.comp]; rw [← add_assoc]; ring
  -- all orbits enter the half-plane
  have hent : ∀ Z ∈ V R, ∃ m : ℕ, (Fm b)^[m] Z ∈ H := fun Z hZ => by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R - Z.re))
    refine ⟨m, ?_⟩
    have := E.re_iter (hVV hZ) m
    change R < ((Fm b)^[m] Z).re; linarith
  let φ : ℂ → ℂ := fun Z => limUnder atTop fun k => (Fm b)^[k] Z - (Fm b)^[k] Z₀
  have hφm : ∀ Z, ∀ m : ℕ, (Fm b)^[m] Z ∈ H → Tendsto (fun k => (Fm b)^[k] Z - (Fm b)^[k] Z₀)
      atTop (𝓝 (φ₀ ((Fm b)^[m] Z) - m)) := fun Z m hm => by
    rw [← tendsto_add_atTop_iff_nat m]
    refine ((hφ₀l _ hm).sub (hstepm m)).congr fun k => ?_
    simp only [Function.iterate_add_apply]; ring
  have hφl : ∀ Z ∈ V R, Tendsto (fun k => (Fm b)^[k] Z - (Fm b)^[k] Z₀) atTop (𝓝 (φ Z)) :=
      fun Z hZ => by
    obtain ⟨m, hm⟩ := hent Z hZ
    exact tendsto_nhds_limUnder ⟨_, hφm Z m hm⟩
  have hφe : ∀ Z, ∀ m : ℕ, (Fm b)^[m] Z ∈ H → φ Z = φ₀ ((Fm b)^[m] Z) - m := fun Z m hm => (hφm Z
      m hm).limUnder_eq
  have hφd : DifferentiableOn ℂ φ (V R) := fun Z hZ => by
    obtain ⟨m, hm⟩ := hent Z hZ
    have h1 : DifferentiableAt ℂ (Fm b)^[m] Z := (E.iter_deriv (hVV hZ) m).differentiableAt
    have h2 : DifferentiableAt ℂ (fun Z => φ₀ ((Fm b)^[m] Z) - m) Z := ((hφ₀d.differentiableAt
        (hHo.mem_nhds hm)).comp Z h1).sub_const _
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [h1.continuousAt.preimage_mem_nhds (hHo.mem_nhds hm)] with x hx using hφe x m hx
  have hφa : ∀ Z ∈ V R, φ (Fm b Z) = φ Z + 1 := fun Z hZ => by
    have h0 : Fm b Z ∈ V R := V_mono (by linarith) (E.step hJ hZ)
    refine tendsto_nhds_unique (hφl _ h0) ((((hφl Z hZ).comp (tendsto_add_atTop_nat 1)).add
        hstep).congr fun k => ?_)
    simp only [Function.comp]; rw [← Function.iterate_succ_apply]; ring
  have hlip : ∀ S ⊆ V R, Convex ℝ S → ∀ Z ∈ S, ∀ Z' ∈ S, ‖(φ Z - φ Z') - (Z - Z')‖ ≤ 1 / 8 * ‖Z -
      Z'‖ := fun S hS hSc Z hZ Z' hZ' => by
    refine le_of_tendsto ((((hφl Z (hS hZ)).sub (hφl Z' (hS hZ'))).sub_const (Z - Z')).norm)
        (Eventually.of_forall fun k => ?_)
    have := lipk k S hS hSc Z hZ Z' hZ'
    rwa [show (Fm b)^[k] Z - (Fm b)^[k] Z₀ - ((Fm b)^[k] Z' - (Fm b)^[k] Z₀) - (Z - Z') =
        ((Fm b)^[k] Z - (Fm b)^[k] Z') - (Z - Z') by ring]
  have hφit : ∀ Z ∈ V R, ∀ m : ℕ, φ ((Fm b)^[m] Z) = φ Z + m := fun Z hZ m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : (Fm b)^[m] Z ∈ V R := V_mono (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
          (E.iter hJ hZ m)
      rw [Function.iterate_succ_apply', hφa _ h0, ih]; push_cast; ring
  refine ⟨R, hJ, φ, hφd, hφa, fun hi Z hZ Z' hZ' h => ?_, 32 * (R + 1), by linarith, fun w hw => ?_⟩
  · -- injectivity
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (Fm b)^[m] Z ∈ H ∧ (Fm b)^[m] Z' ∈ H := by
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R - min Z.re Z'.re))
      have a1 := E.re_iter (hVV hZ) m; have a2 := E.re_iter (hVV hZ') m
      have a3 := min_le_left Z.re Z'.re; have a4 := min_le_right Z.re Z'.re
      exact ⟨m, show R < _ by linarith, show R < _ by linarith⟩
    have h1 := hlip H hHV (hHc R) _ hm.1 _ hm.2
    rw [hφit Z hZ, hφit Z' hZ', h, sub_self, zero_sub, norm_neg] at h1
    have h2 : (Fm b)^[m] Z = (Fm b)^[m] Z' := by
      have := norm_nonneg ((Fm b)^[m] Z - (Fm b)^[m] Z')
      exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    clear hm h1
    induction m with
    | zero => exact h2
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h2
      have h0 : ∀ x ∈ V R, (Fm b)^[m] x ∈ V R := fun x hx => V_mono
        (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) (E.iter hJ hx m)
      exact ih (hi (h0 Z hZ) (h0 Z' hZ') h2)
  · -- the image contains a half-plane
    have hwn : 32 * (R + 1) < ‖w‖ := hw.trans_le ((le_abs_self _).trans (abs_re_le_norm w))
    set B := closedBall w (‖w‖ / 4) with hB
    have hBl : ∀ Z ∈ B, ‖w‖ / 2 ≤ Z.re + |Z.im| := fun Z hZ => by
      have h1 := ell_le w Z
      have h2 := mem_closedBall_iff_norm.1 hZ
      have h3 := norm_le_abs_re_add_abs_im w
      rw [abs_of_pos (show 0 < w.re by linarith)] at h3
      linarith
    have hBV : B ⊆ V R := fun Z hZ => by
      have := hBl Z hZ
      change R < Z.re + |Z.im|; linarith
    have hBc : Convex ℝ B := convex_closedBall _ _
    have hw0 : w ∈ B := mem_closedBall_self (by positivity)
    have hφ0 : φ Z₀ = 0 := (tendsto_nhds_unique (hφl Z₀ (hHV hZ₀H)) (by simp))
    have hZn : ‖Z₀‖ = R + 1 := by rw [hZ₀, norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : ‖φ w - w‖ ≤ 3 / 16 * ‖w‖ := by
      have h2 := hlip H hHV (hHc R) w (show R < w.re by linarith) Z₀ hZ₀H
      rw [hφ0, sub_zero] at h2
      have h3 := norm_sub_le w Z₀
      have h4 := norm_sub_le (φ w - (w - Z₀)) Z₀
      rw [show φ w - (w - Z₀) - Z₀ = φ w - w by ring] at h4
      linarith
    let T : ℂ → ℂ := fun Z => w - (φ Z - Z)
    have hTl : ∀ Z ∈ B, ∀ Z' ∈ B, ‖T Z - T Z'‖ ≤ 1 / 8 * ‖Z - Z'‖ := fun Z hZ Z' hZ' => by
      have := hlip B hBV hBc Z hZ Z' hZ'
      rwa [← norm_neg, show -(T Z - T Z') = (φ Z - φ Z') - (Z - Z') by simp only [T]; ring]
    have hTm : MapsTo T B B := fun Z hZ => by
      have h2 := hTl Z hZ w hw0
      have h3 := mem_closedBall_iff_norm.1 hZ
      rw [hB, mem_closedBall_iff_norm]
      have h4 := norm_add_le (T Z - T w) (T w - w)
      rw [sub_add_sub_cancel, show T w - w = -(φ w - w) by simp only [T]; ring, norm_neg] at h4
      linarith
    have hTc : ContractingWith (1 / 8) (hTm.restrict T B B) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x
          y => ?_⟩
      have := hTl x x.property y y.property
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; push_cast; exact this
    obtain ⟨Z, hZ, hZT, -⟩ := hTc.exists_fixedPoint' isClosed_closedBall.isComplete hTm hw0
        (edist_ne_top _ _)
    refine ⟨Z, hBV hZ, ?_, hBl Z hZ⟩
    have h5 : w - (φ Z - Z) = Z := hZT
    linear_combination -h5

end Abel

end MLC.Flw

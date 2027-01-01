/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Tools for [Jas26b, Section 15]

Quantitative forms of the normal family arguments of Section 15. Only `Schottky` (textbook) is
taken as an input.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-- **Schottky's theorem** (textbook). PROVED (`Bd.schottky`). -/
def Schottky : Prop := ∀ K : ℝ, ∃ S : ℝ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
  (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ K → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ S

/-- A function bounded by `C` on a large disk is nearly constant on small disks. -/
lemma osc {g : ℂ → ℂ} {a z : ℂ} {ρ C : ℝ} (hg : DifferentiableOn ℂ g (ball a ρ))
    (hC : ∀ z ∈ ball a ρ, ‖g z‖ ≤ C) (hz : z ∈ ball a ρ) : ‖g z - g a‖ ≤ 2 * C / ρ * ‖z - a‖ := by
  have ha : a ∈ ball a ρ := mem_ball_self (nonempty_ball.1 ⟨_, hz⟩)
  have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * C) hg (fun w hw => by
    rw [mem_closedBall, dist_eq_norm_sub]
    linarith [norm_sub_le (g w) (g a), hC w hw, hC a ha]) hz
  rwa [dist_eq_norm_sub, dist_eq_norm_sub] at this

/-- Schottky on a disk of radius `ρ`. -/
lemma Schottky.disk (hS : Schottky) (K : ℝ) :
    ∃ S : ℝ,
      ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ),
        0 < ρ →
          DifferentiableOn ℂ g (ball a ρ) →
            (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) →
              ‖g a‖ ≤ K → ∀ z ∈ ball a (ρ / 2), ‖g z‖ ≤ S :=
  by
  obtain ⟨S, h⟩ := hS K
  refine ⟨S, fun g a ρ hρ hg h01 hK z hz => ?_⟩
  have hm : ∀ w ∈ ball (0 : ℂ) 1, a + ρ * w ∈ ball a ρ := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (by simpa using hw)
  have h1 :=
    h (fun w => g (a + ρ * w)) (hg.comp (by fun_prop) hm) (fun w hw => h01 _ (hm w hw))
      (by simpa using hK) ((z - a) / ρ)
      (by
        rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
        rw [mem_ball_iff_norm] at hz; linarith)
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h2 : a + ρ * ((z - a) / ρ) = z := by field_simp; ring
  simpa only [h2] using h1

/-- Unimodular numbers recur near `1`. -/
lemma exists_pow_near {r : ℂ} (hr : ‖r‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧ ‖1 - r ^ a‖ < ε :=
  by
  obtain ⟨x, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n : ℕ => r ^ n)
      (fun n => by simp [hr])
  have hc := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc ε hε
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 : φ N < φ (N + 1) := hφ (by omega)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  simp only [Function.comp_apply, dist_eq_norm_sub] at h1
  have h3 : r ^ φ (N + 1) - r ^ φ N = -(r ^ φ N * (1 - r ^ (φ (N + 1) - φ N))) := by
    rw [mul_sub, ← pow_add]; rw [show φ N + (φ (N + 1) - φ N) = φ (N + 1) by omega]; ring
  rwa [h3, norm_neg, norm_mul, norm_pow, hr, one_pow, one_mul] at h1

/--
**The shortest edge**, [Jas26b, proof of Lemma 15.4(a)]: the limit ratio of consecutive edges is
`1`.
-/
theorem edge_ratio {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ,
      ∃ k₀ : ℕ,
        0 < ρ₀ ∧
          ∀ (r : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (k : ℕ),
            ρ₀ ≤ ρ →
              k₀ ≤ k →
                DifferentiableOn ℂ r (ball s ρ) →
                  (∀ z ∈ ball s ρ, ‖r z‖ ≤ C) →
                    1 ≤ ‖r s‖ →
                      ‖r (s - 2 * π * I)‖ ≤ 1 →
                        (∀ a : ℕ,
                            0 < a →
                              a < k →
                                1 / C ≤
                                  ‖∑ b ∈ Finset.range a,
                                      ∏ t ∈ Finset.range b, r (s + 2 * π * I * t)‖) →
                          ‖r s - 1‖ ≤ ε :=
  by
  by_contra hcon
  push Not at hcon
  have H := fun ν : ℕ => hcon (ν + 1) ν (by positivity)
  choose r s ρ k hρ hk hd hb h1 h2 h3 h4 using H
  have hρt : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun ν => (by have := hρ ν; linarith : (ν : ℝ) ≤ ρ ν))
      tendsto_natCast_atTop_atTop
  have hin : ∀ w : ℂ, ∀ᶠ ν in atTop, s ν + w ∈ ball (s ν) (ρ ν) := fun w =>
    by
    filter_upwards [hρt.eventually_gt_atTop ‖w‖] with ν hν
    simpa [mem_ball_iff_norm] using hν
  have hs0 : ∀ ν, s ν ∈ ball (s ν) (ρ ν) := fun ν =>
    mem_ball_self (lt_of_lt_of_le (by positivity) (hρ ν))
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) C).tendsto_subseq (x := fun ν => r ν (s ν))
      (fun ν => by simpa using hb ν _ (hs0 ν))
  have hsh : ∀ w : ℂ, Tendsto (fun ν => r (φ ν) (s (φ ν) + w)) atTop (𝓝 x) := fun w =>
    by
    have h5 : Tendsto (fun ν => r ν (s ν + w) - r ν (s ν)) atTop (𝓝 0) :=
      by
      refine squeeze_zero_norm' (a := fun ν => 2 * C / ρ ν * ‖w‖) ?_ ?_
      · filter_upwards [hin w] with ν hν
        have := osc (hd ν) (hb ν) hν
        rwa [add_sub_cancel_left] at this
      · simpa using (hρt.const_div_atTop (2 * C)).mul_const ‖w‖
    have := (h5.comp hφ.tendsto_atTop).add hlim
    simpa [Function.comp_def] using this
  have hx1 : ‖x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have := (hsh (-(2 * π * I))).norm
      exact
        le_of_tendsto this
          (Eventually.of_forall fun ν => by simpa [sub_eq_add_neg] using h2 (φ ν))
    · exact ge_of_tendsto hlim.norm (Eventually.of_forall fun ν => h1 (φ ν))
  have hsum : ∀ a : ℕ, 0 < a → 1 / C ≤ ‖∑ b ∈ Finset.range a, x ^ b‖ := fun a ha =>
    by
    have h6 :
      Tendsto
        (fun ν =>
          ∑ b ∈ Finset.range a, ∏ t ∈ Finset.range b, r (φ ν) (s (φ ν) + 2 * π * I * t))
        atTop (𝓝 (∑ b ∈ Finset.range a, x ^ b)) :=
      by
      refine tendsto_finsetSum _ fun b _ => ?_
      have := tendsto_finsetProd (Finset.range b) (fun t _ => hsh (2 * π * I * (t : ℂ)))
      simpa using this
    refine ge_of_tendsto h6.norm ?_
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop a] with ν hν
    exact h3 _ a ha (hν.trans_le (hk _))
  have hx' : x = 1 := by
    by_contra hne
    have hp : 0 < ‖1 - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨a, ha, ha'⟩ := exists_pow_near hx1 (ε := ‖1 - x‖ / C) (by positivity)
    have h7 := hsum a ha
    have h8 : (∑ b ∈ Finset.range a, x ^ b) * (1 - x) = 1 - x ^ a := by
      linear_combination -(geom_sum_mul x a)
    rw [← h8, norm_mul, lt_div_iff₀ hC] at ha'
    rw [div_le_iff₀ hC] at h7
    nlinarith
  have h9 : ε ≤ ‖x - 1‖ :=
    ge_of_tendsto (hlim.sub_const 1).norm (Eventually.of_forall fun ν => (h4 (φ ν)).le)
  rw [hx', sub_self, norm_zero] at h9; linarith

/--
**The critical orbit leaves every disk**, [Jas26b, proof of Lemma 15.4(b) and Proposition 15.5(c)].
-/
theorem escape (hS : Schottky) (K : ℝ) (_hK : 0 ≤ K) :
    ∃ ρ₀ η : ℝ,
      0 < ρ₀ ∧
        0 < η ∧
          ∀ (g : ℂ → ℂ) (s q : ℂ) (ρ : ℝ),
            ρ₀ ≤ ρ →
              DifferentiableOn ℂ g (ball s ρ) →
                (∀ z ∈ ball s ρ, g z ≠ 0 ∧ g z ≠ 1) →
                  ‖q - 1‖ ≤ η → g (s + 2 * π * I) * q = g s - 1 → K < ‖g s‖ :=
  by
  obtain ⟨S, hS⟩ := hS.disk K
  have hpi := Real.pi_pos
  have hS' : 0 < |S| + 1 := by positivity
  refine
    ⟨max (4 * π + 1) (32 * π * (|S| + 1)), 1 / (4 * (|S| + 1)), by positivity, by
      positivity, fun g s q ρ hρ hg h01 hq he => ?_⟩
  by_contra hle
  push Not at hle
  have h1 := (le_max_left _ _).trans hρ
  have h2 := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hb : ∀ z ∈ ball s (ρ / 2), ‖g z‖ ≤ |S| + 1 := fun z hz =>
    (hS g s ρ hρ0 hg h01 hle z hz).trans (by linarith [le_abs_self S])
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos hpi]
  have hz : s + 2 * π * I ∈ ball s (ρ / 2) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hn]; linarith
  have h3 := osc (hg.mono (ball_subset_ball (by linarith))) hb hz
  rw [add_sub_cancel_left, hn] at h3
  have h4 : ‖g (s + 2 * π * I) * (q - 1)‖ ≤ 1 / 4 :=
    by
    rw [norm_mul]
    calc
      _ ≤ (|S| + 1) * (1 / (4 * (|S| + 1))) := by gcongr; exact hb _ hz
      _ = 1 / 4 := by field_simp
  have h5 : 2 * (|S| + 1) / (ρ / 2) * (2 * π) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h6 : (1 : ℂ) = -(g (s + 2 * π * I) - g s) - g (s + 2 * π * I) * (q - 1) := by
    linear_combination he
  have h7 := congrArg norm h6
  rw [norm_one] at h7
  have h8 := norm_sub_le (-(g (s + 2 * π * I) - g s)) (g (s + 2 * π * I) * (q - 1))
  rw [norm_neg] at h8
  linarith

/-- A univalent function on a large disk is nearly affine. -/
theorem near_affine {F : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hF : DifferentiableOn ℂ F (ball 0 L))
    (hi : InjOn F (ball 0 L)) (h0 : F 0 = 0) {x : ℂ} (hx : ‖x‖ < L / 2) :
    ‖F x - deriv F 0 * x‖ ≤ 10 * ‖deriv F 0‖ * ‖x‖ ^ 2 / L := by
  -- rescale to the unit disk
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, L * w ∈ ball (0 : ℂ) L := fun w hw =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hL.le]
    exact mul_lt_of_lt_one_right hL (by simpa using hw)
  let G : ℂ → ℂ := fun w => F (L * w)
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hF.comp (by fun_prop) hm
  have hGi : InjOn G (ball 0 1) := fun a ha b hb hab =>
    mul_left_cancel₀ hL' (hi (hm a ha) (hm b hb) hab)
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hFd : HasDerivAt F (deriv F 0) 0 :=
    (hF.differentiableAt (ball_mem_nhds 0 hL)).hasDerivAt
  have hGd0 : deriv G 0 = deriv F 0 * L :=
    by
    have h1 : HasDerivAt (fun w : ℂ => (L : ℂ) * w) L 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (L : ℂ)
    have h2 : HasDerivAt F (deriv F 0) ((L : ℂ) * 0) := by rwa [mul_zero]
    exact (h2.comp 0 h1).deriv
  let E : ℂ → ℂ := fun z => F z - deriv F 0 * z
  have hE0 : E 0 = 0 := by simp [E, h0]
  have hsub : ball (0 : ℂ) (L / 2) ⊆ ball 0 L := ball_subset_ball (by linarith)
  have hEb : MapsTo E (ball 0 (L / 2)) (closedBall (E 0) (5 / 2 * ‖deriv F 0‖ * L)) :=
    by
    intro z hz
    rw [hE0, mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hz
    have hu : ‖z / L‖ < 1 / 2 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL]; linarith
    have hg := Koebe.growth hGd hGi (z := z / L) (by linarith)
    have hz' : G (z / L) = F z := by simp only [G]; rw [mul_div_cancel₀ _ hL']
    rw [hz', hG0, sub_zero, hGd0, norm_mul, norm_real, Real.norm_of_nonneg hL.le] at hg
    have h3 : ‖deriv F 0‖ * L * ‖z / L‖ / (1 - ‖z / L‖) ^ 2 ≤ ‖deriv F 0‖ * L * 2 :=
      by
      rw [div_le_iff₀
          (by
            have : 0 < 1 - ‖z / L‖ := by linarith
            positivity),
        mul_assoc _ (2 : ℝ), ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [norm_nonneg (z / L)]
    have h4 : ‖deriv F 0 * z‖ ≤ ‖deriv F 0‖ * (L / 2) := by rw [norm_mul]; gcongr
    have h5 := norm_sub_le (F z) (deriv F 0 * z)
    simp only [E]
    nlinarith
  have ho : (E · - E 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ 1) :=
    by
    have := hFd.isLittleO
    simp only [hE0, sub_zero, pow_one, h0, smul_eq_mul] at this ⊢
    exact (this.congr_left fun z => by simp only [E]; ring).norm_right
  have hf :=
    dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) (f := E)
      ((hF.mono hsub).sub (by fun_prop)) hEb ho (z := x) (by simpa using hx)
  rw [hE0, dist_zero_right, dist_zero_right] at hf
  refine hf.trans (le_of_eq ?_)
  have hLn := hL.ne'
  rw [div_div_eq_mul_div, div_pow, eq_div_iff hLn, mul_div_assoc', div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  ring

/-- A univalent function on a large disk that fixes `0` and `1` is near the identity. -/
theorem near_id {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) : ∃ L₀ : ℝ, 2 * A < L₀ ∧ ∀ (F : ℂ → ℂ)
    (L : ℝ), L₀ ≤ L →
    DifferentiableOn ℂ F (ball 0 L) → InjOn F (ball 0 L) → F 0 = 0 → F 1 = 1 →
    ‖deriv F 0 - 1‖ ≤ ε ∧ ∀ x : ℂ, ‖x‖ ≤ A → ‖F x - x‖ ≤ ε := by
  refine ⟨max (2 * A + 1) (max 20 (40 * A ^ 2 / ε)), by
    have := le_max_left (2 * A + 1) (max 20 (40 * A ^ 2 / ε))
    linarith,
    fun F L hL hF hi h0 h1 => ?_⟩
  have h2 := (le_max_left _ _).trans hL
  have h3 := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have h4 := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  set d := deriv F 0
  have h5 := near_affine hL0 hF hi h0 (x := 1) (by rw [norm_one]; linarith)
  rw [h1, mul_one, norm_one, one_pow, mul_one] at h5
  have h6 : ‖d‖ ≤ 2 := by
    have h7 : ‖d‖ ≤ 1 + 10 * ‖d‖ / L := by
      have := norm_sub_le (1 : ℂ) (1 - d)
      rw [sub_sub_cancel, norm_one] at this; linarith
    have h8 : 10 * ‖d‖ / L ≤ ‖d‖ / 2 := by
      rw [div_le_iff₀ hL0]; nlinarith [norm_nonneg d]
    linarith
  have h7 : 20 * A ^ 2 / L ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at h4
    rw [div_le_iff₀ hL0]; nlinarith
  have hb : ∀ y : ℝ, 0 ≤ y → y ≤ A → 10 * ‖d‖ * y ^ 2 / L ≤ ε / 2 := fun y hy hyA => by
    refine le_trans ?_ h7
    gcongr
    nlinarith [sq_nonneg y, norm_nonneg d]
  have h8 : ‖d - 1‖ ≤ 20 / L := by
    rw [norm_sub_rev]; refine h5.trans ?_
    gcongr; linarith
  have h9 : A * (20 / L) ≤ ε / 2 := by
    refine le_trans ?_ h7
    rw [← mul_div_assoc]; gcongr ?_ / L; nlinarith
  refine ⟨?_, fun x hx => ?_⟩
  · have : (20 : ℝ) / L ≤ A * (20 / L) := le_mul_of_one_le_left (by positivity) hA
    linarith
  · have h10 := near_affine hL0 hF hi h0 (x := x) (by linarith)
    have h11 := hb ‖x‖ (norm_nonneg _) hx
    have h12 : ‖(d - 1) * x‖ ≤ ε / 2 := by
      rw [norm_mul, mul_comm]
      exact (mul_le_mul hx h8 (norm_nonneg _) (by linarith)).trans h9
    calc ‖F x - x‖ = ‖(F x - d * x) + (d - 1) * x‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by linarith

/-- **Inverse branches of a polynomial** on a disk without critical values. -/
theorem exists_branch (P : Polynomial ℂ) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hcv : ∀ x, P.derivative.eval x = 0 → P.eval x ∉ ball (P.eval a) R) :
    InjOn P.eval (ball a (R / (4 * ‖P.derivative.eval a‖))) := by
  classical
  set b := P.eval a
  set S : Set ℂ := (P.eval '' {k | P.derivative.eval k = 0})ᶜ
  have hS : ball b R ⊆ S := by rintro y hy ⟨x, hx, rfl⟩; exact hcv x hx hy
  have hcov := (P.isCoveringMapOn_eval.mono hS).isCoveringMap_restrictPreimage
  have hb : b ∈ ball b R := mem_ball_self hR
  have : ContractibleSpace (ball b R) := (convex_ball b R).contractibleSpace ⟨b, hb⟩
  have : LocallyPathConnectedSpace (ball b R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (ball b R)) ⟨b, hb⟩ ⟨a, hb⟩ rfl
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
    rw [Set.domRestrict_apply, hGe _ y.property]; rfl
  have hGa : G b = a := by rw [hGe b hb, hg0]
  have hder : ∀ y ∈ ball b R, HasDerivAt G (P.derivative.eval (G y))⁻¹ y := fun y h =>
    by
    have hne : P.derivative.eval (G y) ≠ 0 := fun h0 => hcv _ h0 (by rw [hPG y h]; exact h)
    refine
      HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds h))
        (P.hasDerivAt _) hne ?_
    filter_upwards [isOpen_ball.mem_nhds h] with z hz using hPG z hz
  have hGd : DifferentiableOn ℂ G (ball b R) := fun y h =>
    (hder y h).differentiableAt.differentiableWithinAt
  have hGi : InjOn G (ball b R) := fun y h z h' he => by rw [← hPG y h, he, hPG z h']
  have hq := koebe.quarter hR hGd hGi
  rw [hGa, (hder b hb).deriv, hGa, norm_inv] at hq
  have he : R * ‖P.derivative.eval a‖⁻¹ / 4 = R / (4 * ‖P.derivative.eval a‖) := by
    rw [mul_comm 4, ← div_div]; rfl
  rw [he] at hq
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := hq hx
  obtain ⟨y', hy', rfl⟩ := hq hy
  simp only [hPG x' hx', hPG y' hy'] at hxy
  rw [hxy]

/--
**The variable `ς = e^{s/k}`**: a function on a left half-plane with period `2πik` and a limit at
`-∞` is a
holomorphic function of `e^{s/k}`, also at `0`. -/
theorem exists_cusp {G : ℂ → ℂ} {Λ : ℝ} {k : ℕ} (hk : 0 < k)
    (hG : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ G s)
    (hper : ∀ s : ℂ, s.re < Λ → G (s + 2 * π * I * k) = G s) {l : ℂ}
    (hl : Tendsto G (comap re atBot) (𝓝 l)) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 (Real.exp (Λ / k))) ∧
        g 0 = l ∧ ∀ s : ℂ, s.re < Λ → g (exp (s / k)) = G s :=
  by
  have hpi := Real.pi_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let h : ℝ := 2 * π * k
  have hh : 0 < h := by positivity
  let F : ℂ → ℂ := fun z => if (I * z).re < Λ then G (I * z) else 0
  have hIz : ∀ z : ℂ, (I * z).re = -z.im := fun z => by simp
  have hF : Function.Periodic F h := fun z =>
    by
    have h1 : I * (z + (h : ℝ)) = I * z + 2 * π * I * k := by simp only [h]; push_cast; ring
    have h2 : (I * (z + (h : ℝ))).re = (I * z).re := by simp [hIz]
    simp only [F, h2]
    split_ifs with h3
    · rw [h1, hper _ h3]
    · rfl
  have hq : ∀ z : ℂ, Function.Periodic.qParam h z = exp (I * z / k) := fun z =>
    by
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [Function.Periodic.qParam]; congr 1; simp only [h]; push_cast; field_simp
  have hFd : ∀ z : ℂ, (I * z).re < Λ → DifferentiableAt ℂ F z := fun z hz =>
    by
    have h1 : DifferentiableAt ℂ (fun z => G (I * z)) z := (hG _ hz).comp z (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 z, (I * y).re < Λ :=
      (by fun_prop : Continuous fun y : ℂ => (I * y).re).continuousAt.eventually_lt_const hz
    filter_upwards [h2] with y hy
    simp only [F, ite_eq_left hy]
  have hFl : Tendsto F (comap im atTop) (𝓝 l) :=
    by
    have h1 : Tendsto (fun z : ℂ => I * z) (comap im atTop) (comap re atBot) :=
      by
      rw [tendsto_comap_iff]
      exact (tendsto_neg_atTop_atBot.comp tendsto_comap).congr fun z => (hIz z).symm
    refine (hl.comp h1).congr' ?_
    have h3 : ∀ᶠ z : ℂ in comap im atTop, -Λ < z.im := tendsto_comap.eventually_gt_atTop _
    filter_upwards [h3] with z hz
    simp only [F, Function.comp_apply]
    rw [ite_eq_left (by rw [hIz]; linarith)]
  have hFev : ∀ᶠ z : ℂ in comap im atTop, DifferentiableAt ℂ F z :=
    by
    have h3 : ∀ᶠ z : ℂ in comap im atTop, -Λ < z.im := tendsto_comap.eventually_gt_atTop _
    filter_upwards [h3] with z hz using hFd z (by rw [hIz]; linarith)
  have hFb : BoundedAtFilter (comap im atTop) F := hFl.isBigO_one ℝ
  have h0 := Function.Periodic.differentiableAt_cuspFunction_zero hh hF hFev hFb
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have hval : Function.Periodic.cuspFunction h F 0 = l :=
    tendsto_nhds_unique (Function.Periodic.tendsto_at_I_inf hh hF hFev hFb) hFl
  refine ⟨Function.Periodic.cuspFunction h F, fun q hq' => ?_, hval, fun s hs => ?_⟩
  · rcases eq_or_ne q 0 with rfl | hq0
    · exact h0.differentiableWithinAt
    · have h1 := Function.Periodic.qParam_right_inv hh.ne' hq0
      have h2 : (I * Function.Periodic.invQParam h q).re < Λ :=
        by
        rw [mem_ball_zero_iff, ← h1, hq, norm_exp] at hq'
        have h3 := Real.exp_lt_exp.1 hq'
        have h4 :
          (I * Function.Periodic.invQParam h q / k).re =
            (I * Function.Periodic.invQParam h q).re / k :=
          by rw [div_natCast_re]
        rw [h4] at h3
        exact (div_lt_div_iff_of_pos_right hk').1 h3
      have h3 := Function.Periodic.differentiableAt_cuspFunction hh.ne' hF (hFd _ h2)
      rw [h1] at h3
      exact h3.differentiableWithinAt
  · have h1 := Function.Periodic.eq_cuspFunction hh.ne' hF (-I * s)
    have h2 : I * (-I * s) = s := by rw [← mul_assoc]; simp
    rw [hq, h2] at h1
    rw [h1]; simp only [F, h2, ite_eq_left hs]

end MLC.Near

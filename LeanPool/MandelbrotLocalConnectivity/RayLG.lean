/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLE
public import LeanPool.MandelbrotLocalConnectivity.RayLF
public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.RootMap

/-!
# Rays at repelling and parabolic points

* `fixed_of_parabolic`: a ray that lands at a fixed point of `f^n` with multiplier one is fixed by
  `f^n` (from the attracting petal of the flower theorem and `cut_fixed`);
* `common_period`: all rays at a repelling or parabolic periodic point are fixed by one iterate;
* `finite_rays`: **finitely many rays land at a repelling or parabolic periodic point**;
* `raysLand`: **the landing theorem** `Centers.RaysLand` (Douady-Hubbard, Sullivan; [Mil00] and
  [Mil06, Section 18]), from the flower theorem.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RayL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ

variable {c : ℂ} {Φ : ℂ → ℂ}

lemma f_open (c : ℂ) : IsOpenMap (f c) := HC.isOpenMap_iter c 1

lemma f_closed (c : ℂ) : IsClosedMap (f c) :=
  by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨f_cont c, ?_⟩).isClosedMap
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  have h1 : Tendsto (fun z : ℂ => ‖z‖ ^ 2 - ‖c‖) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp tendsto_comap)
  refine tendsto_atTop_mono (fun z => ?_) h1
  have h2 := norm_sub_norm_le (z ^ 2) (-c)
  rw [norm_neg, norm_pow, sub_neg_eq_add] at h2
  exact h2

lemma boe_sur (hΦ : Boettcher c Φ) :
    ∀ z ∉ {z | Gr c z = 0}, ∃ θ t, 0 < t ∧ z = Crossing.rayG Φ θ t := fun z hz =>
  by
  have h : 0 < Gr c z := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hz)
  obtain ⟨θ, h1⟩ := exists_ray hΦ h
  exact ⟨θ, _, h, h1⟩

/-- `cut_fixed` for quadratic polynomials -/
theorem fixed_of_pet (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) {n : ℕ} (hn : 0 < n)
    {x : ℂ} (hx : (f c)^[n] x = x) (h0 : ∀ j, (f c)^[j] x ≠ 0) {S : Set ℂ}
    (hS : Pet {z | Gr c z = 0} x S) (hinv : (f c)^[n] '' S ⊆ S) {θ : ℝ}
    (h : Ld (Crossing.rayG Φ) θ x) : ∃ k : ℤ, 2 ^ n * θ = θ + k :=
  cut_fixed (boe_dyn hΦ) hJ (boe_sur hΦ) (fun _ _ e => f_eq_iff.1 e) (f_open c) (f_closed c)
    (ld_mem hΦ h) hn hx h0 hS hinv h

/-- **A ray that lands at a fixed point of `f^n` with multiplier one is fixed by `f^n`.** -/
theorem fixed_of_parabolic (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) (hF : RootMap.Flower)
    {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : (f c)^[n] x = x) (hd : HasDerivAt (f c)^[n] 1 x)
    {θ : ℝ} (h : Ld (Crossing.rayG Φ) θ x) : ∃ k : ℤ, 2 ^ n * θ = θ + k :=
  by
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := SatRoot.exists_expansion hn hx hd
  obtain ⟨v, hv0, hv⟩ := SatRoot.exists_attr hN hg0
  obtain ⟨χ, R, h1, h2, h3, -⟩ := (hF c x n N (g 0) hn hN hg0 hO).petal v hv
  have hinv : (f c)^[n] '' (χ '' {w | R < w.re}) ⊆ χ '' {w | R < w.re} :=
    by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : R < w.re := hw
    exact ⟨w + 1, show R < (w + 1).re by rw [add_re, one_re]; linarith, (h2 w hw).symm⟩
  refine
    fixed_of_pet hΦ hJ hn hx (orbit_ne0 hn hx (by rw [hd.deriv]; exact one_ne_zero)) (S :=
      χ '' {w | R < w.re}) ⟨?_, ?_, ?_, ?_⟩ hinv h
  · exact ((convex_Ioi R).linear_preimage reLm).isPreconnected.image _ h1.continuousOn
  · rintro _ ⟨w, hw, rfl⟩; exact RootMap.Gr_of_lim hn hx ((h3 w hw).lim hN)
  · rintro ⟨w, hw, e⟩
    have h4 := h3 w hw
    rw [e] at h4
    refine hv0 (tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun k => ?_))
    rw [RootMap.iter_mul, Function.iterate_fixed hx, sub_self, mul_zero]
  · have hw : R < ((R + 1 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
    refine mem_closure_of_tendsto ((h3 _ hw).lim hN) (Eventually.of_forall fun k => ?_)
    rw [RootMap.iter_mul]
    induction k with
    | zero => exact ⟨_, hw, rfl⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinv ⟨_, ih, rfl⟩

/-- **A ray that lands at a repelling or parabolic periodic point is periodic.** -/
theorem periodic (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) (hF : RootMap.Flower) {l : ℕ}
    (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hd : 1 < ‖deriv (f c)^[l] x‖ ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[l] x ^ q = 1) {θ : ℝ}
    (h : Ld (Crossing.rayG Φ) θ x) : ∃ p : ℕ, 0 < p ∧ ∃ k : ℤ, 2 ^ (l * p) * θ = θ + k :=
  by
  rcases hd with hd | ⟨q, hq, hd⟩
  · obtain ⟨p, hp, h1⟩ := periodic_of_repelling hΦ hJ hl hx hd h
    exact ⟨p, hp, by rwa [pow_mul]⟩
  · refine
      ⟨q, hq,
        fixed_of_parabolic hΦ hJ hF (Nat.mul_pos hl hq)
          (by rw [Function.iterate_mul, Function.iterate_fixed hx]) ?_ h⟩
    rw [Function.iterate_mul, ← hd]
    exact HasDerivAt.iterate x ((iter_diff c l x).hasDerivAt) hx q

/-- all rays at a repelling or parabolic periodic point are fixed by one iterate -/
theorem common_period (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) (hF : RootMap.Flower)
    {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hd : 1 < ‖deriv (f c)^[l] x‖ ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[l] x ^ q = 1) :
    ∃ p : ℕ, 0 < p ∧ ∀ θ, Ld (Crossing.rayG Φ) θ x → ∃ k : ℤ, 2 ^ (l * p) * θ = θ + k :=
  by
  by_cases h : ∃ θ, Ld (Crossing.rayG Φ) θ x
  · obtain ⟨θ₀, h0⟩ := h
    obtain ⟨p, hp, h1⟩ := periodic hΦ hJ hF hl hx hd h0
    have hd0 : deriv (f c)^[l] x ≠ 0 :=
      by
      rcases hd with hd | ⟨q, hq, hd⟩
      · exact norm_pos_iff.1 (by linarith)
      · intro e; rw [e, zero_pow hq.ne'] at hd; exact zero_ne_one hd
    exact
      ⟨p, hp, fun θ hθ =>
        HypJ.fixed (boe_dyn hΦ) hJ (ld_mem hΦ h0) (Nat.mul_pos hl hp)
          (by rw [Function.iterate_mul, Function.iterate_fixed hx]) (orbit_ne0 hl hx hd0) h0
          h1 hθ⟩
  · exact ⟨1, one_pos, fun θ hθ => absurd ⟨θ, hθ⟩ h⟩

/--
**Finitely many rays land at a repelling or parabolic periodic point.** (At a repelling point
`card_rays` bounds their number.)
-/
theorem finite_rays (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) (hF : RootMap.Flower)
    {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hd : 1 < ‖deriv (f c)^[l] x‖ ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[l] x ^ q = 1) :
    {θ : ℝ | θ ∈ Ico (0 : ℝ) 1 ∧ Ld (Crossing.rayG Φ) θ x}.Finite :=
  by
  obtain ⟨p, hp, h⟩ := common_period hΦ hJ hF hl hx hd
  have hN : (1 : ℝ) < 2 ^ (l * p) := one_lt_pow₀ one_lt_two (Nat.mul_pos hl hp).ne'
  refine
    ((finite_Icc (0 : ℤ) (2 ^ (l * p))).image fun k : ℤ =>
          (k : ℝ) / (2 ^ (l * p) - 1)).subset
      ?_
  rintro θ ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨k, hk⟩ := h θ h2
  have e : (k : ℝ) = (2 ^ (l * p) - 1) * θ := by linarith
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ k := by rw [e]; exact mul_nonneg (by linarith) h0
    exact_mod_cast this
  · have : (k : ℝ) ≤ 2 ^ (l * p) := by rw [e]; nlinarith
    exact_mod_cast this
  · simp only; rw [e]; exact mul_div_cancel_left₀ _ (by linarith)

/--
**The landing theorem.** For `c` in the Mandelbrot set each periodic ray lands at a repelling or
parabolic periodic point, and each ray that lands at such a point is periodic.
-/
theorem raysLand (hF : RootMap.Flower) : Centers.RaysLand := fun Y hY c h0 θ =>
  by
  have hΦ := ArmTen.ext_boettcher hY h0
  refine ⟨fun m hm hθ => ?_, fun x l hl hx hd h => ?_⟩
  · obtain ⟨x, h1, h2, h3⟩ := raysLand_first hY h0 hm hθ
    exact ⟨x, h1, h2, h3.imp_right fun h => ⟨1, one_pos, by rw [h, one_pow]⟩⟩
  · obtain ⟨p, hp, k, hk⟩ := periodic hΦ janiszewski hF hl hx hd (lands_iff.1 h)
    exact ⟨l * p, Nat.mul_pos hl hp, k, by linarith⟩

end MLC.RayL

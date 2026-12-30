/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Closure

/-! # An all-tick quantitative negativity witness -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

theorem wigner_real_value (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) :
    ((wigner L a j x k).re : ℂ) = wigner L a j x k := by
  have hi := congrArg Complex.im (wigner_conj L a j x k)
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

/-- An empty momentum channel has zero mean, but a nonzero recovered beat
forces a negative site. Its magnitude is at least half the beat norm. -/
theorem empty_channel_negativity (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2)
    (k q : Site L) (hk : a (k, j) = 0) (hb : coherence L a j k q ≠ 0) :
    ∃ x, (wigner L a j x k).re ≤ -‖coherence L a j k q‖ / 2 ∧
      (wigner L a j x k).re < 0 := by
  let f (x : Site L) := (wigner L a j x k).re
  let c := ‖coherence L a j k q‖
  let N : ℝ := Fintype.card (Site L)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (Site L) : ℝ)
    exact_mod_cast Fintype.card_pos (α := Site L)
  have hc : 0 < c := norm_pos_iff.mpr hb
  have hsum : (∑ x, f x) = 0 := by
    have hz := congrArg Complex.re (wigner_momentum_marginal L ho a j k)
    simpa only [f, Complex.re_sum, hk, normSq_zero, Complex.ofReal_zero, mul_zero,
      Complex.zero_re] using hz
  have hnorm : c * N ≤ ∑ x, |f x| := by
    have he := congrArg norm (recoverBeat_wigner L ho a j k q)
    unfold recoverBeat at he
    rw [norm_div] at he
    have hv : ‖(Fintype.card (Site L) : ℂ)‖ = N := by simp [N]
    rw [hv] at he
    have he' := (div_eq_iff hN.ne').1 he
    rw [← he']
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro x _
    rw [norm_mul, Complex.norm_conj, character_norm, one_mul, ← wigner_real_value L,
      Complex.norm_real, Real.norm_eq_abs]
  have hn (x : Site L) : |f x| = f x + 2 * max (-(f x)) 0 := by
    by_cases hx : 0 ≤ f x
    · rw [abs_of_nonneg hx, max_eq_right (by linarith), mul_zero, add_zero]
    · have hh : f x ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hh, max_eq_left (by linarith)]
      ring
  by_contra h
  have hneg (x : Site L) : max (-(f x)) 0 < c / 2 := by
    have hx : -c / 2 < f x := lt_of_not_ge (fun hx => h ⟨x, hx, hx.trans_lt (by linarith)⟩)
    exact max_lt (by linarith) (by linarith)
  have hlt : (∑ x : Site L, max (-(f x)) 0) < N * (c / 2) := by
    simpa [N] using Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Site L)))
      Finset.univ_nonempty (fun x _ => hneg x)
  simp_rw [hn, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, zero_add] at hnorm
  linarith

omit [NeZero L] in
theorem root_norm_one {h : ℝ} (hs : StableBand h) (k : Site L) :
    ‖root L h k‖ = 1 := by
  rw [root_eq_exp L hs, Complex.norm_exp_ofReal_mul_I]

omit [NeZero L] in
theorem modeAt_norm (h : ℝ) (hs : StableBand h) (a : PacketMode L → ℂ) (n : ℕ)
    (k : Site L) (j : Fin 2) :
    ‖modeAt h (packetRates L) a n (k, j)‖ = ‖a (k, j)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [Complex.normSq_eq_norm_sq] using
    mode_weight_conserved h (packetRates L) a n (k, j)
      ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L k)) (stable_packet_modes L hs (k, j))

/-- Two distinct modes with arbitrary nonzero complex amplitudes. -/
def twoMode (p r : Site L) (u v : ℂ) : PacketMode L → ℂ :=
  fun m => if m.1 = p then u else if m.1 = r then v else 0

omit [NeZero L] in
theorem midpoint_endpoints (ho : Odd L) (p r : Site L) :
    let k := halve L ho (p+r)
    let q := halve L ho (p-r)
    k + q = p ∧ k - q = r :=
  Prod.mk.inj (Equiv.apply_symm_apply (endpoints L ho) (p, r))

/-- Every tick contains a negative site in the same empty mean-momentum
channel. The witness has a uniform lower bound in magnitude, independent
of the initial phases and the number of steps. -/
theorem native_two_mode_negativity (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (p r : Site L) (hne : p ≠ r) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (n : ℕ) (j : Fin 2) :
    let e := modeAt h (packetRates L) (twoMode L p r u v) n
    let k := halve L ho (p+r)
    (∑ x, wigner L e j x k) = 0 ∧
    (∃ x, (wigner L e j x k).re ≤ -(‖u‖ * ‖v‖) / 2 ∧ (wigner L e j x k).re < 0) ∧
    (∀ x, 0 ≤ (∑ k, wigner L e j x k).re) ∧
      (∀ k, 0 ≤ (∑ x, wigner L e j x k).re) := by
  dsimp only
  let k := halve L ho (p+r)
  let q := halve L ho (p-r)
  let e := modeAt h (packetRates L) (twoMode L p r u v) n
  have hd : k+k = p+r := double_halve L ho _
  obtain ⟨hp, hr⟩ : k+q = p ∧ k-q = r := midpoint_endpoints L ho p r
  have hk₁ : k ≠ p := by
    intro hh
    rw [hh] at hd
    exact hne (add_left_cancel hd)
  have hk₂ : k ≠ r := by
    intro hh
    rw [hh, add_comm p r] at hd
    exact hne (add_left_cancel hd).symm
  have he : e (k, j) = 0 := by
    unfold e modeAt
    simp [twoMode, hk₁, hk₂]
  have hbeat : ‖coherence L e j k q‖ = ‖u‖ * ‖v‖ := by
    unfold coherence
    rw [hp, hr, norm_mul, Complex.norm_conj, modeAt_norm L h hs, modeAt_norm L h hs]
    simp [twoMode, Ne.symm hne]
  have hb : coherence L e j k q ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hbeat]
    exact mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wigner_momentum_marginal L ho]
    change (Fintype.card (Site L) : ℂ) * (normSq (e (k, j)) : ℂ) = 0
    simp [he]
  · simpa only [hbeat] using empty_channel_negativity L ho e j k q he hb
  · intro x
    rw [wigner_position_marginal L ho, Complex.ofReal_re]
    exact normSq_nonneg _
  · intro k'
    rw [wigner_momentum_marginal L ho]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.natCast_re]
    exact mul_nonneg (by positivity) (normSq_nonneg _)

/-- Nonvacuous odd-grid instance with a uniform negative value at least
one half in magnitude, for every valid timestep and every committed tick. -/
theorem period_three_negativity {h : ℝ} (hs : StableBand h) :
    ∃ a : PacketMode 3 → ℂ, ∀ n : ℕ, ∃ x k : Site 3,
      (wigner 3 (modeAt h (packetRates 3) a n) 0 x k).re ≤ -(1/2 : ℝ) := by
  let r : Site 3 := fun i => if i = 0 then 1 else 0
  have hr : (0 : Site 3) ≠ r := by
    intro he
    have hz : (0 : ZMod 3) = 1 := by simpa [r] using congrFun he 0
    exact (by decide : (0 : ZMod 3) ≠ 1) hz
  refine ⟨twoMode 3 0 r 1 1, fun n => ?_⟩
  obtain ⟨_, ⟨x, hx, _⟩, _, _⟩ :=
    native_two_mode_negativity 3 (by decide) hs 0 r hr 1 1 one_ne_zero one_ne_zero n 0
  exact ⟨x, halve 3 (by decide) (0+r), by simpa [neg_div] using hx⟩

end
end C19Wigner

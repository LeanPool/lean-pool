/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzG

/-! # A nonrepelling cycle makes the critical nest periodic

Paper proof: `notes-review/Yoccoz-proof.md`, 9.1. With `perRen`: a parameter in the base whose
critical orbit misses `α` and which is not renormalizable has only repelling cycles.
Neither a perturbation of the parameter nor the immediate basins are used. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- a conformal map `F : X → Y` with `X ⊆ Y`, `F b = b`, `|F'(b)| ≤ 1` has `X = Y` -/
lemma schwarz_onto {X Y : Set ℂ} {F : ℂ → ℂ} {b : ℂ} (hX : IsOpen X)
    (hXs : IsSimplyConnected X) (hXn : X ≠ univ) (hF : Differentiable ℂ F) (hi : InjOn F X)
    (him : F '' X = Y) (hXY : X ⊆ Y) (hb : b ∈ X) (hFb : F b = b) (hd : ‖deriv F b‖ ≤ 1) :
    X = Y := by
  obtain ⟨φ, hφ⟩ := riem hyps.riem hX hXs hXn hb
  have hm : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ X := fun t ht => hφ.image ▸ mem_image_of_mem _ ht
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hU : Unif (fun t => F (φ t)) Y b :=
    ⟨hF.comp_differentiableOn hφ.diff, fun s hs t ht e =>
      hφ.inj hs ht (hi (hm s hs) (hm t ht) e), by rw [← him, ← hφ.image, image_image], by
      rw [hφ.zero, hFb]⟩
  obtain ⟨χ, k1, k2, k3, k4⟩ := hU.exists_inv
  have hYo : IsOpen Y := by
    rw [← hU.image]
    exact
      IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball
        hU.diff.continuousOn hU.inj rfl
  have hχb : χ b = 0 := by have := k3 0 b0; simp only [hφ.zero, hFb] at this; exact this
  set g : ℂ → ℂ := fun t => χ (φ t) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := k1.comp hφ.diff fun t ht => hXY (hm t ht)
  have hg0 : g 0 = 0 := by simp only [hg, hφ.zero, hχb]
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun t ht => by
    rw [hg0]
    exact ball_subset_closedBall (k2 (hXY (hm t ht)))
  have d1 : HasDerivAt φ (deriv φ 0) 0 :=
    (hφ.diff.differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
  have d2 : HasDerivAt χ (deriv χ b) (φ 0) := by rw [hφ.zero]; exact (k1.differentiableAt
      (hYo.mem_nhds (hXY hb))).hasDerivAt
  have d3 : HasDerivAt g (deriv χ b * deriv φ 0) 0 := d2.comp 0 d1
  have d4 : HasDerivAt F (deriv F b) (φ 0) := by rw [hφ.zero]; exact (hF b).hasDerivAt
  have d5 : HasDerivAt χ (deriv χ b) (F (φ 0)) := by
    rw [hφ.zero, hFb]
    exact (k1.differentiableAt (hYo.mem_nhds (hXY hb))).hasDerivAt
  have e : deriv χ b * (deriv F b * deriv φ 0) = 1 :=
    (d5.comp 0 (d4.comp 0 d1)).unique
      ((hasDerivAt_id 0).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds b0] with t ht using k3 t ht))
  have e1 : ‖deriv F b‖ * ‖deriv g 0‖ = 1 := by
    rw [d3.deriv, ← norm_mul, ← norm_one (α := ℂ), ← e]; congr 1; ring
  have e2 : ‖deriv g 0‖ ≤ 1 := norm_deriv_le_one_of_mapsTo_ball hgd hgm one_pos
  have e3 : ‖dslope g 0 0‖ = 1 / 1 := by
    rw [dslope_same, div_one]
    nlinarith [norm_nonneg (deriv g 0), norm_nonneg (deriv F b)]
  have e4 := affine_of_mapsTo_ball_of_norm_dslope_eq_div hgd hgm b0 e3
  rw [div_one] at e3
  set C := dslope g 0 0 with hC
  have hC0 : C ≠ 0 := fun h => by rw [h, norm_zero] at e3; exact zero_ne_one e3
  refine
    Subset.antisymm hXY fun y hy =>
      ?_
        -- `χ y = g t` with `t = χ y / C`
  have ht : C⁻¹ * χ y ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, e3, inv_one, one_mul];
    exact mem_ball_zero_iff.1 (k2 hy)
  have h1 := e4 ht
  simp only [hg0, sub_zero, zero_add, smul_eq_mul] at h1
  have h2 : χ (φ (C⁻¹ * χ y)) = χ y := by
    change g _ = _
    rw [h1, mul_right_comm, inv_mul_cancel₀ hC0, one_mul]
  have h3 := k4 _ (hXY (hm _ ht))
  rw [h2, k4 _ hy] at h3
  rw [h3]; exact hm _ ht

variable {Θ : Finset ℝ} {c α : ℂ}

/-- **a nonrepelling cycle of period `p`: `f^p(0)` is in all critical pieces** -/
theorem Pz.nonrep (Z : Pz Θ c α) {p : ℕ} (hp : 0 < p) {x : ℂ} (hx : (f c)^[p] x = x)
    (hd : ‖deriv (f c)^[p] x‖ ≤ 1) (s : ℕ) : (f c)^[p] 0 ∈ P Θ s c 0 := by
  have h0 := Z.zero_fill
  have hxK : x ∈ fill c := by
    refine ((finite_Iio p).image fun i => (f c)^[i] x).isBounded.subset (range_subset_iff.2 fun j
        => ⟨j % p, Nat.mod_lt j hp, ?_⟩)
    exact (show Function.IsPeriodicPt (f c) p x from hx).iterate_mod_apply j
  have hxα : ∀ n, (f c)^[n] x ≠ α := fun n h => by
    have h1 : (f c)^[p * n] x = x := by rw [Function.iterate_mul]; exact Function.iterate_fixed hx n
    have h2 : x = α := by
      rw [← h1, show p * n = (p * n - n) + n by have := Nat.le_mul_of_pos_left n hp; omega,
          Function.iterate_add_apply, h]
      exact Function.iterate_fixed Z.fix _
    have h3 := HasDerivAt.iterate _ ((FinOrb.differentiable_f c) α).hasDerivAt Z.fix p
    rw [h2, h3.deriv, norm_pow] at hd
    exact absurd hd (not_le.2 (one_lt_pow₀ Z.rep hp.ne'))
  have hoff := fun i n => Z.orb_off hxK hxα i n
  by_cases hcr : ∃ j < p, (0 : ℂ) ∈ P Θ (s + p + (p - j)) c ((f c)^[j] x)
  · obtain ⟨j, hj, h⟩ := hcr
    have h1 : (0 : ℂ) ∈ P Θ (s + p) c ((f c)^[j] x) := Z.P_anti (Prim.fill_iter hxK j)
        (Nat.le_add_right _ _) h
    have h2 := mem_image_of_mem (f c)^[p] h1
    rw [Z.img_iter (Prim.fill_iter hxK j) (fun n => by
      rw [← Function.iterate_add_apply]
      exact hxα _), ← Function.iterate_add_apply, Nat.add_comm,
      Function.iterate_add_apply, hx] at h2
    rwa [P_same (Z.P_anti (Prim.fill_iter hxK j) (Nat.le_add_right s p) h1)]
  · push Not at hcr
    exfalso
    have hi := Z.inj_iter hxK hxα p (s + p) hcr
    have him := Z.img_iter hxK hxα p (s + p)
    rw [hx] at him
    have e := schwarz_onto Z.P_open (Z.P_sc hxK (hoff 0 _)) (fun h => NormedSpace.unbounded_univ ℝ
        ℂ (h ▸ Z.P_bdd hxK)) (Pseudo.f_iter_diff c p) hi him (Z.P_anti hxK (Nat.le_add_right _ _))
        (P_mem (hoff 0 _)) hx hd
    -- levels are multiplied by `2 ^ p`
    obtain ⟨φ, t, -, ht, -, hm⟩ := Z.piece_ray hxK (hoff 0 (s + p))
    have hit : ∀ k : ℕ, ((f c)^[p])^[k] (Rb c φ t) ∈ P Θ (s + p) c x := fun k => by
      induction k with
      | zero => exact hm
      | succ k ih => rw [Function.iterate_succ_apply', ← him]; exact mem_image_of_mem _ (e ▸ ih)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / t) (one_lt_two (α := ℝ))
    have h1 := Z.P_gr hxK (hit k)
    rw [← Function.iterate_mul, Gr_iter_eq, Z.dyn.gr _ _ ht] at h1
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ (p * k) := pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left k
        hp)
    have h3 : (1 / 2 : ℝ) ^ (s + p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [div_lt_iff₀ ht] at hk
    nlinarith

end MLC.Yoc

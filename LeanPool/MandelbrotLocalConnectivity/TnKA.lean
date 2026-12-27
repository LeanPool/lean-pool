/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Tun
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.PullA

/-!
# The tuning data, package K: the boundary of `M` is in the closure of the attracting parameters

Paper proof: `notes-review/TunPackages-proof.md`, K. `dense : Tun.Dense`. If no center is near `c₀
∈ ∂M`, then `z_n(c)/√(-c)` omits `0, 1, -1` near `c₀`, and it is bounded at `c₀`; by Schottky's
theorem it is bounded near `c₀`, uniformly in `n`, so a neighborhood of `c₀` is in `M`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.Thurston (z)

/-- a center has an attracting cycle -/
lemma att_of_zero {c : ℂ} {n : ℕ} (hn : 0 < n) (h : z c n = 0) : c ∈ Fib.Att :=
  by
  refine ⟨n, hn, 0, h, ?_⟩
  rw [(FinOrb.iter_deriv c 0 n).deriv,
    Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp), norm_zero];
  exact one_pos

theorem dense : Tun.Dense := fun c₀ hc₀ =>
  by
  have hS := Near.schottky Uz.planeUnif
  have hM : c₀ ∈ M := isClosed_M.frontier_subset hc₀
  by_contra hcl
  obtain ⟨ρ, hρ, hA⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl c₀ hcl
  have hno : ∀ c ∈ ball c₀ ρ, ∀ n, 0 < n → z c n ≠ 0 := fun c hc n hn h =>
    hA hc (subset_closure (att_of_zero hn h))
  have h0 : ∀ c ∈ ball c₀ ρ, c ≠ 0 := fun c hc e =>
    hno c hc 1 one_pos
      (by simp [z, f, e])
        -- the disk as the unit disk
  set κ : ℂ → ℂ := fun w => c₀ + ρ * w
  have hκ : ∀ w ∈ ball (0 : ℂ) 1, κ w ∈ ball c₀ ρ := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hw)
  have hκd : Differentiable ℂ κ := by fun_prop
  obtain ⟨s, s1, s2⟩ :=
    LitRen.Mod.sqrt_ball (h := fun w => -κ w) hκd.neg.differentiableOn fun w hw =>
      neg_ne_zero.2 (h0 _ (hκ w hw))
  have s0 : ∀ w ∈ ball (0 : ℂ) 1, s w ≠ 0 := fun w hw e =>
    h0 _ (hκ w hw) (by
      have hs := s2 w hw
      rw [e, zero_pow two_ne_zero] at hs
      exact neg_eq_zero.1 hs.symm)
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨S, hSb⟩ := hS (2 / ‖s 0‖)
  have hzd : ∀ n, Differentiable ℂ fun c => z c n := fun n => by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have he : (fun c => z c (n + 1)) = fun c => z c n ^ 2 + c := by
        funext c
        simp only [z, Function.iterate_succ_apply']
        rfl
      rw [he]
      exact (ih.pow 2).add differentiable_id
  have key : ∀ n, 0 < n → ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖z (κ w) n‖ ≤ S * ‖s w‖ := fun n hn w hw =>
    by
    have hwb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
    have h1 :=
      hSb (fun w => z (κ w) n / s w) (((hzd n).comp hκd).differentiableOn.div s1 s0)
        (fun x hx => ?_) ?_ w hw
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (s0 w hwb))] at h1; exact h1
    · refine ⟨div_ne_zero (hno _ (hκ x hx) n hn) (s0 x hx), fun e => ?_⟩
      rw [div_eq_one_iff_eq (s0 x hx)] at e
      refine hno _ (hκ x hx) (n + 1) n.succ_pos ?_
      change (f (κ x))^[n + 1] 0 = 0
      rw [Function.iterate_succ_apply']
      change z (κ x) n ^ 2 + κ x = 0
      rw [e, s2 x hx]; ring
    · have h2 : κ 0 = c₀ := by simp [κ]
      rw [norm_div, h2]
      exact
        div_le_div_of_nonneg_right (mem_M_iff.1 hM n)
          (norm_nonneg _)
            -- a neighborhood of `c₀` is in `M`
  refine
    hc₀.2
      (mem_interior_iff_mem_nhds.2
        (mem_of_superset (ball_mem_nhds c₀ (half_pos hρ)) fun c hc => ?_))
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set w := (c - c₀) / ρ
  have e : κ w = c := by simp only [κ, w]; rw [mul_div_cancel₀ _ hρ']; ring
  have hw : ‖w‖ ≤ 1 / 2 :=
    by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
    have := mem_ball_iff_norm.1 hc; linarith
  change Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)
  refine isBounded_iff_forall_norm_le.2 ⟨max 0 (S * ‖s w‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have := key n hn w hw; rw [e] at this; exact this.trans (le_max_right _ _)

end MLC.Tn

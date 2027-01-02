/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Stability

/-!
# Pairwise intersections of equal-degree tilted harmonics
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

variable {n : ℕ} {e c d : ℝ}

lemma same_split (n : ℕ) (e c d x y t : ℝ) :
    F n e d x y t - F n e c x y t = e ^ 3 * (d - c) * XZ n x y t := by
  unfold F deform twist XZ; ring

lemma lift_same {N : ℕ} (h : Exact N (F n e c) (XZ n))
    (cd : c ≠ d) (he : e ≠ 0) : Exact N (F n e c) (F n e d) := by
  obtain ⟨S, hs, eq, reg⟩ := h
  have hc := mul_ne_zero (pow_ne_zero 3 he) (sub_ne_zero.mpr cd.symm)
  refine ⟨S, hs, ?_, ?_⟩
  · intro p
    rw [eq]
    refine and_congr_right fun _ => and_congr_right fun hf => ?_
    have a := same_split n e c d p.1 p.2.1 p.2.2
    rw [hf, sub_zero] at a
    rw [a, mul_eq_zero, or_iff_right hc]
  rintro ⟨x, y, t⟩ hm i j k T h1 h2
  have D := (h2.sub h1).const_mul (e ^ 3 * (d - c))⁻¹
  have eq' : (fun r => (e ^ 3 * (d - c))⁻¹ *
      (Trace (F n e d) x y t i j k r - Trace (F n e c) x y t i j k r)) =
      Trace (XZ n) x y t i j k := by
    funext r
    simp only [Trace, same_split, inv_mul_cancel_left₀ hc]
  simp only [Pi.sub_apply] at D
  rw [eq', sub_zero, mul_zero] at D
  exact reg _ hm i j k T h1 D

theorem same (n : ℕ) (cd : c ≠ d) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Exact (2 * n) (F n e c) (F n e d) := by
  obtain ⟨_, _, S, hc, H, reg⟩ := transverse_equal n
  have z : F n 0 c = Z n := by funext x y t; simp [F, deform, Z]
  have h : Exact (2 * n) (F n 0 c) (XZ n) := by
    rw [z]
    exact ⟨S, hc, H, fun p hp => reg p.1 p.2.1 p.2.2 hp⟩
  filter_upwards [stability (smooth_deform n c) (smooth_xz n) h, self_mem_nhdsWithin] with e h he
  exact lift_same h cd he

end SplitRoots.Joint
end

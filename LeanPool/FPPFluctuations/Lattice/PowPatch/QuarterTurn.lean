/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Transversal
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart

/-! Quarter turns transport the oriented transversal without changing its estimates. -/

public section

namespace FPPLattice

open AhlbergHoffman.Planar CurvatureVariance

private def powPatch_turn (v : Pt 1) : Pt 1 := pt2 (-(v.snd 0)) v.fst

private theorem powPatch_turn_gridPoint (x : ℤ × ℤ) :
    powPatchGridPoint (rot90 x) = powPatch_turn (powPatchGridPoint x) := by
  change pt2 (↑(-x.2 : ℤ)) x.1 = pt2 (-(x.2 : ℝ)) x.1
  rw [Int.cast_neg]

private theorem powPatch_turn_add (u v : Pt 1) : powPatch_turn (u + v) = powPatch_turn u +
  powPatch_turn v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change -(u.snd 0 + v.snd 0) = -u.snd 0 + -v.snd 0
    ring
  · apply PiLp.ext
    intro j
    rfl

private theorem powPatch_turn_sub (u v : Pt 1) : powPatch_turn (u - v) = powPatch_turn u -
  powPatch_turn v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change -(u.snd 0 - v.snd 0) = -u.snd 0 - -v.snd 0
    ring
  · apply PiLp.ext
    intro j
    rfl

private theorem powPatch_turn_smul (t : ℝ) (v : Pt 1) : powPatch_turn (t • v) = t • powPatch_turn v
  := by
  rw [show t • powPatch_turn v = pt2 (t * (-v.snd 0)) (t * v.fst) from apGeom_pt2_smul ..]
  change pt2 (-(t * v.snd 0)) (t * v.fst) = _
  rw [mul_neg]

private theorem powPatch_turn_inner (u v : Pt 1) : inner ℝ (powPatch_turn u) (powPatch_turn v) =
  inner ℝ u v := by
  rw [powPatch_inner_coords, powPatch_inner_coords u v]
  change (-u.snd 0) * (-v.snd 0) + u.fst * v.fst = _
  ring

private theorem powPatch_turn_norm (v : Pt 1) : ‖powPatch_turn v‖ = ‖v‖ := by
  have h := powPatch_turn_inner v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem powPatch_isLine_turn {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ) :
    IsLine squareLattice (rot90 ∘ ℓ) :=
  ⟨fun k => rot90_adj_iff.mpr (hℓ.adj k), rot90_injective.comp hℓ.injective⟩

private theorem powPatch_finite_turn {ℓ : ℤ → ℤ × ℤ}
    (hfin : ColumnFinite ℓ) (hfin' : ∀ a : ℤ, {k : ℤ | (ℓ k).2 = a}.Finite) :
    ColumnFinite (rot90 ∘ ℓ) ∧ ∀ a : ℤ, {k : ℤ | ((rot90 ∘ ℓ) k).2 = a}.Finite := by
  refine ⟨?_, hfin⟩
  intro a
  apply (hfin' (-a)).subset
  intro k hk
  change -(ℓ k).2 = a at hk
  change (ℓ k).2 = -a
  omega

/-- The band lies on the left of the oriented line, with no restriction on the direction of
the incoming chord. The line has finite fibres in both coordinate directions. -/
theorem powPatch_transversal_left_any_direction {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hfin : ColumnFinite ℓ) (hfin' : ∀ a : ℤ, {k : ℤ | (ℓ k).2 = a}.Finite)
    {s r N : ℤ} (hsr : s ≤ r) {x : ℤ × ℤ} {e : Pt 1} {ε S : ℝ}
    (he : ‖e‖ = 1) (hε : 0 < ε) (hε₀ : ε ≤ 1 / 100) (hS : 100 ≤ ε * S)
    (hstart : 4 * S ≤ ‖powPatchGridPoint (ℓ s) - powPatchGridPoint (ℓ r)‖)
    (hdomain : ∀ k, ‖powPatchGridPoint (ℓ k) - powPatchGridPoint x‖ ≤ 5 * ε * S + 2 →
      0 ≤ k ∧ k ≤ N)
    (hbefore : ∀ k, 0 ≤ k → k < s → 3 * S < ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r)‖)
    (hpre : ∀ k, s ≤ k → k ≤ r → ∃ a : ℝ, 0 ≤ a ∧
      ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r) + a • e‖ ≤ ε ^ 2 * S)
    (hpost : ∀ k, r ≤ k → k ≤ N → ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r)‖ ≤ 3 * S →
      ∃ a : ℝ, 0 ≤ a ∧ ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r) - a • e‖ ≤ ε ^ 2 * S)
    (hx :
      let w := powPatchGridPoint x - powPatchGridPoint (ℓ r);
      (-2 * S - 3 ≤ inner ℝ w e) ∧ inner ℝ w e ≤ -S + 3 ∧
      ε * S / 2 ≤ inner ℝ w (pt2 (-(e.snd 0)) e.fst) ∧
      inner ℝ w (pt2 (-(e.snd 0)) e.fst) ≤ 2 * ε * S) : IsLeftOf ℓ x := by
  let step := powPatch_turn
  let R (k : ℕ) := rot90^[k]
  let T (k : ℕ) := step^[k]
  have hnorm (k : ℕ) (u : Pt 1) : ‖T k u‖ = ‖u‖ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [show step = powPatch_turn from rfl, powPatch_turn_norm, ih]
  have hsub (k : ℕ) (u v : Pt 1) : T k (u - v) = T k u - T k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, show step = powPatch_turn from rfl, powPatch_turn_sub]
  have hadd (k : ℕ) (u v : Pt 1) : T k (u + v) = T k u + T k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, show step = powPatch_turn from rfl, powPatch_turn_add]
  have hsmul (k : ℕ) (a : ℝ) (v : Pt 1) : T k (a • v) = a • T k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, show step = powPatch_turn from rfl, powPatch_turn_smul]
  have hinner (k : ℕ) (u v : Pt 1) : inner ℝ (T k u) (T k v) = inner ℝ u v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [show step = powPatch_turn from rfl, powPatch_turn_inner, ih]
  have hP (k : ℕ) (u : ℤ × ℤ) : powPatchGridPoint (R k u) = T k (powPatchGridPoint u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [R, T, Function.iterate_succ_apply'] at ih ⊢
      rw [powPatch_turn_gridPoint, ih]
  have hLine (k : ℕ) : IsLine squareLattice (R k ∘ ℓ) ∧ ColumnFinite (R k ∘ ℓ) ∧
      ∀ a : ℤ, {i : ℤ | ((R k ∘ ℓ) i).2 = a}.Finite := by
    induction k with
    | zero => exact ⟨hℓ, hfin, hfin'⟩
    | succ k ih =>
      have heq : R (k + 1) ∘ ℓ = rot90 ∘ (R k ∘ ℓ) := by
        funext i
        exact Function.iterate_succ_apply' rot90 k (ℓ i)
      rw [heq]
      exact ⟨powPatch_isLine_turn ih.1, powPatch_finite_turn ih.2.1 ih.2.2⟩
  have hside (k : ℕ) : IsLeftOf (R k ∘ ℓ) (R k x) → IsLeftOf ℓ x := by
    induction k with
    | zero => exact id
    | succ k ih =>
      have heq : R (k + 1) ∘ ℓ = rot90 ∘ (R k ∘ ℓ) := by
        funext i
        exact Function.iterate_succ_apply' rot90 k (ℓ i)
      rw [heq, show R (k + 1) x = rot90 (R k x) from Function.iterate_succ_apply' rot90 k x]
      exact fun h => ih ((isLeftOf_rot90_iff (hLine k).1.adj).mp h)
  have hex : ∃ k : ℕ, 1 / 2 ≤ (T k e).fst := by
    have hs := real_inner_self_eq_norm_sq e
    rw [powPatch_inner_coords, he] at hs
    by_contra! h
    have h₀ : e.fst < 1 / 2 := h 0
    have h₁ : -e.snd 0 < 1 / 2 := h 1
    have h₂ : -e.fst < 1 / 2 := h 2
    have h₃ : e.snd 0 < 1 / 2 := by
      have hh := h 3
      change -(-e.snd 0) < 1 / 2 at hh
      linarith only [hh]
    have hs₁ := mul_pos (show 0 < 1 / 2 - e.fst by linarith only [h₀])
      (show 0 < 1 / 2 + e.fst by linarith only [h₂])
    have hs₂ := mul_pos (show 0 < 1 / 2 - e.snd 0 by linarith only [h₃])
      (show 0 < 1 / 2 + e.snd 0 by linarith only [h₁])
    nlinarith only [hs₁, hs₂, hs]
  obtain ⟨k, hk⟩ := hex
  have hor (u v : ℤ × ℤ) :
      powPatchGridPoint (R k u) - powPatchGridPoint (R k v) =
        T k (powPatchGridPoint u - powPatchGridPoint v) := by rw [hP, hP, hsub]
  apply hside k
  refine powPatch_transversal_left (N := N) (hLine k).1 (hLine k).2.1 hsr (by rwa [hnorm]) hk
    hε hε₀ hS ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [Function.comp_apply, hor, hnorm] using hstart
  · intro j hj
    exact hdomain j (by simpa only [Function.comp_apply, hor, hnorm] using hj)
  · intro j hj hjs
    simpa only [Function.comp_apply, hor, hnorm] using hbefore j hj hjs
  · intro j hj hjr
    obtain ⟨a, ha, hc⟩ := hpre j hj hjr
    refine ⟨a, ha, ?_⟩
    rwa [Function.comp_apply, Function.comp_apply, hor, ← hsmul, ← hadd, hnorm]
  · intro j hj hjN hnear
    obtain ⟨a, ha, hc⟩ := hpost j hj hjN (by simpa only [Function.comp_apply, hor, hnorm] using
    hnear)
    refine ⟨a, ha, ?_⟩
    rwa [Function.comp_apply, Function.comp_apply, hor, ← hsmul, ← hsub, hnorm]
  · have hturn : powPatch_turn (T k e) = T k (powPatch_turn e) :=
      (Function.iterate_succ_apply' step k e).symm.trans (Function.iterate_succ_apply step k e)
    change let w := powPatchGridPoint (R k x) - powPatchGridPoint (R k (ℓ r));
      (-2 * S - 3 ≤ inner ℝ w (T k e)) ∧ inner ℝ w (T k e) ≤ -S + 3 ∧
      ε * S / 2 ≤ inner ℝ w (powPatch_turn (T k e)) ∧ inner ℝ w (powPatch_turn (T k e)) ≤ 2 * ε * S
    simp only [hor, hturn, hinner]
    unfold powPatch_turn
    exact hx

end FPPLattice

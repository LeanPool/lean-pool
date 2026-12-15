/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RetainedPieces
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.NewConnectors
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Build the replacements at the seven fixed cuts from the original-sample tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At the restoration cuts, the original-sample tests give the rounded crossing and the
three adjusted ordinary walks. -/
theorem restore_replace_at_frame_cuts {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r h εv : ℝ) (O : Vertex 1) (ω : Config 1)
    {a b n c p u v z kt shift ya' yz' : ℤ}
    (pieces : RestoreRetainedPieces L a b n p u v z)
    (hnp : n < p) (hr : 0 < r) (hh : 0 < h) (hh16 : h < 1 / 16) (he : 0 ≤ εv)
    (hW : 1 ≤ scaleW μ r t) (hQ : 0 < scaleR μ r t)
    {A Amin B Bmin C₂ Cr K Ehole : ℝ}
    (hA : 0 ≤ A) (hAmin : 0 ≤ Amin) (hCr : 0 ≤ Cr) (hK : 0 ≤ K)
    (hC₂B : C₂ + 1 ≤ Bmin) (hmin : 16 ≤ Bmin)
    (hBmin : Bmin ≤ B) (hCrB : Cr ≤ B) (hAB : Amin + 1 ≤ B)
    (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x) :
    let U := scaledU O r
    let Y := scaledY μ t O r
    let Q := scaleR μ r t
    let δ := h + εv + (L : ℝ) / r
    let j := K * δ ^ (1 / 20 : ℝ)
    let s := 2 * h
    let E := (Amin * (K + 1) ^ (1 / 20 : ℝ) + 1) * δ ^ (1 / 400 : ℝ) * Q
    let InSq := fun x : Vertex 1 => |U x| ≤ Bmin ∧ |Y x| ≤ Bmin
    let InBigSq := fun x : Vertex 1 => |U x| ≤ B ∧ |Y x| ≤ B
    δ ≤ 1 → j ≤ 1 → Ehole + 1 / (2 * scaleW μ r t) ≤ j →
    (∀ y : ℤ, U (cutSite L (a + kt) y) = -1 / 2) →
    (∀ y : ℤ, U (cutSite L (b + kt) y) = -7 / 16) →
    (∀ y : ℤ, U (cutSite L (n + kt) y) = -h) →
    (∀ y : ℤ, U (cutSite L (p + kt) y) = h) →
    (∀ y : ℤ, U (cutSite L (u + kt) y) = 1 / 8) →
    (∀ y : ℤ, U (cutSite L (v + kt) y) = 7 / 16) →
    (∀ y : ℤ, U (cutSite L (z + kt) y) = 1 / 2) →
    |Y (cutSite L (n + kt) (pieces.yn + shift))| ≤ C₂ →
    |Y (cutSite L (a + kt) (pieces.ya + shift))| ≤ Bmin →
    |Y (cutSite L (a + kt) ya')| ≤ Bmin →
    |Y (cutSite L (b + kt) (pieces.yb + shift))| ≤ Bmin →
    |Y (cutSite L (p + kt) (pieces.yp + shift))| ≤ Bmin →
    |Y (cutSite L (u + kt) (pieces.yu + shift))| ≤ Bmin →
    |Y (cutSite L (v + kt) (pieces.yv + shift))| ≤ Bmin →
    |Y (cutSite L (z + kt) (pieces.yz + shift))| ≤ Bmin →
    |Y (cutSite L (z + kt) yz')| ≤ Bmin →
    |Y (cutSite L (a + kt) ya') - Y (cutSite L (a + kt) (pieces.ya + shift))| ≤ j →
    |Y (cutSite L (z + kt) yz') - Y (cutSite L (z + kt) (pieces.yz + shift))| ≤ j →
    |Y (cutSite L (p + kt) (pieces.yp + shift)) - Y (cutSite L (n + kt) (pieces.yn + shift))| ≤
    Ehole →
    (∀ i l x w : ℤ, InSq (cutSite L i x) → InSq (cutSite L l w) →
      1 / Bmin ≤ ((l - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L ω i l x w = (S : EReal) ∧ |S| ≤ Amin * Q) ∧
      (∀ x' w' : ℤ, InSq (cutSite L i x') → InSq (cutSite L l w') →
        ∀ v' : ℝ, v' ≤ 1 →
        |Y (cutSite L i x') - Y (cutSite L i x)| ≤ v' →
        |Y (cutSite L l w') - Y (cutSite L l w)| ≤ v' →
        ∀ S S' : ℝ, cutReduced μ t L ω i l x w = (S : EReal) →
          cutReduced μ t L ω i l x' w' = (S' : EReal) →
          |S' - S| ≤ Amin * (v' + L / r) ^ (1 / 20 : ℝ) * Q)) →
    (∀ w : ℤ, |lineOffset t 0 (cutSite L (p + kt) w - cutSite L (n + kt) (pieces.yn + shift))| ≤ 1 →
      |Y (cutSite L (p + kt) w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L (n + kt) (pieces.yn + shift)) (cutSite L (p + kt) w),
      IsLayeredWalk L (n + kt) (p + kt) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Cr * s ^ (1 / 20 : ℝ) * Q) →
    (∀ (i l : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i l q →
      InBigSq x → InBigSq y → reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ B * Q →
      (∀ x ∈ q.support, |Y x| ≤ A) ∧
      (∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ s →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A * (s + (L : ℝ) / r) ^ (1 / 20 : ℝ))) →
    ∃ (ys : ℤ)
      (first' : (latticeGraph 1).Walk (cutSite L (a + kt) ya') (cutSite L (b + kt) (pieces.yb +
      shift)))
      (crossing : (latticeGraph 1).Walk (cutSite L (n + kt) (pieces.yn + shift)) (cutSite L (p + kt)
      ys))
      (adjust' : (latticeGraph 1).Walk (cutSite L (p + kt) ys) (cutSite L (u + kt) (pieces.yu +
      shift)))
      (last' : (latticeGraph 1).Walk (cutSite L (v + kt) (pieces.yv + shift)) (cutSite L (z + kt)
      yz')),
      IsLayeredWalk L (a + kt) (b + kt) first' ∧ IsLayeredWalk L (n + kt) (p + kt) crossing ∧
      IsLayeredWalk L (p + kt) (u + kt) adjust' ∧ IsLayeredWalk L (v + kt) (z + kt) last' ∧
      (∀ x, x ∈ first'.support ∨ x ∈ crossing.support ∨ x ∈ adjust'.support ∨ x ∈ last'.support →
        |Y x| ≤ A) ∧
      |Y (cutPoint L c crossing) - Y (cutSite L (n + kt) (pieces.yn + shift))| ≤ 2 * A * δ ^ (1 / 20
      : ℝ) ∧
      kernelCost μ t ω first' + kernelCost μ t ω crossing + kernelCost μ t ω adjust' +
        kernelCost μ t ω last' ≤ kernelCost μ t ω (restoreShiftWalk kt shift pieces.first) +
        kernelCost μ t ω (restoreShiftWalk kt shift pieces.adjust) +
        kernelCost μ t ω (restoreShiftWalk kt shift pieces.last) + 2 * Cr * δ ^ (1 / 20 : ℝ) * Q + 3
        * E := by
  intro U Y Q δ j s E InSq InBigSq hδ₁ hj hEhole ha hb hn hp hu hv hz
    hnY haY haY' hbY hpY huY hvY hzY hzY' htrimL htrimR hhole hcut hcross hcompact
  dsimp only [U] at ha hb hn hp hu hv hz
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hq : 0 ≤ (L : ℝ) / r := div_nonneg hL₀.le hr.le
  have hspan : (((p + kt - (n + kt) : ℤ) : ℝ) * L) / r = s := by
    rw [← restore_cut_gap L r O _ _ (pieces.yn + shift) (pieces.yp + shift), hn, hp]
    dsimp [s]
    ring
  have htime : 1 / Bmin ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hmin
  exact restore_build_original_connectors hL μ t r O ω
    (restoreShiftWalk kt shift pieces.first) (restoreShiftWalk kt shift pieces.adjust)
    (restoreShiftWalk kt shift pieces.last)
    ((restore_shiftWalk_layered hL kt shift pieces.first).mpr pieces.first_layered)
    ((restore_shiftWalk_layered hL kt shift pieces.adjust).mpr pieces.adjust_layered)
    ((restore_shiftWalk_layered hL kt shift pieces.last).mpr pieces.last_layered)
    (add_lt_add_left hnp kt) hr hW hQ
    hA hAmin hCr hK (by dsimp [δ]; positivity) hδ₁ hq
    (by dsimp [δ]; linarith only [hh, he])
    (by dsimp [s]; positivity) (by dsimp [s]; linarith only [hh16])
    (by dsimp [s, δ]; linarith only [he, hq])
    (by dsimp [s, δ]; linarith only [he, hq]) hC₂B hBmin hCrB hAB htangent
    hj hEhole hnY (by rw [hn, abs_neg, abs_of_pos hh]; linarith only [hh16, hmin]) hspan.le
    ⟨by rw [ha]; norm_num; linarith only [hmin], haY⟩
    ⟨by rw [ha]; norm_num; linarith only [hmin], haY'⟩
    ⟨by rw [hb]; norm_num; linarith only [hmin], hbY⟩
    ⟨by rw [hp, abs_of_pos hh]; linarith only [hh16, hmin], hpY⟩
    ⟨by rw [hu]; norm_num; linarith only [hmin], huY⟩
    ⟨by rw [hv]; norm_num; linarith only [hmin], hvY⟩
    ⟨by rw [hz]; norm_num; linarith only [hmin], hzY⟩
    ⟨by rw [hz]; norm_num; linarith only [hmin], hzY'⟩
    (by rw [ha, hb]; norm_num; exact (one_div Bmin) ▸ htime)
    (by rw [hp, hu]; linarith only [htime, hh16])
    (by rw [hv, hz]; norm_num; exact (one_div Bmin) ▸ htime)
    htrimL htrimR hhole hcut hcross hcompact

end FPPCurvature

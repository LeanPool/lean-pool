/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-! Rounded anchors for covering intrinsic time-height windows. -/

public section

namespace FPPLattice

open CurvatureVariance Set

/-- An anchor with a rounded time and with height rounded after computing its physical time. -/
@[expose] noncomputable def intCellAnchor (n t w : ℝ) (a : ℤ) (r s : ℝ) : Vertex 1 :=
  let m := a + round (n * r)
  vtx m (round (t * m + w * s))

theorem intCell_anchor_time (n t w : ℝ) (a : ℤ) (r s : ℝ) :
    |((intCellAnchor n t w a r s).1 : ℝ) - a - n * r| ≤ 1 / 2 := by
  change |((a + round (n * r) : ℤ) : ℝ) - a - n * r| ≤ _
  rw [Int.cast_add, add_sub_cancel_left, abs_sub_comm]
  exact abs_sub_round _

theorem intCell_anchor_height (n t w : ℝ) (hw : 0 < w) (a : ℤ) (r s : ℝ) :
    |scCoordY t w (intCellAnchor n t w a r s) - s| ≤ 1 / (2 * w) := by
  let m : ℤ := a + round (n * r)
  change |(((round (t * m + w * s) : ℤ) : ℝ) - t * m) / w - s| ≤ _
  have he : (((round (t * m + w * s) : ℤ) : ℝ) - t * m) / w - s =
      (((round (t * m + w * s) : ℤ) : ℝ) - (t * m + w * s)) / w := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  rw [show 1 / (2 * w) * w = 1 / 2 by field_simp]
  exact (abs_sub_comm _ _).trans_le (abs_sub_round _)

theorem intCell_mesh_cover {B d : ℝ} (hd : 0 < d) {M : ℕ} (hM : B / d ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 B) :
    ∃ k : Fin (M + 1), |x - d * (k : ℕ)| ≤ d := by
  let m := ⌊x / d⌋
  have hm₀ : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg hx.1 hd.le)
  have hmM : m ≤ (M : ℤ) := by
    exact_mod_cast (Int.floor_le (x / d)).trans ((div_le_div_of_nonneg_right hx.2 hd.le).trans hM)
  have hmk : m.toNat ≤ M := by omega
  have hmcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm₀
  refine ⟨⟨m.toNat, Nat.lt_succ_of_le hmk⟩, ?_⟩
  change |x - d * (m.toNat : ℝ)| ≤ _
  rw [hmcast]
  have h₁ := (le_div_iff₀ hd).1 (Int.floor_le (x / d))
  have h₂ := (div_lt_iff₀ hd).1 (Int.lt_floor_add_one (x / d))
  rw [abs_of_nonneg (by linarith only [h₁, mul_comm d (m : ℝ)])]
  nlinarith only [h₂]

theorem intCell_anchor_cover {n t w θ : ℝ} (hn : 0 < n) (hw : 0 < w)
    (htime : 1 ≤ θ * n) (hheight : 1 ≤ θ * w)
    (a : ℤ) (x : Vertex 1) (r s : ℝ) (back : Bool)
    (hr : |((x.1 : ℝ) - a) / n - r| ≤ θ / 2)
    (hs : |scCoordY t w x - s| ≤ θ / 2) :
    let u := intCellAnchor n t w a (if back then r - 1 else r + 1) s
    let d := if back then x - u else u - x
    |(d.1 : ℝ) - n| ≤ θ * n ∧ |(d.2 0 : ℝ) - t * d.1| ≤ θ * w := by
  let R := if back then r - 1 else r + 1
  let u := intCellAnchor n t w a R s
  have hR := intCell_anchor_time n t w a R s
  have hS := intCell_anchor_height n t w hw a R s
  have hr' : |(x.1 : ℝ) - a - n * r| ≤ θ * n / 2 := by
    have he : (((x.1 : ℝ) - a) / n - r) = ((x.1 : ℝ) - a - n * r) / n := by
      field_simp
    rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn] at hr
    linarith only [hr, show θ / 2 * n = θ * n / 2 by ring]
  have hS' : |scCoordY t w u - s| ≤ θ / 2 := hS.trans (by
    apply (div_le_iff₀ (show 0 < 2 * w by positivity)).2
    simpa only [show θ / 2 * (2 * w) = θ * w by ring] using hheight)
  have hdS : |scCoordY t w x - scCoordY t w u| ≤ θ := by
    have hh := abs_sub (scCoordY t w x - s) (scCoordY t w u - s)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [hh, hs, hS']
  have hY : |((x.2 0 : ℝ) - u.2 0) - t * ((x.1 : ℝ) - u.1)| ≤ θ * w := by
    have he : (((x.2 0 : ℝ) - u.2 0) - t * ((x.1 : ℝ) - u.1)) / w =
        scCoordY t w x - scCoordY t w u := by rw [scCoordY, scCoordY, ← sub_div]; congr 1; ring
    rw [← he, abs_div, abs_of_pos hw] at hdS
    exact (div_le_iff₀ hw).1 hdS
  have hY' : |((u.2 0 : ℝ) - x.2 0) - t * ((u.1 : ℝ) - x.1)| ≤ θ * w := by
    rw [← abs_neg]
    convert hY using 2
    ring
  have hR₀ : |(u.1 : ℝ) - a - n * R| ≤ 1 / 2 := hR
  change |((if back then x - u else u - x).1 : ℝ) - n| ≤ θ * n ∧
    |((if back then x - u else u - x).2 0 : ℝ) - t * (if back then x - u else u - x).1| ≤ θ * w
  cases back
  · simp only [Bool.false_eq_true, ite_false, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub]
    change |(u.1 : ℝ) - a - n * (r + 1)| ≤ 1 / 2 at hR₀
    rw [abs_le] at hr' hR₀ ⊢
    exact ⟨⟨by linarith only [hr'.2, hR₀.1, htime], by linarith only [hr'.1, hR₀.2, htime]⟩, hY'⟩
  · simp only [ite_true, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    change |(u.1 : ℝ) - a - n * (r - 1)| ≤ 1 / 2 at hR₀
    rw [abs_le] at hr' hR₀ ⊢
    exact ⟨⟨by linarith only [hr'.1, hR₀.2, htime], by linarith only [hr'.2, hR₀.1, htime]⟩, hY⟩

end FPPLattice

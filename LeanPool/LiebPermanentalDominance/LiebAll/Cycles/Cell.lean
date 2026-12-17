/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Targets
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SupportProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.SupportCost

/-! # Propagating a cell of order and height bounds

For a fixed height, give the bounds on squared contents, the second
moment, the squared first moment and the hook rate in units of `10⁻¹²`.
The short-support masses are decimal rationals, starting at support two.
The checker derives the remaining support bounds by growing tableau
moments and comparing with the two endpoints of the hook estimate.
-/

public section

namespace LiebAll.Cycles.Bands

open Lieb

/-- Order and height constraints with the moment bounds used by the tableau support scan. -/
structure Cell where
  /-- The least matrix order to which the support bounds apply. -/
  lo : ℕ
  /-- The greatest matrix order to which the support bounds apply. -/
  hi : ℕ
  /-- The Young diagram height covered by the cell. -/
  height : ℕ
  /-- The scaled upper bound on maximum squared cell content per unit of order. -/
  A : ℕ
  /-- The scaled upper bound on the sum of squared cell contents per square of the order. -/
  U : ℕ
  /-- The scaled lower bound on squared total content per cube of the order. -/
  G : ℕ
  /-- The scaled exponential rate in the bound for the inverse squared tableau dimension. -/
  Z : ℕ
  /-- The short-support bounds encoded as numerators and powers of ten. -/
  early : List (ℕ × ℕ)

namespace Cell

/-- The fixed-point scale shared by the cell's moment parameters. -/
@[expose] def scale : ℕ := 10^12

/-- The initial support bounds before the recurrence begins. -/
@[expose] def initial (d : Cell) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | 1 => (0,1)
  | j+2 =>
    let p := d.early[j]?.getD (0,0)
    (p.1,10^p.2)

/-- The support-cost bound constructed from the cell's moment, hook and short-support estimates. -/
@[expose] def bound (d : Cell) : ℕ → ℕ × ℕ :=
  Tableau.supportCost d.lo d.hi 20 scale d.A d.U d.G d.initial
    (hook scale d.Z scale d.lo d.hi)

/-- Check the cross products for supports 21 through `j+20`. -/
@[expose] def scan (d : Cell) (t : Targets) : ℕ → Bool
  | 0 => true
  | j+1 =>
    let b := d.bound (j+21)
    let e := t.cost (j+21)
    scan d t j && decide (b.1 * 10^e.2 ≤ e.1 * b.2)

/-- Checks that the hook bound is in range and the support scan meets the coefficient targets. -/
@[expose] def check (d : Cell) (t : Targets) : Bool :=
  decide (d.Z*d.hi < scale*2^30) && d.scan t (d.hi-20)

theorem scale_pos : 0 < scale := by decide +kernel

theorem initial_pos (d : Cell) (j : ℕ) : 0 < (d.initial j).2 := by
  match j with
  | 0 | 1 => exact Nat.zero_lt_one
  | _+2 => exact pow_pos (by decide : 0 < 10) _

theorem scan_sound {d : Cell} {t : Targets} {j l : ℕ} (h : d.scan t j = true)
    (hl : 21 ≤ l) (hj : l ≤ j + 20) :
    (d.bound l).1 * 10^(t.cost l).2 ≤ (t.cost l).1 * (d.bound l).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : l = j+21
    · subst l
      exact of_decide_eq_true h₂
    · exact ih h₁ (by omega)

/-- Only the shape bounds and the first twenty support masses are inputs.
The hook rate is given as an exponential bound to avoid taking logarithms
in the numerical comparison. -/
theorem support_le {d : Cell} {t : Targets} {n : ℕ} (p : Nat.Partition n)
    (h : d.check t = true) (hlo : d.lo ≤ n) (hhi : n ≤ d.hi)
    (hA : ∀ x ∈ (YoungDiagram.ofPartition p).cells,
      ((x.2 : ℝ) - x.1) ^ 2 ≤ d.A / (scale : ℝ) * n)
    (hU : Tableau.contentSq p ≤ d.U / (scale : ℝ) * (n : ℝ) ^ 2)
    (hG : d.G / (scale : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (hZ : (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 ≤
      Real.exp (d.Z / (scale : ℝ) * n))
    (hE : ∀ j ≤ 20, Tableau.mass p j ≤ Tableau.ratio (d.initial j))
    (l : ℕ) (hl : 21 ≤ l) (hln : l ≤ n) : Tableau.supportMass p hln ≤ t.cap l := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,he⟩ := hook_sound scale_pos scale_pos (of_decide_eq_true h₁) (hlo.trans hhi)
    (hln.trans hhi) le_rfl
  have hhook := (supportMass_le_endpoints p hlo hhi hln (by omega) hZ).trans he
  have hb : Tableau.supportMass p hln ≤ Tableau.ratio (d.bound l) :=
    Tableau.supportCost_sound p hlo hhi hln (by omega) scale_pos d.A d.U d.G 20
      hA hU hG d.initial (fun j _ => d.initial_pos j) hE _ hp hhook
  have hb' : 0 < (d.bound l).2 :=
    Tableau.supportCost_pos d.lo d.hi 20 scale d.A d.U d.G d.initial _ l scale_pos hp
  apply hb.trans
  rw [Tableau.ratio, Targets.cap, div_le_div_iff₀ (Nat.cast_pos.mpr hb') (by positivity)]
  exact_mod_cast scan_sound h₂ hl (by omega)

end Cell

end LiebAll.Cycles.Bands

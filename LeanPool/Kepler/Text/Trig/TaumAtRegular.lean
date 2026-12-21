/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Deriv4
public import LeanPool.Kepler.Text.Local.Scs.MainEstimate

/-!
# Taum At Regular

Kepler.Text.TaumAtRegular — lane `sharp-exact-pilot-w1` (2026-12-01).

Sharp-exact pilot for the T11 debt `nliT11_OMKYNLT_3336871894`
(HOL `OMKYNLT_3336871894_SHARP`, `sharp.hl:25`): the corner value
`taum 2 2 2 2 2 2 = 0` plus the `y1`-slot derivative kit and the
monotonicity assembly reducing `mainEstimate_OMKYNLT_3336871894` to the
one derivative-sign slot.

Route (P0): the corner equality is a *pure algebraic consequence* of the
definition of `const1` (`const1 = solY 2 2 2 2 2 2 / π`): with
`D = dihY 2 2 2 2 2 2`, `solY 2…2 = 3D − π` and `ly 2 = 1`, hence
`taum 2…2 = (3D−π)(1+c) − 3cD = (3D−π) − cπ = 0` — no trigonometric
identity is needed (the `π·const1 = sol0` + `arccos(1/3)` route used by
`LocalAuto19.taugen_pi_mul_const1` is not required here).

No new `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


open Filter
open scoped Topology

namespace Kepler.Text

/-- **P0 (corner value)**: `taum` vanishes at the regular tetrahedron
`y = (2,2,2,2,2,2)` (HOL `OMKYNLT_3336871894_SHARP`, `sharp.hl:25`). -/
theorem taum_at_regular : taum 2 2 2 2 2 2 = 0 := by
  have hly : ly 2 = 1 := by unfold ly; norm_num
  have hc : Real.pi * const1 =
      dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi := by
    unfold const1 solY
    field_simp
  unfold taum solY lnazim
  simp only [hly]
  linear_combination -hc

/-! ## P1 — the `y1`-slot derivative kit -/

/-- The taper slope `ly' = −1/(((63 : ℝ) / 25)−2)`. -/
noncomputable def taumTaperSlope : ℝ := (-1 : ℝ) / (((63 : ℝ) / 25) - 2)

theorem hasDerivAt_ly (a : ℝ) : HasDerivAt ly taumTaperSlope a := by
  have h1 : HasDerivAt (fun y : ℝ => 2 - y) (-1 : ℝ) a := (hasDerivAt_id a).const_sub 2
  have h2 : HasDerivAt (fun y : ℝ => (2 - y) / (((63 : ℝ) / 25) - 2))
      ((-1 : ℝ) / (((63 : ℝ) / 25) - 2)) a := by
    convert h1.div_const (((63 : ℝ) / 25) - 2) using 1
  have h3 : HasDerivAt (fun y : ℝ => 1 + (2 - y) / (((63 : ℝ) / 25) - 2))
      ((-1 : ℝ) / (((63 : ℝ) / 25) - 2)) a := h2.const_add 1
  unfold taumTaperSlope
  convert h3 using 1
  funext y; unfold ly; ring

/-- The `y1`-slot partial of `taum` on the slice `y4 = y5 = y6 = 2`
(derivative value of `taum_hasDerivAt_y1`).  Only the `dihY` slot values
`g4dDDihY{1,2,3}` (`Gamma4Deriv4`) and the linear taper `ly` occur; the
three `dihY` calls are the three spherical-excess terms, with the varied
slot cycling `1 → 3 → 2`. -/
noncomputable def taumDerivY1 (y1 y2 y3 : ℝ) : ℝ :=
  (g4dDDihY1 y1 y2 y3 2 2 2 + g4dDDihY3 y2 y3 y1 2 2 2
      + g4dDDihY2 y3 y1 y2 2 2 2) * (1 + const1)
  - const1 * (taumTaperSlope * dihY y1 y2 y3 2 2 2
      + ly y1 * g4dDDihY1 y1 y2 y3 2 2 2
      + ly y2 * g4dDDihY3 y2 y3 y1 2 2 2
      + ly y3 * g4dDDihY2 y3 y1 y2 2 2 2)

/-- **P1**: the `y1`-slot derivative of `taum` on the slice
`y4 = y5 = y6 = 2`.  Built from the landed `dihY` partial kit
(`Gamma4Deriv4.dihY_hasDerivAt_y{1,2,3}`) and the linear `ly` derivative;
the three square-root side conditions are the `deltaY` positivities of the
cycled argument tuples. -/
theorem taum_hasDerivAt_y1 (a1 a2 a3 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (hd1 : 0 < deltaY a1 a2 a3 2 2 2) (hd2 : 0 < deltaY a2 a3 a1 2 2 2)
    (hd3 : 0 < deltaY a3 a1 a2 2 2 2) :
    HasDerivAt (fun t => taum t a2 a3 2 2 2) (taumDerivY1 a1 a2 a3) a1 := by
  have hD1 := dihY_hasDerivAt_y1 a1 a2 a3 2 2 2 h1 hd1
  have hD2 := dihY_hasDerivAt_y3 a2 a3 a1 2 2 2 h2 hd2
  have hD3 := dihY_hasDerivAt_y2 a3 a1 a2 2 2 2 h3 hd3
  have hly := hasDerivAt_ly a1
  have hln1 : HasDerivAt (fun t => lnazim t a2 a3 2 2 2)
      (taumTaperSlope * dihY a1 a2 a3 2 2 2
        + ly a1 * g4dDDihY1 a1 a2 a3 2 2 2) a1 := by
    have h := hly.mul hD1
    exact h
  have hln2 : HasDerivAt (fun t => lnazim a2 a3 t 2 2 2)
      (ly a2 * g4dDDihY3 a2 a3 a1 2 2 2) a1 := by
    simpa [lnazim] using hD2.const_mul (ly a2)
  have hln3 : HasDerivAt (fun t => lnazim a3 t a2 2 2 2)
      (ly a3 * g4dDDihY2 a3 a1 a2 2 2 2) a1 := by
    simpa [lnazim] using hD3.const_mul (ly a3)
  have hsol : HasDerivAt (fun t => solY t a2 a3 2 2 2)
      (g4dDDihY1 a1 a2 a3 2 2 2 + g4dDDihY3 a2 a3 a1 2 2 2
        + g4dDDihY2 a3 a1 a2 2 2 2) a1 := by
    simpa [solY] using ((hD1.add hD2).add hD3).sub_const Real.pi
  have hmain : HasDerivAt
      (fun t => solY t a2 a3 2 2 2 * (1 + const1)
        - const1 * (lnazim t a2 a3 2 2 2 + lnazim a2 a3 t 2 2 2
          + lnazim a3 t a2 2 2 2))
      ((g4dDDihY1 a1 a2 a3 2 2 2 + g4dDDihY3 a2 a3 a1 2 2 2
          + g4dDDihY2 a3 a1 a2 2 2 2) * (1 + const1)
        - const1 * (taumTaperSlope * dihY a1 a2 a3 2 2 2
          + ly a1 * g4dDDihY1 a1 a2 a3 2 2 2
          + ly a2 * g4dDDihY3 a2 a3 a1 2 2 2
          + ly a3 * g4dDDihY2 a3 a1 a2 2 2 2)) a1 :=
    (hsol.mul_const (1 + const1)).sub (((hln1.add hln2).add hln3).const_mul const1)
  exact hmain


/-! ## P2 — monotonicity assembly for `mainEstimate_OMKYNLT_3336871894` -/

/-- On the bank box the squared-distance Gram determinant `deltaY` is
positive: `Δ = 16(a²+b²+c²−4) − 2[(a²−b²)²+(a²−c²)²+(b²−c²)²] ≥ 128 − 33.15 > 0`. -/
theorem deltaY_reg_box_pos {a b c : ℝ} (ha : 2 ≤ a) (ha' : a ≤ ((63 : ℝ) / 25))
    (hb : 2 ≤ b) (hb' : b ≤ ((63 : ℝ) / 25)) (hc : 2 ≤ c) (hc' : c ≤ ((63 : ℝ) / 25)) :
    0 < deltaY a b c 2 2 2 := by
  have e : deltaY a b c 2 2 2 =
      16 * (a ^ 2 + b ^ 2 + c ^ 2 - 4)
        - 2 * ((a ^ 2 - b ^ 2) ^ 2 + (a ^ 2 - c ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2) := by
    unfold deltaY deltaX
    ring
  rw [e]
  have ha2 : (4 : ℝ) ≤ a ^ 2 := by nlinarith only [ha]
  have ha2' : a ^ 2 ≤ 6.3504 := by nlinarith only [ha, ha']
  have hb2 : (4 : ℝ) ≤ b ^ 2 := by nlinarith only [hb]
  have hb2' : b ^ 2 ≤ 6.3504 := by nlinarith only [hb, hb']
  have hc2 : (4 : ℝ) ≤ c ^ 2 := by nlinarith only [hc]
  have hc2' : c ^ 2 ≤ 6.3504 := by nlinarith only [hc, hc']
  have h1 : (128 : ℝ) ≤ 16 * (a ^ 2 + b ^ 2 + c ^ 2 - 4) := by linarith only [ha2, hb2, hc2]
  have sq_diff_le : ∀ u v : ℝ, 4 ≤ u → u ≤ 6.3504 → 4 ≤ v → v ≤ 6.3504 →
      (u - v) ^ 2 ≤ 5.5244 := fun u v hu hu' hv hv' => by nlinarith only [hu, hu', hv, hv']
  have e1 := sq_diff_le (a ^ 2) (b ^ 2) ha2 ha2' hb2 hb2'
  have e2 := sq_diff_le (a ^ 2) (c ^ 2) ha2 ha2' hc2 hc2'
  have e3 := sq_diff_le (b ^ 2) (c ^ 2) hb2 hb2' hc2 hc2'
  linarith only [h1, e1, e2, e3]

/-- The `(y1,y2,y3)` 3-cycle leaves `deltaY 2 2 2` invariant (even edge
permutation `231564` of `deltaX`). -/
theorem deltaY_cycle (a b c : ℝ) : deltaY b c a 2 2 2 = deltaY a b c 2 2 2 := by
  have h := g4d_deltaX_p231564 (a * a) (b * b) (c * c) (4 : ℝ) 4 4
  unfold deltaY at *
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using h

/-- The `(y1,y2,y3)` 3-cycle in the other direction (`312645`). -/
theorem deltaY_cycle' (a b c : ℝ) : deltaY c a b 2 2 2 = deltaY a b c 2 2 2 := by
  have h := g4d_deltaX_p312645 (a * a) (b * b) (c * c) (4 : ℝ) 4 4
  unfold deltaY at *
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using h

/-- The 3-cycle identity for `taum` on the slice `y4 = y5 = y6 = 2`
(pure commutativity of the three spherical-excess terms). -/
theorem taum_cycle (a b c : ℝ) : taum a b c 2 2 2 = taum b c a 2 2 2 := by
  unfold taum solY lnazim
  ring

/-- Monotonicity in the first slot on the bank box, from the derivative sign. -/
theorem taum_mono_y1 {y2 y3 : ℝ} (h2 : 2 ≤ y2) (h2' : y2 ≤ ((63 : ℝ) / 25))
    (h3 : 2 ≤ y3) (h3' : y3 ≤ ((63 : ℝ) / 25))
    (hpos : ∀ y1 : ℝ, 2 ≤ y1 → y1 ≤ ((63 : ℝ) / 25) → 0 < taumDerivY1 y1 y2 y3) :
    ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ ((63 : ℝ) / 25) →
      taum a y2 y3 2 2 2 ≤ taum b y2 y3 2 2 2 := by
  have hD : Convex ℝ (Set.Icc (2 : ℝ) ((63 : ℝ) / 25)) := convex_Icc _ _
  have hcont : ContinuousOn (fun t => taum t y2 y3 2 2 2) (Set.Icc (2 : ℝ) ((63 : ℝ) / 25)) := by
    intro x hx
    have hx1 : 2 ≤ x := hx.1
    have hx2 : x ≤ ((63 : ℝ) / 25) := hx.2
    exact (taum_hasDerivAt_y1 x y2 y3 (by linarith) (by linarith) (by linarith)
      (deltaY_reg_box_pos hx1 hx2 h2 h2' h3 h3')
      (by rw [deltaY_cycle x y2 y3]; exact deltaY_reg_box_pos hx1 hx2 h2 h2' h3 h3')
      (by rw [deltaY_cycle' x y2 y3]; exact deltaY_reg_box_pos hx1 hx2 h2 h2' h3 h3')
      ).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc (2 : ℝ) ((63 : ℝ) / 25)),
      HasDerivWithinAt (fun t => taum t y2 y3 2 2 2) (taumDerivY1 x y2 y3)
        (interior (Set.Icc (2 : ℝ) ((63 : ℝ) / 25))) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact (taum_hasDerivAt_y1 x y2 y3 (by linarith [hx.1]) (by linarith) (by linarith)
      (deltaY_reg_box_pos (le_of_lt hx.1) (le_of_lt hx.2) h2 h2' h3 h3')
      (by rw [deltaY_cycle x y2 y3]
          exact deltaY_reg_box_pos (le_of_lt hx.1) (le_of_lt hx.2) h2 h2' h3 h3')
      (by rw [deltaY_cycle' x y2 y3]
          exact deltaY_reg_box_pos (le_of_lt hx.1) (le_of_lt hx.2) h2 h2' h3 h3')
      ).hasDerivWithinAt
  have hpos' : ∀ x ∈ interior (Set.Icc (2 : ℝ) ((63 : ℝ) / 25)), 0 < taumDerivY1 x y2 y3 := by
    intro x hx
    rw [interior_Icc] at hx
    exact hpos x (le_of_lt hx.1) (le_of_lt hx.2)
  have hs := strictMonoOn_of_hasDerivWithinAt_pos hD hcont hderiv hpos'
  intro a b ha hab hb
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact le_of_lt (hs ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hab, hb⟩ hlt)
  · rw [heq]

/-- **P2**: `mainEstimate_OMKYNLT_3336871894` follows from the single
derivative-sign slot `0 < ∂taum/∂y1` on the bank box (with the corner
value `taum_at_regular` and the 3-cycle `taum_cycle`). -/
theorem mainEstimate_OMKYNLT_3336871894_of_mono
    (hpos : ∀ y1 y2 y3 : ℝ, 2 ≤ y1 → y1 ≤ ((63 : ℝ) / 25) → 2 ≤ y2 → y2 ≤ ((63 : ℝ) / 25) →
      2 ≤ y3 → y3 ≤ ((63 : ℝ) / 25) → 0 < taumDerivY1 y1 y2 y3) :
    mainEstimate_OMKYNLT_3336871894 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  norm_num at h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have e4 : y4 = 2 := le_antisymm h4' h4
  have e5 : y5 = 2 := le_antisymm h5' h5
  have e6 : y6 = 2 := le_antisymm h6' h6
  rw [e4, e5, e6]
  have hm1 : taum 2 y2 y3 2 2 2 ≤ taum y1 y2 y3 2 2 2 :=
    taum_mono_y1 h2 h2' h3 h3'
      (fun t ht ht' => hpos t y2 y3 ht ht' h2 h2' h3 h3') 2 y1 le_rfl h1 h1'
  have hm2 : taum 2 y3 2 2 2 2 ≤ taum y2 y3 2 2 2 2 :=
    taum_mono_y1 h3 h3' (by norm_num) (by norm_num)
      (fun t ht ht' => hpos t y3 2 ht ht' h3 h3' (by norm_num) (by norm_num)) 2 y2 le_rfl h2 h2'
  have hm3 : taum 2 2 2 2 2 2 ≤ taum y3 2 2 2 2 2 :=
    taum_mono_y1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht ht' => hpos t 2 2 ht ht' (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) 2 y3 le_rfl h3 h3'
  have hc1 : taum 2 y2 y3 2 2 2 = taum y2 y3 2 2 2 2 := taum_cycle 2 y2 y3
  have hc2 : taum 2 y3 2 2 2 2 = taum y3 2 2 2 2 2 := taum_cycle 2 y3 2
  rw [hc1] at hm1
  rw [hc2] at hm2
  have h0 : taum 2 2 2 2 2 2 = 0 := taum_at_regular
  linarith

end Kepler.Text

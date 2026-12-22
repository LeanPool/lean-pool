/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Gamma4Deriv5, Gamma4Deriv6, Gamma4Deriv7, Gamma4Deriv8, Gamma4EnvAtoms,
-- Gamma4Env, Gamma4EnvNum
module

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Deriv4

/-! ### Section: `Gamma4Deriv5` -/

@[expose] public section

section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The six `solY` slot derivative values -/

/-- Partial derivative of the solid angle in edge coordinate y1. -/
noncomputable def g4dDSolY1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY1 y1 y2 y3 y4 y5 y6
    + g4dDDihY3 y2 y3 y1 y5 y6 y4
    + g4dDDihY2 y3 y1 y2 y6 y4 y5

/-- Partial derivative of the solid angle in edge coordinate y2. -/
noncomputable def g4dDSolY2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY2 y1 y2 y3 y4 y5 y6
    + g4dDDihY1 y2 y3 y1 y5 y6 y4
    + g4dDDihY3 y3 y1 y2 y6 y4 y5

/-- Partial derivative of the solid angle in edge coordinate y3. -/
noncomputable def g4dDSolY3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY3 y1 y2 y3 y4 y5 y6
    + g4dDDihY2 y2 y3 y1 y5 y6 y4
    + g4dDDihY1 y3 y1 y2 y6 y4 y5

/-- Partial derivative of the solid angle in edge coordinate y4. -/
noncomputable def g4dDSolY4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY4 y1 y2 y3 y4 y5 y6
    + g4dDDihY6 y2 y3 y1 y5 y6 y4
    + g4dDDihY5 y3 y1 y2 y6 y4 y5

/-- Partial derivative of the solid angle in edge coordinate y5. -/
noncomputable def g4dDSolY5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY5 y1 y2 y3 y4 y5 y6
    + g4dDDihY4 y2 y3 y1 y5 y6 y4
    + g4dDDihY6 y3 y1 y2 y6 y4 y5

/-- Partial derivative of the solid angle in edge coordinate y6. -/
noncomputable def g4dDSolY6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY6 y1 y2 y3 y4 y5 y6
    + g4dDDihY5 y2 y3 y1 y5 y6 y4
    + g4dDDihY4 y3 y1 y2 y6 y4 y5

theorem solY_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY t y2 y3 y4 y5 y6) (g4dDSolY1 y1 y2 y3 y4 y5 y6) y1 := by
  have h1 : HasDerivAt (fun t => dihY t y2 y3 y4 y5 y6)
      (g4dDDihY1 y1 y2 y3 y4 y5 y6) y1 :=
    dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 t y5 y6 y4)
      (g4dDDihY3 y2 y3 y1 y5 y6 y4) y1 :=
    dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 t y2 y6 y4 y5)
      (g4dDDihY2 y3 y1 y2 y6 y4 y5) y1 :=
    dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY1]
  convert h using 1; rfl

theorem solY_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 t y3 y4 y5 y6) (g4dDSolY2 y1 y2 y3 y4 y5 y6) y2 := by
  have h1 : HasDerivAt (fun t => dihY y1 t y3 y4 y5 y6)
      (g4dDDihY2 y1 y2 y3 y4 y5 y6) y2 :=
    dihY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY t y3 y1 y5 y6 y4)
      (g4dDDihY1 y2 y3 y1 y5 y6 y4) y2 :=
    dihY_hasDerivAt_y1 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 t y6 y4 y5)
      (g4dDDihY3 y3 y1 y2 y6 y4 y5) y2 :=
    dihY_hasDerivAt_y3 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY2]
  convert h using 1; rfl

theorem solY_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 t y4 y5 y6) (g4dDSolY3 y1 y2 y3 y4 y5 y6) y3 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 t y4 y5 y6)
      (g4dDDihY3 y1 y2 y3 y4 y5 y6) y3 :=
    dihY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 t y1 y5 y6 y4)
      (g4dDDihY2 y2 y3 y1 y5 y6 y4) y3 :=
    dihY_hasDerivAt_y2 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY t y1 y2 y6 y4 y5)
      (g4dDDihY1 y3 y1 y2 y6 y4 y5) y3 :=
    dihY_hasDerivAt_y1 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY3]
  convert h using 1; rfl

theorem solY_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 t y5 y6) (g4dDSolY4 y1 y2 y3 y4 y5 y6) y4 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 t y5 y6)
      (g4dDDihY4 y1 y2 y3 y4 y5 y6) y4 :=
    dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 y5 y6 t)
      (g4dDDihY6 y2 y3 y1 y5 y6 y4) y4 :=
    dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 y6 t y5)
      (g4dDDihY5 y3 y1 y2 y6 y4 y5) y4 :=
    dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY4]
  convert h using 1; rfl

theorem solY_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 y4 t y6) (g4dDSolY5 y1 y2 y3 y4 y5 y6) y5 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 y4 t y6)
      (g4dDDihY5 y1 y2 y3 y4 y5 y6) y5 :=
    dihY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 t y6 y4)
      (g4dDDihY4 y2 y3 y1 y5 y6 y4) y5 :=
    dihY_hasDerivAt_y4 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 y6 y4 t)
      (g4dDDihY6 y3 y1 y2 y6 y4 y5) y5 :=
    dihY_hasDerivAt_y6 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY5]
  convert h using 1; rfl

theorem solY_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 y4 y5 t) (g4dDSolY6 y1 y2 y3 y4 y5 y6) y6 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 y4 y5 t)
      (g4dDDihY6 y1 y2 y3 y4 y5 y6) y6 :=
    dihY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 y5 t y4)
      (g4dDDihY5 y2 y3 y1 y5 y6 y4) y6 :=
    dihY_hasDerivAt_y5 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 t y4 y5)
      (g4dDDihY4 y3 y1 y2 y6 y4 y5) y6 :=
    dihY_hasDerivAt_y4 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY6]
  convert h using 1; rfl

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv6` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## `lmfun` derivatives on the two branches -/

/-- `lmfun` on the affine branch `h < h0` (eventually equals `(h0−h)/(h0−1)`). -/
theorem g4d_lmfun_hasDerivAt_of_lt {x : ℝ} (hx : x < h0) :
    HasDerivAt lmfun (-1 / (h0 - 1)) x := by
  have he : lmfun =ᶠ[𝓝 x] fun q : ℝ => (h0 - q) / (h0 - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hx)] with q hq
    simp only [Set.mem_Iio] at hq
    simp only [lmfun]
    rw [ite_eq_left (le_of_lt hq)]
  have h : HasDerivAt (fun q : ℝ => (h0 - q) / (h0 - 1)) ((0 - 1) / (h0 - 1)) x :=
    ((hasDerivAt_const (x := x) (c := h0)).sub (hasDerivAt_id x)).div_const (h0 - 1)
  have h' : HasDerivAt (fun q : ℝ => (h0 - q) / (h0 - 1)) (-1 / (h0 - 1)) x :=
    h.congr_deriv (by ring)
  exact h'.congr_of_eventuallyEq he

/-- `lmfun` on the zero branch `h0 < h`. -/
theorem g4d_lmfun_hasDerivAt_of_gt {x : ℝ} (hx : h0 < x) :
    HasDerivAt lmfun 0 x := by
  have he : lmfun =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with q hq
    simp only [Set.mem_Ioi] at hq
    simp only [lmfun]
    rw [ite_eq_right (not_le.mpr hq)]
  exact (hasDerivAt_const (x := x) (c := 0)).congr_of_eventuallyEq he

/-- `t ↦ lmfun (t/2)`, chain rule: the point is `x`, the inner value `x/2`. -/
theorem g4d_hasDerivAt_lmfun_div2 {L x : ℝ} (hf : HasDerivAt lmfun L (x / 2)) :
    HasDerivAt (fun t : ℝ => lmfun (t / 2)) (L * (1 / 2)) x := by
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have h := HasDerivAt.comp (𝕜 := ℝ) (x := x) (h := fun t : ℝ => t / 2) (h₂ := lmfun)
    hf hdiv
  convert h using 1; rfl

/-- Partial derivative of the weighted four-face volume term in edge coordinate y1. -/
noncomputable def g4dDVol4f1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY1 y1 y2 y3 y4 y5 y6
     + g4dDSolY1 y1 y5 y6 y4 y2 y3
     + g4dDSolY4 y4 y5 y3 y1 y2 y6
     + g4dDSolY4 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY3 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY2 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY4 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY2 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY2 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y1 y2 y3 y4 y5 y6)

/-- Partial derivative of the weighted four-face volume term in edge coordinate y2. -/
noncomputable def g4dDVol4f2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY2 y1 y2 y3 y4 y5 y6
     + g4dDSolY5 y1 y5 y6 y4 y2 y3
     + g4dDSolY5 y4 y5 y3 y1 y2 y6
     + g4dDSolY2 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY2 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY3 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY6 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY4 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY6 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y2 y3 y1 y5 y6 y4)

/-- Partial derivative of the weighted four-face volume term in edge coordinate y3. -/
noncomputable def g4dDVol4f3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY3 y1 y2 y3 y4 y5 y6
     + g4dDSolY6 y1 y5 y6 y4 y2 y3
     + g4dDSolY3 y4 y5 y3 y1 y2 y6
     + g4dDSolY6 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY3 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY2 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY2 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY6 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY4 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y3 y1 y2 y6 y4 y5)

theorem vol4f_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => vol4f t y2 y3 y4 y5 y6 lmfun) (g4dDVol4f1 y1 y2 y3 y4 y5 y6 L) y1 := by
  have s1 := solY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y1 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y4 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y4 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y1) hf
  have d1 := hf2.mul dt1
  have dt2 := dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y4 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y2 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y2 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f1]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => vol4f y1 t y3 y4 y5 y6 lmfun) (g4dDVol4f2 y1 y2 y3 y4 y5 y6 L) y2 := by
  have s1 := solY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y5 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y5 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y2 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y1 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y2) hf
  have d2 := hf2.mul dt2
  have dt3 := dihY_hasDerivAt_y3 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y6 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y4 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y6 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f2]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 t y4 y5 y6 lmfun) (g4dDVol4f3 y1 y2 y3 y4 y5 y6 L) y3 := by
  have s1 := solY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y6 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y3 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y6 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y2 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y1 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y3) hf
  have d3 := hf2.mul dt3
  have dt4 := dihY_hasDerivAt_y2 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y6 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y4 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f3]
  exact h.congr_deriv (by ring)

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv7` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The three remaining derivative values -/

/-- Partial derivative of the weighted four-face volume term in edge coordinate y4. -/
noncomputable def g4dDVol4f4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY4 y1 y2 y3 y4 y5 y6
     + g4dDSolY4 y1 y5 y6 y4 y2 y3
     + g4dDSolY1 y4 y5 y3 y1 y2 y6
     + g4dDSolY1 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY4 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY6 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY5 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY5 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY5 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y4 y3 y5 y1 y6 y2)

/-- Partial derivative of the weighted four-face volume term in edge coordinate y5. -/
noncomputable def g4dDVol4f5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY5 y1 y2 y3 y4 y5 y6
     + g4dDSolY2 y1 y5 y6 y4 y2 y3
     + g4dDSolY2 y4 y5 y3 y1 y2 y6
     + g4dDSolY5 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY5 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY4 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY6 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY3 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY3 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y5 y1 y6 y2 y4 y3)

/-- Partial derivative of the weighted four-face volume term in edge coordinate y6. -/
noncomputable def g4dDVol4f6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY6 y1 y2 y3 y4 y5 y6
     + g4dDSolY3 y1 y5 y6 y4 y2 y3
     + g4dDSolY6 y4 y5 y3 y1 y2 y6
     + g4dDSolY3 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY6 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY5 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY4 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY5 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY3 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y6 y1 y5 y3 y4 y2)

theorem vol4f_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 t y5 y6 lmfun) (g4dDVol4f4 y1 y2 y3 y4 y5 y6 L) y4 := by
  have s1 := solY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y4 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y1 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y1 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y1 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y4) hf
  have d4 := hf2.mul dt4
  have dt5 := dihY_hasDerivAt_y5 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y5 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f4]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 y4 t y6 lmfun) (g4dDVol4f5 y1 y2 y3 y4 y5 y6 L) y5 := by
  have s1 := solY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y2 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y2 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y5 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y4 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y6 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y3 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y1 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y5) hf
  have d5 := hf2.mul dt5
  have dt6 := dihY_hasDerivAt_y3 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f5]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 y4 y5 t lmfun) (g4dDVol4f6 y1 y2 y3 y4 y5 y6 L) y6 := by
  have s1 := solY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y3 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y6 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y3 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y5 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y4 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y5 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y3 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y1 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y6) hf
  have d6 := hf2.mul dt6
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f6]
  exact h.congr_deriv (by ring)

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv8` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The six `volY` derivative values

`∂volY/∂yᵢ = yᵢ·Δᵢ / (12·√Δ)` (definitionally the values of
`volY_hasDerivAt_y1..y6`). -/

/-- Partial derivative of the tetrahedron volume in edge coordinate y1. -/
noncomputable def g4dDVolY1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Partial derivative of the tetrahedron volume in edge coordinate y2. -/
noncomputable def g4dDVolY2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y2 * g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Partial derivative of the tetrahedron volume in edge coordinate y3. -/
noncomputable def g4dDVolY3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y3 * g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Partial derivative of the tetrahedron volume in edge coordinate y4. -/
noncomputable def g4dDVolY4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Partial derivative of the tetrahedron volume in edge coordinate y5. -/
noncomputable def g4dDVolY5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y5 * deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Partial derivative of the tetrahedron volume in edge coordinate y6. -/
noncomputable def g4dDVolY6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y6 * g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-! ## The six `gamma4fgcy` y-partials -/

theorem gamma4fgcy_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun)
      (g4dDVolY1 y1 y2 y3 y4 y5 y6 - g4dDVol4f1 y1 y2 y3 y4 y5 y6 L) y1 := by
  have hv := volY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun)
      (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 L) y2 := by
  have hv := volY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun)
      (g4dDVolY3 y1 y2 y3 y4 y5 y6 - g4dDVol4f3 y1 y2 y3 y4 y5 y6 L) y3 := by
  have hv := volY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun)
      (g4dDVolY4 y1 y2 y3 y4 y5 y6 - g4dDVol4f4 y1 y2 y3 y4 y5 y6 L) y4 := by
  have hv := volY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun)
      (g4dDVolY5 y1 y2 y3 y4 y5 y6 - g4dDVol4f5 y1 y2 y3 y4 y5 y6 L) y5 := by
  have hv := volY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun)
      (g4dDVolY6 y1 y2 y3 y4 y5 y6 - g4dDVol4f6 y1 y2 y3 y4 y5 y6 L) y6 := by
  have hv := volY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

end Kepler.Text
end

/-! ### Section: `Gamma4EnvAtoms` -/
section
namespace Kepler.Text

/-! ## The box monomial-bound kit -/

/-! ## The nine polynomial atom enclosures (`Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆,u₁₂₆,u₁₃₅,L`) -/

/-! ## The radical `A = √(4·x₁·Δ)` via the rationalisation identity

`g4d_ups_delta`: `Δ₄² + 4x₁Δ = u₁₂₆·u₁₃₅`, so `A² = u₁₂₆·u₁₃₅ − Δ₄²`. -/

end Kepler.Text
end

/-! ### Section: `Gamma4Env` -/
section
namespace Kepler.Text

/-! ## Shared negative quotient helper -/

/-! ## The six `D` enclosures -/

end Kepler.Text
end

/-! ### Section: `Gamma4EnvNum` -/
section
namespace Kepler.Text

/-! ## The enclosures

The two `arccos`/`arcsin` rational brackets are the PA21 numeric seeds
re-derived here (the originals are `private` in `PackingAuto21`):
`arccos(1/3) ≤ 1.231` via the triple-angle identity at `1231/3000`, and
`arcsin(1/3) ≤ 17/50` via `Real.sin_ge_sub_cube` at `17/50`. -/

end Kepler.Text
end

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.StencilLimit

/-! # Longitudinal source with vanishing matter -/

@[expose] public section
namespace LeanGauge.Face
open LeanDirac
noncomputable section



/-- A two - site periodic length in each direction. -/
abbrev Box := PeriodicCubicSite 2

/-- Coordinate steps in the test box. -/
def axes : Steps Box := fun i j => if j = i then 1 else 0

/-- A longitudinal sign texture. No propagating - wave assumption is made. -/
def longitudinal : State Box :=
  ⟨0, fun x => ![0,0,if x 2 = 0 then 19 else -19]⟩

theorem texture_radius (x : Box) : density (longitudinal.chi x) = 361 := by
  by_cases h : x 2 = 0 <;> norm_num [longitudinal, density, Fin.sum_univ_succ,
    Complex.normSq_apply,h]

theorem texture_curl (x : Box) (i j : Fin 3) : B axes longitudinal i j x = 0 := by
  fin_cases i <;> fin_cases j <;> simp [B, plus, A, longitudinal, axes]

/-- Effective current can be nonzero without any matter. -/
theorem source_without_matter :
    current axes (periodicC19Geometry 2) longitudinal 2 0 = -912 := by
  have curl : magneticCurl axes longitudinal 2 0 = 0 := by
    simp [magneticCurl, minus, texture_curl]
  rw [curl_split] at curl
  have spatial : lap19 (periodicC19Geometry 2) (A longitudinal 2) 0 = -912 := by
    let Z := fun n : ℤ => if (n : ZMod 2) = 0 then (19:ℝ) else -19
    have he (n : C19Neighbor) :
        A longitudinal 2 ((periodicC19Geometry 2).neighbor 0 n) = Z (c19Coord 2 n) := by
      simp [A, longitudinal, periodicC19Geometry, periodicC19Neighbor, Z, apply_ite Complex.re]
    have hc : A longitudinal 2 0 = 19 := by simp [A, longitudinal]
    have w := Axial.weights (fun n => Z n - 19) (by simp [Z])
    simp only [lap19, he, hc, w]
    norm_num [Z]
  unfold current
  rw [spatial, vacuum_nonSpring _ _ _ _ (fun _ => rfl) texture_radius]
  linarith

end
end LeanGauge.Face

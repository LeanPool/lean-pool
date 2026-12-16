/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux

/-!
# Helpers for `exteriorProjection`: the geometry of the far corner

Source: Part V, (4.5). All points are in scaled space and are read in the `(A, B)` coordinates `ξ =
abCoord g`.

* `coord_copyNominal_sub`: the `ξ`-coordinates of the nominal point of a copy relative to a fixed
point.
* `tube_disjoint`: the radius-`11` tube of a copy is disjoint from every region inside the `(A, B)`
ball of radius `45`
  about a fixed point as soon as one coordinate of the nominal line stays at distance more than `60`
  from it (the tube
  has `(A, B)` radius at most `(4/3) · 11 < 15`).
* `shiftedCopy`: the copy of the other type through a given lattice translate of the nominal line of
a copy.
* `copyParameterAt_copyNominal`: the nominal parameter of a copy at one of its own nominal points.
-/

@[expose] public section

open Set
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  coord_injective
  abCoord_le)

namespace AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux

variable {μ : PlaneNorm} {f : FlatFace μ} {Λ : Type}

/-- The `(A, B)` coordinates are additive. -/
theorem coord_add (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The `(A, B)` coordinates of the direction of a copy. -/
theorem coord_copyDirection (g : RoadGeometry f) (c : RoadCopy Λ) :
    abCoord g (copyDirection g c) = cond c.isB ![0, 1] ![1, 0] := by
  cases h : c.isB <;> simp [copyDirection, h, coord_A, coord_B]

/-- Two nominal points of one copy differ by a multiple of its direction. -/
theorem copyNominal_sub (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t t' : ℝ) :
    copyNominal g n c t - copyNominal g n c t' = (t - t') • copyDirection g c := by
  unfold copyNominal
  rw [add_sub_add_left_eq_sub, sub_smul]

/-- The `(A, B)` coordinates of the difference of two nominal points of one copy. -/
theorem coord_copyNominal_nominal (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t t' : ℝ) (k :
  Fin 2) :
    abCoord g (copyNominal g n c t - copyNominal g n c t') k = (t - t') * (cond c.isB ![0, 1] ![1,
      0]) k := by
  rw [copyNominal_sub, coord_smul, coord_copyDirection]

/-- The `(A, B)` coordinates of a nominal point of a copy, relative to a fixed point. -/
theorem coord_copyNominal_sub (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t : ℝ) (a : Plane) (k
  : Fin 2) :
    abCoord g (copyNominal g n c t - a) k =
      abCoord g ((1 / (n : ℝ)) • toPlane c.shift - a) k + t * (cond c.isB ![0, 1] ![1, 0]) k := by
  have e : copyNominal g n c t - a = ((1 / (n : ℝ)) • toPlane c.shift - a) + t • copyDirection g c
    := by
    unfold copyNominal
    abel
  rw [e, coord_add, coord_smul, coord_copyDirection]

/-- The nominal parameter of a copy at one of its own nominal points. -/
theorem copyParameterAt_copyNominal (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t : ℝ) :
    copyParameterAt g n c (copyNominal g n c t) = t := by
  unfold copyParameterAt
  have e : copyNominal g n c t - (1 / (n : ℝ)) • toPlane c.shift = t • copyDirection g c := by
    unfold copyNominal
    abel
  rw [e, coord_smul, coord_copyDirection]
  cases c.isB <;> simp

/-- A region inside the `(A, B)` ball of radius `45` misses the tube of a copy over a window of
levels, if the
`k`-th coordinate of the nominal line stays at distance more than `60` from the center of the ball.
-/
theorem tube_disjoint (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (a0 : Plane) (R : Set Plane)
    (hR : ∀ y ∈ R, ‖abCoord g ((1 / (n : ℝ)) • y - a0)‖ ≤ 45) (lo hi : ℝ) (k : Fin 2)
    (hk : ∀ t ∈ Icc lo hi, 60 < |abCoord g (copyNominal g n c t - a0) k|) :
    Disjoint {y : Plane | ∃ t ∈ Icc lo hi,
      ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 11} R := by
  rw [Set.disjoint_left]
  rintro y ⟨t, ht, hy⟩ hyR
  have h1 := abCoord_le g ((1 / (n : ℝ)) • y - copyNominal g n c t) k
  have h2 : |abCoord g ((1 / (n : ℝ)) • y - a0) k| ≤ 45 := by
    have := norm_le_pi_norm (abCoord g ((1 / (n : ℝ)) • y - a0)) k
    rw [Real.norm_eq_abs] at this
    exact this.trans (hR y hyR)
  have h3 : abCoord g (copyNominal g n c t - a0) k = abCoord g ((1 / (n : ℝ)) • y - a0) k -
      abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k := by
    rw [← coord_sub]
    congr 1
    abel
  have h4 := hk t ht
  rw [h3] at h4
  have h5 := abs_sub (abCoord g ((1 / (n : ℝ)) • y - a0) k)
    (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k)
  nlinarith

/-- The lattice translation of a vector by an integer multiple of a period. -/
theorem toPlane_add' (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem toPlane_zsmul' (k : ℤ) (z : ℤ × ℤ) : toPlane (k • z) = (k : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The copy of type `b` and label of `c` whose translation is that of `c` plus `k` periods `z`. -/
def shiftedCopy (c : RoadCopy Λ) (b : Bool) (z : ℤ × ℤ) (k : ℤ) : RoadCopy Λ :=
  ⟨b, c.shift + k • z, c.label⟩

/-- The scaled base point of a shifted copy: `k` periods `d` further on, if `toPlane z = n d`. -/
theorem base_shiftedCopy (n : ℕ+) (c : RoadCopy Λ) (b : Bool) (z : ℤ × ℤ) (k : ℤ) (d : Plane)
    (hz : toPlane z = (n : ℝ) • d) :
    (1 / (n : ℝ)) • toPlane (shiftedCopy c b z k).shift =
      (1 / (n : ℝ)) • toPlane c.shift + (k : ℝ) • d := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  unfold shiftedCopy
  simp only
  rw [toPlane_add', toPlane_zsmul', hz, smul_add, smul_smul, smul_smul]
  congr 2
  field_simp

/-- The base point of the `A`-type shifted copy is the nominal point at level `k` of `c` if `c` is
an `A`-copy.
-/
theorem base_shiftedCopy_nominal (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (b : Bool) (z : ℤ ×
ℤ) (k : ℤ)
    (hz : toPlane z = (n : ℝ) • copyDirection g c) :
    (1 / (n : ℝ)) • toPlane (shiftedCopy c b z k).shift = copyNominal g n c (k : ℝ) :=
  base_shiftedCopy n c b z k _ hz

end AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux

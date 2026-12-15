/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.HelperPlaneRank
public import LeanPool.C149.C149.HelperPlaneInvariance
public import LeanPool.C149.C149.LocalCandidate

/-! Actual two-column plane frame API. -/

@[expose] public section


noncomputable section
open Matrix

namespace C149.DRE43LocalPlaneFrame
open C149.HelperPlaneRank C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper
open C149.HelperPlaneInvariance

variable {N : ℕ}

/-- The ambient index of each of the two coordinate-plane basis vectors. -/
def twoIndex (i : Fin N) (j : Fin 2) : Fin N ⊕ Fin N :=
  if j=0 then Sum.inl i else Sum.inr i

/-- The two coordinate basis columns for the plane indexed by `i`. -/
def coordinateFrame (i : Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin 2) ℂ :=
  fun j k => if j=twoIndex i k then 1 else 0

theorem coordinateFrame_gram (i : Fin N) :
    (coordinateFrame i)ᴴ * coordinateFrame i = 1 := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp [coordinateFrame, twoIndex, Matrix.conjTranspose_apply,
    Matrix.mul_apply]

theorem coordinateFrame_projection (i : Fin N) :
    coordinateFrame i * (coordinateFrame i)ᴴ = coordinatePlane i := by
  ext a b
  cases a <;> cases b
  all_goals simp [coordinateFrame, twoIndex, coordinatePlane,
    Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply]
  all_goals aesop

/-- The coordinate frame rotated into the associated physical plane. -/
def planeFrame {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin 2) ℂ :=
  pairedUnitary d * coordinateFrame i

theorem planeFrame_gram
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N) :
    (planeFrame d i)ᴴ * planeFrame d i=1 := by
  dsimp [planeFrame]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pairedUnitary d)ᴴ,
    pairedUnitary_star_mul d, Matrix.one_mul,
    coordinateFrame_gram]

theorem planeFrame_projection
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N) :
    planeFrame d i * (planeFrame d i)ᴴ=planeProjection d i := by
  dsimp [planeFrame, planeProjection]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinateFrame i),
    coordinateFrame_projection]

theorem coordinateFrame_compression (i : Fin N)
    (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (coordinateFrame i)ᴴ * A * coordinateFrame i =
      fun j k => A (twoIndex i j) (twoIndex i k) := by
  ext j k
  fin_cases j <;> fin_cases k
  all_goals simp [coordinateFrame, twoIndex, Matrix.conjTranspose_apply,
    Matrix.mul_apply]

/-- The complex two-by-two block of the projection on a rank-one plane. -/
def pMatC (t r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t:ℂ), (r:ℂ); (r:ℂ), ((1-t):ℂ)]

theorem degree_one_low
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N)
    (hdeg : degree d i = 1) : d.l i=1-d.h i := by
  have ht := degree_trace d i
  rw [hdeg] at ht
  norm_num at ht
  linarith

theorem planeFrame_P
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N)
    (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ * P * planeFrame d i = pMatC (d.h i) (d.r i) := by
  have hl := degree_one_low d i hdeg
  have hnorm := d.conjugation
  change (pairedUnitary d)ᴴ * P * pairedUnitary d = _ at hnorm
  dsimp [planeFrame]
  calc
    (pairedUnitary d * coordinateFrame i)ᴴ * P *
        (pairedUnitary d * coordinateFrame i) =
      (coordinateFrame i)ᴴ * ((pairedUnitary d)ᴴ * P * pairedUnitary d) *
        coordinateFrame i := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = pMatC (d.h i) (d.r i) := by
      rw [hnorm, coordinateFrame_compression]
      ext j k
      fin_cases j <;> fin_cases k
      all_goals simp [pMatC, twoIndex, hl]

theorem planeFrame_complement
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N)
    (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ * (1-P) * planeFrame d i =
      1-pMatC (d.h i) (d.r i) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    planeFrame_gram d i, planeFrame_P d i hdeg]

/-- The diagonal complex helper block on one plane. -/
def dMatC (N : ℕ) (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((p/(N:ℝ):ℝ):ℂ), 0; 0, ((q/(N:ℝ):ℝ):ℂ)]

theorem planeFrame_tau
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N) (p q : ℝ) :
    (planeFrame d i)ᴴ * repeatedHelper N p q * planeFrame d i =
      dMatC N p q := by
  dsimp [planeFrame]
  calc
    (pairedUnitary d * coordinateFrame i)ᴴ * repeatedHelper N p q *
        (pairedUnitary d * coordinateFrame i) =
      (coordinateFrame i)ᴴ *
        ((pairedUnitary d)ᴴ * repeatedHelper N p q * pairedUnitary d) *
        coordinateFrame i := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = dMatC N p q := by
      rw [helper_conjugation d p q, coordinateFrame_compression]
      ext j k
      fin_cases j <;> fin_cases k
      all_goals simp [dMatC, twoIndex, repeatedHelper]

/-- The diagonal complex square root of the helper block. -/
def rootMatC (N : ℕ) (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt (p/(N:ℝ))):ℂ), 0;
    0, ((Real.sqrt (q/(N:ℝ))):ℂ)]

theorem planeFrame_root
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (i : Fin N) (p q : ℝ) :
    (planeFrame d i)ᴴ * repeatedRoot N p q * planeFrame d i =
      rootMatC N p q := by
  dsimp [planeFrame]
  calc
    (pairedUnitary d * coordinateFrame i)ᴴ * repeatedRoot N p q *
        (pairedUnitary d * coordinateFrame i) =
      (coordinateFrame i)ᴴ *
        ((pairedUnitary d)ᴴ * repeatedRoot N p q * pairedUnitary d) *
        coordinateFrame i := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = rootMatC N p q := by
      rw [root_conjugation d p q, coordinateFrame_compression]
      ext j k
      fin_cases j <;> fin_cases k
      all_goals simp [rootMatC, twoIndex, repeatedRoot]

end C149.DRE43LocalPlaneFrame

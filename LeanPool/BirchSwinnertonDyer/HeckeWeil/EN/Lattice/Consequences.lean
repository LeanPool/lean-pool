/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Geometry
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Lattice
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm

/-! # Consequences of `EmAPI` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A : Reg s}

variable [ProjLaw G]

namespace Em

instance instBT : BT (Em G A) := (EmAPI.built G A).choose

lemma built : Built G A := (EmAPI.built G A).choose_spec

@[simp] lemma dist_val (x y : Em G A) : dist x.val y.val = dist x y :=
  built.dist x y

lemma isometry_val : Isometry (val : Em G A → G A) :=
  Isometry.of_dist_eq dist_val

@[simp] lemma val_zero : (0 : Em G A).val = 0 :=
  built.zero

@[simp] lemma val_shift (x : Em G A) (t : ℝ) :
    (shift x t).val = shift x.val t :=
  built.shift x t

@[simp] lemma val_anchor (t : ℝ) :
    (anchor t : Em G A).val = anchor t := by
  simp [anchor]

@[simp] lemma len_val (x : Em G A) : len x.val = len x :=
  built.len x

@[simp] lemma size_val (x : Em G A) : size x.val = size x := by
  unfold size
  rw [← dist_val x, val_zero]

@[simp] lemma rate_eq : Axis.rate (Em G A) = A.rate :=
  built.rate

@[simp] lemma emit_iff (x y : Em G A) :
    Emit x.val (Value.id _) y.val ↔ y ≤ x :=
  built.le y x

@[simp] lemma lower_iff (x : Em G A) (t : ℝ) :
    Lower x.val t ↔ anchor t ≤ x := by
  rw [← emit_iff, val_anchor]; rfl

@[simp] lemma upper_iff (x : Em G A) (t : ℝ) :
    Upper x.val t ↔ x ≤ anchor t := by
  rw [← emit_iff, val_anchor]; rfl

@[simp] lemma emitter_iff (x : Em G A) :
    IsEmitter x.val ↔ Capped x := by
  simp [IsEmitter, Capped]

variable [Conical G]

/-- Dilation on the emitter completion. -/
def emDil (t : ℝ) (x : Em G A) : Em G A :=
  ⟨dil t x.val, built.dil x t⟩

private lemma dv (t : ℝ) (x : Em G A) :
    (emDil t x).val = dil t x.val := rfl

instance : BTCone (Em G A) where
  toBT := instBT
  dil := emDil
  dil_nonpos ht x := by apply isometry_val.injective; rw [dv, dil_nonpos ht, val_zero]
  dil_one x := by apply isometry_val.injective; rw [dv, dil_one]
  dil_mul ht hr x := by apply isometry_val.injective; rw [dv, dv, dv, dil_mul ht hr]
  dist_dil ht x y := by rw [← dist_val, dv, dv, dist_dil ht, dist_val]
  dist_dil_self ht hr x := by rw [← dist_val, dv, dv, dist_dil_self ht hr, size_val]
  dil_mono t x y h := (emit_iff _ _).mp (built.dil_ord t x y h)

@[simp] lemma val_dil (x : Em G A) (t : ℝ) :
    (dil t x).val = dil t x.val := rfl

end Em

end OAI.NumberTheory.HeckeWeil.Ent

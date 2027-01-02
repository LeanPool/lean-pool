/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.GradeAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm

/-! # Interface for promotion of emitters -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

section
variable {A B C : Reg s} {G : Geo s}

/-- Promoting `x` along `f` with `y` costs, in length, size and distance, no more than the
difference between `y` and `u`. -/
structure PromotedOver [ProjLaw G] (x : G A) (f : Value A B)
    (y u : Em G B) : Prop where
  len_le : len (promote x f y.val) - len x ≤ len y - len u
  size_le : size (promote x f y.val) ^ 2 - size x ^ 2 ≤ size y ^ 2 - size u ^ 2
  dist_le : dist (promote x f y.val) x ≤ dist y u

/-- The specification of a successful promotion of `x` along `f` using the emitter `y`, including
its cost bounds. -/
structure Promoted [ProjLaw G] (x : G A) (f : Value A B) (y : Em G B) :
    Prop where
  lower : Lower (promote x f y.val) 0
  emit : Emit (promote x f y.val) f y.val
  over {u : Em G B} (hu : 0 ≤ u) (hle : u ≤ y) (h : Emit x f u.val) :
    PromotedOver x f y u
  len_le : len (promote x f y.val) - len x ≤ len y
  size_le : size (promote x f y.val) ^ 2 - size x ^ 2 ≤ size y ^ 2
  dist_le : dist (promote x f y.val) x ≤ size y
  size_defect {t} (ht : 0 ≤ t) (hy : y ≤ anchor t) :
    size (promote x f y.val) ^ 2 - size x ^ 2 ≤ 2 * t * defect x f y.val

/-- The first grading component of `w` emits the port of `y` and drops length and squared size by at
least those of the kernel of `y`. -/
structure Eliminates [ProjLaw G] (w : G (A ×ₑ C)) (f : Value A B)
    (y : Em G (B ×ₑ C)) : Prop where
  emit : Emit (grade w).1 f y.port.val
  len_le : len (grade w).1 ≤ len w - len y.ker
  size_le : size (grade w).1 ^ 2 ≤ size w ^ 2 - size y.ker ^ 2

/-- The witness for `x`, `f`, `y` emits `y`, recovers `x` and the kernel of `y` under grading, and
satisfies the length and size estimates. -/
structure Written [ProjLaw G] (a : ℝ) (x : G A) (f : Value A B)
    (y : Em G (B ×ₑ C)) : Prop where
  lower : Lower (witness x f y.val) a
  emit : Emit (witness x f y.val) (fun i u => (f i u.1, u.2)) y.val
  recovered : grade (witness x f y.val) = (x, y.ker.val)
  len_eq : len (witness x f y.val) = len x + len y.ker
  size_le :
    size (witness x f y.val) ^ 2 ≤ size x ^ 2 + size y ^ 2 - size y.port ^ 2

end

/-- Test imposition, costs, preservation of existing tests and bounds.
Use via `PromotionAPI` in presence of `ProjLaw` and `EA`. -/
class PromotionResults (G : Geo s) : Prop where
  -- Works with no cap hypotheses
  promote_len {A B} (x : G A) (f : Value A B) (y : G B) :
    len (promote x f y) - len x = defect x f y
  promote_dist {A B} (x : G A) (f : Value A B) (y : G B) :
    dist (promote x f y) x ≤ disp x f y
  promote_size {A B} (x : G A) (f : Value A B) (y : G B) :
    size (promote x f y) ^ 2 - size x ^ 2 ≤ 2 * disp x f y * size y
  disp_promote {A B C} (x : G A) (f : Value A B) (y : G B) (g : Value A C) (z : G C) :
    disp (promote x f y) g z ≤ disp x g z
  defect_promote {A B C} (x : G A) (f : Value A B) (y : G B) (g : Value A C) (z : G C) :
    defect (promote x f y) g z ≤ defect x g z
  after_promote {A B C} {x : G A} (f : Value A B) (y : G B) {g : Value A C} {z : G C}
      (h : Emit x g z) :
    Emit (promote x f y) g z

  incoming_promote {A B C} (x : G A) (f : Value A B) (y : G B) (g : Value C A) (z : G C) :
    disp z g (promote x f y) ≤
      disp z g x + disp (z ⊗ₑ x) (fun i ca => f i (ca.2 + g i ca.1) - f i ca.2) y

  disp_witness {A B C D} (x : G A) (f : Value A B) (y : G (B ×ₑ C))
      (g : Value A D) (z : G D) :
    disp (witness x f y) (fun i u => g i u.1) z ≤ disp x g z
  after_witness {A B C D} {x : G A} (f : Value A B) (y : G (B ×ₑ C))
      {g : Value A D} {z : G D} (h : Emit x g z) :
    Emit (witness x f y) (fun i u => g i u.1) z
  dist_witness {A B C} (x z : G A) (f : Value A B) (y : G (B ×ₑ C)) :
    dist (witness x f y) (witness z f y) ≤ dist x z

  -- Now with caps
  promoted [ProjLaw G] {A B} {x : G A} (hx : Lower x 0) (f : Value A B) {y : Em G B}
      (hy : 0 ≤ y) (hc : Capped y) :
    Promoted x f y

  written [ProjLaw G] {A B C} {a} {x : G A} (hx : Lower x a) {f : Value A B}
      {y : Em G (B ×ₑ C)} (hy : anchor a ≤ y) (hc : Capped y)
      (hp : Emit x f y.port.val) :
    Written a x f y

  eliminates [ProjLaw G] {A B C} {w : G (A ×ₑ C)} (hw : Lower w 0)
      (f : Value A B) {y : Em G (B ×ₑ C)} (hy : 0 ≤ y) (hc : Capped y)
      (h : Emit w (fun i u => (f i u.1, u.2)) y.val) :
    Eliminates w f y

export PromotionResults (
  promote_len promote_dist promote_size disp_promote defect_promote incoming_promote disp_witness
  dist_witness)

namespace Emit
export PromotionResults (
  after_promote after_witness)
end Emit

namespace Lower
export PromotionResults (
  promoted written eliminates)
end Lower

/-- Interface for promotion and witness extension. -/
class PromotionAPI : Prop extends GradeAPI where
  promotion_inst {s : Scale} (G : Geo s) [ProjLaw G] [EA G] : PromotionResults G

attribute [instance] PromotionAPI.promotion_inst

end OAI.NumberTheory.HeckeWeil.Ent

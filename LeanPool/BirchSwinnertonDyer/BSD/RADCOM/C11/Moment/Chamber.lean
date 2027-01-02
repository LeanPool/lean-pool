/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.Assay
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Unary

/-! # Chambers and their trials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Frobenius

/-- A chamber: a sign flag and a natural number size. -/
structure Chamber where
  /-- The sign flag of the chamber. -/
  pos : Bool
  /-- The natural number size of the chamber. -/
  n : ℕ

namespace Chamber

variable (c : Chamber)

/-- The ordered pair `(x, y)` for a positive chamber and `(y, x)` for a negative one. -/
def pair {R : Type*} (x y : R) : Fin 2 → R :=
  if c.pos then ![x,y] else ![y,x]

/-- The first probe vector, `(1000, 0)` or swapped by the chamber sign. -/
def p : Fin 2 → ℝ := c.pair 1000 0
/-- The second probe vector, `(0, 999)` or swapped by the chamber sign. -/
def q : Fin 2 → ℝ := c.pair 0 999

/-- The diagonal integer matrix with entries `n` and `-n`, ordered by the chamber sign. -/
def d : TBin := diagonal (c.pair c.n (-c.n : ℤ))

/-- The negated determinant of `d + t`. -/
def R (t : TBin) : ℝ := -(c.d + t).det

/-- The linear map sending a real matrix to the form of its symmetric part. -/
def symmetrize (β : Beta) : GBin →ₗ[ℝ] β.Form (Fin 2) :=
  β.form.toLinearMap.comp ({
    toFun m := ⟨(1/2 : ℝ) • (m + mᵀ), by simp [Matrix.IsSymm, add_comm]⟩
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp; ring } : GBin →ₗ[ℝ] _)

/-- The adjugate of `d + t` divided by `R t`. -/
def h (t : TBin) : GBin :=
  (c.R t)⁻¹ • realM (c.d + t).adjugate

/-- The form of the symmetrization of `x.g + v • h x.t`. -/
def score (β : Beta) (x : GVal) (v : ℝ) : β.Form (Fin 2) :=
  symmetrize β (x.g + v • c.h x.t)

/-- The chamber trial built from a measure and functions: its probes, weighted measure and score. -/
def trial (β : Beta) {α : Type} [MeasurableSpace α]
    (μ : Measure α) (g : α → GVal) (v : α → ℝ) :
    Trial (β.dims (Fin 2)) α where
  p := β.probe c.p
  q := β.probe c.q
  η := (1001/999)^2 - 1
  ν := μ.withDensity (fun x => ENNReal.ofReal (c.R (g x).t))
  s x := c.score β (g x) (v x)

end Chamber

/-- Task class asserting the moment claim for grade laws from the chamber trials. -/
class ChamberTheorem : Prop where
  claim {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → GVal} {v : α → ℝ}
    {β : Beta} {u : ℝ} {e : β.Euler (Fin 2)}
    (hg : GradeLaw u μ g)
    (hv : Integrable v μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hs : e.IsSymm)
    (he : e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) =
      ∫ x, GVal.q β (g x).g ∂μ)
    (ht : ∀ pos, ∀ᶠ n in atTop,
      let T := (Chamber.mk pos n).trial β μ g v
      T.Valid → T.rank = (n : ℝ)^2 → T.Outcome (T.rank • e)) :
    MomentClaim β u μ g v

end OAI.NumberTheory.BSD.RADCOM.C11.Moment

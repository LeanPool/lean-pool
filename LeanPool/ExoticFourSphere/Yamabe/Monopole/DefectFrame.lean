/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Form.ExteriorDerivative
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DefectCurrent
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityComponentsDefs
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.Forms

/-!
Data for the frame calculation. `Frame` describes an adapted frame
locally presenting all matter, gauge and geometric fields. `FrameIdentitiesAt` at a
point asks for exterior derivative identities there.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Abbreviation for `((1 : VectorBundle X V).forms n).SmoothSectionAt ⊤ σ x`. -/
abbrev FormAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (σ : Form X V n) (x : X) : Prop :=
  ((1 : VectorBundle X V).forms n).SmoothSectionAt ⊤ σ x

variable (X) in
/-- Data for frame consisting of `e`, `α`, `h`, `N`, `A`. -/
structure Frame where
  /-- E of `Frame`, of type `Solder X E4`. -/
  e : Solder X E4
  /-- The `α` component of `Frame`, with type `Form X ℝ 1`. -/
  α : Form X ℝ 1
  /-- H of `Frame`, of type `X → ℝ`. -/
  h : X → ℝ
  /-- N of `Frame`, of type `Form X ℂ 3`. -/
  N : Form X ℂ 3
  /-- A of `Frame`, of type `X → E →L[ℝ] GaugeAlgebra`. -/
  A : X → E →L[ℝ] GaugeAlgebra
  /-- G of `Frame`, of type `Form X GaugeAlgebra 2`. -/
  G : Form X GaugeAlgebra 2
  /-- V of `Frame`, of type `X → Spinor`. -/
  v : X → Spinor
  /-- U of `Frame`, of type `Form X Spinor 1`. -/
  U : Form X Spinor 1

namespace Frame

variable (f : Frame X)

/-- The `W` construction given by `fun x => TwistedAlmostKahler.omega (f.e x)`. -/
def W : Form X ℝ 2 :=
  fun x => TwistedAlmostKahler.omega (f.e x)

/-- The `H` construction given by `fun x => f.h x • TwistedAlmostKahler.beta (f.e x)`. -/
def H : Form X ℂ 2 :=
  fun x => f.h x • TwistedAlmostKahler.beta (f.e x)

/-- The `F` construction used in `Frame`, with type `X → DualityComponents GaugeAlgebra`. -/
def F : X → DualityComponents GaugeAlgebra :=
  f.e.sd f.G

/-- Wedge coefficients defined by `TwistedAlmostKahler.wedgeCoefficients (f.e x) (f.N x)`. -/
def wedgeCoefficients (x : X) : Calibration.WedgeCoefficients :=
  TwistedAlmostKahler.wedgeCoefficients (f.e x) (f.N x)

/-- The value of `both (f.A x p) (Alternating.to1 (f.α x) p)`. -/
def D (x : X) (p : E) : Spinor → Spinor :=
  both (f.A x p) (Alternating.to1 (f.α x) p)

/-- The value of `both (f.G x ![p,q]) (f.W x ![p,q])`. -/
def R (x : X) (p q : E) : Spinor → Spinor :=
  both (f.G x ![p,q]) (f.W x ![p,q])

/-- The `u` construction used in `Frame`, with type `E →L[ℝ] Spinor`. -/
def u (x : X) : E →L[ℝ] Spinor :=
  Alternating.to1 (f.U x)

/-- The value of `f.u x (f.e.frame x i)`. -/
def w (x : X) (i : Fin 4) : Spinor :=
  f.u x (f.e.frame x i)

/-- The frame identities at with `inv`, `sw`, `sh`, `sv`, `su`. -/
structure FrameIdentitiesAt (x : X) : Prop where
  inv : (f.e x).IsInvertible
  sw : FormAt f.W x
  sh : FormAt f.H x
  sv : SmoothAt ⊤ f.v x
  su : FormAt f.U x
  dw : exteriorDerivative f.W x = 0
  dh : exteriorDerivative f.H x + I • Alternating.scalarWedge (f.α x) (f.H x) = f.h x • f.N x
  nab (p) : f.u x p = diff f.v x p + f.D x p (f.v x)
  curv (p q) : f.R x p q (f.v x) = exteriorDerivative f.U x ![p,q] +
    (f.D x p (f.u x q) - f.D x q (f.u x p))

/-- The `J₁` construction given by `fun x => curr₁ φ (f.W x) (f.H x) (f.v x) (f.U x)`. -/
def J₁ (φ : Spinor → ℂ) : Form X ℝ 3 :=
  fun x => curr₁ φ (f.W x) (f.H x) (f.v x) (f.U x)

/-- The `J₂` construction given by `fun x => curr₂ θ (f.W x) (f.v x) (f.U x)`. -/
def J₂ (θ : Spinor → Spinor →L[ℝ] ℝ) : Form X ℝ 3 :=
  fun x => curr₂ θ (f.W x) (f.v x) (f.U x)

end Frame

/-- Complex torsion contribution. `b` consists of the four torque
components, `(N ∧ e^i)(frame)`. -/
def torsionTerm (B : Spinor → Spinor →L[ℝ] ℂ)
    (b : Calibration.WedgeCoefficients) (v : Spinor) (w : Fin 4 → Spinor) : ℂ :=
  ∑ i, b i * B v (w i)

/-- The first defect current expression in adapted-frame coordinates. -/
def dj₁ (φ : Spinor → ℂ) (h : ℝ) (b : Calibration.WedgeCoefficients)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  2 * (delta eta v w F +
    h * (torsionTerm (tau φ) b v w + gamma (tau φ) v w F).re)

/-- The value of `2 * delta θ v w F`. -/
def dj₂ (θ : Spinor → Spinor →L[ℝ] ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  2 * delta θ v w F

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end ExoticFourSphere

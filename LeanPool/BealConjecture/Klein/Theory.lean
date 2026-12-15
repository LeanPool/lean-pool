/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Frame
public import LeanPool.BealConjecture.Klein.Params
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Shared interfaces of the Klein proof

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

/-- The delta for the Klein finite exclusion, given by `Real.sqrt 108`. -/
def delta : ℝ := Real.sqrt 108

/-- The volume for the Klein finite exclusion, given by `X.det / delta`. -/
def Mat.vol (X : Mat ℝ) : ℝ := X.det / delta

namespace Phys

/-! Integer polynomials for physical model. -/

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- The k for the Klein finite exclusion, given by `v.x^3 * v.y + v.y^3 * v.z + v.z^3 * v.x`. -/
def K (v : Vec R) :=
  v.x^3 * v.y + v.y^3 * v.z + v.z^3 * v.x

/-- The parameter for the Klein finite exclusion, given by `5*v.x^2*v.y^2*v.z^2 - (v.x^5*v.z +
  v.y^5*v.x + v.z^5*v.y)`. -/
def h (v : Vec R) :=
  5*v.x^2*v.y^2*v.z^2 - (v.x^5*v.z + v.y^5*v.x + v.z^5*v.y)

/-- 6g = ∇h. -/
def G (v : Vec R) : Vec R :=
  let f := fun x y z => 10*x*y^2*z^2 - (5*x^4*z + y^5)
  ⟨f v.x v.y v.z, f v.y v.z v.x, f v.z v.x v.y⟩

/-- -6M. -/
def C (v : Vec R) : Mat R :=
  .ofSymm (2*v.x*v.y) (v.x^2) (v.z^2) (2*v.y*v.z) (v.y^2) (2*v.z*v.x)

/-- The index type for the Klein finite exclusion, given by `(C v).mulVec v`. -/
def D (v : Vec R) := (C v).mulVec v

/-- The t for the Klein finite exclusion, given by `(G v).dot ((C v).adj.mulVec (G v))`. -/
def T (v : Vec R) := (G v).dot ((C v).adj.mulVec (G v))

end

/-- The parameter for the Klein finite exclusion, given by `-(K v) / 3`. -/
def q (v : Vec ℝ) := -(K v) / 3

/-- The parameter for the Klein finite exclusion, given by `T v / 12`. -/
def t (v : Vec ℝ) := T v / 12

/-- The index for the Klein finite exclusion, given by `((C v).adj.mulVec (G v)).scale (1/2)`. -/
def k (v : Vec ℝ) := ((C v).adj.mulVec (G v)).scale (1/2)

/-- The weight parameter for the Klein finite exclusion, given by `((D v).cross (G v)).scale
  (-delta/36)`. -/
def w (v : Vec ℝ) := ((D v).cross (G v)).scale (-delta/36)

/-- The l for the Klein finite exclusion, given by `((C (D v)).mulVec (G v)).scale (1/2)`. -/
def l (v : Vec ℝ) := ((C (D v)).mulVec (G v)).scale (1/2)

/-- The j for the Klein finite exclusion, given by `Mat.vol ⟨v, k v, l v⟩`. -/
def j (v : Vec ℝ) := Mat.vol ⟨v, k v, l v⟩

/-- The invs of type `InvData ℝ` used in the Klein finite exclusion. -/
def invs (v : Vec ℝ) : InvData ℝ := ⟨q v, h v, t v, j v⟩

/-- Physical tensor A. -/
def tensor : Form ℝ :=
  ⟨0,-1/6,0,0,0,0,0,0,0,-1/6,0,-1/6,0,0,0⟩

/-- The main basis of type `Mat ℝ` used in the Klein finite exclusion. -/
def mainBasis (v : Vec ℝ) (r s : ℝ) : Mat ℝ :=
  ⟨v, k v, (w v).scale r + (l v).scale s⟩

/-- The side basis of type `Mat ℝ` used in the Klein finite exclusion. -/
def sideBasis (v : Vec ℝ) : Mat ℝ := ⟨v, w v, l v⟩

end Phys

open Phys

/-- A represents the physical tensor in columns of X, scaled by g. -/
def Model (X : Mat ℝ) (g : ℝ) (A : Form ℝ) : Prop :=
  (tensor.pull X).scale g = A

/-- The is z condition, expressed by `∃ z : ℤ, x = z`. -/
def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z

/-- Lattice vector. -/
def InL (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ u : Vec ℤ, L.mulVec u.cast = v

/-- In rational span. -/
def InQ (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ InL L (v.scale n)

/-- The cols condition, expressed by `p X.a ∧ p X.b ∧ p X.c`. -/
def Mat.Cols (X : Mat ℝ) (p : Vec ℝ → Prop) : Prop :=
  p X.a ∧ p X.b ∧ p X.c

/-! Physical model theory. -/

/-- The physical theory alternatives for the Klein finite exclusion: `q`. -/
class PhysicalTheory : Prop where
  syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v)
  hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩
  upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7
  lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v|
  mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v
  sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n
  mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s)
  sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm

  eval {X : Mat ℝ} {g} {A} (vol : X.vol ≠ 0) (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u)
  changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
      (nr : r ≠ 0) (rel : X * P = Y.scale r)
      (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B
  frameQ {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v)
  integral_j {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
      (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) :
    IsZ (j v)

/-! Lattice and geometry theory. -/

/-- The lifted condition, expressed by `invs v = ⟨0, s.z, s.v, (s.u:ℝ)^2⟩ ∧ v.sq ≤ 78^2`. -/
def Lifted (s : Solution) (v : Vec ℝ) : Prop :=
  invs v = ⟨0, s.z, s.v, (s.u:ℝ)^2⟩ ∧ v.sq ≤ 78^2

/-- Canonical-lattice test. -/
def Test (v : Vec ℝ) : Prop := IsZ (K v) ∧ IsZ (h v) ∧ IsZ (T v)

/-- The ready data for the Klein finite exclusion, with `vol`, `test` among its fields. -/
structure Ready (L : Mat ℝ) : Prop where
  vol : L.vol = 1
  test : ∀ v, InL L v → Test v

/-- The gamma condition, expressed by `InQ L v ∧ Test v`. -/
def Gamma (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  InQ L v ∧ Test v

/-- Failure of all nonzero mod-p combinations, divided by p, to pass the test. -/
def Blocked (X : Mat ℝ) (p : ℕ) : Prop :=
  ∀ a b c : ℕ, a < p → b < p → c < p →
    Test ((X.mulVec ⟨a, b, c⟩).scale (p:ℝ)⁻¹) →
    a = 0 ∧ b = 0 ∧ c = 0

/-- The geometry theory data for the Klein finite exclusion, with `pp`, `ready`, `test` among
  its fields. -/
class GeometryTheory : Prop where
  lift (s : Solution) : ∃ v, Lifted s v
  short (L : Mat ℝ) (vol : L.vol = 1) :
    ∃ U : Mat ℤ, U.det = 1 ∧
      (L.mulVec U.a.cast).sq ≤ 7.72 ∧
      (1 ≤ |q (L.mulVec U.a.cast)| → (L.mulVec U.b.cast).sq ≤ 7.72)
  good {L : Mat ℝ} {v} {p : ℕ}
      (pp : p.Prime) (p5 : 5 ≤ p) (p7 : p ≠ 7)
      (ready : Ready L) (rat : InQ L v)
      (test : IsZ (K v / p) ∧ IsZ (h v / p) ∧ IsZ (T v / p)) :
    Test (v.scale (p:ℝ)⁻¹)

  obstruction {L X : Mat ℝ} {p : ℕ} {n d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (pp : p.Prime) (block : Blocked X p)
      (vol : X.vol * d = n) (n0 : n ≠ 0) (pn : (p:ℤ) ∣ n) (pd : ¬(p:ℤ) ∣ d) :
    False
  coords {L X : Mat ℝ} {d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (vol : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d

/-- Output of modular filtering phase: a solution would realize some candidate. -/
def CandidateGoal : Prop :=
  ∀ s : Solution,
  ∃ (L : Mat ℝ) (A : Form ℤ) (v : Vec ℝ) (a : InvData ℤ),
    Ready L ∧ Lifted s L.a ∧ Model L 1 A.cast ∧
    InL L v ∧ a ∈ candidates ∧ invs v = a.cast

end OAI.NumberTheory.Beal.Klein

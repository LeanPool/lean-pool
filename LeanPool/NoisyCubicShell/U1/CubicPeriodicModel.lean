/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.DetectorChannel
public import LeanPool.NoisyCubicShell.U1.FiniteGasModel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! # Finite periodic spin, contour, and detector scaling definitions -/

@[expose] public section

namespace U1.Chi

open Finset U1.OpenFace

noncomputable section

/-- The two-element field used for the linear span of sampled labels. -/
abbrev F₂ :=
  ZMod 2

/-- An integer lattice site with three signed coordinates. -/
abbrev Site :=
  ℤ × ℤ × ℤ

/-- Label variable prime on each of the three cubic coordinate axes. -/
inductive CubicPrime
  | x
  | y
  | z
  deriving DecidableEq

/-- Coordinate of a lattice site on the designated axis. -/
def axisCoordinate (axis : CubicPrime) (p : Site) : ℤ :=
  match axis with
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2

/-- The original cubic periodic box, not a quotient of the observed labels. -/
abbrev TorusSite (N : ℕ) :=
  ZMod N × ZMod N × ZMod N

/-- Coordinate reduction from the cubic lattice to the finite periodic box. -/
def torusProject (N : ℕ) : Site →+ TorusSite N
    where
  toFun p := (p.1, p.2.1, p.2.2)
  map_zero' := by simp
  map_add' p q := by simp

/-- An assignment of binary spins to the sites of the period-`N` torus. -/
abbrev TorusSpin (N : ℕ) :=
  TorusSite N → F₂
/-- A pair of binary fields on the torus, one for each violation type. -/
abbrev TorusCheckPair (N : ℕ) :=
  TorusSpin N × TorusSpin N

/-- The exact two violation fields of the original Hamiltonian, on the real finite torus. -/
def torusSyndrome (N : ℕ) : TorusSpin N →ₗ[F₂] TorusCheckPair N
    where
  toFun
    q :=
    ((fun t => q t + q (t + torusProject N (1, 0, 0)) + q (t + torusProject N (0, 1, 0))),
      (fun t => q t + q (t + torusProject N (1, 1, 0)) + q (t + torusProject N (0, 0, 1))))
  map_add' a
    b := by
    apply Prod.ext <;> funext t <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      ring
  map_smul' c
    a := by
    apply Prod.ext <;> funext t
    · change
        c * a t + c * a (t + torusProject N (1, 0, 0)) +
            c * a (t + torusProject N (0, 1, 0)) =
          c * (a t + a (t + torusProject N (1, 0, 0)) + a (t + torusProject N (0, 1, 0)))
      ring
    · change
        c * a t + c * a (t + torusProject N (1, 1, 0)) +
            c * a (t + torusProject N (0, 0, 1)) =
          c * (a t + a (t + torusProject N (1, 1, 0)) + a (t + torusProject N (0, 0, 1)))
      ring

/-- A torus site together with the Boolean distinguishing the two check types. -/
abbrev TypedTorusCheck (N : ℕ) :=
  Bool × TorusSite N

/-- The same six typed incidences on actual torus coordinates. -/
def torusIncidentChecks (N : ℕ) (p : TorusSite N) : List (TypedTorusCheck N) :=
  [(false, p), (false, p - torusProject N (1, 1, 0)), (false, p - torusProject N (0, 0, 1)),
    (true, p), (true, p - torusProject N (1, 0, 0)), (true, p - torusProject N (0, 1, 0))]

/-- Typed sites are geometrically adjacent if one compatibility equation contains both. -/
def torusRuleEdge (N : ℕ) (a b : TypedTorusCheck N) : Prop :=
  ∃ p : TorusSite N, a ∈ torusIncidentChecks N p ∧ b ∈ torusIncidentChecks N p

/-- Connectedness independent of any ambient spin word; each species is its own
finite set of active vertices. -/
def torusConnectedSupport (N : ℕ) (U : Finset (TypedTorusCheck N)) : Prop :=
  U.Nonempty ∧
    ∀ a ∈ U,
      ∀ b ∈ U, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ torusRuleEdge N x y) a b

/-- Two species conflict if any typed vertices share a coefficient equation.
Overlapping typed vertices therefore conflict as well. -/
def torusContourConflict (N : ℕ) (A B : Finset (TypedTorusCheck N)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, torusRuleEdge N a b

/-- The physical syndrome whose reflected active support is the listed bitmap. -/
def torusTypedBitmap (N : ℕ) (U : Finset (TypedTorusCheck N)) : TorusCheckPair N :=
  ((fun p => if (false, -p) ∈ U then 1 else 0), (fun p => if (true, -p) ∈ U then 1 else 0))

/-- Every admissible small species is a nonempty connected realizable bitmap of
mass below ell. Its activity is exactly u to its mass. -/
abbrev TorusSmallSpec (N : ℕ) (ell : ℕ) :=
  { U : Finset (TypedTorusCheck N) //
    U.card < ell ∧
      torusConnectedSupport N U ∧ torusTypedBitmap N U ∈ LinearMap.range (torusSyndrome N) }

noncomputable instance (N : ℕ) [NeZero N] (ell : ℕ) : Fintype (TorusSmallSpec N ell) :=
  Fintype.ofFinite _

/-- Signed displacement has coordinatewise absolute value at most R. -/
def cubicShort (R : ℕ) (p : Site) : Prop :=
  ∀ i : CubicPrime, -(R : ℤ) ≤ axisCoordinate i p ∧ axisCoordinate i p ≤ (R : ℤ)

/-- A chosen occupied root of a native small contour. -/
def torusSmallRoot (N : ℕ) (ell : ℕ) (U : TorusSmallSpec N ell) :
    TypedTorusCheck N :=
  U.property.2.1.1.choose

/-- The rooted short fill predicate for a small species. -/
def torusLocalFill (N ell : ℕ) (U : TorusSmallSpec N ell) (s : TorusSpin N) : Prop :=
  torusSyndrome N s = torusTypedBitmap N U.val ∧
    ∀ p, s p ≠ 0 →
      ∃ d : Site, cubicShort U.val.card d ∧ -p = (torusSmallRoot N ell U).2 + torusProject N d

section
attribute [local instance] Classical.propDecidable

/-- Binary spin interpreted as a ±1 physical spin. -/
def groundPhysicalSign (a : F₂) : ℝ :=
  if a = 1 then -1 else 1

/-- The physical Hamiltonian's two spin triples, evaluated directly on the finite torus. -/
def torusSpinHamiltonian (N : ℕ) [NeZero N] (J : ℝ) (q : TorusSpin N) : ℝ :=
  (-J) *
    ∑ t : TorusSite N,
      (groundPhysicalSign (q t) * groundPhysicalSign (q (t + torusProject N (1, 0, 0))) *
          groundPhysicalSign (q (t + torusProject N (0, 1, 0))) +
        groundPhysicalSign (q t) * groundPhysicalSign (q (t + torusProject N (1, 1, 0))) *
          groundPhysicalSign (q (t + torusProject N (0, 0, 1))))

/-- Gibbs mass of one finite spin configuration, using the original Hamiltonian. -/
def torusGibbsMass (N : ℕ) [NeZero N] (J β : ℝ) (q : TorusSpin N) : ℝ :=
  Real.exp (-β * torusSpinHamiltonian N J q) /
    (∑ c : TorusSpin N, Real.exp (-β * torusSpinHamiltonian N J c))

/-- The actual Gibbs cylinder on a fixed set of signed lattice sites, with
the spin read at its genuine periodic projection. -/
def torusGibbsCylinder (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ q : TorusSpin N,
    torusGibbsMass N J β q * (if (fun i : ↥O => q (torusProject N i.val)) = v then 1 else 0)

end

/-- Start the manuscript's exact dyadic-minus-one torus sequence after the
irrelevant finite prefix, so the original cube-root cutoff is always legal. -/
def cubicSelectedPeriod (j : ℕ) : ℕ :=
  2 ^ (j + 4) - 1

theorem cubicSelectedPeriod_large (j : ℕ) : 8 ≤ cubicSelectedPeriod j :=
  by
  unfold cubicSelectedPeriod
  have h : 2 ^ 4 ≤ (2 : ℕ) ^ (j + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h
  omega

instance cubicSelectedPeriod_nonzero (j : ℕ) : NeZero (cubicSelectedPeriod j) :=
  ⟨by have := cubicSelectedPeriod_large j; omega⟩

/-- Exact integer cube-root cutoff used in the selected torus construction. -/
def cubicWrapCutoff (N : ℕ) : ℕ :=
  Nat.findGreatest (fun l => l ^ 3 ≤ N) N

section
attribute [local instance] Classical.propDecidable

/-- The exact native good gas mass on arbitrary collections; forbidden collections
have zero probability. -/
def torusNativeGasMass (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell)) : ℝ :=
  gasMass (pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val))
    (fun U => u ^ U.val.card) G

/-- Evaluate a finite thermal observable using the specified spin correction for each gas term. -/
def torusThermalExpectation {W : Type*} (N ell : ℕ) [NeZero N] (u : ℝ) (q : W → Site)
    (f : (W → Bit) → ℝ) (correct : Finset (TorusSmallSpec N ell) → TorusSpin N) : ℝ :=
  ∑ G, torusNativeGasMass N ell u G * f (fun w => correct G (torusProject N (q w)))

end

/-- Side length of the cube when the natural index is radius minus one. -/
def sideLength (r : ℕ) : ℝ :=
  2 * ((r : ℝ) + 1) + 1

/-- The natural dimensionless squared-bias scale used in the converse. -/
def biasScale (r : ℕ) (u : ℝ) : ℝ :=
  (192 * Real.exp 1 * sideLength r) * u

end
end U1.Chi

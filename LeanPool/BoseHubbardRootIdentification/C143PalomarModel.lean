/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

/-! C143 v0.3. Vacuum-started Bose–Hubbard identification from bounded root readouts. -/

@[expose] public section

noncomputable section
namespace C143Palomar

open Filter
open scoped BigOperators Matrix Matrix.Norms.Operator

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The three physical settings in Eq. (3), in the rotating frame. -/
inductive Setting where
  | k0
  | k1
  | k2

/-- The list runs from the first applied interval to the last. -/
abbrev Word := List Setting

/-- Factorial-normalized occupation coordinates at total-number cutoff `Q`. -/
def Occ (V : Type u) [Fintype V] (Q : ℕ) :=
  {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}

/-- The total-number cutoff makes the occupation basis finite. -/
local instance (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- Square matrices on the finite occupation basis. -/
abbrev Mat (V : Type u) [Fintype V] (Q : ℕ) := Matrix (Occ V Q) (Occ V Q) ℂ

/-- Decode a cutoff occupation label into its finitely supported occupation profile. -/
def occ {Q : ℕ} (n : Occ V Q) : Option V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (n.val i).val)

/-- The cutoff occupation label with every mode empty. -/
def vacIndex (Q : ℕ) : Occ V Q := ⟨fun _ => 0, by simp⟩

/-- The occupation matrix for annihilation in a single mode. -/
def annMatrix (Q : ℕ) (i : Option V) : Mat V Q :=
  fun m n => if occ n = occ m + Finsupp.single i 1
    then (Real.sqrt ((occ n i : ℕ) : ℝ) : ℂ) else 0

/-- The creation matrix obtained by taking the adjoint of the cutoff annihilation matrix. -/
def creMatrix (Q : ℕ) (i : Option V) : Mat V Q := (annMatrix Q i)ᴴ

/-- The hopping sign and onsite coefficient are those of Eq. (1). -/
def hMatrix (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) : Mat V Q :=
  (J : ℂ) • (∑ i : Option V, ∑ j : Option V,
    if G.Adj i j then creMatrix Q i * annMatrix Q j else 0) +
  ((U : ℂ) / 2) • (∑ i : Option V, (creMatrix Q i) ^ 2 * (annMatrix Q i) ^ 2)

/-- The normalized settings (K_j=A_j/J) of Eq. (3). -/
def settingMatrix (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) : Setting → Mat V Q
  | .k0 => (J : ℂ)⁻¹ • hMatrix Q G J U
  | .k1 => (J : ℂ)⁻¹ • hMatrix Q G J U + (annMatrix Q none + creMatrix Q none)
  | .k2 => (J : ℂ)⁻¹ • hMatrix Q G J U + Complex.I • (creMatrix Q none - annMatrix Q none)

/-- Truncation by the incoming root occupation, independently of the total cap. -/
def readoutAnn (Q B : ℕ) : Mat V Q :=
  fun m n => if occ n none ≤ B then annMatrix Q none m n else 0

/-- The normalized position quadrature at incoming occupation cutoff `B`. -/
def qMatrix (Q B : ℕ) : Mat V Q :=
  ((2 : ℂ) * (Real.sqrt (B : ℝ) : ℂ))⁻¹ • (readoutAnn Q B + (readoutAnn Q B)ᴴ)

/-- The normalized momentum quadrature at incoming occupation cutoff `B`. -/
def pMatrix (Q B : ℕ) : Mat V Q :=
  (Complex.I * ((2 : ℂ) * (Real.sqrt (B : ℝ) : ℂ))⁻¹) •
    ((readoutAnn Q B)ᴴ - readoutAnn Q B)

/-- Select the momentum quadrature when `useP` is true and the position quadrature otherwise. -/
def finiteReadout (Q B : ℕ) (useP : Bool) : Mat V Q :=
  if useP then pMatrix Q B else qMatrix Q B

/-- Evaluate a cutoff matrix at the vacuum label on both sides. -/
def vacEntry (Q : ℕ) (A : Mat V Q) : ℂ := A (vacIndex Q) (vacIndex Q)

/-- The single-setting propagator at the normalized time `t`. -/
def segment {Q : ℕ} (K : Mat V Q) (t : ℝ) : Mat V Q :=
  NormedSpace.exp (t • (-Complex.I • K))

/-- The first chronological interval acts on the right of the propagator product. -/
def propagator {Q : ℕ} (K : Setting → Mat V Q) :
    (w : Word) → (Fin w.length → ℝ) → Mat V Q
  | [], _ => 1
  | k :: w, t => propagator K w (fun i => t i.succ) * segment (K k) (t 0)

/-- Eq. (B24) at cutoff `Q`. A physical duration `t` gives normalized time `J*t`. -/
def finiteObservation (Q B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (useP : Bool) (t : Fin w.length → ℝ) : ℂ :=
  let W := propagator (settingMatrix Q G J U) w (fun i => J * t i)
  vacEntry Q (Wᴴ * finiteReadout Q B useP * W)

/-- The uncapped expectation is the limit as the total-number cap tends to infinity.
The root cutoff `B` and time vector are held fixed in this limit. -/
def observation (B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (useP : Bool) (t : Fin w.length → ℝ) : ℂ :=
  limUnder atTop (fun Q : ℕ => finiteObservation Q B G J U w useP t)

/-- Equality of both bounded root signals at every nonnegative duration vector. -/
def GlobalReadoutEquality (G G' : SimpleGraph (Option V)) (J U : ℝ) : Prop :=
  ∀ B, 0 < B → ∀ (w : Word) useP (t : Fin w.length → ℝ), (∀ i, 0 ≤ t i) →
    observation B G J U w useP t = observation B G' J U w useP t

/-- The common site label `none` is the root. -/
def RootedIso (G G' : SimpleGraph (Option V)) :=
  {φ : G ≃g G' // φ none = none}

end C143Palomar

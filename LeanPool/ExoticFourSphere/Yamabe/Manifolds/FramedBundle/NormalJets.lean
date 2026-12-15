/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Boundary.CollarDerivatives
public import LeanPool.ExoticFourSphere.Yamabe.Boundary.JetDef
public import LeanPool.ExoticFourSphere.Yamabe.Boundary.TraceDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevSpace
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Sections

/-!
# Framed Bundle: Normal Jets
-/

namespace ExoticFourSphere

namespace Yamabe.Manifolds

noncomputable section
public section
open Boundary Boundary.Jet Sobolev

local notation "T" => UnitAddTorus (Fin 3)
variable {A B X E : Type}
  [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [TopologicalSpace X] [Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FramedBundle

variable (P : FramedVectorBundle X T E) (t : Tube X T)

/-- The jet operator agrees with the chosen normal coefficient in the tube frame. -/
@[expose]
def NormalJetSpec (m i : ℕ) (L : P.bundle.SobolevSections m →L[ℝ] Trace (m - i) E) : Prop :=
  ∀ u : P.bundle.SobolevSections m, (L u).coef = coeff t.side (P.inTubeFrame t u) i

/-- i-th normal jet at the seam. Valid for i < m. -/
def normalJet (m i : ℕ) : P.bundle.SobolevSections m →L[ℝ] Trace (m - i) E :=
  Classical.epsilon (P.NormalJetSpec t m i)

theorem normalJet_spec_of (m i : ℕ) (h : ∃ L, P.NormalJetSpec t m i L) :
    P.NormalJetSpec t m i (P.normalJet t m i) :=
  Classical.epsilon_spec h

/-- Value on the seam in the tube frame. -/
abbrev boundaryTrace (m : ℕ) : P.bundle.SobolevSections m →L[ℝ] Trace m E := P.normalJet t m 0

/-- The insertion property for a tube mode, with the specified cutoff and zero outside the tube. -/
@[expose]
def InsertionSpec (m : ℕ) (κ : ℝ → ℝ)
    (L : Modes (Fin 4) E m →L[ℝ] P.bundle.SobolevSections m) : Prop :=
  ∀ a : Modes (Fin 4) E m, (∀ z ∈ t.domain, P.inTubeFrame t (L a) z
    = κ z.1 • a.eval (periodize z)) ∧
    ∀ x ∉ t.range, L a x = 0

/-- Insert a periodic field in the collar, multiplied by cutoff κ. -/
def insertModes (m : ℕ) (κ : ℝ → ℝ) : Modes (Fin 4) E m →L[ℝ] P.bundle.SobolevSections m :=
  Classical.epsilon (P.InsertionSpec t m κ)

theorem insertModes_spec_of (m : ℕ) (κ : ℝ → ℝ) (h : ∃ L, P.InsertionSpec t m κ L) :
    P.InsertionSpec t m κ (P.insertModes t m κ) :=
  Classical.epsilon_spec h

end FramedBundle

namespace BundleGluing

variable (P : VectorBundleGluing A B X T E) (g : Glue A B X T)

/-- The two components of the splitting operator agree with the restrictions of the section. -/
@[expose]
def splitSpec (m : ℕ)
    (L : P.whole.bundle.SobolevSections m →L[ℝ] P.left.bundle.SobolevSections m ×
      P.right.bundle.SobolevSections m) : Prop :=
  ∀ u : P.whole.bundle.SobolevSections m, (L u).1.val = P.leftSection g u ∧ (L u).2.val
    = P.rightSection g u

/-- Restriction of a global field to the left and right pieces. -/
def splitSobolev (m : ℕ) :
    P.whole.bundle.SobolevSections m →L[ℝ] P.left.bundle.SobolevSections m ×
      P.right.bundle.SobolevSections m :=
  Classical.epsilon (P.splitSpec g m)

theorem splitSobolev_spec_of (m : ℕ) (h : ∃ L, P.splitSpec g m L) :
    P.splitSpec g m (P.splitSobolev g m) :=
  Classical.epsilon_spec h

end BundleGluing

end

end

end Yamabe.Manifolds

end ExoticFourSphere

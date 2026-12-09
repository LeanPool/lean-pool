/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EllipticPDE.Regularity.HigherInterior
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_higher_interior_regularity :
    ∀ {n : ℕ} (Op : EllipticPdes.Sobolev.FullEllipticOp (n + 1))
      {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩm : MeasurableSet Ω),
      IsOpen Ω →
        ∀ (_hA1 : EllipticPdes.Regularity.IsLipCoeff Op.toEllipticCoeff) (k : ℕ)
          (_hA : EllipticPdes.Regularity.IsWkInftyCoeff Op.toEllipticCoeff (k + 1))
          (_hbc : EllipticPdes.Regularity.IsWkInftyLower Op k),
          EllipticPdes.Regularity.InteriorRegularityAt Op hΩm k :=
  _root_.EllipticPdes.Regularity.higher_interior_regularity

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.Assembly.NeutralEnergyOfScreening
public import LeanPool.SandierSerfaty.Assembly.TriangularConfigEnergy
public import LeanPool.SandierSerfaty.Screening.ScreenTheorem

/-!
# The jellium bounds from the square-torus bound

The screening theorem I4 (`SandierSerfaty.Screening.exists_screened_neumannChargeField`, the
screening note's Theorem 4.1) lets us derive two global results from Theorem 1.2 of the Coulomb
preprint. The first bounds neutral field energy by `div_two_pi_triangularEnergy_le_neutralEnergy`.
The second gives the minimum configuration energy by `configEnergy_triangularLattice`.
Definitions 11.4 and 11.6 of Serfaty's *Lectures on Coulomb and Riesz Gases* give the field and
configuration normalizations, respectively.
-/

public section

namespace SandierSerfaty.Assembly

/-- The screening statement holds: it is the screening theorem I4. -/
theorem screeningStatement : ScreeningStatement := fun hmLo hm =>
  SandierSerfaty.Screening.exists_screened_neumannChargeField hmLo hm

/-- The neutral-energy bound follows from the square-torus bound. -/
theorem neutralEnergyBound_of_torusBound (h : TorusBoundStatement) : NeutralEnergyBoundStatement :=
  neutralEnergyBound_of_screening_torusBound screeningStatement h

/-- The jellium energy of the triangular lattice follows from the square-torus bound. -/
theorem triangularConfigEnergy_of_torusBound (h : TorusBoundStatement) :
  TriangularConfigEnergyStatement := triangularConfigEnergy_of_neutralEnergyBound
  (neutralEnergyBound_of_torusBound h)

end SandierSerfaty.Assembly

end

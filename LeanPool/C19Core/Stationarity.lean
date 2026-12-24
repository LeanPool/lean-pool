/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19Core.VariationalTools

/-! # Equations -/

@[expose] public section

namespace LeanEinstein.Stage1
noncomputable section
open BigOperators V37Substrate
open Stage1Native (stateLine stateDifferenceVelocity purePsiDirection pureChiDirection
  centeredSecondDifference psiMomentumPair chiMomentumPair psiEulerLagrangeForce
  chiEulerLagrangeForce c19Bond)

/-- Two adjacent discrete Lagrangians, evaluated directly using the V3.7 release root. -/
def twoStepAction [Fintype S] (g : C19Lattice S) (h : ℝ) (p q r : State S) :=
  h * action g p (stateDifferenceVelocity h p q) +
  h * action g q (stateDifferenceVelocity h q r)

private theorem twoStep_eq [Fintype S] (g : C19Lattice S) (h : ℝ) (p q r : State S) :
    twoStepAction g h p q r = FlatClock.twoStepAction g h p q r := rfl

/-- Stationarity of this action in every independent Ψ and χ direction is
equivalent to the two centered native force equations. -/
theorem equations_of_motion [Fintype S] (g : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (p q r : State S) :
    (∀ e : S → C3,
      HasDerivAt (fun t => twoStepAction g h p (stateLine q (purePsiDirection e) t) r) 0 0 ∧
      HasDerivAt (fun t => twoStepAction g h p (stateLine q (pureChiDirection e) t) r) 0 0) ↔
    ∀ e : S → C3,
      psiMomentumPair (centeredSecondDifference h p q r) e =
        psiEulerLagrangeForce chi0 q (c19Bond g) e - FlatClock.variationDelta g q
          (purePsiDirection e) ∧
      chiMomentumPair 1 (centeredSecondDifference h p q r) e =
        chiEulerLagrangeForce chi0 q (c19Bond g) e - FlatClock.variationDelta g q
          (pureChiDirection e) :=
  by simpa only [twoStep_eq] using
       FlatClock.centered_equations_iff g h hh p q r

/-- Single-site potential from the radial well and the two field densities. -/
def onsite (p c : C3) :=
  radialWell (density c) + density c * density p / 2 + density p ^ 2 / 4

/-- Directed C19 bond energy from the wedge difference and the χ difference. -/
def bond (n : C19Neighbor) (p c p' c' : C3) :=
  c19Weight n / (2 * chi0 ^ 2) * density (difference (wedge c p) (wedge c' p')) +
    c19Weight n / 2 * density (difference c c')

theorem potential_split [Fintype S] (g : C19Lattice S) (q : State S) :
    potential g q = (∑ i, onsite (q.psi i) (q.chi i)) +
      ∑ e : C19Edge S, bond e.2 (q.psi e.1) (q.chi e.1)
        (q.psi (g.neighbor e.1 e.2)) (q.chi (g.neighbor e.1 e.2)) := by
  simp only [potential, onsite, bond, Finset.sum_add_distrib]
  ring

private theorem exchange (x y : C3) : density (difference x y) = density (difference y x) := by
  unfold density difference
  apply Finset.sum_congr rfl
  intro k _
  rw [show y k-x k = -(x k-y k) by ring, Complex.normSq_neg]

theorem bond_reciprocal (n : C19Neighbor) (p c p' c' : C3) :
    bond (c19Reverse n) p' c' p c = bond n p c p' c' := by
  have hw : c19Weight (c19Reverse n) = c19Weight n := by fin_cases n <;> rfl
  simp only [bond, hw]
  rw [exchange (wedge c' p') (wedge c p), exchange c' c]

/-- All terms containing the varied site, with its neighbors held at their current values.
The two summands are the outgoing and incoming directed bonds of the same potential. -/
def incidentPotential (g : C19Lattice S) (q : State S) (i : S) (p c : C3) :=
  onsite p c + ∑ n, (bond n p c (q.psi (g.neighbor i n)) (q.chi (g.neighbor i n)) +
    bond (c19Reverse n) (q.psi (g.neighbor i n)) (q.chi (g.neighbor i n)) p c)

theorem incident_expansion (g : C19Lattice S) (q : State S) (i : S) (p c : C3) :
    incidentPotential g q i p c = onsite p c +
      (∑ n, c19Weight n / chi0^2 * density (difference
        (wedge (q.chi (g.neighbor i n)) (q.psi (g.neighbor i n))) (wedge c p))) +
      ∑ n, c19Weight n * density (difference (q.chi (g.neighbor i n)) c) := by
  unfold incidentPotential
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [bond_reciprocal]
  unfold bond
  rw [exchange (wedge c p), exchange c]
  ring

end
end LeanEinstein.Stage1

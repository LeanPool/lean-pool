/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Dynamics

/-! # Native force and face fields on finite reciprocal lattices -/

@[expose] public section
namespace LeanGauge.Face
open LeanDirac
noncomputable section
variable {S : Type}

/-- Real face amplitudes of the substrate. -/
def A (s : State S) (i : Fin 3) (x : S) := (s.chi x i).re

/-- The exact reciprocal spatial second difference, with both bond orientations. -/
def lap19 (G : C19Lattice S) (f : S → ℝ) (x : S) :=
  2 * ∑ n, c19Weight n * (f (G.neighbor x n) - f x)

private def reverse (G : C19Lattice S) : C19Edge S ≃ C19Edge S :=
  Function.Involutive.toPerm (reverseC19Edge G) (by
    rintro ⟨x,n⟩
    simp [reverseC19Edge, G.neighbor_reverse, c19_reverse_involutive])

variable [Fintype S]

/-- Site and wedge variation alone. The radial well is included here. -/
def nonSpring (G : C19Lattice S) (s : State S) (i : Fin 3) (x : S) :=
  let v : State S := ⟨0, probe x i 1⟩
  (∑ y, substrateSitePotentialFirstVariation 19 s v y) +
    ∑ e, exteriorAreaBondFirstVariation 19 s v (c19Bond G e)

theorem spring_gradient (G : C19Lattice S) (s : State S) (i : Fin 3) (x : S) :
    (∑ e, substrateChiSpringBondFirstVariation s ⟨0, probe x i 1⟩ (c19Bond G e)) =
      -lap19 G (A s i) x := by
  classical
  let term := fun e : C19Edge S =>
    if e.1 = x then c19Weight e.2 * (A s i e.1 - A s i (G.neighbor e.1 e.2)) else 0
  have pair (y : S) (d : C3) :
      c3RealPair d (probe x i 1 y) = if y = x then (d i).re else 0 := by
    by_cases h : y = x <;> simp [probe, c3RealPair, h, mul_ite, apply_ite Complex.re]
  have split (e : C19Edge S) :
      substrateChiSpringBondFirstVariation s ⟨0, probe x i 1⟩ (c19Bond G e) =
        term e + term (reverse G e) := by
    have sub (d u v : C3) : c3RealPair d (difference u v) = c3RealPair d v - c3RealPair d u := by
      simp [difference, c3RealPair, mul_sub, Finset.sum_sub_distrib]
    unfold substrateChiSpringBondFirstVariation chiBondFirstVariation
    rw [sub, pair, pair]
    change _ = term e + term (reverseC19Edge G e)
    simp only [term, reverseC19Edge, G.neighbor_reverse, c19_reverse_weight,
      chiBondDifference, c19Bond, difference, A, Complex.sub_re]
    by_cases k : G.neighbor e.1 e.2 = x <;> simp only [k, ↓reduceIte] <;>
      (by_cases h : e.1 = x <;> simp [h])
  simp only [split, Finset.sum_add_distrib, Equiv.sum_comp (reverse G) term]
  have total : ∑ e, term e = ∑ n, c19Weight n * (A s i x - A s i (G.neighbor x n)) := by
    rw [Fintype.sum_prod_type]
    simp [term]
  rw [total]
  unfold lap19
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem acceleration_readout (G : C19Lattice S) (s : State S) (i : Fin 3) (x : S) :
    A (acceleration s (c19Bond G)) i x = lap19 G (A s i) x - nonSpring G s i x := by
  simp only [A, acceleration, force, substratePotentialFirstVariation, spring_gradient, nonSpring]
  unfold A
  ring

theorem vacuum_nonSpring (G : C19Lattice S) (s : State S) (i : Fin 3) (x : S)
    (matter : ∀ y, s.psi y = 0) (radius : ∀ y, density (s.chi y) = 361) :
    nonSpring G s i x = 0 := by
  have site (y : S) : substrateSitePotentialFirstVariation 19 s ⟨0, probe x i 1⟩ y = 0 := by
    simp only [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      matter, radius]
    norm_num [density, c3RealPair]
  have bond (b : Bond S) : exteriorAreaBondFirstVariation 19 s ⟨0, probe x i 1⟩ b = 0 := by
    simp [exteriorAreaBondFirstVariation, bondAreaDifference, c3RealPair,
      difference, matter, wedge]
  simp [nonSpring, site, bond]

end
end LeanGauge.Face

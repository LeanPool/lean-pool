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
public import LeanPool.LatticeDiracDerivation.Gauge.Amplitude

/-! # Projected square phases cannot encode the native vacuum potential -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

/-- Two representatives of the same orientation, with zero matter field. -/
def signVacuum (b : S → Bool) := breathing (fun _ => 19)
  (fun x => if b x then (-1 : Q) else 1) (fun _ => 0)

/-- Projected phases around all ordered squares of a frame assignment. -/
def squares (p : S → Q) := loop (fun x y => projected (p x) (p y))

theorem sign_flat (b : S → Bool) :
    squares (fun x => if b x then (-1 : Q) else 1) = fun _ _ _ _ => 1 := by
  let g : S → ℂ := fun x => if b x then -1 else 1
  have hn (x : S) : g x ≠ 0 := by simp [g]; split <;> norm_num
  have he : (fun x y => projected (if b x then (-1 : Q) else 1)
      (if b y then (-1 : Q) else 1)) = shift g (fun _ _ => 1) := by
    funext x y
    have one : (⟨1,0⟩ : ℂ) = 1 := rfl
    have neg : (⟨-1,0⟩ : ℂ) = -1 := by apply Complex.ext <;> norm_num
    cases hx : b x <;> cases hy : b y <;>
      norm_num [projected, phaseOf, overlap, readK, shift, g, hx, hy, one, neg]
  funext x y z w
  unfold squares
  rw [he, loop_invariant _ _ hn]
  simp [loop]

variable [Fintype S]

theorem vacuum_cost (b : S → Bool) (G : C19Lattice S) :
    substrateC19Potential 19 (signVacuum b) G =
      361 * ∑ e, cutCost b (c19Bond G e) := by
  have site (x : S) : substrateSitePotential 19 (signVacuum b) x = 0 := by
    cases h : b x <;> norm_num [signVacuum, breathing, h, density, substrateSitePotential,
      substrateRadialWell, Fin.sum_univ_succ, readK, second, Complex.normSq_apply]
  have wedge0 (e : Bond S) : exteriorAreaBond 19 (signVacuum b) e = 0 := by
    simp [exteriorAreaBond, signVacuum, breathing, density, difference, wedge]
  have spring (e : Bond S) :
      substrateChiSpringBond (signVacuum b) e = 361 * cutCost b e := by
    cases h : b e.source <;> cases k : b e.target <;>
      norm_num [signVacuum, breathing, cutCost, substrateChiSpringBond, h, k,
        Fin.sum_univ_succ, difference, density, Complex.normSq_apply, readK, second] <;> ring
  simp [substrateC19Potential, substratePotential, site, wedge0, spring, Finset.mul_sum]

/-- The same plaquette data give different native energies even with zero matter,
constant radius, identical Hopf orientations and no singular overlaps. -/
theorem no_square_energy (b : S → Bool) (G : C19Lattice S) (e : C19Edge S)
    (crossing : b (c19Bond G e).source ≠ b (c19Bond G e).target) :
    ¬ ∃ F : (S → S → S → S → ℂ) → ℝ, ∀ p : S → Q, (∀ x, UnitQ (p x)) →
      substrateC19Potential 19 (breathing (fun _ => 19) p (fun _ => 0)) G = F (squares p) := by
  rintro ⟨F, h⟩
  have same (c : S → Bool) : substrateC19Potential 19 (signVacuum c) G =
      F (fun _ _ _ _ => 1) := by
    unfold signVacuum
    rw [h _ (by intro x; split <;> simp [UnitQ]), sign_flat]
  have gap := cut_strict b G e crossing
  rw [← sub_pos, cut_gap] at gap
  have eq := (same b).trans (same (fun _ => false)).symm
  rw [vacuum_cost, vacuum_cost] at eq
  have zero : ∑ i, cutCost (fun _ => false) (c19Bond G i) = 0 := by simp [cutCost]
  rw [zero] at eq
  linarith

end
end LeanGauge

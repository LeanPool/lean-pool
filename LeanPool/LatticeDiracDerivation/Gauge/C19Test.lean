/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Coupling
public import LeanPool.LatticeDiracDerivation.Core.SubstrateActionVariation

/-! # Exact phase defect on the full directed C19 lattice -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S : Type}

/-- A site-dependent sign on psi with spatially constant chi. -/
def cutState (b : S → Bool) : State S :=
  ⟨fun x => (sample (-1)).psi (b x), fun x => (sample (-1)).chi (b x)⟩

/-- Cost of one directed sign crossing. -/
def cutCost (b : S → Bool) (e : Bond S) : ℝ :=
  if b e.source = b e.target then 0 else 2 * e.weight

theorem cutBond (b : S → Bool) (e : Bond S) :
    exteriorAreaBond 19 (cutState b) e = cutCost b e := by
  cases h : b e.source <;> cases k : b e.target <;>
    norm_num [cutState, sample, exteriorAreaBond, difference, wedge, density, cutCost,
      Complex.normSq_apply, Fin.sum_univ_succ, h, k] <;> ring

variable [Fintype S]

theorem cut_gap (b : S → Bool) (G : C19Lattice S) :
    substrateC19Potential 19 (cutState b) G -
      substrateC19Potential 19 (cutState (fun _ => false)) G =
        ∑ e, cutCost b (c19Bond G e) := by
  have eq (x : S) : substrateSitePotential 19 (cutState b) x =
      substrateSitePotential 19 (cutState (fun _ => false)) x := by
    change substrateSitePotential 19 (sample (-1)) (b x) =
      substrateSitePotential 19 (sample (-1)) false
    rw [same_sites, same_sites]
    cases b x <;> rfl
  have spring (e : Bond S) : substrateChiSpringBond (cutState b) e =
      substrateChiSpringBond (cutState (fun _ => false)) e := rfl
  unfold substrateC19Potential substratePotential
  simp only [eq, spring, cutBond]
  simp [cutCost]

theorem cut_strict (b : S → Bool) (G : C19Lattice S) (e : C19Edge S)
    (crossing : b (c19Bond G e).source ≠ b (c19Bond G e).target) :
    substrateC19Potential 19 (cutState (fun _ => false)) G <
      substrateC19Potential 19 (cutState b) G := by
  rw [← sub_pos, cut_gap]
  apply Finset.sum_pos'
  · intro i _
    have hp := c19_bond_weight_positive G i
    unfold cutCost
    split <;> linarith
  · refine ⟨e, Finset.mem_univ e, ?_⟩
    simp [cutCost, crossing, c19_bond_weight_positive G e]

/-- Additional links on the wedge term only. Kinetic terms are outside this potential. -/
def linkedPotential (r : ℝ) (s : State S) (G : C19Lattice S) (L : S → S → ℂ) :=
  (∑ x, substrateSitePotential r s x) + (∑ e, linkedBond r s (c19Bond G e) L) +
    ∑ e, substrateChiSpringBond s (c19Bond G e)

theorem linked_reduction (r : ℝ) (s : State S) (G : C19Lattice S) :
    linkedPotential r s G (fun _ _ => 1) = substrateC19Potential r s G := by
  simp only [linkedPotential, trivial_link, substrateC19Potential, substratePotential]

/-- With identity links the existing substrate first variation applies in every direction. -/
theorem identity_variation (r : ℝ) (s v : State S) (G : C19Lattice S) :
    AnalyticHasDerivAt
      (fun t => linkedPotential r (stateLine s v t) G (fun _ _ => 1))
      (substratePotentialFirstVariation r s v (c19Bond G)) 0 := by
  simp only [linked_reduction, substrateC19Potential]
  exact substrate_potential_hasDerivAt r s v (c19Bond G)

theorem local_symmetry (r : ℝ) (s : State S) (G : C19Lattice S) (L : S → S → ℂ)
    (g : S → ℂ) (hg : ∀ x, Complex.normSq (g x) = 1) :
    linkedPotential r (twist s g) G (shift g L) = linkedPotential r s G L := by
  have site (x : S) : substrateSitePotential r (twist s g) x = substrateSitePotential r s x := by
    simp [substrateSitePotential, twist, density, hg]
  have es (e : Bond S) : substrateChiSpringBond (twist s g) e = substrateChiSpringBond s e := rfl
  simp only [linkedPotential, site, es, linked_invariant r s _ L g hg]

end
end LeanGauge

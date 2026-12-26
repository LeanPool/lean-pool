/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceDuality
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.PotentialDenominators

/-! # Integral cut and cycle lattices
Real cut-space membership of an integer vector already implies integral
cut-lattice membership in a connected graph.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V U E : Type*}

/-- Integral edge vectors in the kernel of the incidence map. -/
noncomputable abbrev Network.intCycleLattice [Fintype E] (G : Network V E) :
    Submodule ℤ (E → ℤ) :=
  LinearMap.ker (G.incidence ℤ).mulVecLin

/-- Integral edge vectors obtained from vertex potentials via the transpose incidence map. -/
noncomputable abbrev Network.intCutLattice [Fintype V] (G : Network V E) :
    Submodule ℤ (E → ℤ) :=
  LinearMap.range ((G.incidence ℤ)ᵀ).mulVecLin

theorem Network.intCutLattice_of_realCut [Finite E] [Fintype V]
    (G : Network V E) (b : V) (hr : ∀ v, G.Reaches v b) (j : E → ℤ)
    (hj : (fun e => (j e : ℝ)) ∈ G.cutSpace ℝ) :
    j ∈ G.intCutLattice := by
  let := Fintype.ofFinite E
  obtain ⟨p,hp⟩ := hj
  change (G.incidence ℝ)ᵀ *ᵥ p = (fun e => (j e : ℝ)) at hp
  rw [G.transpose_incidence_current] at hp
  let q : V → ℝ := fun v => p v + (-p b)
  have hc : G.current q = fun e => (j e : ℝ) := by
    funext e
    rw [show G.current q e = G.current p e from G.current_add_const p (-p b) e]
    exact congrFun hp e
  have hq : ClearsDenominators 1 q :=
    (G.clearsDenominators_grounded_iff 1 q b (by simp [q]) hr).mpr
      (fun e => ⟨j e,by simp [hc]⟩)
  obtain ⟨z,hz⟩ := (clearsDenominators_iff_exists_vector 1 q).mp hq
  have hqz (v : V) : q v = (z v : ℝ) := by simpa using hz v
  refine ⟨z,?_⟩
  change (G.incidence ℤ)ᵀ *ᵥ z = j
  funext e
  rw [G.transpose_incidence_mulVec]
  have hh := congrFun hc e
  change q (G.tail e) - q (G.head e) = (j e : ℝ) at hh
  simp only [hqz] at hh
  exact_mod_cast hh

theorem Network.IsIncidenceDual.intCutLattice_eq_intCycleLattice
    [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D) :
    D.intCutLattice = G.intCycleLattice := by
  apply le_antisymm
  · rintro j ⟨u,rfl⟩
    change G.incidence ℤ *ᵥ ((D.incidence ℤ)ᵀ *ᵥ u) = 0
    have hh : G.incidence ℤ * (D.incidence ℤ)ᵀ = 0 := h.1
    rw [Matrix.mulVec_mulVec, hh, Matrix.zero_mulVec]
  · intro j hj
    have hz : G.incidence ℤ *ᵥ j = 0 := hj
    have hreal : (fun e => (j e : ℝ)) ∈ G.cycleSpace ℝ := by
      change G.incidence ℝ *ᵥ (fun e => (j e : ℝ)) = 0
      funext v
      have hh := congrArg (fun x : ℤ => (x : ℝ)) (congrFun hz v)
      have hmap (e : E) : ((G.incidence ℤ v e : ℤ) : ℝ) = G.incidence ℝ v e :=
        G.incidence_map (Int.castRingHom ℝ) v e
      simpa only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,
        hmap,Pi.zero_apply,Int.cast_zero] using hh
    rw [← h.cutSpace_eq_cycleSpace ℝ] at hreal
    let b : U := Classical.choice h.2.2.1.nonempty
    exact D.intCutLattice_of_realCut b
      (fun v => (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b)) j hreal

theorem Network.IsIncidenceDual.intCycleLattice_eq_intCutLattice
    [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D) :
    D.intCycleLattice = G.intCutLattice :=
  h.symm.intCutLattice_eq_intCycleLattice.symm

end Theorie.Reseaux

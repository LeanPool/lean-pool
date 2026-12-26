/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.IntegerIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RestrictedNetworks

/-! # Surjectivity of grounded integer incidence and its two lattices -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
/-- An undirected path carries an integral flow with one source and one sink. -/
theorem Network.incidence_image_source_difference (G : Network V E) {a b : V}
    (hr : G.Reaches a b) :
    ∃ j : E → ℤ, G.incidence ℤ *ᵥ j =
      fun v => (if a = v then (1 : ℤ) else 0) - (if b = v then 1 else 0) := by
  classical
  have hcol (e : E) : G.incidence ℤ *ᵥ Pi.single e 1 =
      fun v => (if G.tail e = v then (1 : ℤ) else 0) -
        (if G.head e = v then 1 else 0) := by
    calc
      _ = (G.incidence ℤ).col e := Matrix.mulVec_single_one _ _
      _ = _ := by
        funext v
        by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
          simp [Matrix.col, Network.incidence, ht, hh]
  change Relation.ReflTransGen G.Adj a b at hr
  refine hr.head_induction_on ⟨0,by funext v; simp⟩ ?_
  intro x y hxy _ ih
  obtain ⟨j,hj⟩ := ih
  change G.Step x y ∨ G.Step y x at hxy
  rcases hxy with ⟨e,ht,hh⟩ | ⟨e,ht,hh⟩
  · refine ⟨Pi.single e 1 + j,?_⟩
    rw [Matrix.mulVec_add,hcol,hj,ht,hh]
    funext v
    change ((if x = v then (1 : ℤ) else 0) - (if y = v then 1 else 0)) +
      ((if y = v then 1 else 0) - (if b = v then 1 else 0)) = _
    abel
  · refine ⟨j - Pi.single e 1,?_⟩
    rw [Matrix.mulVec_sub,hj,hcol,ht,hh]
    funext v
    change ((if y = v then (1 : ℤ) else 0) - (if b = v then 1 else 0)) -
      ((if y = v then 1 else 0) - (if x = v then 1 else 0)) = _
    abel

omit [DecidableEq V] [Fintype V] in
theorem Network.reducedIncidence_surjective [Finite V] (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Function.Surjective (G.reducedIncidence {b} ℤ).mulVecLin := by
  classical
  let := Fintype.ofFinite V
  let I := {v : V // v ∉ ({b} : Finset V)}
  let f := (G.reducedIncidence {b} ℤ).mulVecLin
  have h (v : I) : ∃ j : E → ℤ, f j = Pi.single v 1 := by
    obtain ⟨j,hj⟩ := G.incidence_image_source_difference (hr v.val)
    refine ⟨j,?_⟩
    funext w
    have hw : w.val ≠ b := by simpa using w.property
    change (G.incidence ℤ *ᵥ j) w.val = (Pi.single v (1 : ℤ) : I → ℤ) w
    simp only [hj,ite_eq_right hw.symm,sub_zero]
    by_cases h : v = w
    · subst w
      simp
    · have h' : v.val ≠ w.val := fun he => h (Subtype.ext he)
      rw [ite_eq_right h']
      symm
      simp [Ne.symm h]
  choose j hj using h
  intro x
  refine ⟨∑ v : I, x v • j v,?_⟩
  change f (∑ v : I, x v • j v) = x
  simp only [map_sum,map_smul,hj]
  funext w
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

omit [DecidableEq V] in
theorem Network.sum_incidence_mulVec_int (G : Network V E) (j : E → ℤ) :
    ∑ v : V, (G.incidence ℤ *ᵥ j) v = 0 := by
  calc
    _ = ∑ e : E, ∑ v : V, G.incidence ℤ v e * j e := by
      simp only [Matrix.mulVec,dotProduct]
      exact Finset.sum_comm
    _ = 0 := by simp [← Finset.sum_mul,G.incidence_column_sum]

omit [DecidableEq V] [Fintype V] in
theorem Network.reducedIncidence_ker_eq_intCycleLattice [Finite V] (G : Network V E) (b : V) :
    LinearMap.ker (G.reducedIncidence {b} ℤ).mulVecLin = G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  ext j
  constructor
  · intro h
    change G.reducedIncidence {b} ℤ *ᵥ j = 0 at h
    have hz (v : V) (hv : v ≠ b) : (G.incidence ℤ *ᵥ j) v = 0 := by
      exact congrFun h ⟨v,by simpa using hv⟩
    have hs := G.sum_incidence_mulVec_int j
    rw [Finset.sum_eq_single b (fun v _ hv => hz v hv) (by simp)] at hs
    change G.incidence ℤ *ᵥ j = 0
    funext v
    by_cases hv : v = b
    · subst v
      exact hs
    · exact hz v hv
  · intro h
    change G.incidence ℤ *ᵥ j = 0 at h
    change G.reducedIncidence {b} ℤ *ᵥ j = 0
    funext v
    exact congrFun h v.val

omit [Fintype E] in
theorem Network.transpose_reducedIncidence_mulVec (G : Network V E) (b : V)
    (z : {v : V // v ∉ ({b} : Finset V)} → ℤ) :
    ((G.reducedIncidence {b} ℤ)ᵀ *ᵥ z) =
      (G.incidence ℤ)ᵀ *ᵥ zeroExtend {b} z := by
  funext e
  change (∑ j : {v : V // v ∉ ({b} : Finset V)}, G.incidence ℤ j.val e * z j) =
    ∑ j : V, G.incidence ℤ j e * zeroExtend {b} z j
  let f : V → ℤ := fun j => G.incidence ℤ j e * zeroExtend {b} z j
  calc
    _ = ∑ j : {v : V // v ∉ ({b} : Finset V)}, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f,zeroExtend_interior]
    _ = ∑ j ∈ (Finset.univ : Finset V).filter (fun j => j ∉ ({b} : Finset V)), f j := by
      exact (Finset.sum_subtype _ (fun j => by simp) f).symm
    _ = ∑ j : V, f j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ ({b} : Finset V)
      · simp [hj,f,zeroExtend_boundary {b} z hj]
      · simp [hj]
    _ = _ := rfl

omit [Fintype E] in
theorem Network.reducedIncidence_transpose_range_eq_intCutLattice (G : Network V E)
    (b : V) : LinearMap.range ((G.reducedIncidence {b} ℤ)ᵀ).mulVecLin = G.intCutLattice := by
  ext j
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨zeroExtend {b} z,(G.transpose_reducedIncidence_mulVec b z).symm⟩
  · rintro ⟨u,rfl⟩
    let z : {v : V // v ∉ ({b} : Finset V)} → ℤ := fun v => u v.val - u b
    have he : zeroExtend {b} z = fun v => u v - u b := by
      funext v
      by_cases hv : v ∈ ({b} : Finset V)
      · have hb : v = b := by simpa using hv
        subst v
        rw [zeroExtend_boundary _ _ hv,sub_self]
      · exact zeroExtend_interior {b} z ⟨v,hv⟩
    refine ⟨z,?_⟩
    change (G.reducedIncidence {b} ℤ)ᵀ *ᵥ z = (G.incidence ℤ)ᵀ *ᵥ u
    rw [G.transpose_reducedIncidence_mulVec,he]
    funext e
    rw [G.transpose_incidence_mulVec,G.transpose_incidence_mulVec]
    ring

end Theorie.Reseaux

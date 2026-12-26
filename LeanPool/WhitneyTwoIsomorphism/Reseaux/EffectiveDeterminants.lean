/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.BlockResponse
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DeterminantDirichlet

/-! # Reduced determinants and effective resistance

Separate a free boundary vertex from the interior of a principal minor,
then apply the scalar block elimination identity to a unit potential.
No nonsingularity is needed for the multiplicative identity itself.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Split one vertex out of the complement of a finite boundary. -/
def splitOffBoundaryVertex [DecidableEq V] (B : Finset V) (a : V)
    (ha : a ∉ B) : Unit ⊕ {v : V // v ∉ insert a B} ≃ {v : V // v ∉ B} where
  toFun := fun s => match s with
    | .inl _ => ⟨a, ha⟩
    | .inr i => ⟨i.val, fun h => i.property (Finset.mem_insert_of_mem h)⟩
  invFun := fun i => if h : i.val = a then .inl () else .inr ⟨i.val, by
    simp [h, i.property]⟩
  left_inv := by
    intro s
    cases s with
    | inl t => cases t; simp
    | inr i =>
      have hi : i.val ≠ a := fun h => i.property (by simp [h])
      simp [hi]
  right_inv := by
    intro i
    apply Subtype.ext
    by_cases h : i.val = a <;> simp [h]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- A normalized harmonic potential gives the scalar response determinant
    identity, without any reachability or nonsingularity assumption. -/
theorem Network.reducedDet_singleton_eq_of_unitPotential (G : Network V E)
    (a b : V) (hne : a ≠ b) (u : V → ℝ) (hu : G.IsUnitPotential a b u) :
    (G.reducedLaplacian {b} ℝ).det =
      (G.reducedLaplacian {a, b} ℝ).det * G.divergence u a := by
  let I := {v : V // v ∉ ({a, b} : Finset V)}
  let J := {v : V // v ∉ ({b} : Finset V)}
  have ha : a ∉ ({b} : Finset V) := by simpa using hne
  let e : Unit ⊕ I ≃ J := splitOffBoundaryVertex {b} a ha
  let L := G.laplacian ℝ
  let A : Matrix Unit Unit ℝ := Matrix.of (fun _ _ => L a a)
  let B : Matrix Unit I ℝ := Matrix.of (fun _ i => L a i.val)
  let C : Matrix I Unit ℝ := Matrix.of (fun i _ => L i.val a)
  let D : Matrix I I ℝ := G.reducedLaplacian {a, b} ℝ
  let x : I → ℝ := fun i => u i.val
  let z : J → ℝ := fun i => u i.val
  have hz : zeroExtend ({b} : Finset V) z = u := by
    funext v
    by_cases hv : v ∈ ({b} : Finset V)
    · have hvb : v = b := by simpa using hv
      rw [zeroExtend_boundary {b} z hv, hvb, hu.2.1]
    · exact zeroExtend_interior {b} z ⟨v, hv⟩
  have hrow (r : J) : L r.val a + (∑ i : I, L r.val i.val * x i) =
      G.divergence u r.val := by
    let f : J → ℝ := fun s => L r.val s.val * z s
    calc
      L r.val a + (∑ i : I, L r.val i.val * x i) =
          ∑ s : Unit ⊕ I, f (e s) := by
        rw [Fintype.sum_sum_type]
        change L r.val a + (∑ i : I, L r.val i.val * u i.val) =
          (∑ _ : Unit, L r.val a * u a) + ∑ i : I, L r.val i.val * u i.val
        simp [hu.1]
      _ = ∑ s : J, f s := Equiv.sum_comp e f
      _ = (G.reducedLaplacian {b} ℝ *ᵥ z) r := rfl
      _ = G.divergence u r.val := by
        rw [G.reducedLaplacian_mulVec {b} z r, hz, G.laplacian_mulVec_divergence]
  have hblocks : (G.reducedLaplacian {b} ℝ).submatrix e e =
      Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hdet : (Matrix.fromBlocks A B C D).det = (G.reducedLaplacian {b} ℝ).det := by
    rw [← hblocks]
    exact Matrix.det_submatrix_equiv_self e _
  have hinner (i : I) : C i () + (D *ᵥ x) i = 0 := by
    have hi : i.val ≠ a ∧ i.val ≠ b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using i.property
    calc
      C i () + (D *ᵥ x) i = G.divergence u i.val := hrow (e (Sum.inr i))
      _ = 0 := hu.2.2 i.val hi.1 hi.2
  have hresponse : A () () + (B *ᵥ x) () = G.divergence u a := hrow (e (Sum.inl ()))
  calc
    (G.reducedLaplacian {b} ℝ).det = (Matrix.fromBlocks A B C D).det := hdet.symm
    _ = D.det * (A () () + (B *ᵥ x) ()) :=
      det_fromBlocks_unit_eq_of_interior_solution A B C D x hinner
    _ = (G.reducedLaplacian {a, b} ℝ).det * G.divergence u a := by
      rw [hresponse]

/-- Determinant identity for the chosen normalized potential. -/
theorem Network.reducedDet_singleton_eq_conductance_mul (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    (G.reducedLaplacian {b} ℝ).det =
      (G.reducedLaplacian {a, b} ℝ).det * G.effectiveConductance a b hne hr :=
  G.reducedDet_singleton_eq_of_unitPotential a b hne _ (G.unitPotential_spec a b hne hr)

/-- Conductance is the quotient of the one-pole and two-pole minors. -/
theorem Network.effectiveConductance_eq_det_div (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hr =
      (G.reducedLaplacian {b} ℝ).det / (G.reducedLaplacian {a, b} ℝ).det := by
  have hd : (G.reducedLaplacian {a, b} ℝ).det ≠ 0 := by
    apply G.reducedLaplacian_det_ne_zero
    intro v
    rcases hr v with hv | hv
    · exact ⟨a, by simp, hv⟩
    · exact ⟨b, by simp, hv⟩
  apply (eq_div_iff hd).2
  rw [mul_comm]
  exact (G.reducedDet_singleton_eq_conductance_mul a b hne hr).symm

/-- Resistance is the reciprocal determinant quotient for connected poles. -/
theorem Network.effectiveResistance_eq_det_div (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    G.effectiveResistance a b hne hr hab =
      (G.reducedLaplacian {a, b} ℝ).det / (G.reducedLaplacian {b} ℝ).det := by
  unfold Network.effectiveResistance
  rw [G.effectiveConductance_eq_det_div a b hne hr, inv_div]

/-- The real reduced determinant is the image of its integer version. -/
theorem Network.cast_reducedLaplacian_det (G : Network V E) (B : Finset V) :
    ((G.reducedLaplacian B ℤ).det : ℝ) = (G.reducedLaplacian B ℝ).det := by
  have hm := (Int.castRingHom ℝ).map_det (G.reducedLaplacian B ℤ)
  change ((G.reducedLaplacian B ℤ).det : ℝ) =
    ((G.reducedLaplacian B ℤ).map (Int.castRingHom ℝ)).det at hm
  rw [G.reducedLaplacian_map B] at hm
  exact hm

/-- Conductance in terms of integer determinants, with real division. -/
theorem Network.effectiveConductance_eq_int_det_div (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hr =
      ((G.reducedLaplacian {b} ℤ).det : ℝ) / ((G.reducedLaplacian {a, b} ℤ).det : ℝ) := by
  rw [G.cast_reducedLaplacian_det, G.cast_reducedLaplacian_det, G.effectiveConductance_eq_det_div]

/-- Resistance in terms of integer determinants, with real division. -/
theorem Network.effectiveResistance_eq_int_det_div (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    G.effectiveResistance a b hne hr hab =
      ((G.reducedLaplacian {a, b} ℤ).det : ℝ) / ((G.reducedLaplacian {b} ℤ).det : ℝ) := by
  rw [G.cast_reducedLaplacian_det, G.cast_reducedLaplacian_det, G.effectiveResistance_eq_det_div]

end Theorie.Reseaux

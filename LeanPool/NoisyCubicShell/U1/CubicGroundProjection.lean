/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel

public import LeanPool.NoisyCubicShell.U1.CubicTorusGround

/-! # Cubic Ground Projection -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- The actual linear kernel of the two finite torus constraints. -/
def torusGroundSpace (N : ℕ) : Submodule F₂ (TorusSite N → F₂)
    where
  carrier := {g | torusGroundChecks N g}
  zero_mem' := by simp [torusGroundChecks]
  add_mem' := by
    intro a b ha hb t
    have h₁ := (ha t).1
    have h₂ := (ha t).2
    have h₃ := (hb t).1
    have h₄ := (hb t).2
    constructor <;> simp only [Pi.add_apply]
    · linear_combination h₁ + h₃
    · linear_combination h₂ + h₄
  smul_mem' := by
    intro c a ha t
    have h₁ := (ha t).1
    have h₂ := (ha t).2
    constructor <;> simp only [Pi.smul_apply, smul_eq_mul]
    · linear_combination c * h₁
    · linear_combination c * h₂

/-- Observe the original kernel on an arbitrary finite set of lattice sites. -/
def torusGroundRead (N : ℕ) (O : Finset Site) : torusGroundSpace N →ₗ[F₂] (↥O → F₂)
    where
  toFun q i := q.val (torusProject N i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite field span and the corresponding finite restrictions of binary Haar characters. -/
def haarGroundRead (O : Finset Site) :
    Module.Dual F₂ (labSpan (fun i : ↥O => siteM i.val) 1) →ₗ[F₂] (↥O → F₂)
    where
  toFun q i := q (labelV (fun j : ↥O => siteM j.val) 1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every linear binary functional on a finite product is exactly a subset parity. -/
theorem binary_dual_is_parity {I : Type*} [Finite I]
    (f : Module.Dual F₂ (I → F₂)) : ∃ S : Finset I, ∀ x, f x = ∑ i ∈ S, x i := by
  classical
  let := Fintype.ofFinite I
  let e (i : I) : I → F₂ := Pi.single i 1
  let S := univ.filter (fun i => f (e i) = 1)
  refine ⟨S, ?_⟩
  intro x
  have he : x = ∑ i, x i • e i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single j]
    · simp [e]
    · intro i _ hn
      simp [e, Pi.single_eq_of_ne (Ne.symm hn)]
    · simp
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, S, sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ d : F₂, d = 0 ∨ d = 1 by decide) (f (e i)) with h | h <;> simp [h]

/-- Two subspaces of a finite binary product are equal if they admit the same subset
parity constraints. This is dual annihilator injectivity, not an assumption about coefficients.
-/
theorem binary_subspace_eq_of_parities {I : Type*} [Finite I]
    (U V : Submodule F₂ (I → F₂))
    (h : ∀ S : Finset I, (∀ x ∈ U, (∑ i ∈ S, x i) = 0) ↔ (∀ x ∈ V, (∑ i ∈ S, x i) = 0)) :
    U = V := by
  let := Fintype.ofFinite I
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  obtain ⟨S, hS⟩ := binary_dual_is_parity f
  simpa only [Submodule.mem_dualAnnihilator, hS] using h S

/-- The Haar restriction annihilates exactly the zero native-label parities. -/
theorem haarGroundRead_parity (O : Finset Site) (S : Finset ↥O) :
    (∀ x ∈ LinearMap.range (haarGroundRead O), (∑ i ∈ S, x i) = 0) ↔
      (∑ i ∈ S, siteM i.val) = 0 :=
  by
  let v := fun i : ↥O => siteM i.val
  let a : labSpan v 1 := ∑ i ∈ S, labelV v 1 i
  have he : a.val = ∑ i ∈ S, v i := Submodule.coe_sum _ _ S
  have hval (ℓ : Module.Dual F₂ (labSpan v 1)) : (∑ i ∈ S, (haarGroundRead O ℓ) i) = ℓ a :=
    by
    rw [map_sum]
    rfl
  constructor
  · intro hs
    by_contra hn
    have ha : a ≠ 0 := fun hz => hn (by rw [← he, hz]; rfl)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F₂ ha
    have hzero := hs (haarGroundRead O ℓ) (LinearMap.mem_range_self _ _)
    rw [hval, hℓ] at hzero
    exact one_ne_zero hzero
  · intro hs x hx
    obtain ⟨ℓ, rfl⟩ := LinearMap.mem_range.mp hx
    have ha : a = 0 := Subtype.ext (by rw [he, hs]; rfl)
    rw [hval, ha, map_zero]

/-- The image of the exact finite torus ground kernel equals the finite Haar image;
this matches the actual scientific labels on every simultaneously observed site. -/
theorem torus_ground_projection_eq (O : Finset Site) (j : ℕ) (hj : j ≠ 0)
    (hLarge : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ j) :
    LinearMap.range (torusGroundRead (2 ^ j - 1) O) = LinearMap.range (haarGroundRead O) :=
  by
  apply binary_subspace_eq_of_parities
  intro S
  let T : Finset Site := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT : T ⊆ O := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
    exact i.property
  rw [haarGroundRead_parity]
  have hf := torus_ground_fixed_observation O j hj hLarge T hT
  change (∀ x ∈ LinearMap.range (torusGroundRead (2 ^ j - 1) O), (∑ i ∈ S, x i) = 0) ↔ _
  simp only [T, sum_map, Function.Embedding.coeFn_mk] at hf
  rw [← hf]
  constructor
  · intro h q hq
    exact h (torusGroundRead _ O ⟨q, hq⟩) (LinearMap.mem_range_self _ _)
  · intro h x hx
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hx
    exact h q.val q.property

end
end U1.Chi

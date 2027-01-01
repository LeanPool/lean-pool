/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegralLatticeMetric

/-! # Integral Lattice Orthogonality -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie

open scoped BigOperators Matrix

section OrthogonalDecomposition

variable {E : Type*} [Fintype E]

/-- Two sublattices are orthogonal when their vectors pair to zero. -/
def LatticeOrthogonal (A B : Submodule ℤ (E → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, dotProduct x y = 0

/-- The lattice admits two nontrivial orthogonal factors spanning it. -/
def IsOrthogonallyDecomposable (L : Submodule ℤ (E → ℤ)) : Prop :=
  ∃ A B : Submodule ℤ (E → ℤ),
    A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = L ∧ LatticeOrthogonal A B

/-- The lattice has no decomposition into two nontrivial orthogonal factors. -/
def IsOrthogonallyIndecomposable (L : Submodule ℤ (E → ℤ)) : Prop :=
  ¬ IsOrthogonallyDecomposable L

theorem latticeOrthogonal_symm {A B : Submodule ℤ (E → ℤ)}
    (h : LatticeOrthogonal A B) : LatticeOrthogonal B A := by
  intro x hx y hy
  rw [dotProduct_comm]
  exact h y hy x hx

theorem latticeOrthogonal_disjoint {A B : Submodule ℤ (E → ℤ)}
    (h : LatticeOrthogonal A B) : Disjoint A B := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hz : quadraticNorm x = 0 := h x hx.1 x hx.2
  have he : x = 0 := by
    by_contra hn
    have hpR := integralEmbedding_inner_self_pos x hn
    rw [integralEmbedding_inner] at hpR
    have hp : 0 < quadraticNorm x := by exact_mod_cast hpR
    omega
  simp [he]

theorem F1_orthogonalDecomposition_iff (L : Submodule ℤ (E → ℤ)) :
    IsOrthogonallyDecomposable L ↔
      ∃ A B : Submodule ℤ (E → ℤ),
        A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = L ∧ Disjoint A B ∧
          LatticeOrthogonal A B := by
  constructor
  · rintro ⟨A, B, hA, hB, hL, ho⟩
    exact ⟨A, B, hA, hB, hL, latticeOrthogonal_disjoint ho, ho⟩
  · rintro ⟨A, B, hA, hB, hL, _, ho⟩
    exact ⟨A, B, hA, hB, hL, ho⟩

theorem zeroLattice_indecomposable :
    IsOrthogonallyIndecomposable (⊥ : Submodule ℤ (E → ℤ)) := by
  rintro ⟨A, B, hA, _, hL, _⟩
  apply hA
  apply le_antisymm _ bot_le
  calc
    A ≤ A ⊔ B := le_sup_left
    _ = ⊥ := hL

/-- A genuine indecomposable factor is nonzero and admits no nontrivial orthogonal splitting. -/
theorem nonzero_indecomposable_iff (L : Submodule ℤ (E → ℤ)) :
    (L ≠ ⊥ ∧ IsOrthogonallyIndecomposable L) ↔
      L ≠ ⊥ ∧ ∀ A B : Submodule ℤ (E → ℤ),
        A ⊔ B = L → LatticeOrthogonal A B → A = ⊥ ∨ B = ⊥ := by
  classical
  constructor
  · rintro ⟨hL, hi⟩
    refine ⟨hL, ?_⟩
    intro A B hs ho
    by_contra hn
    exact hi ⟨A, B, fun ha => hn (Or.inl ha), fun hb => hn (Or.inr hb), hs, ho⟩
  · rintro ⟨hL, hi⟩
    refine ⟨hL, ?_⟩
    rintro ⟨A, B, ha, hb, hs, ho⟩
    exact (hi A B hs ho).elim ha hb

end OrthogonalDecomposition
section ElementaryOrthogonality

variable {E : Type*} [Fintype E]

omit [Fintype E] in private theorem unit_sum_coordinate_mul_nonpos (x y : E → ℤ)
    (h : UnitCoefficients (x + y)) (e : E) :
    x e * y e ≤ 0 := by
  have he := h e
  change x e + y e = -1 ∨ x e + y e = 0 ∨ x e + y e = 1 at he
  by_contra hn
  have hp : 0 < x e * y e := lt_of_not_ge hn
  rcases (mul_pos_iff.mp hp) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

private theorem unit_sum_orthogonal_coordinate_mul_zero (x y : E → ℤ)
    (h : UnitCoefficients (x + y)) (ho : dotProduct x y = 0) :
    ∀ e, x e * y e = 0 := by
  classical
  intro e
  have hn := unit_sum_coordinate_mul_nonpos x y h
  have hs : (∑ f : E, x f * y f) = 0 := ho
  have he : x e * y e ≤ 0 := hn e
  have hr : (∑ f ∈ Finset.univ.erase e, x f * y f) ≤ 0 :=
    Finset.sum_nonpos (fun f _ => hn f)
  have hd := Finset.sum_erase_add (s := (Finset.univ : Finset E))
    (fun f => x f * y f) (Finset.mem_univ e)
  rw [hs] at hd
  omega

theorem unit_sum_orthogonal_disjoint_support (x y : E → ℤ)
    (h : UnitCoefficients (x + y)) (ho : dotProduct x y = 0) :
    Disjoint (integralSupport x) (integralSupport y) := by
  classical
  rw [Finset.disjoint_left]
  intro e hx hy
  have hz := unit_sum_orthogonal_coordinate_mul_zero x y h ho e
  rcases mul_eq_zero.mp hz with hz | hz
  · exact (mem_integralSupport x e).mp hx hz
  · exact (mem_integralSupport y e).mp hy hz

end ElementaryOrthogonality
section ElementaryIndecomposability

variable {E : Type*} [Fintype E]

/-- The vector has no decomposition into nonzero orthogonal lattice summands. -/
def IsOrthogonallyIndecomposableVector (L : Submodule ℤ (E → ℤ))
    (u : E → ℤ) : Prop :=
  u ∈ L ∧ u ≠ 0 ∧
    ∀ x y : E → ℤ, x ∈ L → y ∈ L → x + y = u →
      dotProduct x y = 0 → x = 0 ∨ y = 0

theorem unit_minimalSupport_indecomposable (L : Submodule ℤ (E → ℤ))
    (u : E → ℤ) (hu : u ∈ L) (hn : u ≠ 0) (hc : UnitCoefficients u)
    (hm : ∀ x : E → ℤ, x ∈ L → x ≠ 0 →
      (∀ e, x e ≠ 0 → u e ≠ 0) → (∀ e, u e ≠ 0 → x e ≠ 0)) :
    IsOrthogonallyIndecomposableVector L u := by
  refine ⟨hu, hn, ?_⟩
  intro x y hx hy he ho
  have hc2 : UnitCoefficients (x + y) := he.symm ▸ hc
  have hz := unit_sum_orthogonal_coordinate_mul_zero x y hc2 ho
  by_cases hxn : x = 0
  · exact Or.inl hxn
  right
  have hsub : ∀ e, x e ≠ 0 → u e ≠ 0 := by
    intro e hxe
    have hye := (mul_eq_zero.mp (hz e)).resolve_left hxe
    have hh := congrFun he e
    change x e + y e = u e at hh
    simpa [hye, ← hh] using hxe
  have hfull := hm x hx hxn hsub
  funext e
  change y e = 0
  by_contra hye
  have hxe := (mul_eq_zero.mp (hz e)).resolve_right hye
  have hh := congrFun he e
  change x e + y e = u e at hh
  have hue : u e ≠ 0 := by simpa [hxe, ← hh] using hye
  exact hfull e hue hxe

end ElementaryIndecomposability
section FactorMembership

variable {E : Type*} [Fintype E]

theorem indecomposableVector_mem_factor
    (L A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = L) (ho : LatticeOrthogonal A B)
    (u : E → ℤ) (hu : IsOrthogonallyIndecomposableVector L u) :
    u ∈ A ∨ u ∈ B := by
  have hm : u ∈ A ⊔ B := hL.symm ▸ hu.1
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
  have hxL : x ∈ L := hL ▸ ((le_sup_left : A ≤ A ⊔ B) hx)
  have hyL : y ∈ L := hL ▸ ((le_sup_right : B ≤ A ⊔ B) hy)
  rcases hu.2.2 x y hxL hyL he (ho x hx y hy) with hz | hz
  · right
    rw [hz, zero_add] at he
    exact he ▸ hy
  · left
    rw [hz, add_zero] at he
    exact he ▸ hx

theorem nonorthogonal_vectors_same_factor
    (A B : Submodule ℤ (E → ℤ)) (ho : LatticeOrthogonal A B)
    (x y : E → ℤ) (hx : x ∈ A ∨ x ∈ B) (hy : y ∈ A ∨ y ∈ B)
    (hn : dotProduct x y ≠ 0) :
    (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exact False.elim (hn (ho x hx y hy))
  · exact False.elim (hn (latticeOrthogonal_symm ho x hx y hy))
  · exact Or.inr ⟨hx, hy⟩

end FactorMembership
section SupportedFactors

variable {E : Type*} [Fintype E]

/-- The sublattice of vectors that vanish outside a given set of coordinates. -/
def supportedFactor (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    Submodule ℤ (E → ℤ) :=
  L ⊓ Submodule.pi Sᶜ (fun _ => (⊥ : Submodule ℤ ℤ))

omit [Fintype E] in theorem mem_supportedFactor
    (L : Submodule ℤ (E → ℤ)) (S : Set E) (x : E → ℤ) :
    x ∈ supportedFactor L S ↔ x ∈ L ∧ ∀ e ∉ S, x e = 0 := by
  simp [supportedFactor, Submodule.mem_pi]

omit [Fintype E] in theorem supportedFactor_le
    (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    supportedFactor L S ≤ L := fun _ hx => hx.1

theorem supportedFactors_orthogonal (L : Submodule ℤ (E → ℤ))
    (S T : Set E) (hST : Disjoint S T) :
    LatticeOrthogonal (supportedFactor L S) (supportedFactor L T) := by
  classical
  intro x hx y hy
  change (∑ e, x e * y e) = 0
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ S
  · have hn : e ∉ T := fun ht => Set.disjoint_left.mp hST he ht
    rw [hy.2 e hn, mul_zero]
  · rw [hx.2 e he, zero_mul]

theorem supportedFactors_compl_orthogonal
    (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    LatticeOrthogonal (supportedFactor L S) (supportedFactor L Sᶜ) := by
  apply supportedFactors_orthogonal
  exact disjoint_compl_right

end SupportedFactors
section ConformalFactors
variable {E : Type*}

theorem conformal_zero (z : E → ℤ) : Conformal 0 z := by
  intro e
  simp

theorem conformal_add {x y z : E → ℤ}
    (hx : Conformal x z) (hy : Conformal y z) :
    Conformal (x + y) z := by
  intro e
  obtain ⟨hxpos, hxneg⟩ := hx e
  obtain ⟨hypos, hyneg⟩ := hy e
  change (0 < x e + y e → 0 < z e) ∧ (x e + y e < 0 → z e < 0)
  constructor
  · intro h
    by_cases hxe : 0 < x e
    · exact hxpos hxe
    · exact hypos (by omega)
  · intro h
    by_cases hxe : x e < 0
    · exact hxneg hxe
    · exact hyneg (by omega)

theorem conformal_list_sum_split (A B : Submodule ℤ (E → ℤ))
    (z : E → ℤ) (ys : List (E → ℤ))
    (hs : ∀ u ∈ ys, (u ∈ A ∨ u ∈ B) ∧ Conformal u z) :
    ∃ a b : E → ℤ, a ∈ A ∧ b ∈ B ∧ a + b = ys.sum ∧
      Conformal a z ∧ Conformal b z := by
  induction ys with
  | nil =>
    exact ⟨0, 0, A.zero_mem, B.zero_mem, by simp, conformal_zero z, conformal_zero z⟩
  | cons u us ih =>
    obtain ⟨a, b, ha, hb, hab, hca, hcb⟩ := ih (fun v hv => hs v (List.mem_cons_of_mem u hv))
    obtain ⟨hu, hcu⟩ := hs u (by simp)
    rcases hu with hu | hu
    · refine ⟨u + a, b, A.add_mem hu ha, hb, ?_, conformal_add hcu hca, hcb⟩
      rw [add_assoc, hab, List.sum_cons]
    · refine ⟨a, u + b, ha, B.add_mem hu hb, ?_, hca, conformal_add hcu hcb⟩
      rw [List.sum_cons, ← hab]
      abel

end ConformalFactors

section CoordinateProjection

variable {E : Type*}

/-- A vector with coordinates outside the specified set replaced by zero. -/
noncomputable def restrictVector (S : Set E) (x : E → ℤ) : E → ℤ :=
  S.indicator x

theorem restrictVector_add (S : Set E) (x y : E → ℤ) :
    restrictVector S (x + y) = restrictVector S x + restrictVector S y :=
  Set.indicator_add S x y

theorem restrictVector_add_compl (S : Set E) (x : E → ℤ) :
    restrictVector S x + restrictVector Sᶜ x = x := by
  classical
  funext e
  by_cases he : e ∈ S <;> simp [restrictVector, Set.indicator, he]

variable [Fintype E]

theorem restrictVector_dot_swap (S : Set E) (x y : E → ℤ) :
    dotProduct (restrictVector S x) y = dotProduct x (restrictVector S y) := by
  classical
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ S <;> simp [restrictVector, Set.indicator, he]

end CoordinateProjection

section StableProjectionDecomposition
variable {E : Type*} [Fintype E]

omit [Fintype E] in
theorem supportedFactors_sup_of_stable (L : Submodule ℤ (E → ℤ))
    (S : Set E) (hs : ∀ x ∈ L, restrictVector S x ∈ L) :
    supportedFactor L S ⊔ supportedFactor L Sᶜ = L := by
  classical
  apply le_antisymm (sup_le (supportedFactor_le L S) (supportedFactor_le L Sᶜ))
  intro x hx
  have he := restrictVector_add_compl S x
  have hc : restrictVector Sᶜ x = x - restrictVector S x := by
    funext e
    by_cases h : e ∈ S <;> simp [restrictVector, Set.indicator, h]
  apply Submodule.mem_sup.mpr
  refine ⟨restrictVector S x, ?_, restrictVector Sᶜ x, ?_, he⟩
  · apply (mem_supportedFactor L S _).mpr
    exact ⟨hs x hx, fun e hn => by simp [restrictVector, Set.indicator, hn]⟩
  · apply (mem_supportedFactor L Sᶜ _).mpr
    refine ⟨?_, fun e hn => by simp [restrictVector, Set.indicator, hn]⟩
    rw [hc]
    exact L.sub_mem hx (hs x hx)

end StableProjectionDecomposition

end Theorie

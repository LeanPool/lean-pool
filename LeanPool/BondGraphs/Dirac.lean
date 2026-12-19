/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Constant Dirac structures

Let `E` be a real inner product space, the space of *flows*. Its dual, the space of *efforts*,
is identified with `E` through the inner product, so that a pair `x = (f, e) : E × E` carries the
*power* `⟪f, e⟫` (`power`). The *power pairing* on `E × E` is the symmetric bilinear form

  `⟪(f, e), (f', e')⟫₊ = ⟪f, e'⟫ + ⟪f', e⟫` (`pairing`),

whose quadratic form is twice the power. A subspace `D` of `E × E` is a (constant) *Dirac
structure* when it equals its orthogonal for the power pairing (`IsDirac`). This is the
linear-algebraic notion of Courant (1990), as used in port-Hamiltonian systems theory
(van der Schaft–Jeltsema, *Port-Hamiltonian Systems Theory: An Introductory Overview*, 2014,
§2.1): the interconnection structure of a physical network is a Dirac structure, and every
Dirac structure is power conserving.

## Main results

* `IsDirac.power_eq_zero`: every element of a Dirac structure carries zero power;
* `le_orth_iff_power_eq_zero`: a subspace is isotropic for the pairing exactly when power
  vanishes on it;
* `pairing_nondegenerate`, `orth_orth`, `finrank_orth`: the pairing is nondegenerate;
* `isDirac_iff_le_orth_and_finrank`: in finite dimension, `D` is Dirac exactly when it is
  isotropic and `dim D = dim E`;
* `IsDirac.eq_of_le`: a Dirac structure is maximal among isotropic subspaces;
* `orth_prod`, `isDirac_prod_iff`: `K × L` (flows in `K`, efforts in `L`) is Dirac exactly
  when `L = Kᗮ` (*Kirchhoff-type* Dirac structures);
* `isDirac_flowGraph_iff`, `isDirac_effortGraph_iff`: the graph of a linear map `J`, in either
  direction, is Dirac exactly when `J` is skew-adjoint.
-/

@[expose] public section

noncomputable section

namespace LeanPool.BondGraphs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Pairing

variable (E) in
/-- The power pairing `⟪(f, e), (f', e')⟫₊ = ⟪f, e'⟫ + ⟪f', e⟫` on flows and efforts. -/
def pairing : LinearMap.BilinForm ℝ (E × E) :=
  LinearMap.mk₂ ℝ (fun x y => inner ℝ x.1 y.2 + inner ℝ y.1 x.2)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul]
      ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul]
      ring)

/-- The power `⟪f, e⟫` carried by a flow–effort pair. -/
def power (x : E × E) : ℝ :=
  inner ℝ x.1 x.2

theorem pairing_apply (x y : E × E) :
    pairing E x y = inner ℝ x.1 y.2 + inner ℝ y.1 x.2 :=
  rfl

theorem pairing_comm (x y : E × E) : pairing E x y = pairing E y x := by
  rw [pairing_apply, pairing_apply]
  ring

/-- The quadratic form of the pairing is twice the power. -/
theorem pairing_self (x : E × E) : pairing E x x = 2 * power x := by
  rw [pairing_apply, power]
  ring

/-- Polarisation: the pairing is the bilinear form of the power. -/
theorem pairing_eq_power_add (x y : E × E) :
    pairing E x y = power (x + y) - power x - power y := by
  simp only [pairing_apply, power, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  ring

theorem power_zero : power (0 : E × E) = 0 := by
  simp [power]

theorem pairing_isRefl : (pairing E).IsRefl := fun x y h => by
  rw [pairing_comm]
  exact h

theorem pairing_separatingLeft : LinearMap.SeparatingLeft (pairing E) := by
  intro x hx
  have h1 := hx (0, x.1)
  have h2 := hx (x.2, 0)
  simp only [pairing_apply, inner_zero_left, inner_zero_right, add_zero, zero_add] at h1 h2
  exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

theorem pairing_separatingRight : LinearMap.SeparatingRight (pairing E) := by
  intro y hy
  have h1 := hy (0, y.1)
  have h2 := hy (y.2, 0)
  simp only [pairing_apply, inner_zero_left, inner_zero_right, add_zero, zero_add] at h1 h2
  exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

/-- The power pairing is nondegenerate. -/
theorem pairing_nondegenerate : (pairing E).Nondegenerate :=
  And.intro pairing_separatingLeft pairing_separatingRight

end Pairing

section Orthogonal

/-- The orthogonal of a subspace of `E × E` for the power pairing. -/
def orth (D : Submodule ℝ (E × E)) : Submodule ℝ (E × E) :=
  (pairing E).orthogonal D

theorem mem_orth {D : Submodule ℝ (E × E)} {y : E × E} :
    y ∈ orth D ↔ ∀ x ∈ D, pairing E x y = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

theorem orth_le_orth {D D' : Submodule ℝ (E × E)} (h : D ≤ D') : orth D' ≤ orth D :=
  LinearMap.BilinForm.orthogonal_le h

theorem le_orth_orth (D : Submodule ℝ (E × E)) : D ≤ orth (orth D) :=
  LinearMap.BilinForm.le_orthogonal_orthogonal pairing_isRefl

/-- A subspace is isotropic for the power pairing exactly when every element carries zero
power. -/
theorem le_orth_iff_power_eq_zero {D : Submodule ℝ (E × E)} :
    D ≤ orth D ↔ ∀ x ∈ D, power x = 0 := by
  constructor
  · intro h x hx
    have h0 := mem_orth.mp (h hx) x hx
    rw [pairing_self] at h0
    linarith
  · intro h y hy
    rw [mem_orth]
    intro x hx
    simp only [pairing_eq_power_add, h _ (D.add_mem hx hy), h x hx, h y hy, sub_zero]

variable [FiniteDimensional ℝ E]

theorem orth_orth (D : Submodule ℝ (E × E)) : orth (orth D) = D :=
  LinearMap.BilinForm.orthogonal_orthogonal pairing_nondegenerate pairing_isRefl D

theorem finrank_prod_self : Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E := by
  rw [Module.finrank_prod]
  ring

theorem finrank_orth (D : Submodule ℝ (E × E)) :
    Module.finrank ℝ (orth D) = 2 * Module.finrank ℝ E - Module.finrank ℝ D := by
  rw [← finrank_prod_self]
  exact LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate D

end Orthogonal

section Dirac

/-- A (constant) Dirac structure: a subspace of flows and efforts equal to its orthogonal for
the power pairing. -/
def IsDirac (D : Submodule ℝ (E × E)) : Prop :=
  orth D = D

theorem IsDirac.le_orth {D : Submodule ℝ (E × E)} (hD : IsDirac D) : D ≤ orth D :=
  ge_of_eq hD

theorem IsDirac.orth_le {D : Submodule ℝ (E × E)} (hD : IsDirac D) : orth D ≤ D :=
  le_of_eq hD

theorem isDirac_iff_le_and_le {D : Submodule ℝ (E × E)} :
    IsDirac D ↔ D ≤ orth D ∧ orth D ≤ D :=
  ⟨fun h => ⟨h.le_orth, h.orth_le⟩, fun h => le_antisymm h.2 h.1⟩

/-- **Power conservation.** Every flow–effort pair of a Dirac structure carries zero power. -/
theorem IsDirac.power_eq_zero {D : Submodule ℝ (E × E)} (hD : IsDirac D) {x : E × E}
    (hx : x ∈ D) : power x = 0 :=
  le_orth_iff_power_eq_zero.mp hD.le_orth x hx

/-- **Power conservation for sums.** Two elements of a Dirac structure are orthogonal for the
pairing. -/
theorem IsDirac.pairing_eq_zero {D : Submodule ℝ (E × E)} (hD : IsDirac D) {x y : E × E}
    (hx : x ∈ D) (hy : y ∈ D) : pairing E x y = 0 :=
  mem_orth.mp (hD.le_orth hy) x hx

/-- A Dirac structure is a maximal isotropic subspace: an isotropic subspace containing it is
equal to it. -/
theorem IsDirac.eq_of_le {D D' : Submodule ℝ (E × E)} (hD : IsDirac D) (hD' : D' ≤ orth D')
    (h : D ≤ D') : D' = D :=
  le_antisymm (hD'.trans ((orth_le_orth h).trans hD.orth_le)) h

/-- The orthogonal of a Dirac structure is a Dirac structure. -/
theorem isDirac_orth {D : Submodule ℝ (E × E)} (hD : IsDirac D) : IsDirac (orth D) := by
  have h : orth D = D := hD
  change orth (orth D) = orth D
  rw [h, h]

/-- **Dimension characterisation.** In finite dimension, a subspace of `E × E` is a Dirac
structure exactly when it is isotropic for the power pairing and has dimension `dim E`. -/
theorem isDirac_iff_le_orth_and_finrank [FiniteDimensional ℝ E] {D : Submodule ℝ (E × E)} :
    IsDirac D ↔ D ≤ orth D ∧ Module.finrank ℝ D = Module.finrank ℝ E := by
  have h := finrank_orth D
  constructor
  · intro hD
    refine ⟨hD.le_orth, ?_⟩
    have hD' : orth D = D := hD
    have h' : Module.finrank ℝ (orth D) = Module.finrank ℝ D :=
      congrArg (fun S : Submodule ℝ (E × E) => Module.finrank ℝ S) hD'
    have hle : Module.finrank ℝ D ≤ Module.finrank ℝ (E × E) := Submodule.finrank_le D
    rw [finrank_prod_self] at hle
    omega
  · rintro ⟨hle, hfin⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- In finite dimension, a Dirac structure is exactly a power-conserving subspace of dimension
`dim E`. -/
theorem isDirac_iff_power_eq_zero_and_finrank [FiniteDimensional ℝ E]
    {D : Submodule ℝ (E × E)} :
    IsDirac D ↔ (∀ x ∈ D, power x = 0) ∧ Module.finrank ℝ D = Module.finrank ℝ E := by
  rw [isDirac_iff_le_orth_and_finrank, le_orth_iff_power_eq_zero]

/-- An isotropic subspace has dimension at most `dim E`. -/
theorem finrank_le_of_le_orth [FiniteDimensional ℝ E] {D : Submodule ℝ (E × E)}
    (hD : D ≤ orth D) : Module.finrank ℝ D ≤ Module.finrank ℝ E := by
  have h := finrank_orth D
  have h' : Module.finrank ℝ D ≤ Module.finrank ℝ (orth D) := Submodule.finrank_mono hD
  have hle : Module.finrank ℝ D ≤ Module.finrank ℝ (E × E) := Submodule.finrank_le D
  rw [finrank_prod_self] at hle
  omega

end Dirac

section Kirchhoff

/-- The orthogonal, for the power pairing, of the subspace with flows in `K` and efforts in
`L` has flows in `Lᗮ` and efforts in `Kᗮ`. -/
theorem orth_prod (K L : Submodule ℝ E) : orth (K.prod L) = Lᗮ.prod Kᗮ := by
  ext y
  rw [mem_orth, Submodule.mem_prod, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h
    constructor
    · intro u hu
      have h0 := h (0, u) (Submodule.mem_prod.2 ⟨K.zero_mem, hu⟩)
      simp only [pairing_apply, inner_zero_left, zero_add] at h0
      rw [real_inner_comm]
      exact h0
    · intro u hu
      have h0 := h (u, 0) (Submodule.mem_prod.2 ⟨hu, L.zero_mem⟩)
      simpa only [pairing_apply, inner_zero_right, add_zero] using h0
  · rintro ⟨h1, h2⟩ x hx
    rw [Submodule.mem_prod] at hx
    rw [pairing_apply, h2 x.1 hx.1, real_inner_comm, h1 x.2 hx.2, add_zero]

theorem prod_eq_prod_iff {K L K' L' : Submodule ℝ E} :
    K.prod L = K'.prod L' ↔ K = K' ∧ L = L' := by
  constructor
  · intro h
    constructor
    · ext u
      have h0 := Submodule.ext_iff.mp h (u, 0)
      simpa [Submodule.mem_prod] using h0
    · ext u
      have h0 := Submodule.ext_iff.mp h (0, u)
      simpa [Submodule.mem_prod] using h0
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Kirchhoff-type Dirac structures.** The subspace with flows in `K` and efforts in `L` is a
Dirac structure exactly when `L` is the orthogonal of `K`. -/
theorem isDirac_prod_iff [FiniteDimensional ℝ E] (K L : Submodule ℝ E) :
    IsDirac (K.prod L) ↔ L = Kᗮ := by
  unfold IsDirac
  rw [orth_prod, prod_eq_prod_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h.symm
  · rintro rfl
    have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    exact ⟨K.orthogonal_orthogonal, rfl⟩

/-- The Kirchhoff-type Dirac structure of a subspace `K` of flows: flows in `K`, efforts in
`Kᗮ`. -/
def kirchhoff (K : Submodule ℝ E) : Submodule ℝ (E × E) :=
  K.prod Kᗮ

theorem mem_kirchhoff {K : Submodule ℝ E} {x : E × E} :
    x ∈ kirchhoff K ↔ x.1 ∈ K ∧ x.2 ∈ Kᗮ :=
  Submodule.mem_prod

theorem isDirac_kirchhoff [FiniteDimensional ℝ E] (K : Submodule ℝ E) : IsDirac (kirchhoff K) :=
  (isDirac_prod_iff K Kᗮ).2 rfl

/-- **Tellegen's theorem** for Kirchhoff-type structures: flows in `K` and efforts in `Kᗮ`
carry zero total power, even when taken from two different instants. -/
theorem inner_eq_zero_of_mem_kirchhoff {K : Submodule ℝ E} {x y : E × E}
    (hx : x ∈ kirchhoff K) (hy : y ∈ kirchhoff K) : inner ℝ x.1 y.2 = 0 :=
  (Submodule.mem_orthogonal _ _).1 (mem_kirchhoff.1 hy).2 x.1 (mem_kirchhoff.1 hx).1

end Kirchhoff

section Graph

/-- The subspace where flows are determined by efforts through `J`: `f = J e`. -/
def flowGraph (J : E →ₗ[ℝ] E) : Submodule ℝ (E × E) where
  carrier := {x | x.1 = J x.2}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Prod.fst_add, Prod.snd_add, map_add, hx, hy]
  zero_mem' := by
    simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, hx]

/-- The subspace where efforts are determined by flows through `J`: `e = J f`. -/
def effortGraph (J : E →ₗ[ℝ] E) : Submodule ℝ (E × E) where
  carrier := {x | x.2 = J x.1}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Prod.fst_add, Prod.snd_add, map_add, hx, hy]
  zero_mem' := by
    simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, hx]

theorem mem_flowGraph {J : E →ₗ[ℝ] E} {x : E × E} : x ∈ flowGraph J ↔ x.1 = J x.2 :=
  Iff.rfl

theorem mem_effortGraph {J : E →ₗ[ℝ] E} {x : E × E} : x ∈ effortGraph J ↔ x.2 = J x.1 :=
  Iff.rfl

/-- A linear map is skew-adjoint when `⟪J a, b⟫ = -⟪a, J b⟫`. -/
def IsSkew (J : E →ₗ[ℝ] E) : Prop :=
  ∀ a b, inner ℝ (J a) b = -inner ℝ a (J b)

theorem isSkew_of_inner_self {J : E →ₗ[ℝ] E} (h : ∀ a, inner ℝ (J a) a = 0) : IsSkew J := by
  intro a b
  have hab := h (a + b)
  simp only [map_add, inner_add_left, inner_add_right, h a, h b] at hab
  linarith [real_inner_comm a (J b)]

/-- **Skew-adjoint maps give Dirac structures.** The subspace `f = J e` is a Dirac structure
exactly when `J` is skew-adjoint. -/
theorem isDirac_flowGraph_iff (J : E →ₗ[ℝ] E) : IsDirac (flowGraph J) ↔ IsSkew J := by
  constructor
  · intro hD
    exact isSkew_of_inner_self fun e => hD.power_eq_zero (x := (J e, e)) (mem_flowGraph.2 rfl)
  · intro hJ
    ext y
    rw [mem_orth, mem_flowGraph]
    constructor
    · intro h
      have key : ∀ e, inner ℝ (y.1 - J y.2) e = 0 := by
        intro e
        have h0 := h (J e, e) (mem_flowGraph.2 rfl)
        simp only [pairing_apply] at h0
        rw [inner_sub_left]
        linarith [real_inner_comm e (J y.2), hJ e y.2]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (key _))
    · intro h x hx
      rw [mem_flowGraph] at hx
      rw [pairing_apply, hx, h]
      linarith [hJ x.2 y.2, real_inner_comm x.2 (J y.2)]

/-- **Skew-adjoint maps give Dirac structures.** The subspace `e = J f` is a Dirac structure
exactly when `J` is skew-adjoint. -/
theorem isDirac_effortGraph_iff (J : E →ₗ[ℝ] E) : IsDirac (effortGraph J) ↔ IsSkew J := by
  constructor
  · intro hD
    refine isSkew_of_inner_self fun f => ?_
    have h0 : inner ℝ f (J f) = 0 := hD.power_eq_zero (x := (f, J f)) (mem_effortGraph.2 rfl)
    rw [real_inner_comm]
    exact h0
  · intro hJ
    ext y
    rw [mem_orth, mem_effortGraph]
    constructor
    · intro h
      have key : ∀ f, inner ℝ (y.2 - J y.1) f = 0 := by
        intro f
        have h0 := h (f, J f) (mem_effortGraph.2 rfl)
        simp only [pairing_apply] at h0
        rw [inner_sub_left]
        linarith [real_inner_comm f y.2, hJ y.1 f]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (key _))
    · intro h x hx
      rw [mem_effortGraph] at hx
      rw [pairing_apply, hx, h]
      linarith [real_inner_comm x.1 (J y.1), hJ y.1 x.1]

end Graph

end LeanPool.BondGraphs

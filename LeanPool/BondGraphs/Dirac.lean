/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Constant Dirac structures

Let `E` be a real inner product space of flows. An effort vector `e : E` represents the
functional `f ↦ ⟪f, e⟫`. In finite dimension this identifies the effort space with the full
algebraic dual of `E`; in arbitrary dimension the results use the inner product pairing between
two copies of `E`. A pair `x = (f, e) : E × E` carries the power `⟪f, e⟫` (`power`).
The symmetric bilinear power pairing on `E × E` is

  `⟪(f, e), (f', e')⟫₊ = ⟪f, e'⟫ + ⟪f', e⟫` (`pairing`),

whose quadratic form is twice the power. A subspace `D` of `E × E` is a constant Dirac
structure when it equals its orthogonal for the power pairing (`IsDirac`). In finite dimension
this is the notion on a space and its dual from Courant (1990), Definition 1.1.1, and
van der Schaft–Jeltsema, *Port-Hamiltonian Systems Theory: An Introductory Overview* (2014),
§2.2, Definition 2.1.

## Main results

* `IsDirac.power_eq_zero`: every element of a Dirac structure carries zero power;
* `le_orth_iff_power_eq_zero`: a subspace is isotropic for the pairing exactly when power
  vanishes on it;
* `pairing_nondegenerate`, `orth_orth`, `finrank_orth`: the pairing is nondegenerate;
* `isDirac_iff_le_orth_and_finrank`: in finite dimension, `D` is Dirac exactly when it is
  isotropic and `dim D = dim E`;
* `IsDirac.eq_of_le`: a Dirac structure is maximal among isotropic subspaces;
* `orth_prod` computes the power orthogonal of `K × L`. In finite dimension,
  `isDirac_prod_iff` says that `K × L` is Dirac exactly when `L = Kᗮ`.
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

/-- The power pairing is nondegenerate. -/
theorem pairing_nondegenerate : (pairing E).Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (B := pairing E)
    (pairing_isRefl (E := E))).mpr pairing_separatingLeft

theorem pairing_separatingRight : LinearMap.SeparatingRight (pairing E) :=
  pairing_nondegenerate.2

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
  constructor
  · intro hD
    refine ⟨hD.le_orth, ?_⟩
    have h := finrank_orth D
    have hD' : orth D = D := hD
    rw [hD'] at h
    omega
  · rintro ⟨hle, hfin⟩
    have hinjective : Function.Injective (pairing E) :=
      LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp pairing_separatingLeft)
    have hisotropic : ∀ x ∈ D, ∀ y ∈ D, pairing E x y = 0 :=
      fun x hx y hy => mem_orth.mp (hle hy) x hx
    have hdim : 2 * Module.finrank ℝ D = Module.finrank ℝ (E × E) := by
      rw [hfin, finrank_prod_self]
    refine le_antisymm (fun x hx => ?_) hle
    exact LinearMap.mem_of_apply_eq_zero_of_two_mul_finrank_eq hinjective
      (Module.finrank_self ℝ) hisotropic hdim fun y hy =>
        pairing_isRefl y x (mem_orth.mp hx y hy)

/-- In finite dimension, a Dirac structure is exactly a power-conserving subspace of dimension
`dim E`. -/
theorem isDirac_iff_power_eq_zero_and_finrank [FiniteDimensional ℝ E]
    {D : Submodule ℝ (E × E)} :
    IsDirac D ↔ (∀ x ∈ D, power x = 0) ∧ Module.finrank ℝ D = Module.finrank ℝ E := by
  rw [isDirac_iff_le_orth_and_finrank, le_orth_iff_power_eq_zero]

/-- An isotropic subspace has dimension at most `dim E`. -/
theorem finrank_le_of_le_orth [FiniteDimensional ℝ E] {D : Submodule ℝ (E × E)}
    (hD : D ≤ orth D) : Module.finrank ℝ D ≤ Module.finrank ℝ E := by
  have h := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    pairing_nondegenerate hD
  rw [finrank_prod_self] at h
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

/-- **Kirchhoff-type Dirac structures.** In finite dimension, the subspace with flows in `K`
and efforts in `L` is a Dirac structure exactly when `L` is the orthogonal of `K`. -/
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

/-- The subspace where efforts are determined by flows through `J`: `e = J f`. -/
def effortGraph (J : E →ₗ[ℝ] E) : Submodule ℝ (E × E) :=
  J.graph

/-- The subspace where flows are determined by efforts through `J`: `f = J e`. -/
def flowGraph (J : E →ₗ[ℝ] E) : Submodule ℝ (E × E) :=
  (effortGraph J).comap (LinearEquiv.prodComm ℝ E E).toLinearMap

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

private theorem orth_comap_prodComm (D : Submodule ℝ (E × E)) :
    orth (D.comap (LinearEquiv.prodComm ℝ E E).toLinearMap) =
      (orth D).comap (LinearEquiv.prodComm ℝ E E).toLinearMap := by
  have hswap : TauCeti.BilinForm.IsIsometry (pairing E)
      (LinearEquiv.prodComm ℝ E E).toLinearMap := by
    refine TauCeti.BilinForm.isIsometry_iff.mpr ?_
    intro x y
    change pairing E x.swap y.swap = pairing E x y
    rw [pairing_apply, pairing_apply]
    change inner ℝ x.2 y.1 + inner ℝ y.2 x.1 = inner ℝ x.1 y.2 + inner ℝ y.1 x.2
    rw [real_inner_comm x.2 y.1, real_inner_comm y.2 x.1, add_comm]
  have h := hswap.map_orthogonal (LinearEquiv.prodComm ℝ E E).surjective D
  change (orth D).map _ = orth (D.map _) at h
  simpa only [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_prodComm] using h.symm

/-- **Skew-adjoint maps give Dirac structures.** The subspace `f = J e` is a Dirac structure
exactly when `J` is skew-adjoint. -/
theorem isDirac_flowGraph_iff (J : E →ₗ[ℝ] E) : IsDirac (flowGraph J) ↔ IsSkew J := by
  unfold IsDirac flowGraph
  rw [orth_comap_prodComm,
    (Submodule.comap_injective_of_surjective (LinearEquiv.prodComm ℝ E E).surjective).eq_iff]
  exact isDirac_effortGraph_iff J

end Graph

end LeanPool.BondGraphs

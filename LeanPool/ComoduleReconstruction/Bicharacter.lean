/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.Coquasitriangular
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.Data.ZMod.Basic

/-!
# Bicharacters and the sign rule

Let `G` be a commutative monoid and `k` a commutative semiring. Comodules over the monoid algebra
`k[G]` are `G`-graded modules. A bicharacter `χ : G × G → kˣ` extends to a coquasitriangular form on
`k[G]` (`isCoquasitriangular_bicharacterForm`). The twisted flip is `m ⊗ n ↦ χ(g, h) n ⊗ m` for `m`
homogeneous of degree `g` and `n` homogeneous of degree `h` (`twistedFlip_bicharacterForm`). Over a
field this gives the braiding, which is a symmetry if `χ(g, h) χ(h, g) = 1`
(`swapForm_bicharacterForm_mul`).

Over a commutative ring, for `G = ℤ/2` and `χ(i, j) = (-1)^{ij}`, this is the sign rule of
super modules (`koszulBicharacter`): two odd vectors are exchanged with the sign `-1`. If `2 ≠ 0`
in `k`, its form differs from the ordinary flip (`bicharacterForm_koszul_eq_one_iff`).
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule WithConv

namespace LeanPool.ComoduleReconstruction

universe u v

section Bicharacter

variable {k : Type u} {G : Type v} [CommSemiring k] [CommMonoid G]

/-- The form `g ⊗ h ↦ χ(g, h)` on the monoid algebra defined by a bicharacter `χ`. -/
noncomputable def bicharacterForm (χ : G →* G →* kˣ) :
    WithConv (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) :=
  toConv (((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).constr k
    fun p => (χ p.1 p.2 : k))

@[simp]
theorem bicharacterForm_single (χ : G →* G →* kˣ) (g h : G) :
    bicharacterForm χ (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) = χ g h := by
  have := ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).constr_basis k
    (fun p => (χ p.1 p.2 : k)) (g, h)
  rwa [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
    at this

omit [CommMonoid G] in
/-- Linear maps on `k[G] ⊗ k[G]` agree if they agree on the tensors `g ⊗ h`. -/
theorem monoidAlgebra_ext₂ {V : Type*} [AddCommMonoid V] [Module k V]
    {f f' : WithConv (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] V)}
    (h : ∀ g g' : G, f (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g' 1) =
      f' (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g' 1)) : f = f' :=
  WithConv.ext <| ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).ext
    fun p => by
      rw [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
      exact h p.1 p.2

omit [CommMonoid G] in
/-- Linear maps on `k[G] ⊗ (k[G] ⊗ k[G])` agree if they agree on the tensors `g ⊗ (h ⊗ l)`. -/
theorem monoidAlgebra_ext₃ {V : Type*} [AddCommMonoid V] [Module k V]
    {f f' : WithConv (MonoidAlgebra k G ⊗[k] (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) →ₗ[k] V)}
    (h : ∀ g g' g'' : G, f (MonoidAlgebra.single g 1 ⊗ₜ
      (MonoidAlgebra.single g' 1 ⊗ₜ MonoidAlgebra.single g'' 1)) =
        f' (MonoidAlgebra.single g 1 ⊗ₜ
          (MonoidAlgebra.single g' 1 ⊗ₜ MonoidAlgebra.single g'' 1))) : f = f' :=
  WithConv.ext <| ((MonoidAlgebra.basis G k).tensorProduct
    ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k))).ext fun p => by
      rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
        MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
      exact h p.1 p.2.1 p.2.2

/-- The product of the forms of two bicharacters is the form of their product. -/
theorem bicharacterForm_mul (χ ψ : G →* G →* kˣ) :
    bicharacterForm χ * bicharacterForm ψ = bicharacterForm (χ * ψ) :=
  monoidAlgebra_ext₂ fun g h => by
    simp [LinearMap.convMul_apply, TensorProduct.comul_tmul]

theorem bicharacterForm_one : bicharacterForm (1 : G →* G →* kˣ) = 1 :=
  monoidAlgebra_ext₂ fun g h => by simp

/-- **Bicharacters are coquasitriangular.** The form `g ⊗ h ↦ χ(g, h)` on the monoid algebra `k[G]`
of a commutative monoid is coquasitriangular for every bicharacter `χ : G × G → kˣ`. -/
theorem isCoquasitriangular_bicharacterForm (χ : G →* G →* kˣ) :
    IsCoquasitriangular (bicharacterForm χ) where
  isUnit := by
    refine ⟨⟨bicharacterForm χ, bicharacterForm χ⁻¹, ?_, ?_⟩, rfl⟩
    · rw [bicharacterForm_mul, mul_inv_cancel, bicharacterForm_one]
    · rw [bicharacterForm_mul, inv_mul_cancel, bicharacterForm_one]
  mul_comm := monoidAlgebra_ext₂ fun g h => by
    simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, mulForm, mulOpForm, mul_comm]
  mul_right := monoidAlgebra_ext₃ fun g h l => by
    simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, MonoidAlgebra.single_mul_single,
      mul_comm]
  mul_left := monoidAlgebra_ext₃ fun g h l => by
    simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, MonoidAlgebra.single_mul_single]

/-- The braiding of a bicharacter exchanges homogeneous vectors of degrees `g` and `h` with the
factor `χ(g, h)`. -/
theorem twistedFlip_bicharacterForm (χ : G →* G →* kˣ) (M N : Type*) [AddCommMonoid M]
    [Module k M] [Comodule k (MonoidAlgebra k G) M] [AddCommMonoid N] [Module k N]
    [Comodule k (MonoidAlgebra k G) N] {m : M} {n : N} {g h : G}
    (hm : coact m = m ⊗ₜ[k] MonoidAlgebra.single g (1 : k))
    (hn : coact n = n ⊗ₜ[k] MonoidAlgebra.single h (1 : k)) :
    twistedFlip M N (bicharacterForm χ) (m ⊗ₜ n) = (χ g h : k) • (n ⊗ₜ m) := by
  rw [twistedFlip_tmul_of_coact M N _ hm hn, bicharacterForm_single]

/-- The braiding of a bicharacter with `χ(g, h) χ(h, g) = 1` is a symmetry. -/
theorem swapForm_bicharacterForm_mul (χ : G →* G →* kˣ) (hχ : ∀ g h, χ g h * χ h g = 1) :
    swapForm (bicharacterForm χ) * bicharacterForm χ = 1 := by
  have h : swapForm (bicharacterForm χ) = bicharacterForm χ⁻¹ :=
    monoidAlgebra_ext₂ fun g h => by
      rw [swapForm_tmul, bicharacterForm_single, bicharacterForm_single, MonoidHom.inv_apply,
        MonoidHom.inv_apply, eq_inv_of_mul_eq_one_left (hχ h g)]
  rw [h, bicharacterForm_mul, inv_mul_cancel, bicharacterForm_one]

end Bicharacter

/-! ### The sign rule -/

section SignRule

variable {k : Type u} [CommRing k]

variable (k) in
/-- The sign `(-1)^{ab}` is additive in `b ∈ ℤ/2`. -/
theorem sign_mul_add (a b c : ZMod 2) :
    (-1 : kˣ) ^ (a.val * (b + c).val) = (-1) ^ (a.val * b.val) * (-1) ^ (a.val * c.val) := by
  have h : ((-1 : kˣ)) ^ 2 = 1 := by rw [neg_sq, one_pow]
  rw [← pow_add, ← mul_add, pow_eq_pow_mod (a.val * (b + c).val) h,
    pow_eq_pow_mod (a.val * (b.val + c.val)) h, ZMod.val_add, Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod]

variable (k) in
/-- The bicharacter `(i, j) ↦ (-1)^{ij}` of `ℤ/2`. -/
def koszulBicharacter : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* kˣ :=
  MonoidHom.mk' (fun i => MonoidHom.mk' (fun j => (-1) ^ (i.toAdd.val * j.toAdd.val))
    fun a b => sign_mul_add k i.toAdd a.toAdd b.toAdd) fun a b => MonoidHom.ext fun c => by
      change (-1 : kˣ) ^ ((a.toAdd + b.toAdd).val * c.toAdd.val) =
        (-1) ^ (a.toAdd.val * c.toAdd.val) * (-1) ^ (b.toAdd.val * c.toAdd.val)
      rw [mul_comm, sign_mul_add, mul_comm c.toAdd.val, mul_comm c.toAdd.val]

theorem koszulBicharacter_apply (i j : ZMod 2) :
    koszulBicharacter k (.ofAdd i) (.ofAdd j) = (-1) ^ (i.val * j.val) := rfl

/-- The sign rule is a symmetry. -/
theorem swapForm_koszul_mul :
    swapForm (bicharacterForm (koszulBicharacter k)) * bicharacterForm (koszulBicharacter k) =
      1 :=
  swapForm_bicharacterForm_mul _ fun i j => by
    change (-1 : kˣ) ^ (i.toAdd.val * j.toAdd.val) * (-1) ^ (j.toAdd.val * i.toAdd.val) = 1
    rw [mul_comm j.toAdd.val, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- For the sign rule, homogeneous vectors of degrees `i` and `j` are exchanged with the sign
`(-1)^{ij}`. -/
theorem twistedFlip_koszul (M N : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k (MonoidAlgebra k (Multiplicative (ZMod 2))) M] [AddCommMonoid N] [Module k N]
    [Comodule k (MonoidAlgebra k (Multiplicative (ZMod 2))) N] {m : M} {n : N} {i j : ZMod 2}
    (hm : coact m = m ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k))
    (hn : coact n = n ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd j) (1 : k)) :
    twistedFlip M N (bicharacterForm (koszulBicharacter k)) (m ⊗ₜ n) =
      (-1 : k) ^ (i.val * j.val) • (n ⊗ₜ m) := by
  rw [twistedFlip_bicharacterForm _ M N hm hn, koszulBicharacter_apply]
  simp

/-- The form of the sign rule is the unit form, that of the flip of vector spaces, if and only if
`2 = 0` in `k`. -/
theorem bicharacterForm_koszul_eq_one_iff :
    bicharacterForm (koszulBicharacter k) = 1 ↔ (2 : k) = 0 := by
  have h2 : (2 : k) = 0 ↔ (-1 : k) = 1 := by
    rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg, eq_comm]
  rw [h2]
  constructor
  · intro h
    have h1 := congrArg (fun f : WithConv (MonoidAlgebra k (Multiplicative (ZMod 2)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 2)) →ₗ[k] k) => f (MonoidAlgebra.single
        (Multiplicative.ofAdd 1) 1 ⊗ₜ MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) h
    simpa [koszulBicharacter_apply, ZMod.val_one] using h1
  · intro h
    refine monoidAlgebra_ext₂ fun i j => ?_
    have hij : ((koszulBicharacter k i j : kˣ) : k) = (-1) ^ (i.toAdd.val * j.toAdd.val) := by
      change (((-1 : kˣ) ^ (i.toAdd.val * j.toAdd.val) : kˣ) : k) = _
      simp
    simp [hij, h]

end SignRule

end LeanPool.ComoduleReconstruction

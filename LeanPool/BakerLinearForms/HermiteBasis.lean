/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# Hermite interpolation over a field of characteristic `0`

For a finite set `E` of nodes and `S₀ ∈ ℕ`, the jet map `q ↦ (q^{(k)}(ζ))_{ζ ∈ E, k < S₀}` on
polynomials of degree `< |E|·S₀` is injective: this is Tau Ceti's Hermite interpolation
(`Polynomial.ordinaryHermiteJet_bijective`) at the nodes `E`, each with multiplicity `S₀`.
Both sides have dimension `|E|·S₀`, so the jet map is a linear isomorphism, and the Hermite basis
`b_{ζ,k}` is the preimage of the standard basis.

The source proves the injectivity by counting roots with multiplicity; Tau Ceti's theorem replaces
that argument.

From `Diaz/Mirror/hermite_basis.lean` of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) at `ab0da60`, where it mirrors the
proof accepted on Prove2Me as `Transcendence.hermite_basis`.
-/

@[expose] public section
namespace BakerLinearForms.Transcendence

namespace HermiteBasis

open Polynomial

variable {K : Type*} [Field K]

/-- The jet map on polynomials of degree `< card E * S₀`. -/
noncomputable def jetMap (E : Finset K) (S₀ : ℕ) :
    degreeLT K (E.card * S₀) →ₗ[K] (↥E × Fin S₀ → K) :=
  LinearMap.pi fun x => leval (x.1 : K) ∘ₗ (derivative ^ (x.2 : ℕ)) ∘ₗ
    (degreeLT K (E.card * S₀)).subtype

lemma jetMap_apply (E : Finset K) (S₀ : ℕ) (q : degreeLT K (E.card * S₀)) (x : ↥E × Fin S₀) :
    jetMap E S₀ q x = (derivative^[x.2] (q : K[X])).eval (x.1 : K) := by
  simp [jetMap, pow_apply_eq_iterate]

/-- The jet map is injective: Tau Ceti's Hermite interpolation
(`Polynomial.ordinaryHermiteJet_bijective`), at the nodes `E`, each with multiplicity `S₀`. -/
lemma jetMap_injective [CharZero K] (E : Finset K) (S₀ : ℕ) : Function.Injective (jetMap E S₀) := by
  have hsum : E.card * S₀ = ∑ _ζ : ↥E, S₀ := by simp
  have hinj := (Polynomial.ordinaryHermiteJet_bijective (a := ((↑) : ↥E → K)) Subtype.val_injective
    (fun _ => S₀) fun _ k _ => (Nat.cast_ne_zero.2 k.factorial_ne_zero).isUnit).injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  have h0 : (⟨q, hsum ▸ q.property⟩ : degreeLT K (∑ _ζ : ↥E, S₀)) = 0 := hinj <| by
    rw [map_zero]
    funext ζ k
    rw [Polynomial.ordinaryHermiteJet_apply]
    simpa [jetMap_apply] using congrFun hq (ζ, k)
  have h1 : (q : K[X]) = 0 := congrArg Subtype.val h0
  exact Subtype.ext h1

/-- The jet map is a linear isomorphism (Hermite interpolation). -/
noncomputable def jetEquiv [CharZero K] (E : Finset K) (S₀ : ℕ) :
    degreeLT K (E.card * S₀) ≃ₗ[K] (↥E × Fin S₀ → K) :=
  haveI := (degreeLTEquiv K (E.card * S₀)).symm.finiteDimensional
  (jetMap E S₀).linearEquivOfInjective (jetMap_injective E S₀) (by
    rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])

end HermiteBasis

open Polynomial HermiteBasis in
/-- **Hermite interpolation** over a field of characteristic `0`. -/
theorem hermite_basis {K : Type*} [Field K] [CharZero K] [DecidableEq K] (E : Finset K) (S₀ : ℕ) :
    ∃ b : ↥E × Fin S₀ → K[X], (∀ x, b x ∈ degreeLT K (E.card * S₀)) ∧
      (∀ x y : ↥E × Fin S₀,
        (derivative^[y.2] (b x)).eval (y.1 : K) = if x = y then 1 else 0) ∧
      ∀ q ∈ degreeLT K (E.card * S₀),
        q = ∑ x : ↥E × Fin S₀, C ((derivative^[x.2] q).eval (x.1 : K)) * b x := by
  refine ⟨fun x => ((jetEquiv E S₀).symm (Pi.single x 1) : degreeLT K (E.card * S₀)),
    fun x => Subtype.prop _, fun x y => ?_, fun q hq => ?_⟩
  · rw [← jetMap_apply]
    change jetEquiv E S₀ ((jetEquiv E S₀).symm (Pi.single x 1)) y = _
    rw [LinearEquiv.apply_symm_apply, Pi.single_apply]
    simp [eq_comm]
  · have hjet : jetEquiv E S₀ ⟨q, hq⟩ = fun x => (derivative^[x.2] q).eval (x.1 : K) :=
      funext fun x => jetMap_apply E S₀ ⟨q, hq⟩ x
    have h := congrArg (fun v => ((jetEquiv E S₀).symm v : K[X])) hjet
    simp only [LinearEquiv.symm_apply_apply] at h
    refine h.trans ?_
    rw [← Finset.univ_sum_single (fun x : ↥E × Fin S₀ => (derivative^[x.2] q).eval (x.1 : K)),
      map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_eq_C_mul, ← Submodule.coe_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

end BakerLinearForms.Transcendence

/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.Semiperfect
public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def

/-! # Side transport for semiperfect rings, and a Kasch criterion

Shared groundwork for `T87` (`LOG_000087`), whose forward direction is the only genuinely
*two-sided* step of the pseudo-Frobenius cluster: a **left** PF ring is **right** Kasch.

Two independent pieces live here.

* `isSemiperfectRing_op` — `IsSemiperfectRing` is left/right symmetric.  Both halves of the
  definition transport: `Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ) ≃ (R ⧸ J(R))ᵐᵒᵖ` (that is `ker_op_quotient_mk`, proved for
  `P24`) and semisimplicity is preserved by Artin–Wedderburn, while idempotent lifting is
  transported elementwise using `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` (TauCeti's
  left/right symmetry of the Jacobson radical).  Semiperfectness is handled here directly.

* `p81_left_of_forall_isMaximal_ann` — the standard criterion **"`R` is left Kasch iff every
  maximal left ideal has nonzero right annihilator"** (Nicholson–Yousif, *Quasi-Frobenius Rings*,
  Proposition 1.44 (3)), in the direction that is used.  Combined with `isSemiperfectRing_op` and
  the Peirce splitting `IsSemiperfectRing.exists_idempotent_of_isMaximal` below, this is what
  turns "left PF" into "right Kasch" in `T87`.
-/

@[expose] public section

universe u

namespace DartLean



section Semiperfect

variable {R : Type u} [Ring R]

open MulOpposite

/-- Idempotent lifting modulo `J(R)` transports to the opposite ring. -/
theorem idempotentsLiftModJacobson_op (h : IdempotentsLiftModJacobson R) :
    IdempotentsLiftModJacobson Rᵐᵒᵖ := by
  intro x hx
  have hx' : unop x * unop x - unop x ∈ Ring.jacobson R := by
    refine TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp ?_
    simpa using hx
  obtain ⟨e, he, hex⟩ := h (unop x) hx'
  refine ⟨op e, ?_, ?_⟩
  · change op e * op e = op e
    rw [← MulOpposite.op_mul, he.eq]
  · refine TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ?_
    simpa using hex

/-- **`IsSemiperfectRing` is left/right symmetric.** Both defining conditions are two-sided:
semisimplicity of the radical quotient and lifting of idempotents modulo the radical.
See Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
Theorem 2.1, conditions (a), (a′) and (b). -/
theorem isSemiperfectRing_op (h : IsSemiperfectRing R) : IsSemiperfectRing Rᵐᵒᵖ := by
  refine ⟨?_, idempotentsLiftModJacobson_op h.2⟩
  refine isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr ?_
  exact P24.symmetric (isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp h.1)

/-- **The Peirce splitting of a maximal left ideal over a semiperfect ring**, in elementwise form:
there is an idempotent `e` with `1 - e ∈ m` and `R e ⊓ m ⊆ J(R)`; in particular `e ≠ 0`.

This is the first half of the proof of `IsSemiperfectRing.exists_isProjectiveCover_quotient_maximal`
(`DartLean/Slop/ChainConditions/Semiperfect.lean`), stated without projective covers so that it
    can be used on the opposite
ring.  Lam, *FCNR*, (24.12); Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 1.48. -/
theorem IsSemiperfectRing.exists_idempotent_of_isMaximal (hR : IsSemiperfectRing R)
    {m : Ideal R} (hm : m.IsMaximal) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ 1 - e ∈ m ∧
      ∀ x : R, x * e ∈ m → x * e ∈ Ring.jacobson R := by
  obtain ⟨hss, hlift⟩ := hR
  have hJm : Ring.jacobson R ≤ m := Ring.jacobson_le_of_isMaximal m
  obtain ⟨K, hsup, hinf, hJK⟩ := exists_ideal_sup_eq_top_inf_le_jacobson hss m
  have h1 : (1 : R) ∈ m ⊔ K := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hba : b - b * b ∈ Ring.jacobson R := by
    refine hinf ⟨?_, ?_⟩
    · have hba' : b - b * b = b * a := by
        rw [eq_sub_of_add_eq hab, mul_sub, mul_one]
      rw [hba']
      exact m.mul_mem_left b ha
    · exact K.sub_mem hb (K.mul_mem_left b hb)
  obtain ⟨e, he, heb⟩ := hlift b (by
    rw [show b * b - b = -(b - b * b) by rw [neg_sub]]
    exact neg_mem hba)
  have heK : e ∈ K := by
    rw [show e = (e - b) + b by abel]
    exact K.add_mem (hJK heb) hb
  have hone : (1 : R) - e ∈ m := by
    rw [show (1 : R) - e = a + (b - e) by rw [← hab]; abel]
    exact m.add_mem ha (hJm (by simpa using neg_mem heb))
  refine ⟨e, he, ?_, hone, fun x hx => hinf ⟨hx, K.mul_mem_left x heK⟩⟩
  rintro rfl
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hone) isUnit_one)

end Semiperfect

section Kasch

variable {R : Type u} [Ring R]

/-- **A ring in which every maximal left ideal has nonzero right annihilator is left Kasch.**

Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 1.44, (3) `⟹` (1) (mirrored to the left).
Every simple left module is `R ⧸ m` for a maximal left ideal `m`; if `m * a = 0` with `a ≠ 0`
then `r + m ↦ r * a` is a well-defined nonzero — hence injective — map `R ⧸ m →ₗ[R] R`, whose
range `R ∙ a` is therefore a minimal left ideal isomorphic to the given simple module. -/
theorem p81_left_of_forall_isMaximal_ann
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0) :
    P81.left R := by
  intro M _ _ hM
  have hnt : Nontrivial M := hM.nontrivial
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  -- `R ⧸ ann x₀ ≃ₗ M`
  set ψ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x₀ with hψ
  have hsurj : Function.Surjective ψ := by
    intro y
    have hspan : Submodule.span R ({x₀} : Set M) = ⊤ :=
      IsSimpleModule.span_singleton_eq_top R hx₀
    have hy : y ∈ Submodule.span R ({x₀} : Set M) := by rw [hspan]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, hr⟩
  set m : Ideal R := LinearMap.ker ψ with hm
  have hmcoatom : IsCoatom m := by
    have : IsSimpleModule R (R ⧸ m) :=
      (LinearMap.quotKerEquivOfSurjective ψ hsurj).isSimpleModule_iff.mpr hM
    exact isSimpleModule_iff_isCoatom.mp this
  obtain ⟨a, ha0, hann⟩ := h m ⟨hmcoatom⟩
  -- `r + m ↦ r * a`
  have hle : m ≤ LinearMap.ker (LinearMap.toSpanSingleton R R a) := by
    intro y hy
    exact LinearMap.mem_ker.mpr (by simpa [smul_eq_mul] using hann y hy)
  set φ : (R ⧸ m) →ₗ[R] R := Submodule.liftQ m (LinearMap.toSpanSingleton R R a) hle with hφ
  set Φ : M →ₗ[R] R := φ ∘ₗ (LinearMap.quotKerEquivOfSurjective ψ hsurj).symm.toLinearMap with hΦ
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    rcases hM.eq_bot_or_eq_top (LinearMap.ker Φ) with hb | ht
    · exact hb
    · exfalso
      have hx : x₀ ∈ LinearMap.ker Φ := ht ▸ Submodule.mem_top
      have hval : Φ x₀ = a := by
        have h1 : (LinearMap.quotKerEquivOfSurjective ψ hsurj).symm x₀ =
            Submodule.Quotient.mk (1 : R) := by
          refine (LinearMap.quotKerEquivOfSurjective ψ hsurj).symm_apply_eq.mpr ?_
          simp [LinearMap.quotKerEquivOfSurjective, hψ, LinearMap.toSpanSingleton]
        simp [hΦ, h1, hφ, LinearMap.toSpanSingleton]
      exact ha0 (hval ▸ LinearMap.mem_ker.mp hx)
  refine ⟨LinearMap.range Φ, ?_, ⟨LinearEquiv.ofInjective Φ hΦinj⟩⟩
  exact (LinearEquiv.ofInjective Φ hΦinj).isSimpleModule_iff.mp hM

end Kasch

end DartLean

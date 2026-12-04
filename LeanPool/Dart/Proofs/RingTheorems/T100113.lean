/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.Proofs.RingTheorems.T343

/-! # `T100113` — a commutative domain is FPF iff it is semihereditary (Prüfer)

**Citation** (DaRT's `CITE_000702`, the citation of `LOG_000599`): C. Faith and S. Page, *FPF Ring
Theory*, LMS Lecture Note Series 88 (1984), Introduction, p. I.3: "a domain `R` is FPF iff `R` is
Prüfer" (commutative context; stated there without proof).

**Scope.**  The forward direction in fact only needs, over a
commutative ring, that the ideal is faithful (`projective_of_P79_left_of_faithful`), which a
nonzero ideal of a domain is.

Proof.  ← is `T343_left` (Prüfer ⟹ FPF).  ⟹: a nonzero f.g. ideal `I` of a domain is a faithful
f.g. module, so FPF gives a surjection `Iⁿ ↠ R`, i.e. `ψₖ : I → R`, `iₖ ∈ I` with
`∑ ψₖ(iₖ) = 1`.  Since `ψₖ(x) iₖ = ψₖ(iₖ) x` (`Ideal.mul_apply_comm`), `x = ∑ ψₖ(x) iₖ`: a finite
dual basis, so `I` is a direct summand of `Rⁿ`, hence projective. -/

@[expose] public section

universe u

namespace DartLean



section Comm

variable {R : Type u} [CommRing R]

/-- Over a commutative left FPF ring, every faithful finitely generated ideal is projective. -/
theorem projective_of_P79_left_of_faithful (h79 : P79.left R) (I : Ideal R) (hfg : I.FG)
    (hf : FaithfulSMul R I) : Module.Projective R I := by
  have hfin : Module.Finite R I := Module.Finite.iff_fg.mpr hfg
  obtain ⟨n, f, hs⟩ := h79 I hfin hf
  obtain ⟨v, hv⟩ := hs 1
  let ψ : Fin n → (I →ₗ[R] R) := fun k => f ∘ₗ LinearMap.single R (fun _ => I) k
  have hsum : ∑ k, ψ k (v k) = 1 := by
    rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    rfl
  let s : I →ₗ[R] (Fin n → R) := LinearMap.pi ψ
  let π : (Fin n → R) →ₗ[R] I :=
    ∑ k, (LinearMap.toSpanSingleton R I (v k)).comp (LinearMap.proj k)
  have H : π.comp s = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [π, s, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_sum,
      Submodule.coe_smul, smul_eq_mul, LinearMap.id_apply]
    calc ∑ k, ψ k x * (v k : R) = ∑ k, ψ k (v k) * (x : R) :=
          Finset.sum_congr rfl fun k _ => Ideal.mul_apply_comm I (ψ k) x (v k)
      _ = x := by rw [← Finset.sum_mul, hsum, one_mul]
  exact Module.Projective.of_split s π H

/-- In a commutative domain, left FPF ⟹ semihereditary. -/
theorem P71_left_of_P79_left [IsDomain R] (h79 : P79.left R) : P71.left R := by
  intro I hfg
  by_cases hI : I = ⊥
  · subst hI
    have : Subsingleton (⊥ : Ideal R) := Submodule.subsingleton_iff_eq_bot.mpr rfl
    exact Module.Projective.of_split (0 : (⊥ : Ideal R) →ₗ[R] (Fin 0 → R)) 0
      (LinearMap.ext fun x => Subsingleton.elim _ _)
  · obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    refine projective_of_P79_left_of_faithful h79 I hfg ⟨fun {r₁ r₂} h => ?_⟩
    have := congrArg Subtype.val (h ⟨y, hyI⟩)
    simp only [Submodule.coe_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ hy0 this

end Comm

variable {R : Type u} [Ring R]

/-- **T100113** (DaRT `variety: 1`, given `PROP_000001 ∧ PROP_000008`): *a commutative domain is
    FPF
(both sides) iff it is semihereditary (both sides)*. -/
@[dart_ring_theorem]
theorem T100113 :
    P1 R ∧ P8 R ∧ (P79.left R ∧ P79.right R) ↔ P1 R ∧ P8 R ∧ (P71.left R ∧ P71.right R) :=
  and_congr_right_iff.mpr fun hcomm => and_congr_right_iff.mpr fun hdom => by
  have h79 := RingProperty.left_iff_right_of_isMulCommutative (P := P79) hcomm
  have h71 := RingProperty.left_iff_right_of_isMulCommutative (P := P71) hcomm
  rw [← h79, ← h71, and_self, and_self]
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsDomain R := hdom
  exact ⟨fun h => P71_left_of_P79_left (R := R) h, fun h => T343_left ⟨hcomm, hdom, h⟩⟩

end DartLean

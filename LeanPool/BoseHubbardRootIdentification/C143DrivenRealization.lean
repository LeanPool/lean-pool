/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenDomainBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich

/-! The common-domain driven Bose–Hubbard Hamiltonian of Appendix B.1. -/

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace LinearPMap ComplexConjugate
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationSectorSum
  C143OccupationHamiltonian C143HamiltonianQuadraticDomain C143SectorHamiltonianClosure
universe u
variable {V : Type u} [Fintype V]

theorem inner_driveOnHalf (β : ℂ) (x y : Hilbert V)
    (hx : HalfNumberDomain x) (hy : HalfNumberDomain y) :
    ⟪driveOnHalf β x hx, y⟫_ℂ = ⟪x, driveOnHalf β y hy⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (inner_creationOnHalf none y x hy hx)
  rw [inner_conj_symm, inner_conj_symm] at h
  unfold driveOnHalf
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, starRingEnd_apply, starRingEnd_apply, star_star, inner_creationOnHalf,
    ← h, add_comm]

/-- The root drive restricted to the domain of the occupation Hamiltonian. -/
def driveMap (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) : (occupationHamiltonian G J U).domain →ₗ[ℂ] Hilbert V := by
  let D := (occupationHamiltonian G J U).domain
  let hs (x : D) : HalfNumberDomain (x : Hilbert V) := halfNumberDomain_of_quadratic
    ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU x).mp x.property)
  refine { toFun := fun x : D => driveOnHalf β x (hs x), map_add' := ?_, map_smul' := ?_ }
  · intro ψ φ
    unfold driveOnHalf creationOnHalf annihilationOnHalf
    have h : halfWeight ((ψ + φ : D) : Hilbert V) (hs (ψ + φ)) =
        halfWeight (ψ : Hilbert V) (hs ψ) + halfWeight (φ : Hilbert V) (hs φ) := by
      ext n
      change _ * (ψ.val n + φ.val n) = _ * ψ.val n + _ * φ.val n
      exact mul_add _ _ _
    simp only [h, map_add, smul_add]
    abel
  · intro a ψ
    simp only [RingHom.id_apply]
    unfold driveOnHalf creationOnHalf annihilationOnHalf
    have h : halfWeight ((a • ψ : D) : Hilbert V) (hs (a • ψ)) =
        a • halfWeight (ψ : Hilbert V) (hs ψ) := by
      ext n
      change (Real.sqrt (W n) : ℂ) * (a * ψ.val n) = a * ((Real.sqrt (W n) : ℂ) * ψ.val n)
      exact mul_left_comm _ _ _
    simp only [h, map_smul, smul_comm β a, smul_comm (star β) a, smul_add]

/-- The setting A(β), with its physical occupation drive and the actual drift domain. -/
def drivenHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) : Hilbert V →ₗ.[ℂ] Hilbert V where
  domain := (occupationHamiltonian G J U).domain
  toFun := (occupationHamiltonian G J U).toFun + driveMap G J U hJ hU β

theorem drivenHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Hilbert V) :
    ψ ∈ (drivenHamiltonian G J U hJ hU β).domain ↔ QuadraticNumberDomain ψ :=
  occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ

/-- Read back the literal action on the common domain. -/
theorem drivenHamiltonian_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (x : (occupationHamiltonian G J U).domain)
    (hx : HalfNumberDomain (x : Hilbert V)) :
    (drivenHamiltonian G J U hJ hU β).toFun x =
      (occupationHamiltonian G J U).toFun x + driveOnHalf β (x : Hilbert V) hx := rfl

section Perturbation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Apply Kato–Rellich to the same-domain perturbation with the checked relative bound. -/
theorem commonDomain_selfAdjoint (H : E →ₗ.[ℂ] E) (hH : IsSelfAdjoint H)
    (D : H.domain →ₗ[ℂ] E) (C : ℝ) (_hC : 0 ≤ C)
    (hD : ∀ x : H.domain, ‖D x‖ ≤ (1 / 4 : ℝ) * ‖H x‖ + C * ‖(x : E)‖)
    (hDsym : ∀ x y : H.domain, ⟪D x, (y : E)⟫_ℂ = ⟪(x : E), D y⟫_ℂ) :
    IsSelfAdjoint (⟨H.domain, H.toFun + D⟩ : E →ₗ.[ℂ] E) := by
  let P : E →ₗ.[ℂ] E := ⟨H.domain, D⟩
  have hP : P.IsFormalAdjoint P := hDsym
  have hbound : P.IsRelativelyBounded H C (1 / 4) := by
    refine ⟨le_rfl, fun x => ?_⟩
    change ‖D x‖ ≤ C * ‖(x : E)‖ + (1 / 4 : ℝ) * ‖H x‖
    rw [add_comm]
    exact hD x
  have heq : H + P = (⟨H.domain, H.toFun + D⟩ : E →ₗ.[ℂ] E) :=
    LinearPMap.ext hbound.domain_add (fun _ _ _ => rfl)
  rw [← heq]
  exact hH.add_of_isRelativelyBounded hP hbound (by norm_num)

end Perturbation

/-- The driven operator is self-adjoint on the exact common quadratic-number domain. -/
theorem drivenHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    IsSelfAdjoint (drivenHamiltonian G J U hJ hU β) := by
  obtain ⟨C, hC, hB9⟩ := drive_relative_bound G J U hJ hU β (1 / 4) (by norm_num)
  let H : Hilbert V →ₗ.[ℂ] Hilbert V := occupationHamiltonian G J U
  let D : H.domain →ₗ[ℂ] Hilbert V := driveMap G J U hJ hU β
  have hH : IsSelfAdjoint H := occupationHamiltonian_selfAdjoint G J U
  have hD (x y : H.domain) :
      ⟪D x, (y : Hilbert V)⟫_ℂ = ⟪(x : Hilbert V), D y⟫_ℂ := by
    have hx : (x : Hilbert V) ∈ (occupationHamiltonian G J U).domain := x.property
    have hy : (y : Hilbert V) ∈ (occupationHamiltonian G J U).domain := y.property
    have hxq : QuadraticNumberDomain (x : Hilbert V) :=
      (occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU (x : Hilbert V)).mp hx
    have hyq : QuadraticNumberDomain (y : Hilbert V) :=
      (occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU (y : Hilbert V)).mp hy
    exact inner_driveOnHalf β (x : Hilbert V) (y : Hilbert V)
      (halfNumberDomain_of_quadratic hxq) (halfNumberDomain_of_quadratic hyq)
  exact commonDomain_selfAdjoint H hH D C hC hB9 hD

end AbPhLean.C143DrivenDomain

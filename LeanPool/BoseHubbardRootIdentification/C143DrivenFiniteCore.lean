/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenRealization
public import Mathlib.Topology.Sequences

/-! Graph approximation by the actual finite occupation core of the driven setting. -/

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace LinearPMap ComplexConjugate Topology
namespace AbPhLean.C143DrivenDomain
open Filter LinearPMap C143UncappedLadderCore C143OccupationHilbert
  C143OccupationHamiltonian C143HamiltonianQuadraticDomain C143FiniteCoreHamiltonianFidelity
universe u
variable {V : Type u} [Fintype V]

/-- The concrete A(β) restricted to the accepted finite occupation submodule. -/
def finiteDrivenHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) : Hilbert V →ₗ.[ℂ] Hilbert V :=
  (drivenHamiltonian G J U hJ hU β).domRestrict (finiteOccupationHamiltonian G J U).domain

theorem finiteDrivenHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    ((finiteDrivenHamiltonian G J U hJ hU β).domain : Set (Hilbert V)) =
      Set.range (embedCore (V := V)) := by
  have hT : finiteOccupationHamiltonian G J U ≤ occupationHamiltonian G J U := by
    rw [occupationHamiltonian_eq_closure]
    exact (finiteOccupationHamiltonian G J U).le_closure
  change (((finiteOccupationHamiltonian G J U).domain ⊓ (occupationHamiltonian G J U).domain :
    Submodule ℂ (Hilbert V)) : Set (Hilbert V)) = _
  rw [inf_eq_left.mpr hT.1]
  exact finiteOccupationHamiltonian_domain G J U

/-- The realized operator agrees with the literal finite occupation actions. -/
theorem drivenHamiltonian_embedCore (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Core V) :
    drivenHamiltonian G J U hJ hU β
      ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩ =
    embedCore (coreHamiltonian G J U ψ +
      (β • creation none ψ + (star β) • annihilation none ψ)) := by
  let x := coreDomainMap G J U ψ
  let hx : HalfNumberDomain (embedCore ψ) := halfNumberDomain_embedCore ψ
  change occupationHamiltonian G J U x + driveOnHalf β (embedCore ψ) hx = _
  have hH : occupationHamiltonian G J U x = embedCore (coreHamiltonian G J U ψ) :=
    LinearMap.congr_fun (occupationCoreAction_eq G J U) ψ
  rw [hH]
  unfold driveOnHalf
  simp only [_root_.map_add, _root_.map_smul, creationOnHalf_embedCore,
    annihilationOnHalf_embedCore]

section RelativeCore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem shared_core (H T : E →ₗ.[ℂ] E) (hH : H = T.closure)
    (hTc : T.IsClosable) (D : H.domain →ₗ[ℂ] E)
    (C : ℝ) (hD : ∀ x : H.domain, ‖D x‖ ≤ ‖H x‖ + C * ‖(x : E)‖)
    (A : E →ₗ.[ℂ] E) (hA : A = ⟨H.domain, H.toFun + D⟩) (hsa : IsSelfAdjoint A) :
    A = (A.domRestrict T.domain).closure := by
  subst A
  let A : E →ₗ.[ℂ] E := ⟨H.domain, H.toFun + D⟩
  let S := A.domRestrict T.domain
  have hTH : T ≤ H := T.le_closure.trans hH.ge
  have hDS : S.domain = T.domain := inf_eq_left.mpr hTH.1
  have hSle : S ≤ A := domRestrict_le
  have hSc : S.IsClosable := hsa.isClosed.isClosable.leIsClosable hSle
  have hScle : S.closure ≤ A := by
    apply LinearPMap.le_of_le_graph
    rw [← hSc.graph_closure_eq_closure_graph]
    exact S.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hSle) hsa.isClosed
  apply le_antisymm _ hScle
  apply le_of_le_graph
  rintro ⟨v, w⟩ hp
  obtain ⟨x, hv, hw⟩ := A.mem_graph_iff.mp hp
  dsimp only at hv hw
  subst v
  subst w
  let xT : T.closure.domain := ⟨x, hH.le.1 x.property⟩
  have hxT : ((x : E), H x) ∈ closure (T.graph : Set (E × E)) := by
    rw [← Submodule.topologicalClosure_coe, hTc.graph_closure_eq_closure_graph,
      hH.le.2 (x := x) (y := xT) rfl]
    exact T.closure.mem_graph xT
  obtain ⟨pairs, hpairs, hlim⟩ := mem_closure_iff_seq_limit.mp hxT
  choose ys hfst hsnd using fun n => T.mem_graph_iff.mp (hpairs n)
  have hy : Tendsto (fun n => (ys n : E)) atTop (𝓝 (x : E)) := by
    simpa only [hfst] using hlim.fst_nhds
  have hyT : Tendsto (fun n => T (ys n)) atTop (𝓝 (H x)) := by
    simpa only [hsnd] using hlim.snd_nhds
  let yH (n : ℕ) : H.domain := ⟨ys n, hTH.1 (ys n).property⟩
  let yS (n : ℕ) : S.domain := ⟨ys n, hDS.symm ▸ (ys n).property⟩
  let xH : H.domain := x
  have hyH : Tendsto (fun n => H (yH n)) atTop (𝓝 (H xH)) := by
    convert hyT using 1
    funext n
    exact (hTH.2 (x := ys n) (y := yH n) rfl).symm
  have hyD : Tendsto (fun n => D (yH n)) atTop (𝓝 (D xH)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp hyH).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul C)
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    simpa only [_root_.map_sub, LinearPMap.map_sub, Submodule.coe_sub] using hD (yH n - xH)
  have hyA : Tendsto (fun n => S (yS n)) atTop (𝓝 (A x)) := by
    have he (n : ℕ) : S (yS n) = H (yH n) + D (yH n) :=
      hSle.2 (x := yS n) (y := yH n) rfl
    have hAx : A x = H xH + D xH := rfl
    simpa only [he, hAx] using hyH.add hyD
  have hp : ((x : E), A x) ∈ closure (S.graph : Set (E × E)) :=
    mem_closure_of_tendsto (hy.prodMk_nhds hyA) (Eventually.of_forall fun n => S.mem_graph (yS n))
  change ((x : E), A x) ∈ (S.closure.graph : Set (E × E))
  rw [← hSc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  exact hp
end RelativeCore

/-- The finite occupation restriction is a core of the actual self-adjoint driven setting. -/
theorem drivenHamiltonian_eq_closure (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) :
    drivenHamiltonian G J U hJ hU β = (finiteDrivenHamiltonian G J U hJ hU β).closure := by
  let H := occupationHamiltonian G J U
  let T := finiteOccupationHamiltonian G J U
  let A := drivenHamiltonian G J U hJ hU β
  let F : H.domain →ₗ[ℂ] Hilbert V := A.toFun
  let D : H.domain →ₗ[ℂ] Hilbert V := F - H.toFun
  have hAe : A = (⟨H.domain, H.toFun + D⟩ : Hilbert V →ₗ.[ℂ] Hilbert V) := by
    have he : H.toFun + D = F := by
      change H.toFun + (F - H.toFun) = F
      rw [← add_sub_assoc, add_sub_cancel_left]
    exact congrArg
      (fun f : H.domain →ₗ[ℂ] Hilbert V => (⟨H.domain, f⟩ : Hilbert V →ₗ.[ℂ] Hilbert V))
      he.symm
  obtain ⟨C, _, hB9⟩ := drive_relative_bound G J U hJ hU β 1 (by norm_num)
  have hD (x : H.domain) : ‖D x‖ ≤ ‖H x‖ + C * ‖(x : Hilbert V)‖ := by
    let hx : HalfNumberDomain (x : Hilbert V) := halfNumberDomain_of_quadratic
      ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU x).mp x.property)
    change ‖H x + driveOnHalf β (x : Hilbert V) hx - H x‖ ≤ _
    rw [add_sub_cancel_left]
    simpa only [one_mul] using hB9 x
  exact shared_core H T (occupationHamiltonian_eq_closure G J U)
    (finiteOccupationHamiltonian_closable G J U) D C hD A hAe
    (drivenHamiltonian_selfAdjoint G J U hJ hU β)

end AbPhLean.C143DrivenDomain

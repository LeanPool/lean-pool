/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveBased
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveHomeo
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveLift
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanPoint

/-!
# Initial normalization for finite triangular targets

Start with a homotopy factorization through a two-dimensional nerve.
The only assumption on its presentation is the ambient condition on
all triangle relators, before restricting to the image. No information
about a decomposition or a presentation of the source is required.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect
universe u

namespace Nerve
variable {Y : Type*} {J : Type} [Fintype J] [LinearOrder J]
    {U : J → Set Y} {A : Stage.{u}}

theorem normalize_map {Z : Type*} [TopologicalSpace Z] (neU : ∀ j, (U j).Nonempty) (two : Two U)
    (amb : Ambient.{u} (relation U)) (fa : CWComplex.Finite A.carrier)
    (ca : ConnectedSpace A.carrier) (f : C(A.carrier, Z))
    (hf : ¬ f.Nullhomotopic) (a : C(A.carrier, Nerve U)) (b : C(Nerve U, Z))
    (ha : f.Homotopic (b.comp a)) :
    ∃ m : Model.{u}, m.Marked ∧ ∃ (p : C(A.carrier, m.src.carrier))
      (r : C(m.tgt.carrier, Z)), (∀ x, Function.Surjective (FundamentalGroup.map p x)) ∧
        f.Homotopic (r.comp (m.f.comp p)) := by
  let : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  let := A.localPathConnected
  let : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  obtain ⟨n, V, φ, g, C, R, hom⟩ := factor a
  let := R.connected
  obtain ⟨i, _⟩ := cover V (Classical.arbitrary (Nerve V))
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨S, points⟩ := C.plan.space_based.{u}
  obtain ⟨D⟩ := C.charts S R.ne
  let e := D.homeo (C.two two)
  have sc := e.symm.surjective.connectedSpace e.symm.continuous
  let p : C(A.carrier, S.A.stage.carrier) := ⟨fun x => e.symm (g x),
    e.symm.continuous.comp g.continuous⟩
  have ep (x) : e (p x) = g x := e.apply_symm_apply _
  have geo : D.map.comp p = g := ContinuousMap.ext ep
  obtain ⟨r, hr⟩ := C.based_factor S R.ne neU D points b
  have step : f.Homotopic (b.comp (C.push.comp g)) := ha.trans ((ContinuousMap.Homotopic.refl
    b).comp hom)
  rw [← geo] at step
  have comm : f.Homotopic (r.comp (S.f.comp p)) := step.trans (hr.comp (.refl p))
  obtain ⟨edge⟩ := S.hasEdge (essential_of_factor p r comm hf)
  obtain ⟨idx⟩ := C.plan.index
  exact ⟨idx.model S sc edge, idx.marked S sc edge (C.ambient amb),
    p, r, R.epi.change e p ep, comm⟩

end Nerve

end WhiteheadDirect

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Site.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PreRaw.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Image
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Rich
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Product
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Room
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.NeutralScale
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Assembly.Catalyst
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Send
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Provided
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.First.Lift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.First.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PreRaw.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Assemble
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.Recovery
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.Return
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Site.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Finish
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Endpoint
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Match.TraceStep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.RichProof

/-! # Wiring of the service interfaces -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Filter C11

private theorem record
    (C N : Sheet)
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength] [C.Linear KB] [C.Compatible KB]
    [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact] [N.Length] [N.Complete]
    [N.ProductLength] [N.Linear KB] [N.Compatible KB]
    [C.Catalytic] (hp : HasPerm N) (hg : GridRich N)
    (β : Beta) (G : Guard C) (h : ∀ ε > 0, StageA.Request C N β ε G) :
    ∃ A : ℕ → StageA C, StageA.ValidSeq β atTop A ∧ ∀ n, G.Holds (A n).raw := by
  obtain ⟨K,γ,hK,hγ,hget⟩ := StageA.GoodStep.exists_stage C N hp hg
  obtain ⟨ε,_,hε,hsmall⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A grow val gd using fun n => hget (hε n) (h _ (hε n)) n
  exact ⟨A, ⟨tendsto_atTop_mono grow tendsto_id, K,γ,ε,hK,hγ,hsmall,fun n => ⟨(hε n).le,val n⟩⟩, gd⟩

public instance spine : Spine := by
  constructor
  intro W V _ _ _ _ _ hp Uj _ J _ δ _ _ G hG a r _ _
  have := QueryService.law hG r
  have := r.limit.fullScale
  have := FirstVarService.out r.limit
  have := ReturnService.wing r.limit
  have := WingLiftService.out r.limit
  have := RecoveryService.out r.limit
  have := EndpointService.out r.limit
  have := VarService.out r.limit
  have sites := SitesService.sites r.limit
  obtain ⟨ι, U, _, D, _, _, L, _, _, M, Φ, _, _, _, _, _, ext, hext, hall⟩ :=
    SlotTheory.provides δ hG r
  let gd := M.worldGuard r.limit.beta
  have hreq : ∀ ε > 0, StageA.Request D.G r.limit.N r.limit.beta ε gd := by
    intro ε hε
    refine Assembly.request _ sites Φ gd (fun g => ?_) hε
    obtain ⟨S, E, _, law, nat, run, seat, ready⟩ := hall g
    exact ⟨S, E, law, nat, run, GatewayService.gateway hG _ hext law seat ready⟩
  have := L.catalytic δ.toMap
  have hp' : HasPerm r.limit.N :=
    HasPerm.MapService.transfer (UP.diag NW.ul W.N) hp
  have hg : GridRich r.limit.N := GridRich.Service.rich NW.ul W.N (by
    obtain ⟨X,h⟩ := W.N.exists_rk_eq (r := 1/2) (by norm_num)
    exact ⟨X, by rw [h]; norm_num⟩)
  obtain ⟨A, valid, grd⟩ := record _ _ hp' hg _ _ hreq
  exact ⟨ι, U, inferInstance, D, inferInstance, inferInstance, L,
    inferInstance, inferInstance, M, r.limit.beta, A, rfl, valid, grd⟩

end OAI.NumberTheory.BSD.RADCOM.C10

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.Layer
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slice.Tensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Flow
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Endpt.Align
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Reg
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Provided
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Hat.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.GearProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UI.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.RawProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.Transfer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.Match

/-!
# Assembly of the renewal step

The matching of a built renewal line (`BuildMatchTheory`) gives `AbilityTheory`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter Topology
universe u

variable {W D : Coh} [W.Here] [D.Here]

section
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
  {L : Limit U (fun _ => W) D} [L.Here]
  {S : GoodSet} {G : QGroup} {C : Clock L S G} [C.i.Here]

private theorem Line.renew (l : Line C) (F : PhaseRF W S G) :
    ∃ F' : PhaseRF D S G, F.Ready C.R →
      F'.Ready (C.R.push C.i.toStrong) ∧ Protect C.i.toMap l.j.tgt l.t F F' ∧
      ∃ a : L.Cover (l.raw F) F'.fam, Line.Build a := by
  by_cases h : F.Ready C.R
  · obtain ⟨Y,a,b⟩ := l.build h
    have g : Gear C.i.toMap l.j.tgt l.t F Y :=
      ⟨BuildMatchTheory.matching b, b.rf, b.rho, fun ht {_ _} hx => b.transfer ht hx, b.upper⟩
    obtain ⟨F',rfl,p,r⟩ :=
      GearTheory.ready C.i.toStrong l.input.neutral l.input.rank h g
    exact ⟨F', fun _ => ⟨r,p,a,b⟩⟩
  · exact ⟨⟨0,fun _ _ _ => Ob.id _,F.intensity,fun _ _ _ => ⟨rfl,rfl⟩⟩,
      fun hh => False.elim (h hh)⟩

private theorem Line.result (l : Line C) :
    ∃ renew, Event C.i.toMap (·.Ready C.R) (·.Ready (C.R.push C.i.toStrong))
      l.j.tgt l.t renew ∧
    ∀ F B P w, F.Ready C.R → P ≤ B.profile → F.Test P →
      ∃ (x : L.BLink), Layer C.i.toMap l.j.tgt l.t F (renew F) B P w x.tgt ∧
        ∃ u, (C.spool (F.prRack C.R B P) w).Thread l.s l.n l.j.g u x := by
  choose renew r using Line.renew l
  refine ⟨renew, ⟨l.input.neutral, l.input.rank,
    fun h => (r _ h).1, fun h => (r _ h).2.1, ?_⟩, ?_⟩
  · intro F₁ F₂ h₁ h₂ f hf
    obtain ⟨_,p₁,_,b₁⟩ := r F₁ h₁
    obtain ⟨_,p₂,_,b₂⟩ := r F₂ h₂
    obtain ⟨g,hg,e⟩ := b₁.hom b₂ hf
    exact ⟨g,p₁.isHom p₂ hf hg e,e⟩
  · intro F B P w h le test
    obtain ⟨_,p,_,b⟩ := r F h
    exact b.layer p ⟨test,le⟩ w

end

instance abilityTheory : AbilityTheory.{u} where
  ability := by
    intro ι _ U _ W D _ _ _ _ _ _ L _ i _ S G R c hc
    obtain ⟨n,hn⟩ := FreeUl.exists_tendsto (U := U)
    let f := Infinite.natEmbedding S
    have ht : Tendsto (fun k => (f (n k)).val) U cofinite :=
      (Subtype.val_injective.comp f.injective).tendsto_cofinite.comp
        (Nat.cofinite_eq_atTop.symm ▸ hn)
    let C : Clock L S G :=
      ⟨i,R,c,hc,_,fun k => (f (n k)).property,
       fun q => (ht.eventually (eventually_cofinite_ne q)).mono fun _ => Ne.symm⟩
    have : C.i.Here := inferInstanceAs i.Here
    refine ⟨fun F B P => C.spool (F.prRack R B P), ?_, ?_⟩
    · intro F B P w h le test
      exact (PhaseRF.Ready.valid_spool C h ⟨test,le⟩ w : _)
    · intro s m j t h
      exact (Line.result (C := C) ⟨s,m,j,t,h⟩ : _)

end OAI.NumberTheory.BSD.RADCOM.Renew

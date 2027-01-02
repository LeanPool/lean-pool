/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Flat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.RepsDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.LimitHere
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Iteration.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Linear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Iteration.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.FlatProof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Service

/-!
# Outer limit installer for C11

New limit on final index-at-Top. Equip output with linearity
over KB and over ℂ (compatible representatives), flatten,
obtain extending Rig.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Coh Diag

/-- Task class installing the outer limit over `ℕ`, yielding a linear extension of the rig. -/
public class Installer : Prop where
  install {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [V.Linear KB] [D.Linear KB]
    {G : QGroup} {F : W.Strong V} {Φ : CoreAction W G}
    {L : Joint U V D} [Shifted L] [L.Linear KB]
    (rig : Rig F L Φ)
    (u : Ultrafilter ℕ) [FreeUl u] :
    FreeUl (fubiniOn u (fun _ => U) Prod.mk) ∧
    ∃ D' : Coh, ∃ _ : D'.Here, ∃ _ : D'.Linear KB,
    ∃ _ : D'.Linear ℂ, ∃ _ : D'.Tower KB ℂ,
    ∃ M : Joint u D D',
    ∃ N : Joint (fubiniOn u (fun _ => U) Prod.mk) V D',
    ∃ ν : Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N,
    ∃ R : ScalarReps u KB ℂ,
    ∃ rig' : Rig F N Φ,
      Shifted M ∧ M.Linear KB ∧ R.Compatible M.g ∧
      Shifted N ∧ N.Linear KB ∧ Rig.Flat ν (fun _ => rig) rig'

public instance installer :
    Installer where
  install {ι U} _ {W V D} _ _ _ _ _ {_ _ _ L} _ _ rig u _ := by
    have : FreeUl (fubiniOn u (fun _ => U) Prod.mk) := fubiniOn.free fubiniOn.inj_prod
    obtain ⟨D', _, ⟨M⟩⟩ := Limit.Theory.exists_limit u (fun _ => D)
    obtain ⟨p,hp⟩ := M.exists_here
    let := p.here
    have : M.Here := hp
    have : Shifted M := ⟨(M.place none).toLines⟩
    obtain ⟨b,_⟩ := M.exists_linear KB
    obtain ⟨R⟩ := ScalarReps.exists_complex (U := u) (k := KB) FreeUl.exists_tendsto
    obtain ⟨c,t,hR⟩ := M.exists_extension R
    obtain ⟨N, ⟨ν⟩⟩ := Limit.FlattenTheory.exists_flatten
      fubiniOn.inj_prod (fun _ => V) (fun _ => L) M
    refine ⟨inferInstance, D', p.here, b, c, t, M, N, ν, R, Rig.flatten ν (fun _ => rig),
      inferInstance, inferInstance, hR, ⟨?_⟩, ?_, Rig.flat_flatten _ _⟩
    · exact (ν.lines_iff (fun _ => Shifted.lines)).mpr Shifted.lines
    · exact (ν.linear_iff KB).mpr inferInstance

end OAI.NumberTheory.BSD.RADCOM.C11

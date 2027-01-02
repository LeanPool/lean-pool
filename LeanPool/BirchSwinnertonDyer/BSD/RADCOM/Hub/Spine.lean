/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Stage

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Keep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Push
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Pads
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PhaseTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Persist.Task
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.Task
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Service

import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Tower
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.DiagHere
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Scaled
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Transform
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.TransportBook
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheoryProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.ConstructionProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Complete
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.StageProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.PushProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.PadsProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Persist.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.Optimizer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Install
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.StageProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.StageProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Finish
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Conclusion
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Push.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.Task.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.StageProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Wiring
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.SpineBuild
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Combine

/-!
# Some side conditions
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Spine

open Sheet Diag

theorem perm (W : Coh) [W.Coords] (sep : ∃ d, Sep.CatSep d W.N) :
    HasPerm W.N := by
  let := W.N.restrictLinear ℚ KB
  obtain ⟨_, h⟩ := sep
  exact PermService.hasPerm h

theorem saturated
    {ι : Type 1} {U : Ultrafilter ι} {V D : Coh} [V.Here] [D.Here]
    (N : Joint U V D) [N.Here] (good : IsGoodUl U) :
    D.IsoSat D.place :=
  Coh.IsoSatService.sat N good D.place fun r => ⟨_, N.place r⟩

theorem scalars
    {ι : Type 1} {U : Ultrafilter ι} {V D : Coh} [V.Coords] [D.Coords]
    (N : Joint U V D) [N.Linear KB] (free : FreeUl U) :
    Nonempty (D.Linear ℂ) := by
  obtain ⟨rep⟩ := ScalarReps.exists_complex (U := U) (k := KB) FreeUl.exists_tendsto
  obtain ⟨s, _⟩ := N.exists_extension rep
  exact ⟨s⟩

/-- The W→V extension with coordinates. -/
theorem inner
    (W : Coh) [W.Coords] :
    ∃ (Uj : Ultrafilter ℕ), FreeUl Uj ∧
    ∃ (V : Coh) (_ : V.Coords) (J : Joint Uj W V),
      Shifted J ∧ ∃ δ : J.Const, δ.Coords := by
  let Uj : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have jf : FreeUl Uj := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨V, core, J⟩ := Coh.Limit.Theory.exists_limit Uj (fun _ => W)
  obtain ⟨J⟩ := J
  obtain ⟨h, hh⟩ := J.exists_here
  let := h.here
  have jh : J.Here := hh
  have js : Shifted J := ⟨(J.place none).toLines⟩
  let δ := J.const
  obtain ⟨c, dc⟩ := Coh.CoordTheory.push_more δ.toStrong
  exact ⟨Uj, jf, V, c.coords, J, js, δ, dc⟩

/-! ### Variation and Gram families (stages C10 and C11) -/

theorem calibrate
    {W V : Coh} [W.Coords] [V.Coords] [W.Scaled]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J] (δ : J.Const) [δ.Coords]
    {a : ℕ} (ha : 0 < a) {G : QGroup} (hG : G.Full) (hp : HasPerm W.N)
    {Φ : CoreAction W G} [Φ.Optimal] (pad : Φ.PadSupply)
    (room : ∃ r : C10.Room W G a, r.Φ = Φ ∧ r.Good) :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D₀ : Coh) (_ : D₀.Here) (_ : D₀.Linear KB),
    ∃ L : Joint U V D₀, Shifted L ∧ L.Linear KB ∧
    ∃ (R : Rig δ.toStrong L Φ) (c : C12.CalBase D₀ a (Fin (4*a)) (ZSeq G ι)),
      c.Valid R := by
  obtain ⟨r, rfl, _⟩ := room
  obtain ⟨_, _, _, _, _, _, _, _, _, rig, β, A, hb, hA, guard⟩ :=
    C10.Spine.realize hp δ hG r
  exact C11.Stage.realize hG pad δ rig ha hb hA guard

/-! ### Spine -/

end OAI.NumberTheory.BSD.RADCOM.Spine

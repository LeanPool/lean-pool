/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.AmplifyBuild
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.ExecuteBuild
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.LiftBuild
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.InstallBuild
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Combine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PhaseTask.Consequences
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
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spine
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.SpineBuild

/-! # Consequences of `Spine` -/

namespace OAI.NumberTheory.BSD.RADCOM.Spine

open Sheet Diag

public theorem lowerShort : LowerShort := by
  classical
  intro E a ha hord
  obtain ⟨T, rfl, _, _, ⟨_⟩⟩ := Tower.exists_tower E
  -- One system for both colors.
  let s : Finset Curve := {T.E, Curve.aux}
  have mem (h : Color) : h.curve T.E ∈ s := by cases h <;> simp [s]
  obtain ⟨P, W, _, _, _, _, _, _, _, book, sep, packet⟩ :=
    C04.Construction.simultaneous s ⟨_, mem .E⟩
  obtain ⟨⟨Y, hY, tag⟩, K, hK, supply⟩ :=
    C06.Stage.build T W P sep (fun h => packet _ (mem h))
  -- Phases with common rotation.
  have primes := fun h => (packet _ (mem h)).1
  have input : C07.Input P Y K := ⟨primes, hY, tag, hK, supply⟩
  obtain ⟨G, R, _, hG, haar, trc, ready, _, primed⟩ := C07.Stage.build input
  -- Energy, volume; action in W (optimal since law + tapes).
  obtain ⟨tapes, room⟩ := C09.Spine.room ha hord hG trc ⟨_, ready⟩
  have law := Rotation.rotor_law haar
  -- Inner limit W→V; variation and Gram families in D₀ over V.
  obtain ⟨_, _, V, _, J, _, δ, _⟩ := Spine.inner W
  obtain ⟨_, U, _, D₀, _, _, L, _, _, _, _, valid⟩ :=
    calibrate δ ha hG (perm W sep) R.rotor.padSupply room
  -- Persistence in V (incl optimal action).
  let F := δ.toStrong
  have _ := J.torComplete
  have _ := F.scaled
  have book' := BookData.Keep.strong F book
  let R' := R.push F
  let Y' := Y.push F.n
  have hY' : Y'.Good := hY.pushT F.n
  have haar' : R'.Haar := haar.push F
  have trc' := trc.push F
  have _ : RLimitTheory.{0} := inferInstance
  have primed' : PhaseV.PrimedAll Y' K R' := C07.Stage.push primed (primes .E) F
  have pres := C08.Persistence.preserve F R R' haar haar' (fun _ _ => rfl)
  have law' := Rotation.rotor_law haar'
  have tapes' : R'.rotor.HasTapes := (ready.push F).toPrefull.hasTapes
  -- Final limit D over V.
  obtain ⟨_, _, D, _, _, N, i, good, _, _, ⟨flatten⟩, _, _, _⟩ := C12.Installer.install L
  have _ := N.torComplete
  have _ := i.toStrong.scaled
  have book'' := BookData.Keep.strong i.toStrong book'
  have sat := saturated N good
  -- Align using splitting over U.
  have _ := Split.Spine.splitting W U
  obtain ⟨S, _, calib, aligned⟩ :=
    C12.Stage.align T ha hG R' R'.rotor.padSupply pres valid flatten i hY'
  -- Translations → points.
  have setup : C13.Setup T D R' :=
    ⟨primes .E _, primes .M _, hG, haar', trc', sat⟩
  obtain ⟨mix, _, _, _, _, _⟩ :=
    C13.Stage.exists_mix i.toStrong Y' R' K S setup primed' calib aligned
  exact C15.Stage.points P mix ⟨ha, sat, book'', scalars N good.free, setup.good, setup.aux⟩

end OAI.NumberTheory.BSD.RADCOM.Spine

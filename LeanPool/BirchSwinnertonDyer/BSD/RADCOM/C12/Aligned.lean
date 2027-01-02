/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Spectrum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Output
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QScalar

/-! # Aligned spectra and pairings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Spectrum

open scoped Quaternion

variable {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
variable {P : GoodSet} {G : QGroup}

/-- A renewal output that is valid for the given colours and mixes axis `j` with each quaternion
basis direction shown by the spectrum. -/
structure Pairing (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) (j : Fin a) (x : ℕ)
    (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {H v y} (k : Fin 4) :
    S.Shows H v → H.supp = {y} → v y = Pi.single j (qb k) → x ≠ y →
      o.Mixes old x y H (fun z => ‖z.s + qb k‖ ^ 2)

/-- For each axis and each point of colour `E` there is a renewal output pairing it with the
spectrum. -/
structure Aligned (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop where
  axis (j : Fin a) {x} : color x = .E → ∃ o, S.Pairing i old new j x o

end OAI.NumberTheory.BSD.RADCOM.C12.Spectrum

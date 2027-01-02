/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Task
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Existence
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Charge
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Product
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Extend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.ExtendSym
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.RegPP

/-! # Discharging the abelization task -/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

public instance theory : AbelTheory where
  abel := abel
  tensor := tensor
  extend := fun j => fun F => fun inj dom => extend_aux j F inj dom (fun H _ _ => ⟨H.regPP⟩)
  extend_sym h := extend_sym h
  extend_iso h := extend_iso h
  trans_ext := fun j => fun h => trans_ext j h
  monoidal := fun j => fun η hu hs => monoidal j η hu hs
  charge := fun j => fun q => charge j q
  length j := length j
  ranked j := ranked j
  complete j := complete j
  product_length j := product_length j

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

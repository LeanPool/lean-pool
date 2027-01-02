/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Mechanism
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Dense
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.DenseBundle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover

/-! # Sections are detected by field points -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open AG AG.Space

variable (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]

private lemma dense_curve : (E.X F).Dense Set.univ := by
  have := UnaryCover.infinite E F
  have := Infinite.of_injective _ (E.points F).injective
  exact Curve.dense_of_infinite Set.infinite_univ

lemma detect_curve : Detect (E.X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (dense_curve E F).eq_hom_value hs ht (fun _ _ => e _)

variable {ι : Type}

lemma detect_pi (E : ι → Curve) [∀ i, (E i).Smooth F] :
    Detect (pi fun i => (E i).X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (Dense.pi (fun i => dense_curve (E i) F)).eq_hom_value hs ht (fun _ _ => e _)

end OAI.NumberTheory.BSD.RADCOM.UnaryAux

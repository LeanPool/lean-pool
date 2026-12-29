/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Word
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Lift
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Algebra
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.TensorAction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.WordFamily
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-!
# Construction from seed
-/

namespace OAI.NumberTheory.BSD.RADCOM.Mix

lemma Interpolated.core {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] {a : ℕ}
    (M : Mix T W a) [M.Interpolated] : M.Core where
  pen_marker {b} hb he := by
    simpa only [show b.front = b from Frame.ext rfl he.symm] using M.pen_front hb
  mult_marker := Interpolated.marker M
  mult_baseMult := Interpolated.baseMult M
  integral := Interpolated.cost
  mult_congr := Interpolated.congr M
  mult_one := Interpolated.one M
  mult_mul := Interpolated.mul M
  mult_zero := Interpolated.zero M
  mult_add := Interpolated.add M
  mult_natural := M.gm_mult
  mult_tensor := Interpolated.tensor M

public instance construction : Construction where
  extend A h := by
    obtain ⟨M,_,e⟩ := h.exists_preliminary
    obtain ⟨N,eq,_⟩ := Lift.interpolate M
    exact ⟨N, Interpolated.core N, eq.symm ▸ e⟩

end OAI.NumberTheory.BSD.RADCOM.Mix

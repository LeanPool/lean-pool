/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Upgrade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheoryProof

/-! # Consequences of `CoordTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

namespace CoordTheory
variable {W V : Coh}

lemma map_coords_dense [W.Coords] [V.Coords] [W.Dense] (F : W.Map V)
    (h : F.PreservesLit W.lit V.lit) : F.Coords := by
  have : F.Here := map_here F (fun r t => by
    rw [← W.lit_line, ← V.lit_line]
    exact h.line (by simp))
  exact map_coords F h

lemma push_more [W.Coords] [V.Here] (F : W.Strong V) [F.Here] :
    ∃ d : V.AddCoords, let := d.coords; F.Coords := by
  obtain ⟨L,hL⟩ := push_lit F W.lit
  obtain ⟨d,hd⟩ := install L (fun r t => by
    rw [← hL.line (by simp), W.lit_line]
    exact (F.place r).line t)
  let := d.coords
  have hd : V.lit = L := hd
  subst L
  exact ⟨d, map_coords F.toMap hL⟩

lemma push_coords [W.Coords] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : V.CoordsData, let := d.coords; F.Coords := by
  obtain ⟨d,hd⟩ := push_here F
  let := d.here
  have : F.Here := hd
  obtain ⟨e,he⟩ := push_more F
  exact ⟨⟨d,e⟩,he⟩

lemma trim_coords [W.Core] [V.Coords] [W.Dense] [W.Trimmed] [W.TorComplete]
    (F : W.Strong V) [F.Trim] :
    ∃ d : W.CoordsData, let := d.coords; F.Coords := by
  obtain ⟨L,hL⟩ := trim_lit F V.lit
  obtain ⟨d,hd⟩ := install_dense L
  let := d.coords
  have hd : W.lit = L := hd
  subst L
  exact ⟨d, map_coords_dense F.toMap hL⟩

end CoordTheory
end OAI.NumberTheory.BSD.RADCOM.Coh

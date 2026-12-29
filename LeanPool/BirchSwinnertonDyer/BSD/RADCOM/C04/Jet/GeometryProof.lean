/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Geometry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.RowAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutLaw
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Fronts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.ChartProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.RowsProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.StackProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof

/-!
# Assembly of page geometry
-/

namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR

lemma assemble_geometry {T : First} [T.Valid] {E : Curve}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} (hp : p.Valid) : p.Geometry where
  valid := hp
  portrait hP hU h := hp.portrait hP (Page.desc hU) h
  rows_ratio := hp.rows_ratio
  event_congr := p.event_congr'
  len_event hw C _ _ hP hU := hp.len_event hw C hP hU
  len_packet hw := p.packet_len hw
  event_empty hw := p.event_empty' hw
  event_univ hw := p.event_univ' hw
  event_union hw C _ _ _ hP hU hV := hp.event_union hw C hP (Page.desc hU) (Page.desc hV)
  event_inter hw C _ _ _ hP hU hV := hp.event_inter hw C hP (Page.desc hU) (Page.desc hV)
  event_restrict hw _ hA _ _ hD _ _ hP hU := hp.event_restrict hw hA hD hP (Page.desc hU)
  event_subdivide hw _ _ _ hf C _ _ hP hU := hp.event_subdivide hw hf C hP (Page.desc hU)
  complemented_event hw C _ _ hP hU := hp.complemented hw C hP (Page.desc hU)
  cut_simplex hw C _ _ hP hb _ ht := hp.cut_simplex hw C hP hb ht
  front_free hw C i _ _ P hP inj d hd sum :=
    (hp.independent_front hw C i P hP inj d hd sum).len_iSup
  level_sweep hw C _ _ hP hb t := hp.level_sweep hw C hP hb t

public instance geometryAPI : GeometryAPI where
  geometry hp := assemble_geometry hp
  charts hp := (assemble_geometry hp).charts

end OAI.NumberTheory.BSD.RADCOM.Jet

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Defs.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat.Specialization

/-! # Consequences of `EvalFlatTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Coh.Place
open Sheet

variable {W : Coh} [W.Strict]

theorem flatOps (v : W.Place) : v.FlatOps := EvalFlatTheory.ops v

theorem flat_spec_quot (v : W.Place) {d A X} (h : 0 ≤ d) (hx : v.Dom A X) :
    v.Flat d ((v.red d A).quot (v.spec d A X)) :=
  (v.flatOps).flat_spec_quot h hx

theorem flat_red (v : W.Place) {d A} (h : 0 ≤ d) (ha : W.Bundle A) :
    v.Flat d (v.red d A) :=
  (v.flatOps).flat_red h ha

namespace Flat
variable {v : W.Place}

theorem iso {d X Y} {f : W.C.Arr} (h : v.Flat d X) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    v.Flat d Y :=
  (v.flatOps).iso h hf hi

theorem mul {d X Y} (h : v.Flat d X) (hy : v.Flat d Y) :
    v.Flat d (X*Y) :=
  (v.flatOps).mul h hy

theorem mono_id_mul {d X} (h : v.Flat d X) {f : W.C.Arr} (hm : f.Mono) (hk : v.Killed d f.tgt) :
    (X.id * f).Mono :=
  (v.flatOps).mono_id_mul h hm hk

theorem exact_id_mul {d X} (h : v.Flat d X) {f g : W.C.Arr}
    (he : Exact f g) (hk : v.Killed d g.src) (hk' : v.Killed d g.tgt) :
    Exact (X.id * f) (X.id * g) :=
  (v.flatOps).exact_id_mul h he hk hk'

theorem len_full_mul {d X} (h : v.Flat d X) {A} (ha : v.Killed d A) {U} (hu : U ≤ A.full)
    (ω : v.Ev) :
    ω.len (X.full * U) = ω.len.obj X * ω.len U / d :=
  (v.flatOps).len_full_mul h ha hu ω

end Flat
end Coh.Place
end OAI.NumberTheory.BSD.RADCOM

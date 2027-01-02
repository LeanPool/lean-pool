/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Wall
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Bridge
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.WidthBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Standard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Bridge.Consequences

/-! # Consequences of `Arithmetic` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter CategoryTheory AG Space

section
variable {E : Curve} {A : HMat ℕ} {m : LitMult E} {c : ℝ}
variable {P : QMat ℕ ℕ} {t : pt KB ⟶ E.world}

lemma Good.pull (hm : Good A m c) (hP : P.Integral True color color) :
    Good (A.pull P) (LitMult.pull A P m) c := Arithmetic.good_pull hm hP

lemma Good.deck (hm : Good A m c) (ht : IsOfFinAddOrder t) :
    Good A (LitMult.deck A t m) c := Arithmetic.good_deck hm ht

lemma Adm.pull (hm : Adm A m) (hP : P.Integral True color color) :
    Adm (A.pull P) (LitMult.pull A P m) :=
  hm.imp fun _ h => h.pull hP

lemma Adm.deck (hm : Adm A m) (ht : IsOfFinAddOrder t) :
    Adm A (LitMult.deck A t m) :=
  hm.imp fun _ h => h.deck ht

lemma adm_wall (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • v.sq) (wall E a v P r) :=
  (good_wall _ hv hP hr).adm

end

namespace Coord

variable (d : Coord) (E : Curve) {i : ℕ} {r s : ℚ}

lemma nice_pencil (hi : color i = .E) (b) :
    (E.wLine (d.baseWidth i)).Nice (d.pencil E i b) (pencilCost E) := by
  rw [←labelCost_basic E b]
  exact d.nice_form E _ hi

lemma good_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Good (d.width i r) (d.ell E i a r) (r * labelCost E a) := by
  rw [width_eq]
  exact good_bake (d.standard_baseWidth i) (d.nice_form E a hi) hr

lemma adm_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Adm (d.width i r) (d.ell E i a r) :=
  (d.good_ell E hi a hr).adm

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult

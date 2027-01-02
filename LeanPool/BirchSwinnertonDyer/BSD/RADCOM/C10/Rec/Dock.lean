/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Split

import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Critical
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Transit
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Arrows
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Install

/-!
# Return via installation

A docking appends rows to the geometry and proposes new pins there.
The pins are installed to transport templates, but **not** retained
in the stage: templates exit (descend) to pre-installation geometry,
with an amplification by windows. Pivots are chosen to make this rank
preserving at a target residual.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit}

lemma Term.BReached.exitWith [s.PPLaw]
    {I : Type} [Fintype I] {P R Q : Pins I}
    (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    {Y W : s.N.Ob} {U : Term s Q Y} {X z d}
    (h : U.BReached (R.after X) (R.afterLink X z) d)
    (pos : (R.res X).PosDef)
    {p : s.N.Arr} (hp : p :ₒ s.plate R (pinTint α) ⟶ W)
    {r : ℝ} (hr : 0 ≤ r) :
    (U.exit t α W p).BReached X z
      ((R.res X).det ^ s.a *
        (d + (U.ker t α p).F (R.after X) (R.afterLink X z) r r)
      - s.M (R.res X)⁻¹ (R.mat.adj * z) * (U.exit t α W p).rk X) := by
  obtain rfl := hp.tgt
  exact .exit t α h pos (hp.mul (show Y.id :ₒ Y ⟶ Y by wt)) _ (U.demote_ker ..) rfl hr

namespace Stage

variable {Ω : Samples} {D C : Type} {a : D → C}

/-- A block extension with additional pins and targeted residual. -/
structure Dock (S : Stage s Ω a) where
  /-- The extended geometry of the docking. -/
  G : Geo Ω a
  /-- The extension from the stage geometry to `G`. -/
  e : S.toGeo.Ext G
  /-- The additional pins proposed on the new geometry. -/
  R : Pins G.I
  free : (e.pe.trans (G.P.inl R)).Free
  /-- The positive definite target residual on the new pins, at most `1`. -/
  target : HMat R.J
  pos : target.PosDef
  le : target ≤ 1

namespace Dock

variable {S : Stage s Ω a} (d : S.Dock)

/-- The pin system of `d.G` concatenated with the proposed pins `d.R`. -/
abbrev Q := d.G.P.cat d.R
/-- The pin split of the concatenation into the original and new pins. -/
def split : PinSplit d.G.P d.R d.Q := Pins.split ..

/-- The pin embedding of the stage's pins into the concatenated system. -/
def emb : PinEmb S.P d.Q := d.e.pe.trans d.split.left
theorem free_emb : d.emb.Free := d.free
theorem emb_anc : d.emb.anc = d.e.pe.anc := rfl

/-- A chosen injective coloring of the new pins by natural numbers. -/
def tint : d.R.J ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat _).choose_spec⟩
/-- The windows object of the new pins at the pivot parameters of the target. -/
def W := s.pinWindows d.R (pinTint d.tint) (pivots d.target)
/-- The projection arrow of the new pins at the pivot parameters of the target. -/
def p := s.pinProject d.R (pinTint d.tint) (pivots d.target)

/-- The template lifted to the installed pin system. -/
def installed (U : S.Tpl) : Term s d.Q S.Y := U.lift d.emb

/-- The kernel of the installed template under the pin projection. -/
def ker (U : S.Tpl) : Term s d.Q S.Y := (d.installed U).ker d.split d.tint d.p

variable [s.Law]

theorem p_on : d.p :ₒ s.plate d.R (pinTint d.tint) ⟶ d.W := s.pinProject_on ..

theorem rk_W : d.W.rk = d.target.det ^ s.a :=
  s.rk_pivot_windows _ _ d.pos d.le

theorem rk_W_pos : 0 < d.W.rk := by
  rw [d.rk_W]
  exact pow_pos d.pos.det_pos _

/-- The returned stage on the dock geometry, amplified by the window object. -/
@[instance_reducible] def T : Stage s Ω a where
  toGeo := d.G
  Y := d.W * S.Y
  r := S.r * d.W.rk
  r_pos := mul_pos S.r_pos d.rk_W_pos

/-- The stage extension from `S` to the returned stage `d.T`. -/
def extn : S.Ext d.T where
  geo := d.e
  amp :=
    { W := d.W
      f := S.Y.swap d.W
      f_on := Ob.swap_on S.Y d.W
      f_iso := Ob.iso_swap S.Y d.W
      r_eq := rfl }

/-- Template after return. -/
def descend (U : S.Tpl) : d.T.Tpl := (d.installed U).exit d.split d.tint d.W d.p

theorem extn_W : d.extn.amp.W = d.W := rfl

theorem descend_mono : Monotone d.descend :=
  fun _ _ h => Term.exit_mono _ _ (Term.lift_mono h _) _ _

theorem descend_le (U : S.Tpl) : d.descend U ≤ d.extn.lift U :=
  Term.exit_lift_le d.split d.tint (U.lift d.e.pe) d.p_on

variable {X : HMat d.G.I}

theorem rk_installed (U : S.Tpl) (h : d.Q.Legal X) :
    (d.installed U).rk X = U.rk (X.select d.e.pe.anc) :=
  Term.rk_lift h d.free_emb U

theorem rk_descend (U : S.Tpl) (h : d.G.P.Legal X) (hr : (d.R.res X).PosDef) :
    (d.descend U).rk X = (d.R.res X).det ^ s.a *
      ((d.installed U).rk (d.R.after X) - (d.ker U).rk (d.R.after X)) :=
  Term.rk_exit _ _ _ h hr d.p_on.tgt

theorem rk_descend_target (U : S.Tpl) (h : d.G.P.Legal X)
    (hr : d.R.res X = d.target) :
    (d.descend U).rk X = U.rk ((d.R.after X).select d.e.pe.anc) * d.W.rk := by
  have hp : (d.R.res X).PosDef := hr.symm ▸ d.pos
  rw [← d.rk_installed U (d.split.legal_after h hp), d.rk_W, mul_comm]
  have v := Term.rk_exit_critical d.split d.tint (d.installed U) h hp
  rw [hr] at v
  exact v

theorem reached_descend {U : S.Tpl} {z : QCol d.G.I} {c r : ℝ}
    (h : U.BReached ((d.R.after X).select d.e.pe.anc)
      (QMat.select d.e.pe.anc * d.R.afterLink X z) c)
    (hpos : (d.R.res X).PosDef) (hr : 0 ≤ r) :
    (d.descend U).BReached X z
      ((d.R.res X).det ^ s.a *
        (c + (d.ker U).F (d.R.after X) (d.R.afterLink X z) r r)
      - s.M (d.R.res X)⁻¹ (d.R.mat.adj * z) * (d.descend U).rk X) := by
  have g : (d.installed U).BReached (d.R.after X) (d.R.afterLink X z) c :=
    h.lift d.free_emb rfl rfl
  exact g.exitWith d.split d.tint hpos d.p_on hr

end Dock
end Stage
end OAI.NumberTheory.BSD.RADCOM.C10

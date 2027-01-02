/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Octave

/-!
# Scores at a bandwidth

Access to a score at the top bandwidth and at sparse bandwidths, and assembly of scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

/-- Sparse eligible bandwidths. -/
@[trop_unfold] def Sparse (b : ℝˢ) := 0 < b ∧ b ≤ (gS.v)⁻¹ ∧ gS.Mod b⁻¹

/-- Access a score at a bandwidth. Top works always; sparse also
at the working scale. -/
def Audible (G : Scale) (b : ℝˢ) : Prop :=
  G = topS ∨ (G = gS ∧ Sparse b)

theorem topAudible (b) : Audible topS b := .inl rfl
theorem Sparse.audible {b} (h : Sparse b) : Audible gS b := .inr ⟨rfl,h⟩

theorem Audible.le {G b} (h : Audible G b) : gS ≤ G := by
  rcases h with rfl|⟨rfl,_⟩ <;> rtrop

/-- Score on the master alphabet. -/
structure Score (E : Env) where
  /-- The hyperfinite measure on notes assigned to each real parameter. -/
  raw : ℝˢ → HMeasure (Note E)
  legal_to : Legal raw
  hears : ∀ {G b}, Audible G b → G.ModMass (raw b)
  short : ∀ b, gS.Light (HMeasure.supp (raw b))

attribute [instance] Score.short

namespace Score

variable {E : Env}

-- Law pulled from function
instance : Law (Score E) ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull raw

instance : AllLegal (Score E) := ⟨fun s => s.legal_to⟩

@[legal] theorem legal_raw : Legal (@raw E) := legal_fun fun _ _ h => h

@[legal] theorem legal_mk : Legal (@mk E) := by
  legal_intro I f hf l _l h _h s _s
  exact hf

variable {G : Scale} {b : ℝˢ}

/-- The `Mix` at the audible band `a` built from the raw measure of `s` at `b`, using the hearing
and smallness bounds of `s`. -/
def atBand (s : Score E) (a : Audible G b) : Mix G (Note E) :=
  ⟨s.raw b, (s.hears a).bound, ⟨(s.short b).bound.mono a.le⟩⟩

/-- Dense mixture (at top). Means band zero; can still use octave ladder. -/
abbrev dense (s : Score E) := s.atBand (topAudible 0)

/-- Sparse emission mixture. -/
abbrev sparse (s : Score E) (h : Sparse b) := s.atBand h.audible

@[legal] theorem legal_atBand : Legal (fun (b : ℝˢ) (s : Score E) (a : Audible G b) =>
    s.atBand a) := by
  unfold atBand; legal

@[legal] theorem legal_dense : Legal (@dense E) := by legal

@[legal] theorem legal_sparse : Legal (fun (b : ℝˢ) (s : Score E) (h : Sparse b) => s.sparse h) :=
    by legal

instance : Zero (Score E) :=
  ⟨⟨fun _ => 0, by legal, fun {G _} _ => ⟨(0 : Mix G (Note E)).modest⟩, fun _ => inferInstance⟩⟩

instance : Add (Score E) :=
  ⟨fun s t => ⟨fun b => s.raw b + t.raw b, by legal, fun a =>
    ⟨(s.atBand a + t.atBand a).modest⟩, fun _ => inferInstance⟩⟩

@[legal] theorem legal_add : Legal (· + · : Score E → _ → _) := by legal

/-- Variable scaling by nonnegative part. -/
def pedal (c : ℝˢ → ℝˢ) (s : Score E) (lc : Legal c)
    (mc : ∀ {G b}, Audible G b → G.Mod (c b)) : Score E :=
  ⟨fun b => HMeasure.scale (c b) (s.raw b), by legal, fun a =>
    ⟨((s.atBand a).scale _ (mc a)).modest⟩, fun _ => inferInstance⟩

/-- Constant-across-bandwidth scaling by nonnegative part. -/
def scale (c : ℝˢ) (s : Score E) (mc : gS.Mod c := by trop) : Score E :=
  s.pedal (fun _ => c) (by legal) (fun a => mc.mono a.le)

/-- The score assigning to every band the Dirac measure at the single note `i`. -/
def atom (i : Note E) : Score E :=
  ⟨fun _ => HMeasure.dirac i, by legal, fun _ => inferInstance, fun _ => inferInstance⟩

@[legal] theorem legal_pedal : Legal (@pedal E) := by unfold pedal; legal
@[legal] theorem legal_scale : Legal (@scale E) := by unfold scale; legal
@[legal] theorem legal_atom : Legal (@atom E) := by unfold atom; legal

@[simp] theorem atBand_zero (a : Audible G b) : atBand (0 : Score E) a = 0 := rfl

theorem atBand_add (a : Audible G b) (s t : Score E) :
    (s+t).atBand a = s.atBand a + t.atBand a := rfl

theorem atBand_scale (a : Audible G b) (c) (s : Score E) (mc) :
    (s.scale c mc).atBand a = (s.atBand a).scale c (mc.mono a.le) := rfl

theorem atBand_pedal (a : Audible G b) (c) (s : Score E) (lc mc) :
    (s.pedal c lc mc).atBand a = (s.atBand a).scale (c b) (mc a) := rfl

theorem atBand_atom (a : Audible G b) (i : Note E) :
    (atom i).atBand a = Mix.atom i := rfl

variable {I : Obj.{0}} [gS.Small I]

/-- The score whose raw measure at each band is the sum over `i` of the raw measures of `s i`. -/
def sum (s : I → Score E) (h : Legal s := by legal) : Score E :=
  letI := gS.small_hFinite I
  ⟨fun b => HMeasure.sum (fun i => (s i).raw b), by legal, fun a =>
    letI := (inferInstance : gS.Small I).mono a.le
    ⟨(Mix.sum (fun i => (s i).atBand a) (by legal)).modest⟩, fun _ => HMeasure.light_sum (by legal)⟩

@[legal] theorem legal_sum : Legal (fun (s : I → Score E) h => sum s h) := by
  unfold sum; legal

theorem atBand_sum [G.Small I] (a : Audible G b) (s : I → Score E) (h) :
    (sum s h).atBand a = Mix.sum (fun i => (s i).atBand a) (by legal) := rfl

end Score

/-! Smallness instances for assembling scores. -/

scoped instance : gS.Small Col := .of_mod (by trop)
scoped instance : topS.Small Col := .of_mod (by trop)
scoped instance : gS.Small Check := Scale.small_hFin (by trop)
scoped instance : topS.Small Check := Scale.small_hFin (by trop)
scoped instance (E : Env) : topS.Small (Rung E) := .of_mod (by trop)

end OAI.NumberTheory.RankCircuits.Harp

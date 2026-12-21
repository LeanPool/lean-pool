/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.SupProfiles
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.TwoPoint
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw

/-!
# Marginal transfer against the transported DOV landscape (A-K4 nodes U2, U3)

The results of `Profiles.lean`, `SupProfiles.lean` and `TwoPoint.lean` with the second law the
transported Dauvergne–Ortmann–Virág landscape `dovFieldLaw P`, which satisfies `IsDLLaw` given
statement M (`isDLLaw_dovFieldLaw_of_marginalFact`). This is DZ's `M` (a pre-landscape) against
DZ's `L` (the directed landscape).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Existence PathLaws.DL.Draft

variable {μ : FieldLaw} {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}

/-- **DZ (17), forward.** -/
theorem map_evolveWedgeProfile_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (w : FiniteWedge) {s t : ℝ} (hst : s < t) :
    (μ : Measure Field).map (evolveWedgeProfile w s t hst) =
      (dovFieldLaw P : Measure Field).map (evolveWedgeProfile w s t hst) :=
  map_evolveWedgeProfile_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) w hst

/-- **DZ (17), backward.** -/
theorem map_bwdWedgeProfile_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (g : FiniteWedge) {s t : ℝ} (hst : s < t) :
    (μ : Measure Field).map (bwdWedgeProfile g s t hst) =
      (dovFieldLaw P : Measure Field).map (bwdWedgeProfile g s t hst) :=
  map_bwdWedgeProfile_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) g hst

/-- Rows of a pre-landscape have the laws of the directed landscape's rows. -/
theorem map_fieldRow_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) (x : ℝ) :
    (μ : Measure Field).map (fieldRow s t hst x) =
      (dovFieldLaw P : Measure Field).map (fieldRow s t hst x) :=
  map_fieldRow_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst x

/-- Columns of a pre-landscape have the laws of the directed landscape's columns. -/
theorem map_fieldColumn_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) (y : ℝ) :
    (μ : Measure Field).map (fieldColumn s t hst y) =
      (dovFieldLaw P : Measure Field).map (fieldColumn s t hst y) :=
  map_fieldColumn_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst y

/-- **DZ (25), forward**, for `f` continuous on an open set and `-∞` off it. -/
theorem map_fwdSup_open_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) {ι : Type*} (y : ι → ℝ) :
    (μ : Measure Field).map (fun K i => fwdSup U f s t hst K (y i)) =
      (dovFieldLaw P : Measure Field).map (fun K i => fwdSup U f s t hst K (y i)) :=
  map_fwdSup_open_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst hU hf y

/-- **DZ (25), backward**, for `g` continuous on an open set and `-∞` off it. -/
theorem map_bwdSup_open_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContinuousOn g U) {ι : Type*} (x : ι → ℝ) :
    (μ : Measure Field).map (fun K i => bwdSup U g s t hst K (x i)) =
      (dovFieldLaw P : Measure Field).map (fun K i => bwdSup U g s t hst K (x i)) :=
  map_bwdSup_open_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst hU hg x

/-- **DZ (20), different end times.** -/
theorem map_pair_endTime_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t₁ t₂ : ℝ} (h₁ : s < t₁) (h₂ : t₁ < t₂) (x y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t₁ h₁ x y, fieldAt K s t₂ (h₁.trans h₂) x y)) =
      (dovFieldLaw P : Measure Field).map
        (fun K => (fieldAt K s t₁ h₁ x y, fieldAt K s t₂ (h₁.trans h₂) x y)) :=
  map_pair_endTime_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) h₁ h₂ x y

/-- **DZ (20), different start times.** -/
theorem map_pair_startTime_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s₁ s₂ t : ℝ} (h₁ : s₁ < s₂) (h₂ : s₂ < t) (x y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s₁ t (h₁.trans h₂) x y, fieldAt K s₂ t h₂ x y)) =
      (dovFieldLaw P : Measure Field).map
        (fun K => (fieldAt K s₁ t (h₁.trans h₂) x y, fieldAt K s₂ t h₂ x y)) :=
  map_pair_startTime_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) h₁ h₂ x y

/-- **DZ (20), different endpoints.** -/
theorem map_pair_endPoint_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) (x y₁ y₂ : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t hst x y₁, fieldAt K s t hst x y₂)) =
      (dovFieldLaw P : Measure Field).map
        (fun K => (fieldAt K s t hst x y₁, fieldAt K s t hst x y₂)) :=
  map_pair_endPoint_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst x y₁ y₂

/-- **DZ (20), different start points.** -/
theorem map_pair_startPoint_eq_dov (hμ : IsDLLaw μ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {s t : ℝ} (hst : s < t) (x₁ x₂ y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t hst x₁ y, fieldAt K s t hst x₂ y)) =
      (dovFieldLaw P : Measure Field).map
        (fun K => (fieldAt K s t hst x₁ y, fieldAt K s t hst x₂ y)) :=
  map_pair_startPoint_eq hμ (isDLLaw_dovFieldLaw_of_marginalFact P hP hM) hst x₁ x₂ y

end KPZIdentification.DZ

end

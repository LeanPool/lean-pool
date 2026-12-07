/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.DependentRate
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.Independent
public import LeanPool.C182DirectionalRank.PhaseProperPhysical
public import LeanPool.C182DirectionalRank.PhaseLineReadback
public import LeanPool.C182DirectionalRank.PhaseEndpoint
public import LeanPool.C182DirectionalRank.PhaseNoLine

/-! The six registered directional-rank and three-pocket phase claims. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology Pointwise
namespace C182DirectionalRankRegistry
open C182TriadOp C182FiniteTag
open C182Joint (Config)

theorem dependent_measured_matching_rate
    {D m k : ℕ} (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (nonempty : ∀ i, (Ω i).Nonempty)
    (null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (dep : ∃ x ν : Site (D + 2), ‖ν‖ = 1 ∧
      ¬ LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x ν => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        c*R^(D+3) ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C*R^(D+3) :=
  C182FiniteTag.actual_round_dependent_measured_rate_Thm1_i a ha u unit Ω op bound nonempty
      null_boundary separation dep

theorem visible_independent_measured_ceiling
    {D m k : ℕ} (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (_nonempty : ∀ i, (Ω i).Nonempty)
    (_null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (ind : ∀ x v : Site (D+2), ‖v‖=1 →
      LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x v => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        0 ≤ commonMaskedExcess P ∧
        commonMaskedExcess P ≤ C * R^(D+2) * Real.log R :=
  C182FiniteTag.actual_round_visible_independent_Thm1_ii a ha u unit Ω op bound _nonempty
      _null_boundary separation ind

open U22V (unitPhaseTag)
open scoped ENNReal

theorem actual_proper_phase_masks_at_positive_radius
    {d : ℕ} (hd : 0 < d) (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let S : Finset (Fin 3) := Finset.univ
    ∃ P Q : Measure (Config (ProbePoint d S)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
      (∀ U ⊆ S, 0 < commonMaskedHole Q U ∧ commonMaskedHole Q U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z') U Ω A R n) ∧
      (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) :=
  C182FiniteTag.actual_proper_phase_masks_at_positive_radius hd z z' hz hz' Ω A meas bound sep hA
      ma ab R hR

theorem actual_round_phase_uniform_crossover
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D + 2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (z : ℂ), ‖z‖ = 1 → ∃ q : ℂ, ‖q‖ = 1 ∧ (1/2 : ℝ) ≤ q.re ∧ z = -(q^3) ∧
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          c * R^(D+2) * nativePhaseEnvelope R (1-q.re) ≤ commonMaskedExcess P ∧
          commonMaskedExcess P ≤ C * R^(D+2) * nativePhaseEnvelope R (1-q.re) :=
  C182FiniteTag.actual_round_phase_uniform_crossover a ha Ω op bound sep x nu hnu hit

theorem actual_round_signed_endpoint_contrast
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D + 2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P Q : Measure (Config (ProbePoint (D+2) S)),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag (-1)) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole Q U ∧
          commonMaskedHole Q U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag 1) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) ∧
        nativePhaseJ3 P - nativePhaseJ3 Q = Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        c * R^(D+3) ≤ Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        Real.log (commonMaskedHole Q S / commonMaskedHole P S) ≤ C * R^(D+3) ∧
        c * R^(D+3) ≤ nativePhaseJ3 P ∧ nativePhaseJ3 P ≤ C * R^(D+3) ∧
        |nativePhaseJ3 Q| ≤ C * R^(D+2) :=
  C182FiniteTag.actual_round_signed_endpoint_contrast a ha Ω op bound sep x nu hnu hit

theorem actual_round_no_transversal_phase_ceiling
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (noHit : ∀ x nu : Site (D+2), ‖nu‖ = 1 → ¬ (∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i)) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ z : ℂ, ‖z‖ = 1 →
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          0 ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C * R^(D+2) * Real.log R :=
  C182FiniteTag.actual_round_no_transversal_phase_ceiling a ha Ω op bound sep noHit

end C182DirectionalRankRegistry

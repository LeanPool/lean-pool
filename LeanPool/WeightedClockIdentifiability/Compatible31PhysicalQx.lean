/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ActualTwoPort29
public import LeanPool.WeightedClockIdentifiability.PhysicalQx

/-!
# Actual local31 readings force the DRE20 Qx equation

The model is the accepted arbitrary-finite positive connected two-port model,
with literal control order 01,02,12,13,23. Rates and exterior coordinates are
arbitrary real numbers. The 31 inputs are one baseline and two readings for
each of the 15 singleton/pair supports. `Compatible31` contains only equality
of these actual raw stationary readings. In particular it contains no transfer
identity, Green-positivity premise, scalar `ValidTable`, or target equation.

This module treats the accepted gain-times-stationary-occupation readout.
Fixed-weight readouts first require the separate accepted effective-rate
reduction; this module does not prove that reduction or the edge32 adapter.
-/

@[expose] public section

namespace C109DRE20.Compatible31PhysicalQx

open Matrix
open CXS6106n.ObservationSeparation CXS6106n.TwoPortForests
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open CXS6106n.SelectedSupportDeterminants CXS6106n.ForestObservations29
open CXS6106n.ConnectedEdgeResponse
open C109DRE20.PhysicalQx

noncomputable section

/-- Exactly the five singleton and ten unordered pair supports. -/
def Support31 := {F : Finset (Fin 5) // F.card = 1 ∨ F.card = 2}

instance : Fintype Support31 := inferInstanceAs (Fintype {F : Finset (Fin 5) // F.card
  = 1 ∨ F.card = 2})

theorem support31_card : Fintype.card Support31 = 15 := by decide

/-- One baseline and two levels on each selected support: 1 + 2*15 = 31. -/
structure Readings31 where
  /-- The reading at the unperturbed intervention. -/
  baseline : ℝ
  /-- The readings at the first intervention level, indexed by support. -/
  level1 : Support31 → ℝ
  /-- The readings at the second intervention level, indexed by support. -/
  level2 : Support31 → ℝ

/-- The support containing just the specified cell. -/
def singletonSupport (e : Fin 5) : Support31 := ⟨{e}, Or.inl (Finset.card_singleton e)⟩

/-- The support containing the specified distinct pair of cells. -/
def pairSupport (e f : Fin 5) (hef : e ≠ f) : Support31 :=
  ⟨{e,f}, Or.inr (Finset.card_pair hef)⟩

/-- Unused equal-index pair fields are zero; every distinct pair reads the same
unordered support, so no additional observations are hidden in this table. -/
def Readings31.normalized (D : Readings31) : ObservationTable (Fin 5) where
  singleton1 e := D.level1 (singletonSupport e) / D.baseline
  singleton2 e := D.level2 (singletonSupport e) / D.baseline
  pair1 e f := if h : e = f then 0 else D.level1 (pairSupport e f h) / D.baseline
  pair2 e f := if h : e = f then 0 else D.level2 (pairSupport e f h) / D.baseline

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Only actual raw measurement agreement; physical support, positive rates,
connectivity and the five literal labels are supplied by `PhysicalTwoPort`. -/
structure Compatible31 (D : Readings31) (m : PhysicalTwoPort n E) : Prop where
  baseline : m.reading 0 = D.baseline
  level1 : ∀ F : Support31, m.reading (liftIncrement m.cell F.val 1) = D.level1 F
  level2 : ∀ F : Support31, m.reading (liftIncrement m.cell F.val 2) = D.level2 F

/-- The measured baseline is positive, so normalizing the raw data is safe. -/
theorem compatible31_baseline_pos (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m) : 0 < D.baseline := by
  rw [← hc.baseline]
  change 0 < CXS6106n.ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ 0
  rw [baseline_reading]
  exact mul_pos m.θpos
    (physical_prerequisites m.src m.dst m.f m.r m.fpos m.rpos m.connected).2.2.2

/-- Every nonnegative symmetric increment has a finite physical denominator.
This is derived from positive connected support, for every selected support. -/
theorem actual_denominator (m : PhysicalTwoPort n E) (F : Finset (Fin 5))
    (d : ℝ) (hd : 0 ≤ d) : actualDet m.A F d ≠ 0 := by
  rw [PhysicalTwoPort.A, ← selected_det _ m.cell m.cell_injective F d]
  exact positive_denominator m.src m.dst m.f m.r _ m.fpos m.rpos
    (liftIncrement_pos m.cell F d hd) m.connected

/-- The actual normalized reading is the local selected determinant response;
no numerator or denominator response equation is supplied as a premise. -/
theorem actual_response (m : PhysicalTwoPort n E) (F : Finset (Fin 5))
    (d : ℝ) (hd : 0 ≤ d) :
    m.normalizedSetting F d = actualDet m.B F d / actualDet m.A F d := by
  rw [PhysicalTwoPort.A, PhysicalTwoPort.B,
    ← selected_det _ m.cell m.cell_injective F d,
    ← selected_det _ m.cell m.cell_injective F d]
  exact reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
    (liftIncrement_pos m.cell F d hd) m.θpos m.connected

lemma Compatible31.normalized_level1 (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m) (F : Support31) :
    m.normalizedSetting F.val 1 = D.level1 F / D.baseline := by
  unfold PhysicalTwoPort.normalizedSetting
  rw [hc.baseline, hc.level1 F]

lemma Compatible31.normalized_level2 (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m) (F : Support31) :
    m.normalizedSetting F.val 2 = D.level2 F / D.baseline := by
  unfold PhysicalTwoPort.normalizedSetting
  rw [hc.baseline, hc.level2 F]

/-- Actual raw compatibility implies all scalar singleton/pair equations and
all required finite response denominators. There is no competitor genericity
or observed coefficient-equality premise. -/
theorem compatible31_valid_table (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m) :
    ValidTable (fun e f : Fin 5 => e ≠ f) D.normalized m.A m.B := by
  constructor
  · intro e
    simpa [actualDet_single] using actual_denominator m {e} 1 (by norm_num)
  · intro e
    simpa [actualDet_single] using actual_denominator m {e} 2 (by norm_num)
  · intro e
    have hh := (actual_response m {e} 1 (by norm_num)).symm.trans
      (Compatible31.normalized_level1 D m hc (singletonSupport e))
    simpa [Readings31.normalized, singletonSupport, actualDet_single,
      singletonObservation, mul_comm] using hh
  · intro e
    have hh := (actual_response m {e} 2 (by norm_num)).symm.trans
      (Compatible31.normalized_level2 D m hc (singletonSupport e))
    simpa [Readings31.normalized, singletonSupport, actualDet_single,
      singletonObservation, mul_comm] using hh
  · intro e f hef
    simpa [actualDet_pair _ _ _ hef, pairDenominator, principalMinor₂,
      CXS6106n.TripleDeterminants.principal2, mul_comm] using
      actual_denominator m {e,f} 1 (by norm_num)
  · intro e f hef
    simpa [actualDet_pair _ _ _ hef, pairDenominator, principalMinor₂,
      CXS6106n.TripleDeterminants.principal2, mul_comm] using
      actual_denominator m {e,f} 2 (by norm_num)
  · intro e f hef
    have hh := (actual_response m {e,f} 1 (by norm_num)).symm.trans
      (Compatible31.normalized_level1 D m hc (pairSupport e f hef))
    simpa [Readings31.normalized, pairSupport, hef, actualDet_pair _ _ _ hef,
      pairObservation, pairDenominator, principalMinor₂,
      CXS6106n.TripleDeterminants.principal2, mul_comm] using hh
  · intro e f hef
    have hh := (actual_response m {e,f} 2 (by norm_num)).symm.trans
      (Compatible31.normalized_level2 D m hc (pairSupport e f hef))
    simpa [Readings31.normalized, pairSupport, hef, actualDet_pair _ _ _ hef,
      pairObservation, pairDenominator, principalMinor₂,
      CXS6106n.TripleDeterminants.principal2, mul_comm] using hh

/-- Every diagonal, order-two principal minor and off-diagonal product is
forced by the actual31 readings for arbitrary real physical competitors. -/
theorem compatible31_extracts_invariants (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized) :
    (∀ e, m.A e e = extractedDiagonalA D.normalized e ∧
      m.B e e = extractedDiagonalB D.normalized e) ∧
    (∀ e f, e ≠ f →
      principalMinor₂ m.A e f = extractedMinorA D.normalized e f ∧
      principalMinor₂ m.B e f = extractedMinorB D.normalized e f ∧
      m.A e f * m.A f e = extractedProductA D.normalized e f ∧
      m.B e f * m.B f e = extractedProductB D.normalized e f) := by
  exact table_extract (fun e f : Fin 5 => e ≠ f) D.normalized m.A m.B
    (compatible31_valid_table D m hc) hflat

/-- The physical model forces the accepted literal DRE20 data polynomial for
its arbitrary real coordinate B01. Only nonflat observed data and the measured
nonzero product p01 are extra guards. Green positivity and B=DTU are derived
from the positive connected model with its actual five labelled controls. -/
theorem compatible31_forces_Qx (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : extractedProductB D.normalized 0 1 ≠ 0) :
    0 < extractedMinorB D.normalized 1 2 / extractedMinorB D.normalized 0 1 ∧
    0 < extractedMinorB D.normalized 0 2 / extractedMinorB D.normalized 0 1 ∧
    m.B 0 1 ≠ 0 ∧ (Qx D.normalized).eval (m.B 0 1) = 0 := by
  have hp := m.transfer_positive
  exact competitor_Qx_of_observations_and_transfer
    (fun e f : Fin 5 => e ≠ f) D.normalized m.A m.B m.rates m.T
    (compatible31_valid_table D m hc) hflat (by decide) (by decide) (by decide)
    m.numerator_factor hp.s1 hp.s2 hp.k12 hp.k21 hp.green12 hp01


end
end C109DRE20.Compatible31PhysicalQx

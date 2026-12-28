/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Volume
public import LeanPool.C19Core.C19Geometry
public import LeanPool.C19Core.Dynamics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Exact C19 action update in finite complex coordinates -/

@[expose] public section

namespace Liouville

open LeanDirac
open MeasureTheory

noncomputable section

@[fun_prop] theorem measurable_complexMk {α : Type*} [MeasurableSpace α]
    {re im : α → ℝ} (hre : Measurable re) (him : Measurable im) :
    Measurable (fun a => (⟨re a, im a⟩ : ℂ)) := by
  simpa [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using
    Complex.measurableEquivRealProd.symm.measurable.comp (hre.prodMk him)

/-- A lossless finite-coordinate chart for both native complex fields. -/
abbrev Coord (S : Type) := (Bool × S × Fin 3) → ℂ

/-- Encode both native C3 fields in one lossless complex coordinate chart. -/
def encode {S : Type} (s : State S) : Coord S :=
  fun c => if c.1 then s.chi c.2.1 c.2.2 else s.psi c.2.1 c.2.2

/-- Decode the coordinate chart back into the two native field families. -/
def decode {S : Type} (q : Coord S) : State S :=
  ⟨fun x i => q (false, x, i), fun x i => q (true, x, i)⟩

@[fun_prop] theorem measurable_decodedPsi {S : Type} (x : S) :
    Measurable (fun q : Coord S => (decode q).psi x) := by
  apply Measurable.of_eval
  intro i
  simpa [decode] using (measurable_pi_apply (false, x, i) :
    Measurable (fun q : Coord S => q (false, x, i)))

@[fun_prop] theorem measurable_decodedChi {S : Type} (x : S) :
    Measurable (fun q : Coord S => (decode q).chi x) := by
  apply Measurable.of_eval
  intro i
  simpa [decode] using (measurable_pi_apply (true, x, i) :
    Measurable (fun q : Coord S => q (true, x, i)))

@[fun_prop] theorem measurable_wedge {α : Type*} [MeasurableSpace α]
    {u v : α → C3} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => wedge (u a) (v a)) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · change Measurable (fun a => u a 0 * v a 1 - u a 1 * v a 0)
    fun_prop
  · change Measurable (fun a => u a 0 * v a 2 - u a 2 * v a 0)
    fun_prop
  · change Measurable (fun a => u a 1 * v a 2 - u a 2 * v a 1)
    fun_prop

@[fun_prop] theorem measurable_density {α : Type*} [MeasurableSpace α]
    {u : α → C3} (hu : Measurable u) :
    Measurable (fun a => density (u a)) := by
  unfold density
  fun_prop

@[fun_prop] theorem measurable_c3RealPair {α : Type*} [MeasurableSpace α]
    {u v : α → C3} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => c3RealPair (u a) (v a)) := by
  unfold c3RealPair
  fun_prop

@[fun_prop] theorem measurable_bondAreaDifference {S : Type}
    (edge : Bond S) :
    Measurable (fun q : Coord S => bondAreaDifference (decode q) edge) := by
  unfold bondAreaDifference difference
  fun_prop

@[fun_prop] theorem measurable_bondAreaFirstVariation {S : Type}
    (direction : State S) (edge : Bond S) :
    Measurable (fun q : Coord S => bondAreaFirstVariation (decode q) direction edge) := by
  unfold bondAreaFirstVariation difference wedgeFirstVariation c3Add
  fun_prop

@[fun_prop] theorem measurable_siteFirstVariation {S : Type}
    (direction : State S) (x : S) :
    Measurable (fun q : Coord S =>
      substrateSitePotentialFirstVariation 19 (decode q) direction x) := by
  unfold substrateSitePotentialFirstVariation substrateRadialWellFirstVariation
  dsimp
  fun_prop

@[fun_prop] theorem measurable_areaFirstVariation {S : Type}
    (direction : State S) (edge : Bond S) :
    Measurable (fun q : Coord S =>
      exteriorAreaBondFirstVariation 19 (decode q) direction edge) := by
  unfold exteriorAreaBondFirstVariation
  fun_prop

@[fun_prop] theorem measurable_springFirstVariation {S : Type}
    (direction : State S) (edge : Bond S) :
    Measurable (fun q : Coord S =>
      substrateChiSpringBondFirstVariation (decode q) direction edge) := by
  unfold substrateChiSpringBondFirstVariation chiBondDifference chiBondFirstVariation difference
  fun_prop

@[fun_prop] theorem measurable_potentialFirstVariation {S E : Type}
    [Fintype S] [Fintype E] (bond : E → Bond S) (direction : State S) :
    Measurable (fun q : Coord S =>
      substratePotentialFirstVariation 19 (decode q) direction bond) := by
  unfold substratePotentialFirstVariation
  fun_prop

theorem decode_encode {S : Type} (s : State S) : decode (encode s) = s := by
  cases s
  rfl

theorem encode_decode {S : Type} (q : Coord S) : encode (decode q) = q := by
  funext ⟨b, x, i⟩
  cases b <;> rfl

/-- The force is evaluated from the pinned full substrate potential. -/
def coordAcceleration {S E : Type} [Fintype S] [Fintype E]
    (bond : E → Bond S) (q : Coord S) : Coord S :=
  encode (LeanGauge.acceleration (decode q) bond)

theorem measurable_coordAcceleration {S E : Type} [Fintype S] [Fintype E]
    (bond : E → Bond S) : Measurable (coordAcceleration bond) := by
  classical
  apply Measurable.of_eval
  intro c
  rcases c with ⟨b, x, i⟩
  cases b
  all_goals
    unfold coordAcceleration encode LeanGauge.acceleration LeanGauge.force
    simp only [Bool.false_eq_true, ↓reduceIte]
    fun_prop

theorem native_step_conjugacy {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (bond : E → Bond S) (old now : State S) :
    encode (LeanGauge.advance h bond old now) =
      2 • encode now - encode old + h ^ 2 • coordAcceleration bond (encode now) := by
  classical
  funext ⟨b, x, i⟩
  cases b <;> simp [encode, coordAcceleration, decode_encode, LeanGauge.advance,
    sub_eq_add_neg]

/-- The exact native pair update, expressed in additive phase-space coordinates. -/
def nativePairStep {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (bond : E → Bond S) (z : Coord S × Coord S) : Coord S × Coord S :=
  (z.2, encode (LeanGauge.advance h bond (decode z.1) (decode z.2)))

theorem nativePairStep_eq_pairStep {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (bond : E → Bond S) (z : Coord S × Coord S) :
    nativePairStep h bond z = pairStep h (coordAcceleration bond) z := by
  rcases z with ⟨p, q⟩
  simp only [nativePairStep, pairStep]
  rw [native_step_conjugacy]
  simp [encode_decode]


/-- Finite native phase-space volume is preserved by the actual coupled update. -/
theorem nativePairStep_measurePreserving {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (bond : E → Bond S) :
    MeasurePreserving (nativePairStep h bond)
      ((volume : Measure (Coord S)).prod volume)
      ((volume : Measure (Coord S)).prod volume) := by
  classical
  have hf : Measurable (coordAcceleration bond) := measurable_coordAcceleration bond
  have hk : Measurable (fun q : Coord S =>
      2 • q + h ^ 2 • coordAcceleration bond q) := by
    have h2 : Measurable (fun q : Coord S => 2 • q) := by fun_prop
    exact h2.add (hf.const_smul (h ^ 2))
  have hv := pairStepK_measurePreserving
    (μ := (volume : Measure (Coord S)))
    (fun q : Coord S => 2 • q + h ^ 2 • coordAcceleration bond q) hk
  convert hv using 1
  funext z
  rw [nativePairStep_eq_pairStep]
  simp only [pairStep]
  congr 1
  abel

end
end Liouville

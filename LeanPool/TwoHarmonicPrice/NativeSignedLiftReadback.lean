/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeIntegralWhitening
public import LeanPool.TwoHarmonicPrice.NativeSignedWeakTorusWindow
public import LeanPool.TwoHarmonicPrice.NativePeriodicMobilityWhitening

/-! Convert the reconstructed stochastic row to the literal weak-window equation. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable {d : ℕ}

/-- Evaluates a state-dependent matrix along the lifted process. -/
def along (X : Field Ω (Fin d)) (A : State d → Mat d) := fun t ω => A (X t ω)

/-- Restricts the coordinate drivers to the closed time interval. -/
def driver (T : ℝ≥0) (W : Fin d → Proc Ω) := fun (t : Icc (0 : ℝ) (T : ℝ)) ω i =>
  W i (closedWindowNNReal t) ω

/-- Evaluates one coordinate of the drift along the lifted process. -/
def driftPath (X : Field Ω (Fin d)) (b : State d → State d) (i : Fin d) : Proc Ω := fun t ω =>
  b (X t ω) i

/-- Removes the initial value and integrated drift from one coordinate, then scales by 1/√2. -/
def noise (X : Field Ω (Fin d)) (b : State d → State d) (i : Fin d) : Proc Ω := fun t ω =>
  (X t ω i - X 0 ω i - area (driftPath X b i) t ω) / Real.sqrt 2

theorem along_regular {X : Field Ω (Fin d)} (ad : ∀ t, Measurable[F t] (X t))
    (xc : ∀ ω, Continuous (fun t => X t ω)) {S : State d → Mat d}
    (sc : ∀ i j, Continuous (fun x => S x i j)) {C : ℝ} (hc : 0 ≤ C)
    (sb : ∀ x i j, ‖S x i j‖ ≤ C) (i : Fin d) : Regular F (matRow (along X S) i) :=
  ⟨fun t j => ((sc i j).measurable.comp (ad t)).stronglyMeasurable, fun ω j =>
    (sc i j).comp (xc ω), C, hc, fun t ω j => sb (X t ω) i j⟩

omit [IsFiniteMeasure P] in
theorem weak_from_rows {X : Field Ω (Fin d)} (ad : ∀ t, Measurable[F t] (X t))
    (xc : ∀ ω, Continuous (fun t => X t ω)) {S : State d → Mat d} {b : State d → State d}
    {W : Fin d → Proc Ω} (rows : ∀ i, AllRows F P (matRow (along X S) i) W (noise X b i))
    (T : ℝ≥0) :
    NativeWindowWeakSolution P T.coe_nonneg (fun t => F (closedWindowNNReal t)) (driver T W) b
      S (X 0) (onWindow T X) := by
  refine
    ⟨fun t => ad _, ae_of_all _ fun ω => (xc ω).comp (continuous_closedWindowNNReal T), ?_⟩
  intro r i
  let t := closedWindowNNReal r
  let u := ((rows i).sq t).toLp (noise X b i t)
  have eu : u =ᵐ[P] noise X b i t := ((rows i).sq t).coeFn_toLp
  have ed (ω : Ω) :
    nativePrefixDriftIntegral T.coe_nonneg (onWindow T X) (fun x => b x i) r ω =
      area (driftPath X b i) t ω := by
    unfold nativePrefixDriftIntegral area
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le r.2.1] at hv
    dsimp only
    rw [projIcc_of_mem T.coe_nonneg
        (show v ∈ Icc (0 : ℝ) (T : ℝ) from ⟨hv.1, hv.2.trans r.2.2⟩)]
    have he : closedWindowNNReal (T := T) ⟨v, hv.1, hv.2.trans r.2.2⟩ = v.toNNReal :=
      NNReal.eq (Real.coe_toNNReal _ hv.1).symm
    rw [onWindow, he]
    rfl
  have heq :
    ∀ᵐ ω ∂P,
      onWindow T X r ω i - X 0 ω i =
        nativePrefixDriftIntegral T.coe_nonneg (onWindow T X) (fun x => b x i) r ω +
          Real.sqrt 2 * u ω := by
    filter_upwards [eu] with ω ew
    rw [ed, ew, noise, mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
    change X t ω i - X 0 ω i = _
    ring
  refine ⟨u, ⟨?_, heq⟩, ?_⟩
  · refine ((rows i).equation t).congr fun n => integral_congr_ae ?_
    filter_upwards [eu] with ω ew
    rw [ew]
    rfl
  · intro v hv
    apply Lp.ext
    filter_upwards [heq, hv.2] with ω e g
    exact
      mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0) (add_left_cancel (g.symm.trans e))

end Bridge
end C201.AppendixB.Path

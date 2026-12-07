/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.AllCriticalHostNull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Quadratic Clock Same Measurement

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.QuadraticClockSameMeasurement
open Set Filter Topology MeasureTheory MeasureTheory.Measure
  RecurrenceCountableAtlas FourHostOriginalFitSections AllCriticalHostNull RecurrenceRegularJet

/-- The normalized host quadratic evaluated at the selected host observation. -/
@[expose] def rhs (X : Fin 13 → Coord 4 → ℝ) (j : Fin 13) (v : Coord 8) : ℝ :=
  v 4 + v 5 * X j (host v) + v 6 * (X j (host v))^2
/-- The discriminant of the normalized guest quadratic equation. -/
@[expose] def disc (X : Fin 13 → Coord 4 → ℝ) (j : Fin 13) (v : Coord 8) : ℝ :=
  1 + 4 * v 7 * rhs X j v
/-- The rationalized quadratic root that gives the guest length at a matched observation. -/
@[expose] def len (X : Fin 13 → Coord 4 → ℝ) (j : Fin 13) (v : Coord 8) : ℝ :=
  2 * rhs X j v / (1 + Real.sqrt (disc X j v))
/-- The hyperbolic cosine of one of the thirteen recovered guest lengths. -/
@[expose] def val13 (X : Fin 13 → Coord 4 → ℝ) (j : Fin 13) (v : Coord 8) : ℝ :=
  Real.cosh (len X j v)
/-- Coefficient packs with admissible host coordinates and positive discriminants at all samples.
-/
@[expose] def domain (P : Set (Coord 4)) (X : Fin 13 → Coord 4 → ℝ) : Set (Coord 8) :=
  {v | host v ∈ P ∧ ∀ j, 0 < disc X j v}
/-- The difference of the two outer values in a consecutive quartet. -/
@[expose] def outer (y : Fin 13 → ℝ) (j : Fin 10) := y ⟨j.val + 3,by omega⟩ - y ⟨j.val,by omega⟩
/-- The difference of the two interior values in a consecutive quartet. -/
@[expose] def middle (y : Fin 13 → ℝ) (j : Fin 10) := y ⟨j.val + 2,by omega⟩ - y ⟨j.val + 1,by
  omega⟩

private theorem proj_a (k : Fin 8) (v : Coord 8) : AnalyticAt ℝ (fun z : Coord 8 => z k) v :=
  (ContinuousLinearMap.proj (R := ℝ) k : Coord 8 →L[ℝ] ℝ).analyticAt v

private theorem host_a (v : Coord 8) : AnalyticAt ℝ host v :=
  analyticAt_pi_iff.mpr (fun i => proj_a (Fin.castAdd 4 i) v)

private theorem rhs_a {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ}
    (hX : ∀ j, AnalyticOnNhd ℝ (X j) P) (j : Fin 13) {v : Coord 8} (hv : host v ∈ P) :
    AnalyticAt ℝ (rhs X j) v := by
  have a := (hX j _ hv).comp (host_a v)
  exact ((proj_a 4 v).add ((proj_a 5 v).mul a)).add ((proj_a 6 v).mul (a.pow 2))

private theorem disc_a {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ}
    (hX : ∀ j, AnalyticOnNhd ℝ (X j) P) (j : Fin 13) {v : Coord 8} (hv : host v ∈ P) :
    AnalyticAt ℝ (disc X j) v :=
  analyticAt_const.add ((analyticAt_const.mul (proj_a 7 v)).mul (rhs_a hX j hv))

private theorem domain_open {P : Set (Coord 4)} (hP : IsOpen P) {X : Fin 13 → Coord 4 → ℝ}
    (hX : ∀ j, AnalyticOnNhd ℝ (X j) P) : IsOpen (domain P X) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hp : ∀ᶠ z in 𝓝 v, host z ∈ P := (host_a v).continuousAt (hP.mem_nhds hv.1)
  have hd : ∀ᶠ z in 𝓝 v, ∀ j, 0 < disc X j z := eventually_all.mpr fun j =>
    (disc_a hX j hv.1).continuousAt (lt_mem_nhds (hv.2 j))
  exact hp.and hd

private theorem len_a {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ}
    (hX : ∀ j, AnalyticOnNhd ℝ (X j) P) (j : Fin 13) {v : Coord 8} (hv : v ∈ domain P X) :
    AnalyticAt ℝ (len X j) v := by
  have ha := (Real.contDiffAt_sqrt (n := ⊤) (hv.2 j).ne').analyticAt.comp (disc_a hX j hv.1)
  exact (analyticAt_const.mul (rhs_a hX j hv.1)).div (analyticAt_const.add ha)
    (by change 1 + Real.sqrt (disc X j v) ≠ 0; positivity)

private theorem val_a {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ}
    (hX : ∀ j, AnalyticOnNhd ℝ (X j) P) (j : Fin 13) :
    AnalyticOnNhd ℝ (val13 X j) (domain P X) := by
  intro v hv
  have ha := len_a hX j hv
  change AnalyticAt ℝ (fun z => Real.cosh (len X j z)) v
  simp only [Real.cosh_eq]
  exact (ha.rexp'.add ha.neg.rexp').div_const

/-- Exact rationalized root at the measured data, including zero guest
distance or zero guest quadratic coefficient. -/
theorem measured_root {d s y : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (h : s = y + d * y ^ 2) :
    0 < 1 + 4*d*s ∧ 2*s/(1+Real.sqrt (1+4*d*s)) = y := by
  have e : 1 + 4*d*s = (1+2*d*y)^2 := by rw [h]; ring
  have hp : 0 < 1+2*d*y := by positivity
  rw [e,Real.sqrt_sq hp.le]
  constructor
  · positivity
  · apply (div_eq_iff (by linarith : 1+(1+2*d*y) ≠ 0)).mpr
    rw [h]; ring

/-- The analytic root satisfies the original equation throughout the whole
discriminant-positive chart; coefficients need not keep the measured signs. -/
theorem clock_root_equation {d s : ℝ} (h : 0 < 1 + 4 * d * s) :
    let l := 2*s/(1+Real.sqrt (1+4*d*s))
    l + d*l^2 = s := by
  dsimp only
  have hd : 1+Real.sqrt (1+4*d*s) ≠ 0 := by positivity
  have hs := congrArg (fun a : ℝ => s*a) (Real.sq_sqrt h.le)
  generalize Real.sqrt (1+4*d*s) = r at hs hd ⊢
  field_simp [hd]
  nlinarith only [hs]

private theorem measured_fits {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ} {v : Coord 8}
    {y : Fin 13 → ℝ} {τ : ℝ} (hP : host v ∈ P) (hd : 0 ≤ v 7) (hy : ∀ j, 0 ≤ y j)
    (hclock : ∀ j, rhs X j v = y j + v 7 * (y j) ^ 2)
    (hpos : 0 < Real.cosh (y 2) - Real.cosh (y 1))
    (hr : ∀ j, outer (Real.cosh ∘ y) j = τ * middle (Real.cosh ∘ y) j) :
    v ∈ fits (domain P X) (val13 X) ∧ ∀ j, len X j v = y j := by
  have ha j := measured_root hd (hy j) (hclock j)
  have he (j : Fin 13) : val13 X j v = Real.cosh (y j) := congrArg Real.cosh (ha j).2
  refine ⟨⟨⟨hP,fun j => (ha j).1⟩,?_,?_⟩,fun j => (ha j).2⟩
  · simpa only [he] using hpos
  · intro i
    have h0 : Real.cosh (y 3) - Real.cosh (y 0) = τ * (Real.cosh (y 2) - Real.cosh (y 1)) := hr 0
    have hi := hr i.succ
    change Real.cosh (y ⟨i.val+4,by omega⟩) - Real.cosh (y ⟨i.val+1,by omega⟩) =
      τ * (Real.cosh (y ⟨i.val+3,by omega⟩) - Real.cosh (y ⟨i.val+2,by omega⟩)) at hi
    simp only [RecurrenceRegularJet.residual,he,hi,h0]
    ring

private theorem section_rec {P : Set (Coord 4)} {X : Fin 13 → Coord 4 → ℝ} {v : Coord 8}
    (hv : v ∈ fits (domain P X) (val13 X)) :
    let Y := fun j => val13 X j v
    ∀ j, outer Y j = (outer Y 0 / middle Y 0) * middle Y j := by
  dsimp only
  intro j
  have hp : 0 < middle (fun i => val13 X i v) 0 := hv.2.1
  refine Fin.cases (motive := fun k => outer (fun i => val13 X i v) k =
    (outer (fun i => val13 X i v) 0 / middle (fun i => val13 X i v) 0) * middle (fun i => val13 X i
      v) k) ?_ (fun i => ?_) j
  · exact (div_mul_cancel₀ _ hp.ne').symm
  · rw [div_mul_eq_mul_div₀,eq_div_iff hp.ne']
    exact sub_eq_zero.mp (hv.2.2 i)

/-- Exception chosen before the normalized coefficients, measured guest
lengths and recurrence multiplier. The section goes through all eight
original coordinates; recovered lengths are exactly the measured lengths.
All ten recurrence relations and the normalized clock hold along it. -/
theorem measured_quadratic_clock_common_host_sections {P : Set (Coord 4)} (hP : IsOpen P)
    (X : Fin 13 → Coord 4 → ℝ) (hX : ∀ j, AnalyticOnNhd ℝ (X j) P)
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    ∃ N : Set (Coord 4), MeasurableSet N ∧ μ N = 0 ∧
      ∀ (v : Coord 8) (y : Fin 13 → ℝ) (τ : ℝ), host v ∈ P → host v ∉ N →
        0 ≤ v 7 → (∀ j, 0 ≤ y j) → (∀ j, rhs X j v = y j + v 7*(y j)^2) →
        0 < Real.cosh (y 2) - Real.cosh (y 1) →
        (∀ j, outer (Real.cosh ∘ y) j = τ * middle (Real.cosh ∘ y) j) →
        ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host v ∈ B ∧
          AnalyticOnNhd ℝ σ B ∧ σ (host v) = v ∧ (∀ j, len X j (σ (host v)) = y j) ∧
          ∀ u ∈ B, host (σ u) = u ∧ (∀ j, 0 < disc X j (σ u)) ∧
            (∀ j, let l := len X j (σ u); l + (σ u) 7*l^2 = rhs X j (σ u)) ∧
            let Y := fun j => val13 X j (σ u)
            0 < middle Y 0 ∧ ∀ j, outer Y j = (outer Y 0 / middle Y 0) * middle Y j := by
  obtain ⟨N,hm,h0,h⟩ := common_four_host_Haar_null_original_fit_sections
    (domain_open hP hX) (val13 X) (val_a hX) μ
  refine ⟨N,hm,h0,?_⟩
  intro v y τ hp hn hd hy hc hpos hr
  obtain ⟨hf,hl⟩ := measured_fits hp hd hy hc hpos hr
  obtain ⟨B,σ,hB,hv,ha,he,hs⟩ := h v hf hn
  refine ⟨B,σ,hB,hv,ha,he,by simpa only [he] using hl,?_⟩
  intro u hu
  obtain ⟨hf',hh⟩ := hs u hu
  exact ⟨hh,hf'.1.2,fun j => clock_root_equation (hf'.1.2 j),hf'.2.1,section_rec hf'⟩

end C179Analytic.QuadraticClockSameMeasurement

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSevenClockTable
public import LeanPool.C173.C173NativeSpringDarkMonomialVertexCovariance
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Clock Term Covariance Site Sum -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- Original unscaled observation power at one actual site/time; the
unique factor 16^m is accounted for separately, not hidden in the clock. -/
def nativeSpringClockSiteUnscaled {H : ℝ≥0}
    (G : PairGraph) (α k : ℝ) (y : Call34.BrightPath H)
    (v : NativeSpringClockTerm) (i : Site) (z : StatePath Site H) : ℝ :=
  ∫ t, (y t) ^ v.brightDegree * nativeSpringDarkFlagWord G α k i v.flags t z
    ∂vertexTimeMeasure H v.kind

theorem native_spring_clock_term_unscaled_site_sum {H : ℝ≥0}
    (G : PairGraph) (α k : ℝ) (y : Call34.BrightPath H)
    (v : NativeSpringClockTerm) (z : StatePath Site H) :
    nativeSpringClockTermValue G α k y v z =
      (v.coefficient/(16 : ℝ) ^ v.brightDegree)*
        ∑ i : Site, nativeSpringClockSiteUnscaled G α k y v i z := by
  have h (t : Horizon (H : ℝ)) :
      (y t/16) ^ v.brightDegree = (1/(16 : ℝ) ^ v.brightDegree) * (y t) ^ v.brightDegree := by
    calc
      (y t/16) ^ v.brightDegree = (y t) ^ v.brightDegree/(16 : ℝ) ^ v.brightDegree := div_pow _ _ _
      _ = _ := by rw [div_eq_mul_inv, one_div, mul_comm]
  unfold nativeSpringClockTermValue nativeSpringClockSiteUnscaled
  simp_rw [h, mul_assoc, integral_const_mul, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- Both actual term functions are L² under the actual (fixed)
zero-observation dark marginal. Their covariance is a finite sum
of exactly the original unscaled-column source covariance, with
the original product of printed coefficients and bright scales. -/
theorem native_spring_actual_clock_term_covariance_site_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ}
    (hK : (pairStiffness G α k).PosDef) (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (v w : NativeSpringClockTerm) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let A := nativeSpringClockTermValue G α k y v
    let B := nativeSpringClockTermValue G α k y w
    let F := nativeSpringClockSiteUnscaled G α k y v
    let E := nativeSpringClockSiteUnscaled G α k y w
    MemLp A 2 μ ∧ MemLp B 2 μ ∧
      cov[A, B;μ] =
        ((v.coefficient/(16 : ℝ) ^ v.brightDegree) * (w.coefficient/(16 : ℝ) ^ w.brightDegree))*
          ∑ i : Site, ∑ j : Site, cov[F i, E j;μ] := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α k 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let F := nativeSpringClockSiteUnscaled G α k y v
  let E := nativeSpringClockSiteUnscaled G α k y w
  let A := nativeSpringClockTermValue G α k y v
  let B := nativeSpringClockTermValue G α k y w
  let c₁ := v.coefficient/(16 : ℝ) ^ v.brightDegree
  let c₂ := w.coefficient/(16 : ℝ) ^ w.brightDegree
  have mf (i j : Site) : MemLp (F i) 2 μ ∧ MemLp (E j) 2 μ := by
    have e := native_spring_dark_monomial_vertex_covariance G hK hα hk hT path hind hH
      (id : Fin 2 → Fin 2) (fun _ => i) v.flags (id : Fin 2 → Fin 2) (fun _ => j) w.flags
      v.kind w.kind (fun t => (y t) ^ v.brightDegree) (fun t => (y t) ^ w.brightDegree)
      (y.continuous.pow _) (y.continuous.pow _)
    exact ⟨e.1, e.2.1⟩
  have hF (i : Site) : MemLp (F i) 2 μ := (mf i 0).1
  have hE (j : Site) : MemLp (E j) 2 μ := (mf 0 j).2
  have ea : A = fun z => c₁*∑ i : Site, F i z :=
    funext (native_spring_clock_term_unscaled_site_sum G α k y v)
  have eb : B = fun z => c₂*∑ j : Site, E j z :=
    funext (native_spring_clock_term_unscaled_site_sum G α k y w)
  change MemLp A 2 μ ∧ MemLp B 2 μ ∧ cov[A, B;μ] = _
  rw [ea, eb]
  have iF : MemLp (fun z => ∑ i : Site, F i z) 2 μ :=
    memLp_finsetSum _ (fun i _ => hF i)
  have iE : MemLp (fun z => ∑ j : Site, E j z) 2 μ :=
    memLp_finsetSum _ (fun j _ => hE j)
  refine ⟨iF.const_mul _, iE.const_mul _, ?_⟩
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum hF hE, mul_assoc]

end C173.SpringBridge

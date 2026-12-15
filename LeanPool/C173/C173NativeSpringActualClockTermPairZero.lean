/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringClockTermCovarianceSiteSum
public import LeanPool.C173.C173NativeSpringActualCovarianceRemainder
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Clock Term Pair Zero -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

/-- The degree and endpoint cases eliminated by the measured bridge witness. -/
def nativeSpringClockTermKillsFirst (v w : NativeSpringClockTerm) : Prop :=
  v.brightDegree = 0 ∨ w.brightDegree = 0 ∨
    (v.brightDegree = 1 ∧ w.brightDegree = 1) ∨
    v.kind = .endpointZero ∨ v.kind = .endpointHorizon

/-- The odd-left, even-right parity condition on the original dark legs. -/
def nativeSpringClockTermOddEven (v w : NativeSpringClockTerm) : Prop :=
  v.flags.length % 2 = 1 ∧ w.flags.length % 2 = 0

/-- A literal pair from the original seven-row action has zero
measured W pairing in any of the four exact elimination cases.
Both endpoint orientations and both dark parity orientations are
included. The actual shifted dark law is based at k, but W uses
the original bright reference at κ. -/
theorem native_spring_actual_clock_term_pair_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (C173.StaticEq30.pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (v w : NativeSpringClockTerm)
    (kill : nativeSpringClockTermKillsFirst v w ∨ nativeSpringClockTermKillsFirst w v ∨
      nativeSpringClockTermOddEven v w ∨ nativeSpringClockTermOddEven w v) :
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let A (x : Ω) := nativeSpringClockTermValue G α k (Y x) v
    let B (x : Ω) := nativeSpringClockTermValue G α k (Y x) w
    Integrable (fun x => W x * cov[A x, B x;μ]) P ∧
      (∫ x, W x * cov[A x, B x;μ] ∂P) = 0 := by
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
    (0 : Call34.BrightPath H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let F (v : NativeSpringClockTerm) (i : Site) (x : Ω) :=
    nativeSpringClockSiteUnscaled G α k (Y x) v i
  let C (v w : NativeSpringClockTerm) (i j : Site) (x : Ω) :=
    W x * cov[F v i x, F w j x;μ]
  let A (x : Ω) := nativeSpringClockTermValue G α k (Y x) v
  let B (x : Ω) := nativeSpringClockTermValue G α k (Y x) w
  let Cfac := (v.coefficient/(16 : ℝ) ^ v.brightDegree) * (w.coefficient/(16 : ℝ) ^ w.brightDegree)
  have clock (v w : NativeSpringClockTerm) (i j : Site)
      (h : nativeSpringClockTermKillsFirst v w) :
      Integrable (C v w i j) P ∧ (∫ x, C v w i j x ∂P) = 0 :=
    native_spring_actual_monomial_covariance_remainder_zero G hα hκ hk hT hK path shifted
      hind hShifted hH a b c p q r hab hbc hsep hpq hqr
      (id : Fin 2 → Fin 2) (fun _ => i) v.flags
      (id : Fin 2 → Fin 2) (fun _ => j) w.flags v.kind w.kind v.brightDegree w.brightDegree h
  have odd (v w : NativeSpringClockTerm) (i j : Site)
      (h : nativeSpringClockTermOddEven v w) :
      Integrable (C v w i j) P ∧ (∫ x, C v w i j x ∂P) = 0 := by
    have z (x : Ω) : cov[F v i x, F w j x;μ] = 0 := by
      have e := native_spring_dark_monomial_vertex_covariance G hK hα hk hT
        shifted hShifted hH (id : Fin 2 → Fin 2) (fun _ => i) v.flags
        (id : Fin 2 → Fin 2) (fun _ => j) w.flags v.kind w.kind
        (fun t => (Y x t) ^ v.brightDegree) (fun t => (Y x t) ^ w.brightDegree)
        ((Y x).continuous.pow _) ((Y x).continuous.pow _)
      have ek := (native_spring_dark_two_monomial_kernel G hK hα hk hT shifted hShifted hH
        (id : Fin 2 → Fin 2) (fun _ => i) v.flags (id : Fin 2 → Fin 2) (fun _ => j) w.flags).2
      have ee := e.2.2
      change cov[F v i x, F w j x;μ] = _ at ee
      rw [ee]
      simp only [ek h.1 h.2, mul_zero, integral_zero]
    have e : C v w i j = fun _ => 0 := by
      funext x
      exact (congrArg (W x*·) (z x)).trans (mul_zero _)
    rw [e]
    exact ⟨integrable_const (0 : ℝ), integral_zero _ _⟩
  have comm (i j : Site) : C v w i j = C w v j i := by
    funext x
    exact congrArg (W x*·) (covariance_comm _ _)
  have each (i j : Site) : Integrable (C v w i j) P ∧ (∫ x, C v w i j x ∂P) = 0 := by
    rcases kill with h|h|h|h
    · exact clock v w i j h
    · rw [comm i j]
      exact clock w v j i h
    · exact odd v w i j h
    · rw [comm i j]
      exact odd w v j i h
  have ex (x : Ω) : W x * cov[A x, B x;μ] = Cfac*∑ i : Site, ∑ j : Site, C v w i j x := by
    have e := (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT
      shifted hShifted hH (Y x) v w).2.2
    change cov[A x, B x;μ] = Cfac*∑ i : Site, ∑ j : Site, cov[F v i x, F w j x;μ] at e
    rw [e]
    calc
      _ = Cfac * (W x*∑ i : Site, ∑ j : Site, cov[F v i x, F w j x;μ]) := by ring
      _ = _ := by simp only [Finset.mul_sum, C]
  have hJ (i : Site) : Integrable (fun x => ∑ j : Site, C v w i j x) P :=
    integrable_finsetSum _ (fun j _ => (each i j).1)
  have hSum : Integrable (fun x => ∑ i : Site, ∑ j : Site, C v w i j x) P :=
    integrable_finsetSum _ (fun i _ => hJ i)
  have zero : (∫ x, ∑ i : Site, ∑ j : Site, C v w i j x ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hJ i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (each i j).1)]
    exact Finset.sum_eq_zero (fun j _ => (each i j).2)
  change Integrable (fun x => W x * cov[A x, B x;μ]) P ∧
    (∫ x, W x * cov[A x, B x;μ] ∂P) = 0
  simp_rw [ex]
  exact ⟨hSum.const_mul Cfac, by rw [integral_const_mul, zero, mul_zero]⟩

end C173.SpringBridge

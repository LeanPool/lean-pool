/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZqStationaryObservationLaw

/-! The full concrete S2 upper certificate, with the observation measure
identified as the unique physical generator law on the entire window.
Depth, traffic, maximum escape and entropy bounds refer to the SAME array. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open A62U12.Family A62U12.Flow A62U12.Bridge A62U12.Mark A62U12.Window A62U12.Palm
  A62U12.Physical A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete measurable structure used for the word-register generator. -/
local instance generatorRegisterMeasurableSpace (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem s2_generator_upper (k : ℕ) (c W : ℝ) (hc : Real.log (3 / 2) ≤ c) (hW : 0 ≤ W) :
    ∃ F : ℝ,∃ K : ℕ,1≤F ∧ ∀ ε : ℝ,0<ε → ε≤1 →
    ∃ J : ℕ,(2:ℝ)^J≤2*F/ε ∧
    let B := 2^(4*J)
    ∃ G : ∀ i,Guarantees B J ((s2 k c hc) i).D ((s2 k c hc) i).g (minMass k),
    let A := wordMachine k (s2 k c hc) J B (minMass_pos k) G (s2_cal k c hc)
    let f := idealVisit k (s2 k c hc)
    let q := timedRow k (s2 k c hc) J B (minMass_pos k) G (s2_cal k c hc)
    let T := appendPerm (2*k+1) (Word k)
    (∑ x,rho A x)=1 ∧ (∀ x,physical A x x=0) ∧
    (∀ x y,0<physical A x y ∨ ∃ z,0<physical A x z ∧ 0<physical A z y) ∧
    (∑ x,∑ y,flow A x y)≤(1+coeff k (s2 k c hc))*(2*F/ε) ∧
    entropy A≤(Real.log 2*coeff k (s2 k c hc)+3*((25+3*(K:ℝ))*Real.log 2))*(2*F/ε) ∧
    (∀ x,(∑ y,physical A x y)≤4*(2*F/ε)^2) ∧
    ∃ P Q : Measure (Icc 0 W→Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      realizesGenerator A Prod.fst W Q ∧ (∀ ν,realizesGenerator A Prod.fst W ν→ν=Q) ∧
      ∀ E,MeasurableSet E →
      P E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) f) (regDraw (fun x y => ENNReal.ofReal (old T x y)) f) W E ∧
      Q E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) q) (regDraw (fun x y => ENNReal.ofReal (A.reg x y)) q) W E ∧
      P E≤Q E+ENNReal.ofReal ε ∧ Q E≤P E+ENNReal.ofReal ε := by
  obtain ⟨F,K,hF,upper⟩ := s2_physical_upper k c W hc hW
  refine ⟨F,K,hF,?_⟩;intro ε eh eh1
  obtain ⟨J,depth,G,nm,loops,reach,cost,entr,esc,P,Q,pP,pQ,movie⟩ := upper ε eh eh1
  let B := 2^(4*J)
  have hB : 0<B := by dsimp [B];positivity
  obtain ⟨μ,_,gen,vals,unique⟩ := word_stationary_observation k (s2 k c hc) J B (minMass_pos
    k) G (s2_cal k c hc) hB W hW
  have same : Q=μ := by
    apply Measure.ext;intro E hm
    exact (movie E hm).2.1.trans (vals E hm).symm
  refine ⟨J,depth,G,nm,loops,reach,cost,entr,esc,P,Q,pP,pQ,same ▸ gen,?_,movie⟩
  intro ν h;exact (unique ν h).trans same.symm
end A62U12.Path

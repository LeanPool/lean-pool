/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordComputation
public import LeanPool.BlaschkeLebesgue.Certificates.ProjectiveParameterJets

/-! Exact parameter jets for the total deficit and the fraction assigned to the opposite pair. -/

@[expose] public noncomputable section

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions

/-- Jet of the first deficit along a path of total deficits and fractions. -/
def realA (A T : SecondOrder.Jet) : SecondOrder.Jet := A.mul ((SecondOrder.Jet.const 1).sub T)
/-- Jet of the second deficit along a path of total deficits and fractions. -/
def realB (A T : SecondOrder.Jet) : SecondOrder.Jet := A.mul T

/-- The prepared real parameter jets along a path in total-and-fraction coordinates. -/
def realPath (A T : SecondOrder.Jet) : Params SecondOrder.Jet :=
  paramsOut (Program.realJet parameterProgram.tail (pushEnv A (parameterEnv (realA A T) (realB A
      T))))

private theorem real_sum (A T : SecondOrder.Jet) : (realA A T).add (realB A T) = A := by
  rcases A with ⟨av,ad,add⟩
  rcases T with ⟨tv,td,tdd⟩
  simp only [realA, realB, SecondOrder.Jet.add, SecondOrder.Jet.sub, SecondOrder.Jet.neg,
    SecondOrder.Jet.mul, SecondOrder.Jet.const, SecondOrder.Jet.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem realPath_v (A T : SecondOrder.Jet) :
    (realPath A T).map SecondOrder.Jet.v = realParams (A.v*(1-T.v)) (A.v*T.v) := by
  have he : realPath A T = paramsRealJet (realA A T) (realB A T) := by
    change _ = paramsOut (Program.realJet parameterProgram.tail
      (pushEnv ((realA A T).add (realB A T)) (parameterEnv (realA A T) (realB A T))))
    rw [real_sum]
    rfl
  rw [he, paramsRealJet_v]
  simp [realA, realB, SecondOrder.Jet.mul, SecondOrder.Jet.sub, SecondOrder.Jet.add,
    SecondOrder.Jet.neg, SecondOrder.Jet.const, sub_eq_add_neg]

private theorem path_inputs {p : ℕ} {A T : Jet} {a t : SecondOrder.Jet}
    (ha : A.Contains p a) (ht : T.Contains p t) :
    ∀ i, (pushEnv A (parameterEnv (Jet.mul p A (Jet.sub (Jet.const p (Interval.integer p 1)) T))
      (Jet.mul p A T)) i).Contains p (pushEnv a (parameterEnv (realA a t) (realB a t)) i) := by
  have hone : (Interval.integer p 1).Contains p (1:ℝ) := by
    exact_mod_cast Interval.contains_integer p 1
  intro i
  rcases i with _ | _ | i
  · exact ha
  · exact Jet.contains_mul ha (Jet.contains_sub (Jet.contains_const hone) ht)
  · exact Jet.contains_mul ha ht

theorem pathParams_sound {p : ℕ} {A T : Jet} {par : Params Jet} {a t : SecondOrder.Jet}
    (h : pathParams p A T = some par) (ha : A.Contains p a) (ht : T.Contains p t) :
    par.Rel (fun I z ↦ I.Contains p z) (realPath a t) := by
  obtain ⟨env, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact paramsOut_rel (Program.jet_sound he (path_inputs ha ht))

theorem pathParams_valid {p : ℕ} {A T : Jet} {par : Params Jet} {a t : ℝ → SecondOrder.Jet} {x : ℝ}
    (h : pathParams p A T = some par) (ha : A.Contains p (a x)) (ht : T.Contains p (t x))
    (va : SecondOrder.Jet.ValidAt a x) (vt : SecondOrder.Jet.ValidAt t x) :
    Params.ValidAt (fun z ↦ realPath (a z) (t z)) x := by
  obtain ⟨env, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have vi (i : ℕ) : SecondOrder.Jet.ValidAt
      (fun z ↦ pushEnv (a z) (parameterEnv (realA (a z) (t z)) (realB (a z) (t z))) i) x := by
    rcases i with _ | _ | i
    · exact va
    · exact va.mul ((SecondOrder.Jet.validAt_const 1 x).sub vt)
    · exact va.mul vt
  have v := Program.jet_validAt he (path_inputs ha ht) vi
  exact ⟨v 1,v 0,v 7,v 2⟩

theorem path_params_values {p : ℕ} {A T : Jet} {par : Params Jet} {a t : SecondOrder.Jet}
    (h : pathParams p A T = some par) (ha : A.Contains p a) (ht : T.Contains p t) :
    (par.map Jet.v).Rel (fun I z ↦ I.Contains p z) (realParams (a.v*(1-t.v)) (a.v*t.v)) := by
  rw [← realPath_v a t]
  have hpar := pathParams_sound h ha ht
  exact ⟨hpar.1.1,hpar.2.1.1,hpar.2.2.1.1,hpar.2.2.2.1⟩

theorem cornerParams_sound {p : ℕ} {A T : Interval} {par : Params Interval} {a t : ℝ}
    (h : cornerParams p A T = some par) (ha : A.Contains p a) (ht : T.Contains p t) :
    par.Rel (fun I z ↦ I.Contains p z) (realParams (a*(1-t)) (a*t)) := by
  have hone : (Interval.integer p 1).Contains p (1:ℝ) := by
    exact_mod_cast Interval.contains_integer p 1
  exact paramsInterval_sound h (Interval.contains_mul ha (Interval.contains_sub hone ht))
      (Interval.contains_mul ha ht)

end BlaschkeLebesgue.Certificates.PairChord

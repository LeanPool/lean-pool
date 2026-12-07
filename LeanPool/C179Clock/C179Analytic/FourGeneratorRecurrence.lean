/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.QuotientPortPairDescent
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Four Generator Recurrence

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.FourGeneratorRecurrence
open Matrix Polynomial Set Filter Topology MeasureTheory MeasureTheory.Measure
  RecurrenceCountableAtlas FourHostOriginalFitSections QuadraticClockSameMeasurement
    NativeUpperHalfClock MeasuredLiftHyperbolicArea
open scoped UpperHalfPlane MatrixGroups

/-- The rational polynomial ring in the four common recurrence generators. -/
abbrev R4 := MvPolynomial (Fin 4) ℚ
/-- Advance three consecutive formal samples using the common recurrence multiplier. -/
@[expose] def triple : ℕ → R4 × R4 × R4
  | 0 => (MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2)
  | n+1 => let p := triple n; (p.2.1,p.2.2,p.1+MvPolynomial.X 3*(p.2.2-p.2.1))
/-- The formal polynomial for the sample at position `n`. -/
@[expose] def coordinate (n : ℕ) : R4 := (triple n).1
/-- The monic linear relation defining a formal sample over the generator ring. -/
@[expose] def relation (i : Fin 13) : R4[X] := X-C (coordinate i.val)
/-- Specialize the four generators to the first three samples and the recurrence multiplier. -/
@[expose] def generators (y : Fin 13 → ℝ) (t : ℝ) : Fin 4 → ℝ := ![y 0,y 1,y 2,t]

private theorem coordinate_next (n : ℕ) :
    coordinate (n+3) = coordinate n+MvPolynomial.X 3*(coordinate (n+2)-coordinate (n+1)) := rfl

/-- The full ten recurrences produce actual rational polynomials in the
four common scalar generators, not thirteen separately supplied algebraic
relations. -/
theorem coordinate_eval (y : Fin 13 → ℝ) (t : ℝ) (h : ∀ n, outer y n = t * middle y n)
    (i : Fin 13) :
    (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (generators y t)) (coordinate i.val) = y i := by
  let φ := MvPolynomial.eval₂Hom (Rat.castHom ℝ) (generators y t)
  have ev (j : Fin 4) : φ (MvPolynomial.X j) = generators y t j := by simp [φ]
  have go (n : ℕ) (hn : n < 13) : φ (coordinate n) = y ⟨n,hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _|n
      · exact ev 0
      rcases n with _|n
      · exact ev 1
      rcases n with _|n
      · exact ev 2
      have hr := h ⟨n,by omega⟩
      change y ⟨n+3,by omega⟩-y ⟨n,by omega⟩ = t*(y ⟨n+2,by omega⟩-y ⟨n+1,by omega⟩) at hr
      rw [coordinate_next,map_add,map_mul,map_sub,ev,ih n (by omega) (by omega),
        ih (n+2) (by omega) (by omega),ih (n+1) (by omega) (by omega)]
      change y ⟨n,by omega⟩+t*(y ⟨n+2,by omega⟩-y ⟨n+1,by omega⟩)=y ⟨n+3,by omega⟩
      linarith only [hr]
  exact go i.val i.isLt

/-- Exact hrel / hcoeff interface: same four generators for all 13 marks;
degree-one monic relations have coefficient 1 even when measured marks
or the multiplier vanish. -/
theorem four_generators_named_monic (y : Fin 13 → ℝ) (τ : ℝ)
    (hr : ∀ n, outer y n = τ * middle y n) (i : Fin 13) :
    (relation i).eval₂ (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (generators y τ)) (y i) = 0 ∧
    ((relation i).coeff 1).eval₂ (Rat.castHom ℝ) (generators y τ) = 1 := by
  constructor
  · simp [relation,coordinate_eval y τ hr i]
  · simp [relation]

/-- Actual receiver's imaginary coordinate moves; the source point and
the receiver's horizontal coordinate do not. -/
@[expose] def height (u w : ℍ) (t : ℝ) : Coord 4 := ![u.re,u.im,w.re,t]

private theorem height_a (u w : ℍ) (t : ℝ) : AnalyticAt ℝ (height u w) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_id

private theorem pj (i : Fin 8) (v : Coord 8) : AnalyticAt ℝ (fun z : Coord 8 => z i) v :=
  (ContinuousLinearMap.proj (R := ℝ) i : Coord 8 →L[ℝ] ℝ).analyticAt v

private theorem normalized_len_a (g : Fin 13 → PGL(2, ℝ)) (v : Coord 8) (j : Fin 13)
    (hh : host v ∈ nativeDomain g) (hD : 0 < disc (fun i => nativeDist (g i)) j v) :
    AnalyticAt ℝ (len (fun i => nativeDist (g i)) j) v := by
  have hHost : AnalyticAt ℝ host v := analyticAt_pi_iff.mpr (fun i => pj (Fin.castAdd 4 i) v)
  have x := (native_dist_analytic (g j) hh.1 (hh.2 j)).comp hHost
  have r : AnalyticAt ℝ (rhs (fun i => nativeDist (g i)) j) v :=
    ((pj 4 v).add ((pj 5 v).mul x)).add ((pj 6 v).mul (x.pow 2))
  have d : AnalyticAt ℝ (disc (fun i => nativeDist (g i)) j) v :=
    analyticAt_const.add ((analyticAt_const.mul (pj 7 v)).mul r)
  have a := (Real.contDiffAt_sqrt (n := ⊤) hD.ne').analyticAt.comp d
  exact (analyticAt_const.mul r).div (analyticAt_const.add a)
    (by change 1+Real.sqrt _ ≠ 0; positivity)

/-- The exact measured fit yields real-analytic clock coefficients,
actual host distance germs, and same-center guest length germs on the
receiver-height line. All thirteen guest coshes admit explicit monic
relations over the same four analytic generators with rational polynomial
coefficients. No generic existential selection replaces the original fit. -/
theorem same_measured_fit_height_four_germs (g : Fin 13 → PGL(2, ℝ)) (u w : ℍ) (v : Coord 8)
    (y : Fin 13 → ℝ) (hv : host v = liftCoord (u, w)) (hp : host v ∈ nativeDomain g)
    (hfit : sameFit (fun i => nativeDist (g i)) v y) :
    ∃ (c : ℝ → Coord 8) (b : Fin 13 → ℝ → ℝ) (gen : Fin 4 → ℝ → ℝ),
      AnalyticAt ℝ c w.im ∧ c w.im = v ∧ (∀ i, b i w.im = y i) ∧
      (∀ i, AnalyticAt ℝ (b i) w.im) ∧ (∀ j, AnalyticAt ℝ (gen j) w.im) ∧
      (∀ i, AnalyticAt ℝ (fun t => nativeDist (g i) (height u w t)) w.im) ∧
      ∀ᶠ t in 𝓝 w.im, host (c t) = height u w t ∧
        (∀ i, let x := nativeDist (g i) (height u w t)
          b i t + (c t) 7*(b i t)^2 = (c t) 4+(c t) 5*x+(c t) 6*x^2) ∧
        ∀ i, (relation i).eval₂ (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (fun j => gen j t))
            (Real.cosh (b i t)) = 0 ∧
          ((relation i).coeff 1).eval₂ (Rat.castHom ℝ) (fun j => gen j t) = 1 := by
  obtain ⟨B,σ,hB,h0,hs,hcv,hcent,he⟩ := hfit
  let X := fun i => nativeDist (g i)
  let c := σ ∘ height u w
  let b i t := len X i (c t)
  let V t i := Real.cosh (b i t)
  let τ t := outer (V t) 0 / middle (V t) 0
  let G j t := generators (V t) (τ t) j
  have hh : height u w w.im = host v := hv.symm
  have cc : c w.im = v := (congrArg σ hh).trans hcv
  have ca : AnalyticAt ℝ c w.im := (hs _ (hh ▸ h0)).comp (height_a u w _)
  have bc (i) : b i w.im = y i := (congrArg (len X i) (congrArg σ hh)).trans (hcent i)
  have ba (i) : AnalyticAt ℝ (b i) w.im := by
    have hd := (he (host v) h0).2.1 i
    rw [hcv] at hd
    have a : AnalyticAt ℝ (len X i) (c w.im) := by
      rw [cc]
      exact normalized_len_a g v i hp hd
    exact a.comp ca
  have va (i) : AnalyticAt ℝ (fun t => V t i) w.im := by
    change AnalyticAt ℝ (fun t => Real.cosh (b i t)) w.im
    simp only [Real.cosh_eq]
    exact ((ba i).rexp'.add (ba i).neg.rexp').div_const
  have ma : 0 < middle (V w.im) 0 := by
    have hm := (he (host v) h0).2.2.2.1
    change 0 < val13 X 2 (σ (host v))-val13 X 1 (σ (host v)) at hm
    change 0 < val13 X 2 (σ (height u w w.im))-val13 X 1 (σ (height u w w.im))
    rwa [hh]
  have ta : AnalyticAt ℝ τ w.im := ((va 3).sub (va 0)).div ((va 2).sub (va 1)) ma.ne'
  have ga (j : Fin 4) : AnalyticAt ℝ (G j) w.im := by
    fin_cases j
    · exact va 0
    · exact va 1
    · exact va 2
    · exact ta
  have xa (i) : AnalyticAt ℝ (fun t => X i (height u w t)) w.im := by
    have a : AnalyticAt ℝ (X i) (height u w w.im) := by
      rw [hh]
      exact native_dist_analytic (g i) hp.1 (hp.2 i)
    exact a.comp (height_a u w w.im)
  refine ⟨c,b,G,ca,cc,bc,ba,ga,xa,?_⟩
  have evB : ∀ᶠ t in 𝓝 w.im, height u w t ∈ B := (height_a u w _).continuousAt (hB.mem_nhds (hh ▸
    h0))
  filter_upwards [evB] with t ht
  obtain ⟨hcoord,_,hclock,_,hrec⟩ := he (height u w t) ht
  refine ⟨hcoord,?_,fun i => four_generators_named_monic (V t) (τ t) hrec i⟩
  intro i
  have hz := hclock i
  change b i t + (c t) 7 * (b i t)^2 =
    (c t) 4 + (c t) 5 * X i (host (c t)) + (c t) 6 * (X i (host (c t)))^2 at hz
  rw [show host (c t) = height u w t from hcoord] at hz
  exact hz

end C179Analytic.FourGeneratorRecurrence

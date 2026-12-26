/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.RealMeasuredTaylor
public import LeanPool.C179Clock.C179Analytic.FiveTermClock

/-! # Five Term Formal Fit

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.FiveTermFormalFit
open C179Winding.ScalarTaylorGerm C179Winding.RealMeasuredTaylor C179Analytic.FiveTermClock
open Matrix Filter Set C179Analytic.FourGeneratorRecurrence
open scoped Topology UpperHalfPlane MatrixGroups
local notation "S" => PowerSeries ℂ

theorem zero_from_germ {c : ℝ} (f : analyticFuncs c) (he : f.val =ᶠ[𝓝 c] 0) :
    realComplexMap c f = 0 := by
  have hg : realJet c f.val = realJet c (fun _ => 0) := by
    ext n
    rw [coeff_realJet,coeff_realJet]
    exact congrArg ((n.factorial : ℝ)⁻¹ * ·) (he.iteratedDeriv_eq n)
  change PowerSeries.map Complex.ofRealHom (realJet c f.val) = 0
  rw [hg,realJet_const,map_zero,map_zero]

/-- Exact substitution of every one of the original five support monomials
into formal scalar series. The input is a local real functional equation,
not pre-existing formal-field data. -/
theorem support_to_series {c : ℝ} (a : Fin 5 → analyticFuncs c) (g b : analyticFuncs c)
    (he : ∀ᶠ t in 𝓝 c,
      ∑ j, (a j).val t * (g.val t) ^ (support j).1 * (b.val t) ^ (support j).2 = 0) :
    ∑ j, realComplexMap c (a j) * (realComplexMap c g)^(support j).1 *
      (realComplexMap c b)^(support j).2=0 := by
  let w : analyticFuncs c := ∑ j, a j * g^(support j).1 * b^(support j).2
  have hw : w.val =ᶠ[𝓝 c] 0 := by
    filter_upwards [he] with t ht
    let ev : analyticFuncs c →+* ℝ := (Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp (analyticFuncs
      c).val.toRingHom
    change ev w=0
    change ev (∑ j, a j * g^(support j).1 * b^(support j).2)=0
    rw [map_sum]
    simp only [map_mul,map_pow]
    have hev (v : analyticFuncs c) : ev v=v.val t := rfl
    simpa only [hev] using ht
  simpa only [w,map_sum,map_mul,map_pow] using zero_from_germ w hw

/-- The coefficients have their actual real value in the constant term. -/
theorem real_value {c : ℝ} (f : analyticFuncs c) :
    (realComplexMap c f).constantCoeff=(f.val c : ℂ) := by
  change (PowerSeries.map Complex.ofRealHom (realJet c f.val)).constantCoeff=_
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,realJet_zero_value]
  rfl

private abbrev qFunc (c : ℝ) : ℚ →+* analyticFuncs c :=
  (algebraMap ℝ (analyticFuncs c)).comp (Rat.castHom ℝ)

/-- Embed the rational numbers as constant complex power series. -/
@[expose] def qSeries : ℚ →+* S := PowerSeries.C.comp (Rat.castHom ℂ)

private theorem transport_Q {c : ℝ} :
    (realComplexMap c).comp (qFunc c)=qSeries := by
  exact Subsingleton.elim _ _

/-- All rational-generator reductions commute with the same non-injective
ring map on actual real functions, since a locally vanishing difference
is killed by every Taylor coefficient. -/
theorem coordinate_to_series {c : ℝ} (G : Fin 4 → analyticFuncs c) (f : analyticFuncs c)
    (p : MvPolynomial (Fin 4) ℚ)
    (he : (fun t => (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (fun j => (G j).val t)) p) =ᶠ[𝓝 c]
      f.val) :
    (MvPolynomial.eval₂Hom qSeries (fun j => realComplexMap c (G j))) p = realComplexMap c f := by
  let w : analyticFuncs c := (MvPolynomial.eval₂Hom (qFunc c) G) p
  have hw : (w-f).val =ᶠ[𝓝 c] 0 := by
    filter_upwards [he] with t ht
    let ev : analyticFuncs c →+* ℝ := (Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp (analyticFuncs
      c).val.toRingHom
    change ev (w-f)=0
    rw [map_sub,sub_eq_zero]
    change ev ((MvPolynomial.eval₂Hom (qFunc c) G) p)=_
    have hhom : ev.comp (qFunc c) = Rat.castHom ℝ := Subsingleton.elim _ _
    rw [MvPolynomial.map_eval₂Hom,hhom]
    exact ht
  have h := zero_from_germ (w-f) hw
  rw [map_sub,sub_eq_zero] at h
  change realComplexMap c ((MvPolynomial.eval₂Hom (qFunc c) G) p)=_ at h
  rwa [MvPolynomial.map_eval₂Hom,transport_Q] at h

/-- The 13 physical principal logs, same chosen real guests, and normalized
five coefficient functions are now in the SAME formal scalar series ring. -/
theorem actual_five_support {g : Fin 13 → PGL(2, ℝ)} {u v : ℍ} {y : Fin 13 → ℝ}
    {P Q : Polynomial ℝ} (orig : OriginalGerms g u v y P Q) :
    ∃ (a : Fin 5 → analyticFuncs v.im) (b : Fin 13 → analyticFuncs v.im) (G : Fin 4 → analyticFuncs
      v.im)
        (B : Fin 13 → analyticFuncs v.im),
      (∀ t, (a 3).val t=1) ∧
      (∀ i, (realComplexMap v.im (b i)).constantCoeff = (y i : ℂ)) ∧
      supportBipoly (fun i => (a i).val v.im)=
        Polynomial.C (Polynomial.C (-(Q.coeff 1))⁻¹)*
          (Polynomial.C P-Q.map (Polynomial.C : ℝ →+* Polynomial ℝ)) ∧
      (∀ i t, (B i).val t=Real.cosh ((b i).val t)) ∧
      (∀ i : Fin 13, (MvPolynomial.eval₂Hom qSeries (fun j => realComplexMap v.im (G j)))
        (coordinate i.val)=
        realComplexMap v.im (B i)) ∧
      ∀ i, ∑ j, realComplexMap v.im (a j) *
        (jet (v.im : ℂ) (C179Analytic.PrincipalComplexHost.b1NativeHeightLog v.re ((g i)⁻¹ •
          u)))^(support j).1 *
        (realComplexMap v.im (b i))^(support j).2=0 := by
  obtain ⟨a,b,G,ha,hHost,hb,hG,h3,hcenter,hPoly,hh,he⟩ := orig
  refine ⟨fun j => ⟨a j,ha j⟩,fun i => ⟨b i,hb i⟩,fun j => ⟨G j,hG j⟩,
    fun i => ⟨fun t => Real.cosh (b i t),Real.analyticAt_cosh.comp (hb i)⟩,h3,?_,hPoly,fun _ _ =>
      rfl,?_,?_⟩
  · intro i; rw [real_value]; exact congrArg Complex.ofReal (hcenter i)
  · intro i
    apply coordinate_to_series
    filter_upwards [he] with t ht
    have h := (ht i).2.1
    have hh := sub_eq_zero.mp (show Real.cosh (b i t) -
        (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (fun j => G j t)) (coordinate i.val)=0 by
      simpa only [relation,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C] using h)
    exact hh.symm
  · intro i
    let f : analyticFuncs v.im := ⟨_,hHost i⟩
    rw [physical_holomorphic_equals_real_map f _ (hh i).1 (hh i).2]
    apply support_to_series
    filter_upwards [he] with t ht
    exact (ht i).1
end C179Winding.FiveTermFormalFit

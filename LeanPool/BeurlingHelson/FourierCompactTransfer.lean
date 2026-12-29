/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusDecomposition

/-! # Phase transfer for trigonometric polynomials on tori -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactTransfer
open UnitAddTorus MeasureTheory FourierHitCover FourierNearUnitMain FourierDiagonalInduction
open FourierTorusDecomposition
open scoped ComplexConjugate BigOperators ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {G : Type*} [TopologicalSpace G]

/-- Pull back a nearunit torus polynomial through an actual surjective
continuous evaluation map and correct its normalized phase by a continuous
principal argument. This is the finite approximation transfer; the
character-evaluation map and Fourier tail are explicit inputs. -/
theorem close_torus_phase_transfer (r : ℕ)
    (ev : C(G, UnitAddTorus (Fin r))) (hev : Function.Surjective ev)
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (g : C(UnitAddTorus (Fin r), ℂ))
    (hs : Summable (fun k => ‖mFourierCoeff g k‖)) (M : ℝ) (hM : 1 ≤ M)
    (hMass : (∑' k, ‖mFourierCoeff g k‖) ≤ M)
    (hclose : ∀ x, ‖f x - g (ev x)‖ ≤ tolerance M) :
    ∃ (P : C(G,ℝ)) (k : Fin r→ℤ),
      (∀ x,f x=phaseExp (P x)*mFourier k (ev x)) ∧
      ∀ x y, |P x-P y|≤Real.exp (realLineConstant*M^8*(Real.log (2*M))^2)-2+Real.pi := by
  have hnear (z : UnitAddTorus (Fin r)) : |‖g z‖-1|≤tolerance M := by
    obtain ⟨x,rfl⟩:=hev z
    have hh := norm_sub_norm_le (g (ev x)) (f x)
    rw [hu,norm_sub_rev] at hh
    have hh' := norm_sub_norm_le (f x) (g (ev x))
    rw [hu] at hh'
    exact abs_le.mpr ⟨by linarith [hh',hclose x],hh.trans (hclose x)⟩
  obtain ⟨Q,k,hQ,hosc⟩:=torus_nearunit_actual_decomposition_bound r g hs M hM hMass hnear
  have htol := tolerance_small M hM
  let h : G→ℂ := fun x=>g (ev x)
  have hh (x : G) : |‖h x‖-1|≤tolerance M := hnear (ev x)
  have hnz (x : G) : h x≠0 := by
    intro he
    have hb := abs_le.mp (hh x)
    simp [he] at hb
    linarith
  let z : G→ℂ := fun x=>f x*conj (h x)
  have hzc : Continuous z :=
      f.continuous.mul (Complex.continuous_conj.comp (g.continuous.comp ev.continuous))
  have hzclose (x : G) : ‖z x-1‖≤tolerance M := by
    have hF : f x*conj (f x)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
    have he : z x-1=f x*conj (h x-f x) := by
      unfold z
      rw [map_sub,mul_sub,hF]
    rw [he,norm_mul,hu,one_mul,Complex.norm_conj,norm_sub_rev]
    exact hclose x
  have hzre (x : G) : 0<(z x).re := by
    have hb := Complex.abs_re_le_norm (z x-1)
    simp only [Complex.sub_re,Complex.one_re] at hb
    have H := abs_le.mp (hb.trans (hzclose x))
    linarith
  let E : C(G,ℝ) := ⟨fun x=>(z x).arg, continuous_iff_continuousAt.mpr
    (fun x=>(Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hzre x)))).comp
        hzc.continuousAt)⟩
  have hE (x : G) : |E x|≤Real.pi/2 := (Complex.abs_arg_le_pi_div_two_iff.mpr (hzre x).le)
  have hphase (x : G) : phaseExp (E x)*(h x/(‖h x‖:ℂ))=f x := by
    have hn : (‖h x‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnz x)
    have hzNorm : ‖z x‖=‖h x‖ := by unfold z;rw [norm_mul,hu,one_mul,Complex.norm_conj]
    have hp := Complex.norm_mul_exp_arg_mul_I (z x)
    rw [hzNorm] at hp
    change (‖h x‖:ℂ)*phaseExp (E x)=z x at hp
    have he : phaseExp (E x)=z x/(‖h x‖:ℂ) := (eq_div_iff hn).mpr (by rw [mul_comm];exact hp)
    rw [he]
    unfold z
    have hprod : conj (h x)*h x=(‖h x‖:ℂ)^2 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;ring
    field_simp
    calc
      _=f x*(conj (h x)*h x):=by ring
      _=_:=by rw [hprod]
  let P : C(G,ℝ) := Q.comp ev + E
  refine ⟨P,k,?_,?_⟩
  · intro x
    have hEq := (hQ (ev x))
    change h x/(‖h x‖:ℂ)=phaseExp (Q (ev x))*mFourier k (ev x) at hEq
    have he := hphase x
    rw [hEq] at he
    change f x=phaseExp (Q (ev x)+E x)*mFourier k (ev x)
    unfold phaseExp
    push_cast
    rw [add_mul,Complex.exp_add]
    unfold phaseExp at he
    rw [←he]
    ring
  · intro x y
    have hQxy := hosc (ev x) (ev y)
    have hQbound := (Real.log_le_iff_le_exp (by positivity : 0<2+|Q (ev x)-Q (ev y)|)).mp hQxy
    have hEbound := abs_sub (E x) (E y)
    have habs : |P x-P y|≤|Q (ev x)-Q (ev y)|+|E x-E y| := by
      change |Q (ev x)+E x-(Q (ev y)+E y)|≤_
      rw [show Q (ev x)+E x-(Q (ev y)+E y)=(Q (ev x)-Q (ev y))+(E x-E y) by ring]
      exact abs_add_le _ _
    linarith [hE x,hE y]

/-- Literal finite torus polynomial, indexed by its integer exponents. -/
def torusPoly (r : ℕ) (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ) : C(UnitAddTorus (Fin r),ℂ) :=
  ∑ k∈s,c k • mFourier k

theorem torusPoly_apply (r : ℕ) (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ)
    (x : UnitAddTorus (Fin r)) :
    torusPoly r s c x=∑ k∈s,c k*mFourier k x := by
  simp [torusPoly,ContinuousMap.sum_apply,smul_eq_mul]

theorem mFourierCoeff_monomial (r : ℕ) (m n : Fin r → ℤ) :
    mFourierCoeff (mFourier m) n=if n=m then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin r))) n m
  rw [ContinuousMap.inner_toLp] at h
  unfold mFourierCoeff
  simpa only [mFourier_neg,smul_eq_mul,mul_comm] using h

theorem torusPoly_coeff (r : ℕ) (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ) (n : Fin r → ℤ) :
    mFourierCoeff (torusPoly r s c) n=if n∈s then c n else 0 := by
  classical
  unfold mFourierCoeff
  have he : (fun x : UnitAddTorus (Fin r)=>mFourier (-n) x • torusPoly r s c x)=
      fun x=>∑ k∈s,c k*(mFourier (-n) x*mFourier k x) := by
    funext x
    rw [torusPoly_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he,integral_finsetSum]
  · have h (k : Fin r→ℤ) : (∫ x : UnitAddTorus (Fin r),c k*(mFourier (-n) x*mFourier k x))=
        c k*(if n=k then 1 else 0) := by
      rw [integral_const_mul]
      congr 1
      exact mFourierCoeff_monomial r k n
    simp only [h]
    simp
  · intro k _
    exact (continuous_const.mul
        ((mFourier (-n)).continuous.mul (mFourier k).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem torusPoly_mass (r : ℕ) (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ) :
    Summable (fun k=>‖mFourierCoeff (torusPoly r s c) k‖) ∧
      (∑' k,‖mFourierCoeff (torusPoly r s c) k‖)=∑ k∈s,‖c k‖ := by
  classical
  have hzero (k : Fin r→ℤ) (hk : k∉s) : ‖mFourierCoeff (torusPoly r s c) k‖=0 := by
    simp [torusPoly_coeff,hk]
  refine ⟨summable_of_ne_finset_zero hzero,?_⟩
  rw [tsum_eq_sum hzero]
  apply Finset.sum_congr rfl
  intro k hk
  simp [torusPoly_coeff,hk]

theorem finite_polynomial_phase_transfer (r : ℕ)
    (ev : C(G, UnitAddTorus (Fin r))) (hev : Function.Surjective ev)
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (s : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ)
    (M : ℝ) (hM : 1 ≤ M) (hMass : ∑ k ∈ s, ‖c k‖ ≤ M)
    (hclose : ∀ x, ‖f x - ∑ k ∈ s, c k * mFourier k (ev x)‖ ≤ tolerance M) :
    ∃ (P : C(G,ℝ)) (k : Fin r→ℤ),
      (∀ x,f x=phaseExp (P x)*mFourier k (ev x)) ∧
      ∀ x y, |P x-P y|≤Real.exp (realLineConstant*M^8*(Real.log (2*M))^2)-2+Real.pi := by
  obtain ⟨hs,hm⟩:=torusPoly_mass r s c
  apply close_torus_phase_transfer r ev hev f hu (torusPoly r s c) hs M hM (hm.le.trans hMass)
  intro x
  rw [torusPoly_apply]
  exact hclose x

end FourierCompactTransfer

end
end FourierBank

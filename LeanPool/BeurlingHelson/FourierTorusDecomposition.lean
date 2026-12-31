/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusNearUnit
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Lifting circle-valued maps on the torus -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTorusDecomposition
open MeasureTheory UnitAddTorus FourierHitCover FourierTorusLine
open scoped BigOperators unitInterval
variable {d : Type*}

/-- The covering map from `ℝ^d` to the unit torus, reducing each coordinate modulo one. -/
def cover (x : d → ℝ) : UnitAddTorus d := fun i=>(x i:UnitAddCircle)

theorem cover_add (x y : d → ℝ) : cover (x+y)=cover x+cover y := by
  funext i
  simp [cover]

theorem cover_int (k : d → ℤ) : cover (fun i=>(k i:ℝ))=0 := by
  funext i
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨k i,by simp⟩

theorem cover_openQuotient : IsOpenQuotientMap (cover : (d→ℝ)→UnitAddTorus d) := by
  exact IsOpenQuotientMap.piMap (fun _=>QuotientAddGroup.isOpenQuotientMap_mk)

theorem cover_continuous : Continuous (cover : (d→ℝ)→UnitAddTorus d) :=
  cover_openQuotient.continuous

/-- Lift a circle-valued function on the Euclidean cover by homotopy
lifting of the straight-line contraction, not a supplied lift. -/
theorem torus_universal_lift (f : C(UnitAddTorus d, Circle)) :
    ∃ Q : C((d→ℝ),ℝ),∀ x,Circle.exp (Q x)=f (cover x) := by
  let H : C(unitInterval × (d→ℝ),Circle) :=
    ⟨fun tx=>f (cover (fun i=>(tx.1:ℝ)*tx.2 i)),
        f.continuous.comp (cover_continuous.comp (by fun_prop))⟩
  let f0 : C((d→ℝ),ℝ) := ContinuousMap.const _ ((f (cover 0):ℂ).arg)
  have hH0 : ∀ x,H (0,x)=Circle.exp (f0 x) := by
    intro x
    change f (cover (fun i=>(0:ℝ)*x i))=Circle.exp ((f (cover 0):ℂ).arg)
    rw [Circle.exp_arg]
    congr 1
    funext i
    simp [cover]
  let A := Circle.isCoveringMap_exp.liftHomotopy H f0 hH0
  let Q : C((d→ℝ),ℝ) := ⟨fun x=>A (1,x),A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨Q,?_⟩
  intro x
  have hh := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f0 hH0) (1,x)
  change Circle.exp (Q x)=f (cover (fun i=>(1:ℝ)*x i)) at hh
  simpa using hh

theorem lift_shift_constant (f : C(UnitAddTorus d, Circle)) (Q : C((d → ℝ), ℝ))
    (hQ : ∀ x, Circle.exp (Q x) = f (cover x)) (k : d → ℤ) :
    ∀ x,Q (x+(fun i=>(k i:ℝ)))-Q x=Q (fun i=>(k i:ℝ))-Q 0 := by
  let K : d→ℝ := fun i=>(k i:ℝ)
  let g : (d→ℝ)→ℝ := fun x=>Q (x+K)-Q x
  have hg : Continuous g := by unfold g;fun_prop
  have he (x : d→ℝ) : Circle.exp (g x)=1 := by
    unfold g
    rw [Circle.exp_sub,hQ,hQ,cover_add,cover_int,add_zero]
    simp
  intro x
  have hh := Circle.isCoveringMap_exp.const_of_comp hg (fun x y=>by rw [he,he]) x 0
  simpa [g,K] using hh

theorem lift_shift_add (f : C(UnitAddTorus d, Circle)) (Q : C((d → ℝ), ℝ))
    (hQ : ∀ x, Circle.exp (Q x) = f (cover x)) (k l : d → ℤ) :
    Q (fun i=>((k+l) i:ℝ))-Q 0 =
      (Q (fun i=>(k i:ℝ))-Q 0)+(Q (fun i=>(l i:ℝ))-Q 0) := by
  have h := lift_shift_constant f Q hQ l (fun i=>(k i:ℝ))
  have he : (fun i=>((k+l) i:ℝ))=(fun i=>(k i:ℝ))+(fun i=>(l i:ℝ)) := by
    funext i
    simp
  rw [he]
  linarith

theorem lift_shift_int (f : C(UnitAddTorus d, Circle)) (Q : C((d → ℝ), ℝ))
    (hQ : ∀ x, Circle.exp (Q x) = f (cover x)) (k : d → ℤ) :
    ∃ n : ℤ,Q (fun i=>(k i:ℝ))-Q 0=(n:ℝ)*(2*Real.pi) := by
  apply Circle.exp_eq_one.mp
  rw [Circle.exp_sub,hQ,hQ,cover_int]
  have hzero : cover (0:d→ℝ)=0 := by funext i;simp [cover]
  rw [hzero]
  simp

variable [Fintype d]

/-- The homomorphism on `ℤ^d` giving the change of the lift `Q` under integer translations. -/
def shiftHom (Q : C((d → ℝ), ℝ)) (f : C(UnitAddTorus d, Circle))
    (hQ : ∀ x, Circle.exp (Q x) = f (cover x)) : (d→ℤ)→+ℝ where
  toFun k := Q (fun i=>(k i:ℝ))-Q 0
  map_zero' := by
    have he : (fun i : d=>((0: d→ℤ) i:ℝ))=0 := by funext i;simp
    rw [he,sub_self]
  map_add' := lift_shift_add f Q hQ

theorem shift_linear (f : C(UnitAddTorus d, Circle)) (Q : C((d → ℝ), ℝ))
    (hQ : ∀ x, Circle.exp (Q x) = f (cover x)) :
    ∃ n : d→ℤ,∀ k : d→ℤ,Q (fun i=>(k i:ℝ))-Q 0=2*Real.pi*∑ i,(n i:ℝ)*(k i:ℝ) := by
  classical
  have h (i : d) := lift_shift_int f Q hQ (Pi.single i 1)
  choose n hn using h
  refine ⟨n,?_⟩
  intro k
  let A := shiftHom Q f hQ
  have hk : k=∑ i,(k i) • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  have hA : A k=∑ i,(k i:ℝ)*A (Pi.single i 1) := by
    calc
      A k = A (∑ i,(k i) • Pi.single i 1) := congrArg A hk
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul,zsmul_eq_mul]
  change Q (fun i=>(k i:ℝ))-Q 0=_
  calc
    _=A k:=rfl
    _=∑ i,(k i:ℝ)*(2*Real.pi*(n i:ℝ)) := by
      rw [hA]
      apply Finset.sum_congr rfl
      intro i _
      change (k i:ℝ)*(Q (fun j=>((Pi.single i 1 : d→ℤ) j:ℝ))-Q 0)=_
      rw [hn i]
      ring
    _= _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The linear phase `2π * ∑ i, n i * x i`. -/
def linearPhase (n : d → ℤ) (x : d → ℝ) : ℝ := 2*Real.pi*∑ i,(n i:ℝ)*x i

theorem linearPhase_add (n : d → ℤ) (x y : d → ℝ) :
    linearPhase n (x+y)=linearPhase n x+linearPhase n y := by
  unfold linearPhase
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem linearPhase_continuous (n : d → ℤ) : Continuous (linearPhase n) := by
  unfold linearPhase
  fun_prop

theorem linearPhase_fourier (n : d → ℤ) (x : d → ℝ) :
    phaseExp (linearPhase n x)=mFourier n (cover x) := by
  unfold linearPhase mFourier cover phaseExp
  simp only [ContinuousMap.coe_mk,AddCircle.fourier_coe_apply]
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  simp only [div_one]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype d] in
theorem cover_eq_integer_diff (x y : d → ℝ) (h : cover x = cover y) :
    ∃ k : d→ℤ,x=y+(fun i=>(k i:ℝ)) := by
  classical
  have he (i : d) : ((x i-y i:ℝ):UnitAddCircle)=0 := by
    rw [AddCircle.coe_sub,show (x i:UnitAddCircle)=y i from congrFun h i,sub_self]
  have H (i : d) := (AddCircle.coe_eq_zero_iff 1).1 (he i)
  choose k hk using H
  refine ⟨k,?_⟩
  funext i
  have hh := hk i
  simp only [zsmul_eq_mul,mul_one] at hh
  change x i=y i+(k i:ℝ)
  linarith

theorem torus_winding_decomposition_circle (f : C(UnitAddTorus d, Circle)) :
    ∃ (P : C(UnitAddTorus d,ℝ)) (n : d→ℤ),
      ∀ x,(f x:ℂ)=phaseExp (P x)*mFourier n x := by
  classical
  obtain ⟨Q,hQ⟩:=torus_universal_lift f
  obtain ⟨n,hn⟩:=shift_linear f Q hQ
  let B : (d→ℝ)→ℝ := fun x=>Q x-linearPhase n x
  have hB : Continuous B := Q.continuous.sub (linearPhase_continuous n)
  have he (x y : d→ℝ) (h : cover x=cover y) : B x=B y := by
    obtain ⟨k,hk⟩:=cover_eq_integer_diff x y h
    rw [hk]
    unfold B
    rw [linearPhase_add]
    have h1 := lift_shift_constant f Q hQ k y
    have h2 := hn k
    change Q (y+fun i=>(k i:ℝ))-Q y=Q (fun i=>(k i:ℝ))-Q 0 at h1
    unfold linearPhase
    linarith
  let P0 : UnitAddTorus d→ℝ := fun x=>B (Function.invFun cover x)
  have hsurj : Function.Surjective (cover : (d→ℝ)→UnitAddTorus d) := cover_openQuotient.surjective
  have hP0 (x : d→ℝ) : P0 (cover x)=B x := by
    apply he
    exact Function.rightInverse_invFun hsurj (cover x)
  have hP : Continuous P0 := by
    rw [←cover_openQuotient.continuous_comp_iff]
    have h : P0 ∘ cover=B := funext hP0
    rwa [h]
  refine ⟨⟨P0,hP⟩,n,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := hsurj x
  change (f (cover y):ℂ)=phaseExp (P0 (cover y))*mFourier n (cover y)
  rw [hP0,←linearPhase_fourier]
  have hQ' := congrArg (fun c : Circle=>(c:ℂ)) (hQ y)
  change phaseExp (Q y)=(f (cover y):ℂ) at hQ'
  rw [←hQ']
  unfold B phaseExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem torus_winding_decomposition (f : C(UnitAddTorus d, ℂ)) (hu : ∀ x, ‖f x‖ = 1) :
    ∃ (P : C(UnitAddTorus d,ℝ)) (n : d→ℤ),∀ x,f x=phaseExp (P x)*mFourier n x := by
  let F : C(UnitAddTorus d,Circle) :=
    ⟨fun x=>⟨f x,(mem_sphere_zero_iff_norm).2 (hu x)⟩, f.continuous.subtype_mk _⟩
  exact torus_winding_decomposition_circle F

/-- Nonzero continuous functions have an actual normalized winding
decomposition, so the robust torus oscillation premise is discharged. -/
theorem normalized_torus_winding_decomposition (f : C(UnitAddTorus d, ℂ)) (hnz : ∀ x, f x ≠ 0) :
    ∃ (P : C(UnitAddTorus d,ℝ)) (n : d→ℤ),
      ∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*mFourier n x := by
  have hn (x : UnitAddTorus d) : (‖f x‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnz x)
  let F : C(UnitAddTorus d,ℂ) :=
    ⟨fun x=>f x/(‖f x‖:ℂ), f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) hn⟩
  have hu (x : UnitAddTorus d) : ‖F x‖=1 := by
    change ‖f x/(‖f x‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self
        (norm_ne_zero_iff.mpr (hnz x))]
  exact torus_winding_decomposition F hu

open FourierNearUnitMain FourierTorusNearUnit FourierDiagonalInduction

theorem torus_nearunit_actual_decomposition_bound (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hs : Summable (fun k => ‖mFourierCoeff f k‖)) (M : ℝ) (hM : 1 ≤ M)
    (hMass : (∑' k, ‖mFourierCoeff f k‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ (P : C(UnitAddTorus (Fin r),ℝ)) (k : Fin r→ℤ),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*mFourier k x) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  have hnz (x : UnitAddTorus (Fin r)) : f x≠0 := by
    intro hh
    have H := abs_le.mp (hne x)
    have htol := tolerance_small M hM
    simp [hh] at H
    linarith
  obtain ⟨P,k,H⟩:=normalized_torus_winding_decomposition f hnz
  exact ⟨P,k,H,torus_nearunit_phase_oscillation r f hs M hM hMass hne P k H⟩

end FourierTorusDecomposition

end
end FourierBank

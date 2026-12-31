/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Integer relations and closures of torus subgroups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCharacterRelations
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : Type*} [Fintype d]

theorem mFourier_arg_add (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x+y)=mFourier n x*mFourier n y := by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,zsmul_add,
        AddCircle.toCircle_add,
    Circle.coe_mul,Finset.prod_mul_distrib]

theorem invariant_coeff_zero (H : AddSubgroup (UnitAddTorus d)) (f : C(UnitAddTorus d, ℂ))
    (hinv : ∀ x y, y ∈ H → f (x + y) = f x) (n : d → ℤ)
    (h : ∃ y ∈ H, mFourier (-n) y ≠ 1) : mFourierCoeff f n=0 := by
  obtain ⟨y,hy,hne⟩ := h
  have hh := integral_add_right_eq_self (μ:=(volume : Measure (UnitAddTorus d)))
    (fun x : UnitAddTorus d=>mFourier (-n) x • f x) y
  have he : (fun x : UnitAddTorus d=>mFourier (-n) (x+y) • f (x+y)) =
      fun x=>mFourier (-n) y * (mFourier (-n) x • f x) := by
    funext x
    rw [mFourier_arg_add,hinv x y hy]
    simp only [smul_eq_mul]
    ring
  rw [he,integral_const_mul] at hh
  change mFourier (-n) y * mFourierCoeff f n = mFourierCoeff f n at hh
  have hz : (mFourier (-n) y-1)*mFourierCoeff f n=0:=by rw [sub_mul,one_mul,hh,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem subgroup_infDist_invariant (H : AddSubgroup (UnitAddTorus d)) (x y : UnitAddTorus d)
    (hy : y ∈ H) : Metric.infDist (x+y) (H:Set (UnitAddTorus d))=
    Metric.infDist x (H:Set (UnitAddTorus d)) := by
  have hne : (H:Set (UnitAddTorus d)).Nonempty := ⟨0,H.zero_mem⟩
  apply le_antisymm
  · apply (Metric.le_infDist hne).2
    intro s hs
    have h := Metric.infDist_le_dist_of_mem (x:=x+y) (H.add_mem hs hy)
    rw [dist_add_right] at h
    exact h
  · apply (Metric.le_infDist hne).2
    intro s hs
    have h := Metric.infDist_le_dist_of_mem (x:=x) (H.sub_mem hs hy)
    have he : s-y+y=s := sub_add_cancel s y
    rw [←dist_add_right x (s-y) y,he] at h
    exact h

/-- A finite torus subgroup is characterized by its integer Fourier relations.
The proof is the distance function and uniqueness of all Fourier coefficients. -/
theorem mem_closure_of_relations (H : AddSubgroup (UnitAddTorus d)) (x : UnitAddTorus d)
    (hx : ∀ n:d→ℤ,(∀ y∈H,mFourier n y=1)→mFourier n x=1) :
    x ∈ closure (H:Set (UnitAddTorus d)) := by
  classical
  let f : C(UnitAddTorus d,ℂ) := ⟨fun x=>Metric.infDist x (H:Set (UnitAddTorus d)),
    Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hInv : ∀ u y,y∈H→f (u+y)=f u := by
    intro u y hy
    exact congrArg Complex.ofReal (subgroup_infDist_invariant H u y hy)
  let g : C(UnitAddTorus d,ℂ) := ⟨fun y=>f (y+x)-f y,
    (f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous⟩
  have hz (n:d→ℤ) : mFourierCoeff g n=0 := by
    have hh := integral_add_right_eq_self (μ:=(volume : Measure (UnitAddTorus d)))
      (fun y : UnitAddTorus d=>mFourier (-n) y • f y) x
    have hmul : mFourier (-n) x * (∫ y : UnitAddTorus d,mFourier (-n) y • f (y+x)) =
        mFourierCoeff f n := by
      have he : (fun y : UnitAddTorus d=>mFourier (-n) (y+x) • f (y+x)) =
          fun y=>mFourier (-n) x*(mFourier (-n) y • f (y+x)) := by
        funext y
        rw [mFourier_arg_add]
        simp only [smul_eq_mul]
        ring
      rw [he,integral_const_mul] at hh
      exact hh
    have hf1 : Integrable (fun y : UnitAddTorus d=>mFourier (-n) y • f (y+x)) := by
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact HasCompactSupport.of_compactSpace _
    have hf2 : Integrable (fun y : UnitAddTorus d=>mFourier (-n) y • f y) := by
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact HasCompactSupport.of_compactSpace _
    unfold mFourierCoeff
    change (∫ y : UnitAddTorus d,mFourier (-n) y • (f (y+x)-f y))=0
    simp_rw [smul_sub]
    rw [integral_sub hf1 hf2]
    change (∫ y : UnitAddTorus d,mFourier (-n) y • f (y+x))-mFourierCoeff f n=0
    by_cases hAnn : ∀ y∈H,mFourier (-n) y=1
    · rw [hx (-n) hAnn,one_mul] at hmul
      rw [hmul,sub_self]
    · push Not at hAnn
      have h0:=invariant_coeff_zero H f hInv n hAnn
      rw [h0,mul_eq_zero] at hmul
      rcases hmul with h | h
      · have hnorm : ‖mFourier (-n) x‖=1 := by
          simp only [mFourier, AddCircle.fourier_apply, ContinuousMap.coe_mk, norm_prod,
              Circle.norm_coe,Finset.prod_const_one]
        rw [h,norm_zero] at hnorm
        norm_num at hnorm
      · rw [h,h0,sub_zero]
  have hsum : Summable (mFourierCoeff g) := summable_of_ne_finset_zero (s:=∅) (fun n _=>hz n)
  have hh := (hasSum_mFourier_series_apply_of_summable (f:=g) hsum 0).tsum_eq.symm
  simp only [hz,zero_smul,tsum_zero] at hh
  change f (0+x)-f 0=0 at hh
  rw [zero_add,sub_eq_zero] at hh
  have hzero : f 0=0 := by
    change (Metric.infDist 0 (H:Set (UnitAddTorus d)):ℂ)=0
    rw [Metric.infDist_zero_of_mem H.zero_mem,Complex.ofReal_zero]
  rw [hzero] at hh
  apply (Metric.mem_closure_iff_infDist_zero ⟨0,H.zero_mem⟩).2
  exact Complex.ofReal_eq_zero.mp hh

theorem mem_closed_subgroup_of_relations (H : AddSubgroup (UnitAddTorus d))
    (hc : IsClosed (H : Set (UnitAddTorus d))) (x : UnitAddTorus d)
    (hx : ∀ n:d→ℤ,(∀ y∈H,mFourier n y=1)→mFourier n x=1) : x∈H := by
  have h:=mem_closure_of_relations H x hx
  rwa [hc.closure_eq] at h


theorem mFourier_sum_eval (n : d → ℤ) (x : UnitAddTorus d) :
    mFourier n x = (AddCircle.toCircle (∑ i,n i • x i):Circle) := by
  classical
  unfold mFourier
  simp only [ContinuousMap.coe_mk,AddCircle.fourier_apply]
  induction (Finset.univ : Finset d) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,AddCircle.toCircle_add,Circle.coe_mul,ih]

theorem mFourier_eq_one_iff_sum (n : d → ℤ) (x : UnitAddTorus d) :
    mFourier n x=1 ↔ ∑ i,n i • x i=0 := by
  rw [mFourier_sum_eval]
  constructor
  · intro h
    apply AddCircle.injective_toCircle (T:=1) one_ne_zero
    simpa using (show AddCircle.toCircle (∑ i,n i • x i)=1 from Subtype.ext h)
  · intro h
    rw [h,AddCircle.toCircle_zero]
    rfl

variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup Γ]

/-- The homomorphism from `G` to the torus evaluating the characters indexed by the finite family
`a`. -/
def evalFamily (χ : Γ →+ (G →+ UnitAddCircle)) (a : d → Γ) : G →+ UnitAddTorus d where
  toFun g i := χ (a i) g
  map_zero' := by funext i; simp
  map_add' := by intro g h;funext i;simp

omit [Fintype d] in
/-- Finite evaluation of any additive target character whose source characters
are embedded in the compact group's character family. No independence premise
on the listed characters, and no abstract duality theorem. -/
theorem finite_character_realization [Finite d]
    (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (a : d → Γ) (v : Γ →+ UnitAddCircle) :
    ∃ g:G, ∀ i, χ (a i) g=v (a i) := by
  cases nonempty_fintype d
  classical
  let E := evalFamily χ a
  let H := E.range
  let x : UnitAddTorus d := fun i=>v (a i)
  have hCont : Continuous E := continuous_pi (fun i=>hc (a i))
  have hClosed : IsClosed (H:Set (UnitAddTorus d)) := by
    change IsClosed (Set.range E)
    exact (isCompact_range hCont).isClosed
  have hRel : ∀ n:d→ℤ,(∀ y∈H,mFourier n y=1)→mFourier n x=1 := by
    intro n hn
    rw [mFourier_eq_one_iff_sum]
    have h0 : ∑ i,n i • a i=0 := by
      apply hi
      ext g
      let ev : (G →+ UnitAddCircle) →+ UnitAddCircle :=
        { toFun := fun k=>k g, map_zero' := rfl, map_add' := fun _ _=>rfl }
      change ev (χ (∑ i,n i • a i))=ev (χ 0)
      rw [map_sum,map_sum,map_zero,map_zero]
      simp only [map_zsmul]
      have h := hn (E g) ⟨g,rfl⟩
      rw [mFourier_eq_one_iff_sum] at h
      exact h
    change ∑ i,n i • v (a i)=0
    rw [←Finset.sum_congr rfl (fun i _=>v.map_zsmul (n i) (a i)),←map_sum,h0,map_zero]
  obtain ⟨g,hg⟩:=mem_closed_subgroup_of_relations H hClosed x hRel
  exact ⟨g,fun i=>congrFun hg i⟩


/-- Compact finite-intersection extension: all additive target characters
of the abstract embedded group are realized as evaluation at a point. -/
theorem character_realization
    (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (v : Γ →+ UnitAddCircle) :
    ∃ g:G, ∀ γ,χ γ g=v γ := by
  classical
  let t : Γ→Set G := fun γ=>{g|χ γ g=v γ}
  have hclosed : ∀ γ,IsClosed (t γ) := fun γ=>isClosed_eq (hc γ) continuous_const
  have hfinite (u : Finset Γ) : ((Set.univ:Set G) ∩ ⋂ i ∈ u,t i).Nonempty := by
    obtain ⟨g,hg⟩:=finite_character_realization χ hi hc (fun i:u=>i.val) v
    refine ⟨g,Set.mem_univ _,?_⟩
    simp only [Set.mem_iInter]
    intro i hui
    exact hg ⟨i,hui⟩
  obtain ⟨g,hg,hall⟩:=isCompact_univ.inter_iInter_nonempty t hclosed hfinite
  exact ⟨g,fun γ=>Set.mem_iInter.mp hall γ⟩


end FourierCharacterRelations

end
end FourierBank

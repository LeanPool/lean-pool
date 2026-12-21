/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Uncapped
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzznWordRival

/-! Match the uncapped lower bound to the prior *same-film* literal
bidirected upper machine, rather than a different model or a capped class. -/

@[expose] public section
namespace U12B145
open Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family A62U12.Bridge
  A62U12.Mark A62U12.Palm A62U12.Physical
open scoped ENNReal NNReal
noncomputable section


/-- Dissipation values attained by finite rivals whose observed window laws meet the target TV
tolerance. -/
def nativeCosts {W : ℝ} (target : Measure (Icc 0 W → Bool)) (start ε : ℝ) : Set ℝ :=
  {q | ∃ (X : Type) (F : Fintype X) (dec : DecidableEq X) (m : MeasurableSpace X),
    let _ := F; let _ := dec; let _ := m
    ∃ singles : MeasurableSingletonClass X,
    let _ := singles
    ∃ (C : Rival X) (b : X→Bool) (H : Measure (RegularPath X)),
    IsProbabilityMeasure H ∧ hiddenLaw (rivalSkeleton C) (H.map Subtype.val) ∧
      eventTV target (H.map (readWindow b start W ∘ Subtype.val))≤ENNReal.ofReal ε ∧
      q=dissipation C}


theorem native_costs_upper (k c hc d W) (W0 : 0 ≤ W) :
    ∃ U : ℝ,0<U ∧ ∀ ε : ℝ,0<ε→ε≤1→
    ∃ q∈nativeCosts ((idealFilm k c hc).map (readWindow id d W)) d ε,q≤U/ε := by
  obtain ⟨F,K,fn,upper⟩ := physical_to_physical k c W hc W0
  let B := (Real.log 2*coeff k (s2 k c hc)+3*((25+3*(K:ℝ))*Real.log 2))*(2*F)
  let U := max 1 B
  refine ⟨U,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε ep et
  obtain ⟨J,_,G,nm,_,entr,_,H,hH,hidden,_,tv⟩ := upper ε ep et
  let N := 2^(4*J)
  let A := wordMachine k (s2 k c hc) J N (minMass_pos k) G (s2_cal k c hc)
  let _ : MeasurableSpace (Site A) := ⊤
  let _ : MeasurableSingletonClass (Site A) := ⟨fun _ => trivial⟩
  let C := wordRival k (s2 k c hc) J N (minMass_pos k) G (s2_cal k c hc)
    (by dsimp [N];positivity) nm
  let b : Site A→Bool := fun x=>x.1.1.1
  have law : hiddenLaw (rivalSkeleton C) (H.map Subtype.val) := by
    intro l p F
    refine (hidden nm l p F).trans ?_
    symm
    dsimp only [C,wordRival]
    exact array_frames A nm _ _ _ _ none l F
  refine ⟨dissipation C,⟨Site A,inferInstance,inferInstance,inferInstance,
    inferInstance,C,b,H,hH,law,tv d,rfl⟩,?_⟩
  have e : dissipation C=entropy A := rfl
  rw [e]
  apply entr.trans
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) ep.le

/-- The infimum of admissible physical-time dissipation for the same observed
fixed W-film is Θ(1/epsilon) in the native reciprocal finite rival class. -/
theorem native_uncapped_entropy_theta (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    let L := reach k v z
    let W := L+outerR k u v z c
    let P := (idealFilm k c hc).map (readWindow id (-L) W)
    ∃ a A εmax : ℝ,0<a ∧ 0<A ∧ 0<εmax ∧ ∀ ε : ℝ,0<ε→ε≤εmax→
      a/ε≤sInf (nativeCosts P (-L) ε) ∧ sInf (nativeCosts P (-L) ε)≤A/ε := by
  intro L W P
  have w0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨L0,R0,slack,_⟩ := design_geometry k hc hu hv hz (s:=Real.log 2/4) (by positivity)
    (by linarith only [w0])
  have W0 : 0≤W := (add_nonneg L0 R0.le).trans slack.le
  obtain ⟨U,U0,up⟩ := native_costs_upper k c hc (-L) W W0
  obtain ⟨η,η0,lower⟩ := original_uncapped_W_lower k c hc u v z hu hv hcut hz hshort
  let a := inverseNumerator k u v z c/2
  have a0 : 0<a := by
    have hc0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
    have hi0 : 0<hi c := by unfold hi;linarith only [hc0,w0]
    have sg := signal_pos k hu hv hz (c:=c)
    have g := perGuard_pos k hu hv hz (c:=c)
    dsimp only [a,inverseNumerator]
    positivity
  refine ⟨a,U,min 1 η,a0,U0,lt_min zero_lt_one η0,?_⟩
  intro ε ε0 εsmall
  have ε1 : ε≤1 := εsmall.trans (min_le_left _ _)
  have ε2 : ε≤η := εsmall.trans (min_le_right _ _)
  obtain ⟨q,hq,qu⟩ := up ε ε0 ε1
  let S := nativeCosts P (-L) ε
  have all (x : ℝ) (hx : x∈S) : a/ε≤x := by
    obtain ⟨X,F,dec,m,sing,C,b,H,p,l,tv,eq⟩ := hx
    let _ := F
    let _ := dec
    let _ := m
    let _ := sing
    let _ := p
    rw [eq]
    exact lower ε ε0 ε2 C b H l tv
  exact ⟨le_csInf ⟨q,hq⟩ all,(csInf_le ⟨a/ε,all⟩ hq).trans qu⟩

end
end U12B145

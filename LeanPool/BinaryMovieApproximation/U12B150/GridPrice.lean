/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B150.Quadratic

/-! Native fixed-W entropy necessity from the finite deterministic frames
alone, at the original design-dependent quadratic resolution. -/

@[expose] public section
namespace U12B150
noncomputable section


open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 U12B145 in
open scoped ENNReal NNReal in
theorem ideal_grid_measure (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (L : ℝ) {W h : ℝ} (W0 : 0 ≤
    W)
    (hh : 0 < h) :
    (((idealFilm k c hc).map (readWindow id (-L) W)).map (gridFromMovie hh W0)) =
      (idealFilm k c hc).map (gridPrefix ⌊W/h⌋₊ h L) := by
  rw [Measure.map_map (gridFromMovie_meas hh W0) (readWindow_meas ..)]
  rfl

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 U12B145 in
open scoped ENNReal NNReal in
theorem native_grid_measure {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (b : X → Bool) (P : Measure (RegularPath X)) (stat : ∀ d, P.map (timeShift d) = P)
    (L : ℝ) {W h : ℝ} (W0 : 0 ≤ W) (hh : 0 < h) :
    ((P.map (readWindow b (-L) W ∘ Subtype.val)).map (gridFromMovie hh W0))=
      (((P.map Subtype.val).map (nativeTape b h)).map (takeFrames ⌊W/h⌋₊)) := by
  classical
  let := Fintype.ofFinite X
  rw [translated_native P stat b (-L) W,
    Measure.map_map (gridFromMovie_meas hh W0) ((readWindow_meas ..).comp measurable_subtype_coe)]
  have E : gridFromMovie hh W0 ∘ (readWindow b 0 W ∘ (Subtype.val : RegularPath X→(ℝ→X)))=
      (takeFrames ⌊W/h⌋₊ ∘ nativeTape b h) ∘ Subtype.val := by
    funext f i
    change b (f.val ((i.val:ℝ)*h+0))=b (f.val ((i.val:ℝ)*h))
    rw [add_zero]
  rw [E,←Measure.map_map ((takeFrames_meas _).comp (nativeTape_meas b h)) measurable_subtype_coe,
    ←Measure.map_map (takeFrames_meas _) (nativeTape_meas b h)]

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 U12B145 in
open scoped ENNReal NNReal in
/-- One half of the inverse-cost numerator used for the sampled-grid bound. -/
def gridNumerator (k : ℕ) (u v z c : ℝ) : ℝ := inverseNumerator k u v z c/2

open Classical Set MeasureTheory A62U12.Ideal A62U12.Path A62U12.Family U12B136 U12B139 U12B145 in
open scoped ENNReal NNReal in
/-- Uniform inverse entropy estimate for exact quadratic grid-TV data;
no bound on the unobserved portions of the competitor movie. -/
theorem quadratic_native_price (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    let L := reach k v z
    let T := L+shortRight k u v z c
    let W := L+outerR k u v z c
    ∃ εmax : ℝ,0<εmax ∧ εmax≤1 ∧
    ∀ ε : ℝ,0<ε→ε≤εmax→
      let h := quadraticStep W T ε
      ∃ (W0 : 0≤W) (hh : 0<h),h≤min 1 u ∧
      ∀ {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        (C : Rival X) (b : X→Bool) (P : Measure (RegularPath X)) [IsProbabilityMeasure P],
      hiddenLaw (rivalSkeleton C) (P.map Subtype.val) →
      eventTV (((idealFilm k c hc).map (readWindow id (-L) W)).map (gridFromMovie hh W0))
        ((P.map (readWindow b (-L) W ∘ Subtype.val)).map (gridFromMovie hh W0))≤ENNReal.ofReal ε →
      (gridNumerator k u v z c/2)/ε≤dissipation C := by
  intro L T W
  let R := shortRight k u v z c
  let G := signal k u v z c
  let A := gridNumerator k u v z c
  let D := entropyLoss u
  let K := gridScale W T
  let w := Real.log 2
  have w0 : 0<w := Real.log_pos (by norm_num)
  have G0 : 0<G := signal_pos k hu hv hz
  have m0 := perGuard_pos k hu hv hz (c:=c)
  have c0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have B0 : 0<hi c := by unfold hi;linarith only [c0,w0]
  have A0 : 0<A := by dsimp [A,gridNumerator,inverseNumerator];positivity
  have D0 : 0<D := by dsimp [D,entropyLoss];positivity
  have ⟨L0,R0,slack,_⟩ := design_geometry k hc hu hv hz (s:=w/4) (by positivity)
    (by change w/4<w/2;linarith only [w0])
  have T0 : 0<T := add_pos_of_nonneg_of_pos L0 R0
  have K0 : 0<K := gridScale_pos T0.le slack
  let εmax : ℝ := min (1/4) (min (G*w/256) (min (G*hi c/128)
    (min (K*Real.sqrt (min 1 u)) (min (1/K) ((A/(2*D))^2)))))
  have pos : 0<εmax := by
    dsimp only [εmax]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (mul_pos K0 (Real.sqrt_pos.mpr (lt_min zero_lt_one hu)))
        (lt_min (one_div_pos.mpr K0) (sq_pos_of_pos (div_pos A0 (by positivity)))))))
  refine ⟨εmax,pos,(min_le_left _ _).trans (by norm_num),?_⟩
  intro ε ε0 εsm h
  have ⟨eq,ew,eb,eh,einv,eloss⟩ : ε≤1/4 ∧ ε≤G*w/256 ∧ ε≤G*hi c/128 ∧
      ε≤K*Real.sqrt (min 1 u) ∧ ε≤1/K ∧ ε≤(A/(2*D))^2 := by
    simpa only [εmax,le_min_iff] using εsm
  have ε1 : ε≤1 := eq.trans (by norm_num)
  have εHalf : ε<1/2 := eq.trans_lt (by norm_num)
  let s := 64*ε/G
  have s0 : 0<s := by unfold s;positivity
  have sw : s<Real.log 2/2 := by
    change 64*ε/G<w/2
    exact (div_lt_iff₀ G0).mpr (by nlinarith only [ew,mul_pos G0 w0])
  have sB : 2*s≤hi c := by
    change 2*(64*ε/G)≤hi c
    rw [←mul_div_assoc]
    exact (div_le_iff₀ G0).mpr (by nlinarith only [eb])
  obtain ⟨hh,hhlim,budget,_⟩ := quadratic_budget T0 slack hu ε0 eh
  have W0 : 0≤W := T0.le.trans slack.le
  refine ⟨W0,hh,hhlim,?_⟩
  intro X _ _ _ _ C b P prob pl tv
  have nx : Nonempty X := by
    by_contra no
    let _ : IsEmpty X := not_nonempty_iff.mp no
    simpa using C.norm
  obtain ⟨Q,_,_,st,uniq⟩ := rival_cadlag_law C (Classical.choice nx)
  have stat : ∀ d,P.map (timeShift d)=P := by rw [uniq P pl];exact st
  rw [ideal_grid_measure k c hc L W0 hh,native_grid_measure b P stat L W0 hh] at tv
  let _ : IsProbabilityMeasure (P.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr prob
  have contrast : 16*(ε+2*ε)≤G*s := by
    change _≤G*(64*ε/G)
    rw [show G*(64*ε/G)=64*ε by field_simp]
    linarith only [ε0]
  have bound := guarded_native_grid_price C b (P.map
    Subtype.val) pl k c hc u v z s hu hv hcut hz hshort
    s0 sw sB hh (hhlim.trans (min_le_left _ _)) ε0.le εHalf ε0.le contrast tv budget
  have term : (hi c)^2*perGuard k u v z c/(2*s)=A/ε := by
    unfold s A gridNumerator inverseNumerator
    change _=(hi c)^2*perGuard k u v z c*G/64/2/ε
    field_simp
  rw [term] at bound
  have ls := quadratic_log_absorb T0.le slack hu A0 ε0 ε1 einv eloss
  change (2/u)*(1+Real.log (1/h))+3≤(A/2)/ε at ls
  have e : A/ε=(A/2)/ε+(A/2)/ε := by ring
  change (A/2)/ε≤dissipation C
  linarith only [bound,ls,e]

end
end U12B150

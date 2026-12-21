/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.NativeJoin

/-! For the same actual stationary target, replacing the CP51
grid-index central cutoff by the physical epoch cutoff changes the
entire selected expectation by a vanishing L1 amount. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143 U12B176
open A62U12.Ideal (Epochs epochLaw)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem averaged_box_swap_limit (P : Measure Film) [IsProbabilityMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P) {a b : ℤ} (ab : a < b)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let T := (b:ℝ)-(a:ℝ)
    let Pn (n : ℕ) := P.map (sample (mesh n))
    let U (n : ℕ) := (Pn n).prod (epochLaw (T/mesh n).toNNReal)
    Tendsto (fun n=>∫ p,|fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p-
      boxedGrid (mesh n) T (-(a:ℝ)) (1-(a:ℝ)) (boxRanksN n a b) l r G p| ∂U n)
      atTop (𝓝 0) := by
  dsimp only
  let T := (b:ℝ)-(a:ℝ)
  have T0 : 0<T := sub_pos.mpr (by exact_mod_cast ab)
  let N (n : ℕ) := P.map (sample (mesh n))
  let rr := ∫ f,trueCount f ∂P
  let R := 2*(|rr|+1)
  have R0 : 0<R := by dsimp [R];positivity
  let _ (n : ℕ) : IsProbabilityMeasure (N n) :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr inferInstance
  have E : ∀ᶠ n in atTop,2*(N n).real ingress/mesh n≤R := by
    have u := (native_dyadic_intensity P st finite).eventually (Iio_mem_nhds
      (show rr < |rr|+1 by linarith [le_abs_self rr]))
    filter_upwards [u] with n q
    change (N n).real ingress/mesh n< |rr|+1 at q
    rw [mul_div_assoc]
    dsimp [R]
    linarith only [q]
  rw [Metric.tendsto_nhds]
  intro ε ep
  let δ := ε/(12*(R+1))
  have dp : 0<δ := by dsimp [δ];positivity
  let v (n : ℕ) := 6*δ+3*mesh n+T*(T*mesh n/δ^2)+2*Real.sqrt (T*mesh n)
  have vl : Tendsto v atTop (𝓝 (6*δ)) := by
    have root : Tendsto (fun n=>Real.sqrt (T*mesh n)) atTop (𝓝 0) := by
      have f := (mesh_lim.const_mul T)
      have m := (Real.continuous_sqrt.continuousAt (x:=T*0)).tendsto.comp f
      simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using m
    have a := (((tendsto_const_nhds (x:=6*δ)).add (mesh_lim.const_mul 3)).add
        (((mesh_lim.const_mul T).div_const (δ^2)).const_mul T)).add (root.const_mul 2)
    simpa only [v,mul_zero,zero_div,add_zero] using a
  have six : 6*δ<ε/R := by
    dsimp only [δ]
    apply (lt_div_iff₀ R0).mpr
    field_simp [show R+1≠0 by positivity]
    nlinarith
  filter_upwards [E,vl.eventually (Iio_mem_nhds six)] with n rB ev
  let hh := mesh n
  let U := (N n).prod (epochLaw (T/hh).toNNReal)
  let F := fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G
  let B := boxedGrid hh T (-(a:ℝ)) (1-(a:ℝ)) (boxRanksN n a b) l r G
  let Err := ∫ p,|F p-B p| ∂U
  have enn : 0≤Err := integral_nonneg (fun _=>abs_nonneg _)
  change dist Err 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg enn]
  have bnd : Err≤(2*(N n).real ingress/hh)*v n :=
    actual_swap_mean_bound (N n) (grid_stationary_of_line P st _) T0 (mesh_pos n) dp _ _
      (boxRanksN_time n ab.le) l r mG
  have vn : 0≤v n := by dsimp [v];positivity [mesh_pos n]
  have b := (mul_le_mul_of_nonneg_right rB vn)
  have rz : R*v n<ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ R0).mp ev
  exact bnd.trans_lt (b.trans_lt rz)

open scoped Classical in
theorem box_mean_in_grid (P : Measure Film)
    (st : lineStationary P) (n : ℕ) {a b : ℤ} (ab : a ≤ b)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let T := (b:ℝ)-(a:ℝ)
    let ν := epochLaw (T/mesh n).toNNReal
    ∫ p,boxedGrid (mesh n) T (-(a:ℝ)) (1-(a:ℝ)) (boxRanksN n a b) l r G p
        ∂(P.map (sample (mesh n))).prod ν =
      ∫ p,realizedMarks n a b l r G p ∂P.prod ν := by
  dsimp only
  let ν := epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal
  let J (p : Film×Epochs) := (shiftedTape n a p.1,p.2)
  let B := boxedGrid (mesh n) ((b:ℝ)-(a:ℝ)) (-(a:ℝ)) (1-(a:ℝ)) (boxRanksN n a b) l r G
  have law : (P.prod ν).map J=(P.map (sample (mesh n))).prod ν := by
    have e := Measure.map_prod_map P ν (shiftedTape_measurable n a) (measurable_id (α:=Epochs))
    rw [Measure.map_id,shiftedTapeLaw P st n a] at e
    exact e.symm
  have jm : Measurable J := ((shiftedTape_measurable n a).comp measurable_fst).prodMk measurable_snd
  change ∫ p,B p ∂(P.map (sample (mesh n))).prod ν=_
  rw [←law,integral_map jm.aemeasurable
    (boxedGrid_measurable _ _ _ _ _ _ _ mG).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (boxedGrid_is_CP51 n ab l r G))

open scoped Classical in
/-- Original physically timed finite-box marked expectation on the
literal full observed epoch stream. The source is the stationary
target; no independent arrival-gap representation has been invoked. -/
theorem native_timed_target_expectation (P : Measure Film) [IsProbabilityMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P) {a b : ℤ} (ab : a < b)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (boundary : ∀ᵐ f ∂P, ∀ i ∈ physicalCenters a b l r f,
      blockDurations (physicalBlock a b l r i f) ∉ frontier G) :
    let T := (b:ℝ)-(a:ℝ)
    Tendsto (fun n=>∫ p,fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p
      ∂(P.map (sample (mesh n))).prod (epochLaw (T/mesh n).toNNReal))
      atTop (𝓝 (∫ f,nativeMarks a b l r G f ∂P)) := by
  dsimp only
  let T := (b:ℝ)-(a:ℝ)
  have T0 : 0<T := sub_pos.mpr (by exact_mod_cast ab)
  let N (n : ℕ) := P.map (sample (mesh n))
  let U (n : ℕ) := (N n).prod (epochLaw (T/mesh n).toNNReal)
  let F := fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G
  let B (n : ℕ) := boxedGrid (mesh n) T (-(a:ℝ)) (1-(a:ℝ)) (boxRanksN n a b) l r G
  let E (n : ℕ) := ∫ p,|F p-B n p| ∂U n
  let M := ∫ f,nativeMarks a b l r G f ∂P
  let _ (n : ℕ) : IsProbabilityMeasure (N n) :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr inferInstance
  have lim : Tendsto (fun n=>∫ p,B n p ∂U n) atTop (𝓝 M) := by
    have H := actual_product_mark_expectation P st finite ab l r mG boundary
    apply H.congr
    intro n
    exact (box_mean_in_grid P st n ab.le l r mG).symm
  have swap := averaged_box_swap_limit P st finite ab l r mG
  have bound (n : ℕ) : |(∫ p,F p ∂U n)-(∫ p,B n p ∂U n)|≤E n := by
    rw [←integral_sub (fullTimed_integrable (N n) T0 (mesh_pos n) _ _ l r mG)
      (boxedGrid_integrable (N n) T0 (mesh_pos n) _ _ _ l r mG)]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=U n) (fun p=>F p-B n p))
  have sw : Tendsto (fun n=>(∫ p,F p ∂U n)-(∫ p,B n p ∂U n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ d0
    filter_upwards [swap.eventually (Iio_mem_nhds d0)] with n q
    rw [Real.dist_eq,sub_zero]
    exact (bound n).trans_lt q
  have all := sw.add lim
  simpa only [sub_add_cancel,zero_add] using all

open scoped Classical in
/-- Actual physically timed target transfer with the original positive
crossing-price normalizer and then full deterministic-box exhaustion. -/
theorem native_timed_exhausted_normalization (P : Measure Film) [IsProbabilityMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P) (r0 : 0 < ∫ f, trueCount f ∂P)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (zero : (∫ f, fullNativeMarks l r (frontier G) f ∂P) = 0) :
    let rate := ∫ f,trueCount f ∂P
    let rg (n : ℕ) := (P.map (sample (mesh n))).real ingress/mesh n
    (∀ m : ℕ,
      let a := boxLo m
      let b := boxHi m
      let T := (b:ℝ)-(a:ℝ)
      Tendsto (fun n=>(∫ p,fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p
          ∂(P.map (sample (mesh n))).prod (epochLaw (T/mesh n).toNNReal))/rg n) atTop
        (𝓝 ((∫ f,nativeMarks a b l r G f ∂P)/rate))) ∧
    Tendsto (fun m=>(∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P)/rate) atTop
      (𝓝 ((∫ f,fullNativeMarks l r G f ∂P)/rate)) := by
  dsimp only
  constructor
  · intro m
    have ab : boxLo m<boxHi m := by unfold boxLo boxHi;omega
    exact (native_timed_target_expectation P st finite ab l r mG
      (boundary_zero_gives_local P finite l r G zero m)).div (native_dyadic_intensity P st
        finite) r0.ne'
  · exact (physical_expectation_exhaustion P finite l r mG).div_const _

end
end U12B213

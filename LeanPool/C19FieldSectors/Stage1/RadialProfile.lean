/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage1.OrbitTools
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Radial Profile -/

@[expose] public section

/- Source: LeanEinstein.FlatClockRunningBody -/
namespace LeanEinstein.FlatClock.RunningBody
noncomputable section
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance BigOperators Filter Topology Set
open V37EightSiteScreening (matter)

/-- A representative member of the already proved uniform running family.
10 is an initial χ magnitude in the open populated band, not an action coefficient. -/
def bath := 19^2 * HandoffTests.populationSq (10/19)
/-- Onsite restoring response written in terms of displacement from the populated reference. -/
def restore (u : ℝ) := -(bath + 3*((10-u)^2-361)^5/19^8)*(10-u)

theorem restore_zero : restore 0=0 := by norm_num [restore,bath,HandoffTests.populationSq]

/-- The uniform load cancels the constant well force; the susceptibility
at a strictly populated resting magnitude is positive. -/
theorem linear_mass (x : ℝ) :
    HasDerivAt (fun u : ℝ =>
      -(19^2*HandoffTests.populationSq (x/19)+3*((x-u)^2-361)^5/19^8)*(x-u))
      (30*x^2*(1-(x/19)^2)^4) 0 := by
  have hu := (hasDerivAt_id (0:ℝ)).const_sub x
  have h := ((((((hu.pow 2).sub_const 361).pow 5).const_mul 3).div_const (19^8)).const_add
    (19^2*HandoffTests.populationSq (x/19))).neg.mul hu
  convert h using 1
  · rfl
  · simp [HandoffTests.populationSq]; ring

private theorem local_stiffness : ∃ δ ∈ Ioc (0:ℝ) 1,
    MonotoneOn (fun u => restore u - 80*u) (Icc 0 δ) := by
  have smooth : ContDiff ℝ 1 restore := by unfold restore; fun_prop
  have h0 : 80 < deriv restore 0 := by
    rw [show deriv restore 0 = _ from (linear_mass 10).deriv]; norm_num
  have ev := (smooth.continuous_deriv (by decide)).continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨s,hs,ball⟩ := Metric.eventually_nhds_iff.mp ev
  let δ := min (s/2) 1
  have hd : 0<δ := lt_min (by positivity) zero_lt_one
  refine ⟨δ,⟨hd,min_le_right _ _⟩,?_⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold restore; fun_prop)
    (by unfold restore; fun_prop)
  intro u hu
  have ui := interior_subset hu
  have inside : dist u 0 < s := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ui.1]
    linarith [ui.2,min_le_left (s/2) (1:ℝ)]
  have der := ((smooth.differentiable (by decide) u).hasDerivAt.sub
    ((hasDerivAt_id u).const_mul 80)).deriv
  change 0 ≤ deriv (fun u => restore u-80*u) u
  change deriv (fun x => restore x - 80*x) u = _ at der
  rw [der]; linarith [ball inside]

/-- A spatial envelope for a comparison inequality, never a prepared χ profile. -/
def W (i : Site) := (16/(16+latticeRadius i))^2
private theorem wb (i : Site) : 0 < W i ∧ W i ≤ 1 := by
  have h := lattice_radius_nonnegative i
  have l : 16/(16+latticeRadius i) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  exact ⟨by unfold W; positivity, pow_le_one₀ (by positivity) l⟩
private theorem short (i : Site) (h : ∀ a, |(i a : ℝ)| ≤ 1) : latticeRadius i ≤ 2 := by
  have k : (latticeRadius i)^2=(i 0:ℝ)^2+(i 1:ℝ)^2+(i 2:ℝ)^2 := by
    simp [latticeRadius,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,add_assoc]
  have f (j) := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  simp only [sq_abs,one_pow] at f
  nlinarith [f 0,f 1,f 2]
private theorem bounds (N : ℝ) (hn : 0 ≤ N) (i : Site) :
    (∀ e, W (infiniteGeometry.neighbor i e) ≤ 2*W i) ∧
    0≤matter N i ∧ matter N i ≤ 2*N*W i ∧ matter N i ≤ N := by
  have ri := lattice_radius_nonnegative i
  constructor
  · intro e
    let j := infiniteGeometry.neighbor i e
    have coord : ∀ (a : Fin 3) (d : C19Neighbor), |c19Coord a d|≤1 := by decide
    have rd := short (fun a => c19Coord a e) (fun a => by exact_mod_cast coord a e)
    have dist := (abs_le.mp (probe_bond_radius_variation i (fun a => c19Coord a e))).1
    change -latticeRadius _ ≤ latticeRadius j-latticeRadius i at dist
    have rj := lattice_radius_nonnegative j
    have frac : 16/(16+latticeRadius j) ≤ (9/8:ℝ)*(16/(16+latticeRadius i)) := by
      field_simp; linarith
    have p := pow_le_pow_left₀ (by positivity) frac 2
    rw [mul_pow] at p
    change (16/(16+latticeRadius j))^2 ≤ 2*(16/(16+latticeRadius i))^2
    nlinarith [sq_nonneg (16/(16+latticeRadius i))]
  · unfold matter; split_ifs with hi
    · have r := short i fun j => by rcases (mem_exterior_unit_core _).mp hi j with hj|hj <;>
        simp [hj]
      have f : (8/9:ℝ) ≤ 16/(16+latticeRadius i) := (le_div_iff₀ (by positivity)).2 (by linarith)
      have w : 1 ≤ 2*W i := by unfold W; nlinarith [pow_le_pow_left₀ (by norm_num) f 2]
      exact ⟨hn,by nlinarith [mul_le_mul_of_nonneg_left w hn],le_rfl⟩
    · exact ⟨le_rfl,by positivity [(wb i).1],hn⟩

private theorem sum_weights : (∑ e : C19Neighbor, 2*c19Weight e)=48 := by
  norm_num [c19Weight, LeanDirac.c19Weight, Fin.sum_univ_succ]

/-- Solve the nonlinear increment about the fixed bath on the infinite
lattice. Only the eight positive excess populations are prescribed. -/
theorem profile : ∃ δ ∈ Ioc (0:ℝ) 1, ∀ N, 0 < N → N ≤ δ →
    ∃ u : Site → ℝ, (∀ i, 0≤u i ∧ u i≤N*W i) ∧
      ∀ i, load 19 (fun j => bath+matter N j) (fun j => 10-u j) i=0 := by
  classical
  obtain ⟨δ,hd,mono⟩ := local_stiffness
  refine ⟨δ,hd,?_⟩
  intro N hn hN
  let cap := fun i => N*W i
  have cap0 (i) : 0 ≤ cap i := by dsimp [cap]; positivity [(wb i).1]
  have capδ (i) : cap i ≤ δ := (mul_le_of_le_one_right hn.le (wb i).2).trans hN
  let (i : Site) : Fact ((0:ℝ)≤cap i) := ⟨cap0 i⟩
  let Box := (i : Site) → Icc (0:ℝ) (cap i)
  let F := fun i v => (48+matter N i)*v+restore v
  have inc (i) : StrictMonoOn (F i) (Icc 0 (cap i)) := by
    intro a ha b hb hab
    have m := mono ⟨ha.1,ha.2.trans (capδ i)⟩ ⟨hb.1,hb.2.trans (capδ i)⟩ hab.le
    dsimp [F]
    nlinarith only [m,hab,mul_le_mul_of_nonneg_left hab.le (bounds N hn.le i).2.1]
  let rhs := fun (v : Box) i => (∑ e : C19Neighbor, 2*c19Weight e*(v (infiniteGeometry.neighbor
    i e):ℝ)) + 10*matter N i
  have inv (v : Box) (i : Site) : ∃ z : Icc (0:ℝ) (cap i), F i z = rhs v i := by
    have ⟨near,nonneg,bound,_⟩ := bounds N hn.le i
    have low : 0≤rhs v i := add_nonneg (Finset.sum_nonneg fun e _ =>
      mul_nonneg (by positivity [c19_weight_positive e]) (v _).property.1) (by positivity)
    have sumBound : (∑ e : C19Neighbor, 2*c19Weight e*(v (infiniteGeometry.neighbor i e):ℝ)) ≤
        48*(2*cap i) := by
      rw [←sum_weights,Finset.sum_mul]
      apply Finset.sum_le_sum; intro e _
      apply mul_le_mul_of_nonneg_left _ (by positivity [c19_weight_positive e])
      exact (v _).property.2.trans (by
        dsimp [cap]
        nlinarith [mul_le_mul_of_nonneg_left (near e) hn.le])
    have m := mono (show (0:ℝ)∈Icc 0 δ from ⟨le_rfl,hd.1.le⟩) ⟨cap0 i,capδ i⟩ (cap0 i)
    simp only [restore_zero,mul_zero,sub_zero] at m
    have range : rhs v i ∈ Icc (F i 0) (F i (cap i)) := by
      refine ⟨by simpa [F,restore_zero] using low,?_⟩
      change _+10*matter N i ≤ (48+matter N i)*cap i+restore (cap i)
      have b : matter N i≤2*cap i := by dsimp [cap]; linarith
      nlinarith only [sumBound,b,m,mul_nonneg nonneg (cap0 i),cap0 i]
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (cap0 i) (show ContinuousOn (F i) _ by
      dsimp [F,restore]; fun_prop) range
    exact ⟨⟨z,hz⟩,eq⟩
  let T : Box →o Box := {
    toFun := fun v i => (inv v i).choose
    monotone' := by
      intro v w le i
      apply le_of_not_gt; intro h
      have lt := inc i (inv w i).choose.property (inv v i).choose.property h
      rw [(inv w i).choose_spec,(inv v i).choose_spec] at lt
      apply lt.not_ge
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (show (v _:ℝ) ≤ (w _:ℝ) from le _)
        (by positivity [c19_weight_positive e]) }
  let u := fun i => (T.lfp i : ℝ)
  refine ⟨u,fun i => (T.lfp i).property,?_⟩
  intro i
  have eq := (inv T.lfp i).choose_spec
  have fixed : (inv T.lfp i).choose = T.lfp i := congrFun T.map_lfp i
  rw [fixed] at eq
  change (48+matter N i)*u i + restore (u i) = (∑ e, 2*c19Weight e*u (infiniteGeometry.neighbor
    i e))+10*matter N i at eq
  have lap : 12*L (fun j => 10-u j) i = (∑ e, 2*c19Weight e*u (infiniteGeometry.neighbor i
    e))-48*u i := by
    unfold L radialLaplacian normalizedWeight
    rw [Finset.mul_sum,←sum_weights,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; ring
  unfold load; rw [lap]; unfold restore at eq
  linear_combination -eq

/-- A smooth local readout of a screened profile has no inverse-radius
coefficient, including at sites where the displacement vanishes exactly. -/
private theorem smooth_tail {u : Site → ℝ} {N : ℝ}
    (box : ∀ i, 0 ≤ u i ∧ u i ≤ N * W i) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 10) :
    Tendsto (fun i => latticeRadius i*(f (10-u i)-f 10)) cofinite (𝓝 0) := by
  have inv : Tendsto (fun i => (16+latticeRadius i)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left cofinite 16 lattice_radius_tendsto)
  have w0 : Tendsto (fun i => N*W i) cofinite (𝓝 0) := by
    simpa [W,div_eq_mul_inv,mul_pow,←mul_assoc] using ((inv.pow 2).const_mul (N*16^2))
  have u0 := squeeze_zero (fun i => (box i).1) (fun i => (box i).2) w0
  have weighted : Tendsto (fun i => latticeRadius i*u i) cofinite (𝓝 0) := by
    apply squeeze_zero (fun i => mul_nonneg (lattice_radius_nonnegative i) (box i).1)
      (g := fun i => (N*16^2)*(16+latticeRadius i)⁻¹)
    · intro i
      calc _ ≤ (16+latticeRadius i)*(N*W i) := mul_le_mul (by linarith) (box i).2
                  (box i).1 (by positivity [lattice_radius_nonnegative i])
           _ = _ := by
             unfold W
             field_simp [show 16+latticeRadius i≠0 by positivity [lattice_radius_nonnegative i]]
    · simpa using inv.const_mul (N*16^2)
  have cf : Tendsto (fun i => 10-u i) cofinite (𝓝 10) := by simpa using u0.const_sub 10
  have quot := hf.hasDerivAt.continuousAt_div.tendsto.comp cf
  have prod := weighted.neg.mul quot
  simp only [neg_zero,zero_mul] at prod
  apply prod.congr
  intro i
  change -(latticeRadius i*u i)*Function.update (fun x : ℝ => (f x-f 10)/(x-10)) 10 (deriv f 10)
    (10-u i) = _
  by_cases hz : u i=0
  · simp [hz]
  · rw [Function.update_of_ne (by intro eq; apply hz; linarith : 10-u i ≠ 10)]
    rw [show 10-u i-10 = -(u i) by ring]
    field_simp [hz]

private theorem bath_range : 0 < bath ∧ bath < 1000 := by norm_num [bath,HandoffTests.populationSq]

/-- One native weak body at fixed ambient density, with its screened clock tail. -/
theorem fixed_bath_body :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ N, 0<N → N≤δ →
    ∃ r : Site → ℝ,
      let ρ := fun i => bath+matter N i
      let q := rotatingLayers (1/19) 0 r ρ
      (∀ n, EulerStepForSitePotential (incident 19) 1 (1/19) (q n) (q (n+1)) (q (n+2))) ∧
      (∀ n i, density ((q n).psi i)=ρ i ∧ V37CycleClockLoad.clock (q n) i=r i/19) ∧
      (∀ i ∈ exteriorUnitCore, r i < 10) ∧
      Tendsto r cofinite (𝓝 10) ∧
      Tendsto (fun i => latticeRadius i*(1-r i/10)) cofinite (𝓝 0) := by
  obtain ⟨δ,hδ,solve⟩ := profile
  refine ⟨δ,hδ,?_⟩
  intro N hn hN
  obtain ⟨u,box,row⟩ := solve N hn hN
  let r := fun i => 10-u i
  let ρ := fun i => bath+matter N i
  have bound i : 9 ≤ r i ∧ r i ≤ 10 := by
    dsimp [r]; have hi := (box i).2.trans (mul_le_of_le_one_right hn.le (wb i).2)
    constructor <;> linarith [(box i).1,hδ.2]
  have occ i : 0≤ρ i := add_nonneg bath_range.1.le (bounds N hn.le i).2.1
  have band i : 0≤V2.centeredPhaseRateSq (1/19) (r i^2+ρ i) := by
    unfold V2.centeredPhaseRateSq
    apply mul_nonneg (by positivity [occ i])
    have r2 := sq_le_sq' (by linarith [(bound i).1] : -10≤r i) (bound i).2
    have m := (bounds N hn.le i).2.2.2
    dsimp [ρ]; linarith [bath_range.2,hδ.2]
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · intro n
    apply (flat_rotating_step_iff 19 _ 0 (by norm_num) r ρ occ (by norm_num
      [V2.centeredPhaseRateSq]) band n).2
    intro i
    simpa only [load,L,ρ,r,sub_zero,add_comm (bath+matter N i)] using row i
  · intro n i
    obtain ⟨p,c,_⟩ := orbit_readings (h := 1/19) (by norm_num) r ρ occ band n i
    refine ⟨p,?_⟩
    unfold V37CycleClockLoad.clock V37CycleClockLoad.y
    rw [c]
    have z : density (c3ScaleReal (r i) haloDirection)=r i^2 := by
      simp [density,haloDirection,LeanDirac.c3ScaleReal,basis,Fin.sum_univ_three,
        Complex.normSq_apply]
      ring
    rw [z,Real.sqrt_sq (by linarith [(bound i).1])]; rfl
  · intro i hi
    apply lt_of_le_of_ne (bound i).2
    intro same
    have nonneg : 0 ≤ L r i := Finset.sum_nonneg fun e _ =>
      mul_nonneg (div_nonneg (c19_weight_positive _).le (by norm_num))
        (by rw [same]; linarith [(bound (infiniteGeometry.neighbor i e)).2])
    have eq : load 19 ρ r i=0 := row i
    unfold load at eq; rw [same] at eq
    simp [ρ,matter,hi,bath,HandoffTests.populationSq] at eq
    norm_num at eq
    linarith
  · have inv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left cofinite 16
      lattice_radius_tendsto)
    have w0 : Tendsto (fun i => N*W i) cofinite (𝓝 0) := by
      simpa [W,div_eq_mul_inv,mul_pow,←mul_assoc] using ((inv.pow 2).const_mul (N*16^2))
    have lim : Tendsto u cofinite (𝓝 0) := squeeze_zero (fun i => (box i).1) (fun i => (box i).2) w0
    simpa [r] using lim.const_sub 10
  · simpa [r,←mul_neg] using (smooth_tail box (f:=fun x : ℝ => x/10) (by fun_prop)).neg

end
end LeanEinstein.FlatClock.RunningBody

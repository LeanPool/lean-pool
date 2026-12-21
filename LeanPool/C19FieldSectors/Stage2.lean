/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage1

/-! # Stage2 -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- Radius of the rotating reference, fixed before measuring the source response. -/
scoped notation "χref" => (7565233 / 500000 : ℝ)

/-- Radial force per unit amplitude, directly from the released sixth-power well. -/
def w (y : ℝ) := 3*(y-19^2)^5/19^8
/-- Derivative of the radial load polynomial at the squared reference magnitude. -/
def slope : ℝ := 15*(χref^2-19^2 : ℝ)^4/19^8
/-- Uniform population used for the rotating Stage 2 reference. -/
def bath : ℝ := (slope*χref^2-w (χref^2))/(3/2*(1-slope))
/-- Sum of the reference population and the radial load at the reference magnitude. -/
def K := bath + w (χref^2)
/-- Reference squared magnitude plus three halves of the reference population. -/
def D := (χref:ℝ)^2 + 3*bath/2

theorem cancellation : slope*D = K+bath/2 := by norm_num [slope,D,K,bath,w]
theorem background_interior : 0 < bath ∧ 0 < D ∧
    0 < V2.centeredPhaseRateSq (1/19) K ∧
    0 < V2.centeredPhaseRateSq (1/19) (χref^2+bath) := by
  norm_num [bath,D,K,slope,w,V2.centeredPhaseRateSq]

/-- Local χ magnitude obtained by subtracting the scaled profile from its reference value. -/
def radius (s x : ℝ) := χref-s*x
/-- Population that balances the radial load for the specified profile and Laplacian. -/
def population (s x lap : ℝ) := K-w ((radius s x)^2)+12*s*lap/radius s x
/-- Local energy of the rotating family as a function of squared χ magnitude and population. -/
def bulk (y p : ℝ) := (y-19^2)^6/(4*19^8) + y*p + 3*p^2/4 + K*y/2

private theorem radius_laplacian (s : ℝ) (u : FlatClock.Site → ℝ) (i : FlatClock.Site) :
    FlatClock.L (fun j => radius s (u j)) i = -s * FlatClock.L u i := by
  unfold FlatClock.L radialLaplacian
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by unfold radius; ring

/-- The free radial Euler row determines the required population uniquely, site by site. -/
theorem population_iff (s : ℝ) (u p : FlatClock.Site → ℝ) (i : FlatClock.Site)
    (hr : 0 < radius s (u i)) :
    (12*FlatClock.L (fun j => radius s (u j)) i +
      (w ((radius s (u i))^2)+p i-K)*radius s (u i)=0) ↔
    p i = population s (u i) (FlatClock.L u i) := by
  rw [radius_laplacian]
  unfold population
  constructor
  · intro h
    field_simp [hr.ne']
    linarith only [h]
  · intro h
    rw [h]
    field_simp [hr.ne']
    ring

theorem free_family (u : FlatClock.Site → ℝ) (s : ℝ)
    (hr : ∀ i, 0 < radius s (u i))
    (hp : ∀ i, 0 < population s (u i) (FlatClock.L u i))
    (hb : ∀ i, 0 ≤ V2.centeredPhaseRateSq (1 / 19)
      ((radius s (u i)) ^ 2 + population s (u i) (FlatClock.L u i))) :
    Stage1.FreelyEvolves (1/19) (rotatingLayers (1/19) K
      (fun i => radius s (u i)) (fun i => population s (u i) (FlatClock.L u i))) := by
  intro n
  have same : FlatClock.incident 19 = Stage1.incidentPotential infiniteGeometry :=
    funext fun q => funext fun i => funext fun p => funext fun c => Stage1.incident_is_native q
      i p c
  rw [← same]
  apply (FlatClock.flat_rotating_step_iff _ _ _ (by norm_num) _ _ (fun i => (hp i).le)
    background_interior.2.2.1.le hb n).2
  intro i
  change 12 * FlatClock.L (fun j => radius s (u j)) i +
    (w ((radius s (u i))^2)+population s (u i) (FlatClock.L u i)-K)*radius s (u i)=0
  exact (population_iff s u (fun j => population s (u j) (FlatClock.L u j)) i (hr i)).2 rfl

theorem bulk_first_variation (x lap : ℝ) :
    HasDerivAt (fun s => bulk ((radius s x)^2) (population s x lap)) (12*D*lap/χref) 0 := by
  have dr : HasDerivAt (fun s : ℝ => χref-s*x) (0-1*x) 0 :=
    (hasDerivAt_const 0 (χref:ℝ)).sub ((hasDerivAt_id' 0).mul_const x)
  have dy := dr.pow 2
  have dw := (((dy.sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  have dp := ((hasDerivAt_const 0 K).sub dw).add
    ((((hasDerivAt_id' (0:ℝ)).const_mul 12).mul_const lap).div dr (by norm_num))
  have E := (((((dy.sub_const (19^2)).pow 6).div_const (4*19^8)).add (dy.mul dp)).add
    (((dp.pow 2).const_mul 3).div_const 4)).add ((dy.const_mul K).div_const 2)
  convert E using 1
  · funext s
    rfl
  · norm_num [K,D,bath,slope,w]
    ring

/-- Two-layer energy at one site including its kinetic, onsite and bond contributions. -/
def nativeEnergy (q next : State FlatClock.Site) (i : FlatClock.Site) :=
  (density (difference (q.psi i) (next.psi i)) + density (difference (q.chi i) (next.chi i))) /
    (2*(1/19:ℝ)^2) + Stage1.onsite (q.psi i) (q.chi i) +
    ∑ d : C19Neighbor, Stage1.bond d (q.psi i) (q.chi i)
      (q.psi (infiniteGeometry.neighbor i d)) (q.chi (infiniteGeometry.neighbor i d))

private theorem ray_norm : density haloDirection = 1 := by simp [density,haloDirection,basis]

private theorem scaled_ray_norm (z : ℂ) (x : ℝ) :
    density (c3ScaleComplex z (c3ScaleReal x haloDirection)) = Complex.normSq z * x^2 := by
  have he : c3ScaleComplex z (c3ScaleReal x haloDirection) =
      c3ScaleComplex (z*(x:ℂ)) haloDirection := by
    funext j
    simp [c3ScaleComplex,LeanDirac.c3ScaleReal,mul_assoc]
  rw [he,density_aligned_complex_scale _ _ ray_norm,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem orbit_readout_at_rate (rate : ℝ) (ok : 0 ≤ V2.centeredPhaseRateSq (1 / 19) rate)
    (r p : FlatClock.Site → ℝ) (pos : ∀ i, 0 < r i) (occ : ∀ i, 0 ≤ p i)
    (band : ∀ i, 0 ≤ V2.centeredPhaseRateSq (1 / 19) (r i ^ 2 + p i)) (n : ℕ) (i : FlatClock.Site) :
    let q := rotatingLayers (1/19) rate r p
    V37CycleClockLoad.clock (q n) i = r i / 19 ∧
    nativeEnergy (q n) (q (n+1)) i = (bulk (r i^2) (p i)+(rate-K)*r i^2/2) +
      ∑ d : C19Neighbor, c19Weight d/2*(r (infiniteGeometry.neighbor i d)-r i)^2 := by
  intro q
  let z := fun m => V2.clockAmplitude 1 (1/19) rate m
  have zn m : Complex.normSq (z m)=1 := infinite_clock_density _ _ _ _ (by norm_num) ok
  have cd j : density ((q n).chi j) = r j^2 := (scaled_ray_norm (z n) (r j)).trans (by rw [zn,
    one_mul])
  have pd j : density ((q n).psi j) = p j :=
    (density_aligned_complex_scale _ _ ray_norm).trans (infinite_clock_density _ _ _ _ (occ j)
      (band j))
  have area j : wedge ((q n).chi j) ((q n).psi j)=c3Zero := by
    funext k
    fin_cases k <;> simp [q,rotatingLayers,c3ScaleComplex,LeanDirac.c3ScaleReal,
      haloDirection,basis,wedge,LeanDirac.c3Zero]
  have zd : Complex.normSq (z (n+1)-z n) = (1/19:ℝ)^2*rate := by
    have t := clock_endpoint_density 1 (1/19) rate n (by norm_num) ok haloDirection ray_norm
    have he : difference (c3ScaleComplex (z n) haloDirection) (c3ScaleComplex (z (n+1))
      haloDirection) =
        c3ScaleComplex (z (n+1)-z n) haloDirection := by funext j; simp [difference,
          c3ScaleComplex,sub_mul]
    change density (difference (c3ScaleComplex (z n) _) (c3ScaleComplex (z (n+1)) _)) = _ at t
    simpa [he,density_aligned_complex_scale _ _ ray_norm] using t
  have kt : difference ((q n).chi i) ((q (n+1)).chi i) =
      c3ScaleComplex (z (n+1)-z n) (c3ScaleReal (r i) haloDirection) := by
    funext j; simp [q,z,rotatingLayers,difference,c3ScaleComplex,sub_mul]
  have kb j : difference ((q n).chi i) ((q n).chi j) =
      c3ScaleComplex (z n) (c3ScaleReal (r j-r i) haloDirection) := by
    funext a
    simp [q,z,rotatingLayers,difference,c3ScaleComplex,LeanDirac.c3ScaleReal,sub_mul,mul_sub]
  constructor
  · change Real.sqrt (density ((q n).chi i))/19 = _
    rw [cd,Real.sqrt_sq (pos i).le]
  · have kp := clock_endpoint_density (p i) (1/19) (r i^2+p i) n (occ i) (band i) haloDirection
      ray_norm
    change density (difference ((q n).psi i) ((q (n+1)).psi i)) = _ at kp
    unfold nativeEnergy Stage1.onsite
    rw [kp,kt,scaled_ray_norm,zd,cd,pd]
    congr 1
    · unfold bulk V37Substrate.radialWell V37Substrate.chi0
      ring
    · apply Finset.sum_congr rfl
      intro d _
      simp only [Stage1.bond,area,kb,scaled_ray_norm,zn,one_mul]
      simp [difference,LeanDirac.c3Zero,density]

theorem orbit_readout (r p : FlatClock.Site → ℝ) (pos : ∀ i, 0 < r i) (occ : ∀ i, 0 ≤ p i)
    (band : ∀ i, 0 ≤ V2.centeredPhaseRateSq (1 / 19) (r i ^ 2 + p i)) (n : ℕ) (i : FlatClock.Site) :
    let q := rotatingLayers (1/19) K r p
    V37CycleClockLoad.clock (q n) i = r i / 19 ∧
    nativeEnergy (q n) (q (n+1)) i = bulk (r i^2) (p i) +
      ∑ d : C19Neighbor, c19Weight d/2*(r (infiniteGeometry.neighbor i d)-r i)^2 := by
  simpa using orbit_readout_at_rate K background_interior.2.2.1.le r p pos occ band n i

theorem full_first_variation (u : FlatClock.Site → ℝ) (i : FlatClock.Site) :
    HasDerivAt (fun s => bulk ((radius s (u i))^2) (population s (u i) (FlatClock.L u i)) +
      ∑ d : C19Neighbor, c19Weight d/2*
        (radius s (u (infiniteGeometry.neighbor i d))-radius s (u i))^2)
      (12*D*FlatClock.L u i/χref) 0 := by
  let B := ∑ d : C19Neighbor, c19Weight d/2*(u i-u (infiniteGeometry.neighbor i d))^2
  have eqn (s : ℝ) : (∑ d : C19Neighbor, c19Weight d/2*
      (radius s (u (infiniteGeometry.neighbor i d))-radius s (u i))^2) = s^2*B := by
    dsimp [B]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by unfold radius; ring)
  simp_rw [eqn]
  convert (bulk_first_variation (u i) (FlatClock.L u i)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const B) using 1
  simp

/-- Bounded profiles admit one open interval of strengths for the whole infinite lattice. -/
theorem admissible {u : FlatClock.Site → ℝ} {M : ℝ} (hm : 0 < M)
    (hu : ∀ i, |u i| ≤ M) (hl : ∀ i, |FlatClock.L u i| ≤ M) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
      0 < radius s (u i) ∧ 0 < population s (u i) (FlatClock.L u i) ∧
      0 < V2.centeredPhaseRateSq (1/19) (radius s (u i)^2+population s (u i) (FlatClock.L u
        i)) := by
  let f (p : ℝ × ℝ) := K-w ((χref-p.1)^2)+12*p.2/(χref-p.1)
  have cf : ContinuousAt f (0,0) := by unfold f w; fun_prop (disch := norm_num)
  have cb : ContinuousAt (fun p : ℝ × ℝ => V2.centeredPhaseRateSq (1/19) ((χref-p.1)^2+f p))
    (0,0) := by
    unfold V2.centeredPhaseRateSq; fun_prop
  have init : f (0,0)=bath := by simp [f,K]
  have a : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < χref - p.1 :=
    (show ContinuousAt (fun p : ℝ × ℝ => χref - p.1) (0,0) by fun_prop).eventually
      (lt_mem_nhds (by norm_num : 0 < (χref:ℝ)-0))
  have b := cf.eventually (lt_mem_nhds (show 0 < f (0,0) by rw [init]; exact background_interior.1))
  have c := cb.eventually (lt_mem_nhds (show 0 < V2.centeredPhaseRateSq (1/19) ((χref-(0:ℝ))^2+f
    (0,0)) by
    simpa [init] using background_interior.2.2.2))
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp (a.and (b.and c))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (div_pos hd hm)] with s hs i
  have sm : |s| * M < δ := (lt_div_iff₀ hm).mp (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  have bound (x : ℝ) (hx : |x| ≤ M) : |s*x| < δ :=
    (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg s)).trans_lt sm)
  have mem : (s*u i,s*FlatClock.L u i) ∈ Metric.ball ((0,0):ℝ × ℝ) δ := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using And.intro (bound _ (hu i)) (bound _
      (hl i))
  simpa [f,radius,population,mul_assoc] using ball mem

end
end LeanEinstein.Stage2

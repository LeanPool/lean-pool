/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.Extended

/-! # Source Audit -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- Two-layer energy density at a site of a finite reciprocal C19 lattice. -/
def siteEnergy (g : C19Lattice S) (h : ℝ) (q next : State S) (i : S) :=
  (density (difference (q.psi i) (next.psi i)) + density (difference (q.chi i) (next.chi i))) /
    (2*h^2) + Stage1.onsite (q.psi i) (q.chi i) +
    ∑ d : C19Neighbor, Stage1.bond d (q.psi i) (q.chi i)
      (q.psi (g.neighbor i d)) (q.chi (g.neighbor i d))

/-- The local two-layer readout specializes the finite-lattice T+U allocation. -/
theorem energy_allocation [Fintype S] (g : C19Lattice S) (h : ℝ) (q next : State S) :
    (∑ i, siteEnergy g h q next i) =
      V37Substrate.kinetic (stateDifferenceVelocity h q next) + V37Substrate.potential g q := by
  have speed (x y : C3) :
      density (fun j => (y j-x j)/(h:ℂ)) = density (difference x y)/h^2 := by
    simp [density,difference,map_div₀,Complex.normSq_ofReal,Finset.sum_div,pow_two]
  rw [Stage1.potential_split]
  unfold siteEnergy V37Substrate.kinetic stateDifferenceVelocity
  simp only [Finset.sum_add_distrib,Fintype.sum_prod_type,speed,Finset.sum_div,one_mul]
  have splitSpeed (x y : ℝ) : (x+y)/(2*h^2) = x/h^2/2 + y/h^2/2 := by ring
  simp only [splitSpeed, Finset.sum_add_distrib]
  ring

theorem native_energy_allocation (q next : State Site) (i : Site) :
    nativeEnergy q next i = siteEnergy infiniteGeometry (1/19) q next i := rfl

/-- The common χ phase advances uniformly; the released clock reads χ magnitude. -/
theorem common_chi_phase_step (u : Site → ℝ) (s : ℝ) (n : ℕ) (i : Site) :
    ((bodyHistory u s (n+1)).chi i) = c3ScaleComplex (V2.harmonicPhaseStep (1/19) K)
      ((bodyHistory u s n).chi i) := by
  funext j
  simp [bodyHistory,rotatingLayers,V2.clockAmplitude,c3ScaleComplex,pow_succ]
  ring

private theorem c19_exterior_maximum (u : CubicSite → ℝ) (boundary : Set CubicSite) {L : ℝ}
    (hL : L ≤ 0) (hVac : Tendsto u cofinite (𝓝 L))
    (hBoundary : ∀ i ∈ boundary, u i ≤ 0)
    (hLap : ∀ i ∉ boundary, radialLaplacian infiniteGeometry u i ≤ 0) :
    ∀ i, u i ≤ 0 := by
  classical
  intro i
  by_contra! hi
  have hS : {j | u i ≤ u j}.Finite := by
    simpa only [eventually_cofinite, not_lt] using (tendsto_order.1 hVac).2 (u i) (hL.trans_lt hi)
  have hiS : i ∈ hS.toFinset := hS.mem_toFinset.mpr (show u i ≤ u i from le_rfl)
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image hS.toFinset u ⟨i, hiS⟩
  have hMax (j : CubicSite) : u j ≤ u m := by
    by_cases hj : j ∈ hS.toFinset
    · exact hm j hj
    · have hLess : u j < u i := lt_of_not_ge (mt hS.mem_toFinset.mpr hj)
      exact hLess.le.trans (hm i hiS)
  have hProp (j : CubicSite) (hj : u j = u m) (d : C19Neighbor) :
      u (infiniteGeometry.neighbor j d) = u m := by
    have hTerm (e : C19Neighbor) (_ : e ∈ Finset.univ) :
        0 ≤ normalizedWeight e * (u j - u (infiniteGeometry.neighbor j e)) :=
      mul_nonneg (div_nonneg (c19_weight_positive e).le (by norm_num))
        (sub_nonneg.mpr (hj ▸ hMax _))
    have hjb : j ∉ boundary := fun hb => (not_lt_of_ge (hBoundary j hb))
      (by rw [hj]; exact hi.trans_le (hm i hiS))
    have hLzero : radialLaplacian infiniteGeometry u j = 0 :=
      le_antisymm (hLap j hjb) (Finset.sum_nonneg hTerm)
    have hZero := (Finset.sum_eq_zero_iff_of_nonneg hTerm).1 hLzero d (Finset.mem_univ d)
    have hWeight : normalizedWeight d ≠ 0 :=
      (div_pos (c19_weight_positive d) (by norm_num)).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hWeight)).symm.trans hj
  let p (n : ℕ) : CubicSite := fun a => m a + if a = 0 then (n : ℤ) else 0
  have hpStep (n : ℕ) :
      p (n+1) = infiniteGeometry.neighbor (p n) (compactPositiveFace 0) := by
    funext a
    have ha : c19Coord a (compactPositiveFace 0) = if a = 0 then 1 else 0 := by
      fin_cases a <;> decide
    change _ = p n a + c19Coord a (compactPositiveFace 0)
    simp only [p, ha, Nat.cast_succ]
    split <;> ring
  have hp (n : ℕ) : u (p n) = u m := by
    induction n with
    | zero => rw [show p 0 = m by ext a; simp [p]]
    | succ n ih => rw [hpStep]; exact hProp (p n) ih (compactPositiveFace 0)
  have hp₀ (n : ℕ) : p n 0 = m 0 + (n : ℤ) := by simp [p]
  have hInject : Function.Injective p := by
    intro a b he
    have he₀ := congrFun he 0
    rw [hp₀, hp₀] at he₀
    omega
  have hEventually := (tendsto_order.1 (hVac.comp hInject.tendsto_cofinite)).2 (u i)
    (hL.trans_lt hi)
  obtain ⟨n, hn⟩ := hEventually.exists
  exact (not_lt_of_ge (hm i hiS)) (hp n ▸ hn)

private theorem c19_radial_neg (u : CubicSite → ℝ) (i : CubicSite) :
    radialLaplacian infiniteGeometry (fun j => -u j) i = -radialLaplacian infiniteGeometry u i := by
  unfold radialLaplacian
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A decaying solution of the homogeneous native equation vanishes. -/
private theorem c19_harmonic_decay_zero (u : CubicSite → ℝ)
    (hVac : Tendsto u cofinite (𝓝 0))
    (hLap : ∀ i, radialLaplacian infiniteGeometry u i = 0) (i : CubicSite) :
    u i = 0 := by
  have hPos := c19_exterior_maximum u ∅ le_rfl hVac (by simp) (fun j _ => (hLap j).le) i
  have hNeg : ∀ j, radialLaplacian infiniteGeometry (fun k => -u k) j = 0 := by
    intro j
    rw [c19_radial_neg, hLap, neg_zero]
  have hNegVac : Tendsto (fun k => -u k) cofinite (𝓝 0) := by simpa using hVac.neg
  have h := c19_exterior_maximum (fun k => -u k) ∅ le_rfl hNegVac
    (by simp) (fun j _ => (hNeg j).le) i
  linarith

/-- Start with any bounded decaying tangent on the admitted rotating family.
Compact support of its measured energy determines its fractional clock response
uniquely. The hypotheses supply neither a Green profile nor a clock profile
as a function of the source. -/
theorem clock_from_measured_energy (u : Site → ℝ) (bounded : BoundedProfile u)
    (decay : Tendsto u cofinite (𝓝 0)) (n : ℕ) (cut : Finset Site)
    (out : ∀ i ∉ cut, deriv (fun s => nativeEnergy (bodyHistory u s n) (bodyHistory u s (n + 1))
      i) 0 = 0)
    (i : Site) :
    deriv (fun s => bodyDent u s n i) 0 =
      (∑ j ∈ cut, c19SliceKernel (i-j) *
        deriv (fun s => nativeEnergy (bodyHistory u s n) (bodyHistory u s (n+1)) j) 0)/(12*D) := by
  have measured := measured_body u bounded decay n
  have support (j : Site) (hj : j ∉ cut) : FlatClock.L u j=0 := by
    have h := out j hj
    rw [(measured.1 j).deriv] at h
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)) with h0 | h0
    · exact False.elim ((mul_ne_zero (by norm_num) background_interior.2.1.ne') h0)
    · exact h0
  let v := potential cut (FlatClock.L u)
  obtain ⟨row,_,vd⟩ := potential_facts cut (FlatClock.L u) support
  have uniq := c19_harmonic_decay_zero (fun j => u j-v j) (by simpa using decay.sub vd)
    (fun j => by rw [c19_radial_sub]; change FlatClock.L u j - FlatClock.L v j = 0; exact
      sub_eq_zero.mpr (row j).symm) i
  rw [(measured.2 i).deriv]
  have src (j : Site) : c19SliceKernel (i-j) * deriv (fun s => nativeEnergy
      (bodyHistory u s n) (bodyHistory u s (n+1)) j) 0 =
      (12*D/χref)*(c19SliceKernel (i-j)*FlatClock.L u j) := by rw [(measured.1 j).deriv]; ring
  simp_rw [src]
  rw [← Finset.mul_sum, sub_eq_zero.mp uniq]
  change v i/χref = (12*D/χref)*v i/(12*D)
  field_simp [background_interior.2.1.ne']

end
end LeanEinstein.Stage2

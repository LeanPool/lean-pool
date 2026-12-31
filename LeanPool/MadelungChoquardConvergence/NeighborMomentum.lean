/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.RateError
public import LeanPool.SchrodingerPoissonConvergence.SlowAdmissibility

/-! # Live spatial error and phase current on neighboring C19 sites -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- The directed difference of a site field. -/
abbrev edge (f : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) : ℂ :=
  edgeDifference infiniteC19 f i d

/-- Difference between the live matter field and the comparison matter. -/
def Launch.matterError (u : Launch) (ref : History) (n : ℕ) : Profile CubicSite :=
  fun i => (u.layer n).1 i - (ref n).1 i

/-- Difference between the live regulator field and the comparison regulator. -/
def Launch.regulatorError (u : Launch) (ref : History) (n : ℕ) : Profile CubicSite :=
  fun i => (u.layer n).2 i - (ref n).2 i

/-- Subtract the exact coupled update at the two endpoints. The inputs
are the full native nonlinear errors, including both reference defects. -/
theorem Launch.live_neighbor_error_step (u : Launch) (ref : History)
    (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    let P := u.matterError ref
    let C := u.regulatorError ref
    edge (P (n + 2)) i d =
      2 * edge (P (n + 1)) i d - edge (P n) i d +
        (u.h : ℂ) ^ 2 * edge (matterFree (P (n + 1))) i d +
          edge (matterErrorInput u.h u.layer ref n) i d ∧
    edge (C (n + 2)) i d =
      2 * edge (C (n + 1)) i d - edge (C n) i d +
        (u.h : ℂ) ^ 2 * edge (stencil infiniteC19 (C (n + 1))) i d +
          edge (regulatorErrorInput u.h u.layer ref n) i d := by
  have h (j : CubicSite) :
      u.matterError ref (n + 2) j = 2 * u.matterError ref (n + 1) j - u.matterError ref n j +
        (u.h : ℂ) ^ 2 * matterFree (u.matterError ref (n + 1)) j +
          matterErrorInput u.h u.layer ref n j ∧
      u.regulatorError ref (n + 2) j = 2 * u.regulatorError ref (n + 1) j - u.regulatorError ref n
        j +
        (u.h : ℂ) ^ 2 * stencil infiniteC19 (u.regulatorError ref (n + 1)) j +
          regulatorErrorInput u.h u.layer ref n j :=
    live_error_updates u.h u.p0 u.c0 u.p1 u.c1 ref n j
  obtain ⟨hp, hc⟩ := h i
  obtain ⟨hq, hd⟩ := h (infiniteC19.neighbor i d)
  dsimp only [edge, edgeDifference]
  exact ⟨by linear_combination hq - hp, by linear_combination hd - hc⟩

/-- The incoming native energy controls both fields' neighboring differences
in the unweighted lattice square norm. The reference can vary in time. -/
theorem incoming_controls_neighbor_error {h ε : ℝ} {z : ℂ}
    {p c : ℕ → Profile CubicSite} {n : ℕ} {K : ℝ}
    (hin : IncomingEnergyBounds h ε z p c n K) :
    BondBound 2 (p (n + 1)) (5 * K) ∧ BondBound 2 (c (n + 1)) (5 * K) := by
  have hK : 0 ≤ K := by linarith only [hin.matterSixth.1]
  exact ⟨bond_bound_from_energy (by positivity) hin.matterBonds.1 hin.matterBonds.2,
    bond_bound_from_energy (by positivity) hin.regulatorBonds.1 hin.regulatorBonds.2⟩

/-- Physical-volume-weighted square norm of the normalized neighboring
errors. The volume weight contributes t³ at mesh t², while one normalized
spatial derivative of the t⁴ weak field divides by t⁶. -/
theorem incoming_controls_scaled_neighbors {h t L : ℝ} {z : ℂ}
    {p c : ℕ → Profile CubicSite} {n : ℕ} (ht : 0 < t)
    (hin : IncomingEnergyBounds h (t ^ 2) z p c n (L * t ^ 5)) (d : C19Neighbor) :
    SpatialBound 2 (fun i => edge (p (n + 1)) i d / ((t ^ 3 : ℝ) : ℂ)) (5 * L * t ^ 2) ∧
      SpatialBound 2 (fun i => edge (c (n + 1)) i d / ((t ^ 3 : ℝ) : ℂ)) (5 * L * t ^ 2) := by
  obtain ⟨hp, hc⟩ := incoming_controls_neighbor_error hin
  have he : 5 * (L * t ^ 5) / t ^ 3 = 5 * L * t ^ 2 := by field_simp [ht.ne']
  rw [← he]
  exact ⟨(hp d).div_real (pow_pos ht _), (hc d).div_real (pow_pos ht _)⟩

private theorem edge_of_sq {f : Profile CubicSite} {M : ℝ}
    (hf : SpatialBound 2 f M) (d : C19Neighbor) :
    SpatialBound 2 (fun i => edge f i d) (2 * M) := by
  rw [two_mul]
  exact SpatialBound.sq_of_norm_add (hf.neighbor d) hf fun i => norm_sub_le _ _

/-- The difference in the native exterior-area profile contains the live
regulator times the matter error and the reference matter times the regulator
error. No ℓ² bound on the regulator error itself is required. -/
theorem incoming_controls_area_error {h ε : ℝ} {z : ℂ}
    {p c : ℕ → Profile CubicSite} {n : ℕ} {K M : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hM : 0 < M)
    (hin : IncomingEnergyBounds h ε z p c n K)
    (a b : Profile CubicSite)
    (ha : SpatialBound 3 a (M * ε)) (hb : ∀ i, ‖b i - 19 + c (n + 1) i‖ ≤ ε ^ 2) :
    let E := fun i => (b i + c (n + 1) i) * (a i + p (n + 1) i) - b i * a i
    SpatialBound 2 E ((40 + 15 * M) * K / ε) ∧ BondBound 2 E ((104 + 30 * M) * K) := by
  intro E
  let C := fun i => b i + c (n + 1) i
  let u := p (n + 1)
  let v := c (n + 1)
  have hK : 0 ≤ K := by linarith only [hin.matterSixth.1]
  have hε₂ : ε ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hC (i : CubicSite) : ‖C i‖ ≤ 20 := by
    have hz : ‖C i - 19‖ ≤ ε ^ 2 := by
      change ‖b i + c (n + 1) i - 19‖ ≤ _
      rw [show b i + c (n + 1) i - 19 = b i - 19 + c (n + 1) i by ring]
      exact hb i
    have h := norm_add_le (C i - 19) (19 : ℂ)
    rw [sub_add_cancel, show ‖(19 : ℂ)‖ = 19 by norm_num] at h
    linarith only [h, hz, hε₂]
  have hCedge (i : CubicSite) (d : C19Neighbor) : ‖edge C i d‖ ≤ 2 * ε ^ 2 := by
    have hz (j : CubicSite) : ‖C j - 19‖ ≤ ε ^ 2 := by
      simpa only [C, sub_eq_add_neg, add_right_comm] using hb j
    change ‖C (infiniteC19.neighbor i d) - C i‖ ≤ _
    have h := norm_sub_le (C (infiniteC19.neighbor i d) - 19) (C i - 19)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, hz i, hz (infiniteC19.neighbor i d)]
  have hsplit (i : CubicSite) : E i = C i * u i + a i * v i := by
    dsimp [E, C, u, v]
    ring
  have hCu := SpatialBound.mul_bounded_left (by norm_num : 0 ≤ (20 : ℝ)) hC hin.matterMiddle
  have hvM : SpatialBound 6 v (15 * K) := hin.regulatorSixth
  have hAv : SpatialBound 2 (fun i => a i * v i) ((M * ε) * (15 * K)) := by
    by_cases hk : K = 0
    · have hv0 (i : CubicSite) : v i = 0 := by
        have hh := hvM.site_le (by decide) i
        rw [hk, mul_zero] at hh
        exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      simp only [hv0, mul_zero, hk, SpatialBound, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, le_refl, implies_true, and_self]
    · exact SpatialBound.mul_three_six (by positivity) (by positivity : 0 < 15 * K) ha hvM
  constructor
  · have hE : SpatialBound 2 E (20 * (2 * K / ε) + (M * ε) * (15 * K)) := by
      rw [show E = (fun i => C i * u i) + (fun i => a i * v i) from funext hsplit]
      exact hCu.add_sq hAv
    refine hE.mono ?_
    apply (le_div_iff₀ he).mpr
    field_simp [he.ne']
    nlinarith only [mul_nonneg (mul_nonneg hM.le hK) (sub_nonneg.mpr hε₂)]
  · intro d
    have hP := (incoming_controls_neighbor_error hin).1 d
    have hx : SpatialBound 2 (fun i => edge (fun j => C j * u j) i d)
        (20 * (5 * K) + (2 * ε ^ 2) * (2 * K / ε)) := by
      have hleft : SpatialBound 2 (fun i => C (infiniteC19.neighbor i d) * edge u i d) (20 * (5 *
        K)) :=
        SpatialBound.mul_bounded_left (by norm_num) (fun i => hC _) hP
      have hright : SpatialBound 2 (fun i => edge C i d * u i) ((2 * ε ^ 2) * (2 * K / ε)) :=
        SpatialBound.mul_bounded_left (by positivity) (fun i => hCedge i d) hin.matterMiddle
      have hprod (i : CubicSite) : edge (fun j => C j * u j) i d =
          C (infiniteC19.neighbor i d) * edge u i d + edge C i d * u i := by
        unfold edge edgeDifference
        ring
      rw [show (fun i => edge (fun j => C j * u j) i d) =
        (fun i => C (infiniteC19.neighbor i d) * edge u i d) +
          (fun i => edge C i d * u i) from funext hprod]
      exact hleft.add_sq hright
    have hy := edge_of_sq hAv d
    have eadd (i : CubicSite) : edge E i d =
        edge (fun j => C j * u j) i d + edge (fun j => a j * v j) i d := by
      unfold edge edgeDifference
      rw [hsplit, hsplit]
      ring
    have hE : SpatialBound 2 (fun i => edge E i d)
        (20 * (5 * K) + (2 * ε ^ 2) * (2 * K / ε) + 2 * ((M * ε) * (15 * K))) := by
      rw [show (fun i => edge E i d) = (fun i => edge (fun j => C j * u j) i d) +
        (fun i => edge (fun j => a j * v j) i d) from funext eadd]
      exact hx.add_sq hy
    refine hE.mono ?_
    rw [show (2 * ε ^ 2) * (2 * K / ε) = 4 * ε * K by field_simp [he.ne']; ring]
    nlinarith only [mul_nonneg hK (sub_nonneg.mpr he₁),
      mul_nonneg (mul_nonneg hM.le hK) (sub_nonneg.mpr he₁)]

end
end C19Madelung

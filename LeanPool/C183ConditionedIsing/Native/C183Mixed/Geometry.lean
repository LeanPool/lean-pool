/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Tail

/-! The legitimate local reach is set by the closest real cut tail.
Finite folded envelopes then aggregate over those oriented bonds, not
over all torus sites or a postulated mixed gas. -/

@[expose] public section

namespace C183Mixed
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem native_zero_perimeter_truncation_is_zero (β J t : ℝ) (a B : Mark L)
    (L4 : 4 ≤ L) {R : ℕ} (r : R ≤ L) (x : Point L) (m : ℕ) :
    nativeTruncatedAnchorCharge β J t a B r x 0 m=0 := by
  rw [actual_truncation_all_ordered_labels]
  have eq :
      (∑ xs : AtomSequence B r (m+1),if physicalAnchor (xs 0).val.1=x ∧
          totalTuplePerimeter xs≤0 then connectedTupleWeight β J t a xs else 0)=0 := by
    apply sum_eq_zero
    intro xs _
    have lo : 4≤atomPerimeter (xs 0) := (canonical_native_perimeter L4 (xs 0).property.1).1
    have le : atomPerimeter (xs 0)≤totalTuplePerimeter xs :=
      single_le_sum (fun j _=>Nat.zero_le (atomPerimeter (xs j))) (mem_univ (0:Fin (m+1)))
    have no : ¬totalTuplePerimeter xs≤0 := by omega
    simp [no]
  rw [eq,zero_div]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_mixed_site_pressure_from_perimeter_tails {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (x : Point L) (D : ℕ)
    (legal : D = 0 ∨ cutFreeSquare B x (14 * D + 2)) :
    |nativeAnchoredPressure β J t a B r x-
        nativeAnchoredPressure β J t a (fun _ _=>B x.1 x.2) r x|≤
      (2*tailSiteConstant)*nativeLocalActivation β J t*Real.exp (-(D:ℝ)) := by
  let B0 : Mark L := fun _ _=>B x.1 x.2
  let P (s : Mark L) := anchorCharge β J t a s r x
  let T (s : Mark L) := nativeTailAnchorCharge β J t a s r x D
  have tr (m : ℕ) :
      nativeTruncatedAnchorCharge β J t a B r x D m=
        nativeTruncatedAnchorCharge β J t a B0 r x D m := by
    rcases legal with z|h
    · subst D
      rw [native_zero_perimeter_truncation_is_zero β J t a B L4,
        native_zero_perimeter_truncation_is_zero β J t a B0 L4]
    · exact exact_truncated_mixed_homogeneous_anchor_charge β J t a B r L4 x D m h
  have e (m : ℕ) : P B m-P B0 m=T B m-T B0 m := by
    unfold P T
    rw [native_anchor_exact_truncated_plus_tail β J t a B r x D m,
      native_anchor_exact_truncated_plus_tail β J t a B0 r x D m,tr]
    ring
  have p (s : Mark L) : Summable (P s) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a s x).1
  have tS (s : Mark L) : Summable (T s) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_native_site_tail_sum t0 L4 H r poly a s x D).1
  have exactDiff : (∑' m,P B m)-(∑' m,P B0 m)=(∑' m,T B m)-(∑' m,T B0 m) := by
    rw [←(p B).tsum_sub (p B0),←(tS B).tsum_sub (tS B0)]
    exact tsum_congr e
  change |(∑' m,P B m)-(∑' m,P B0 m)|≤_
  rw [exactDiff]
  exact ((abs_sub _ _).trans (add_le_add
    (actual_native_site_tail_sum t0 L4 H r poly a B x D).2.2
    (actual_native_site_tail_sum t0 L4 H r poly a B0 x D).2.2)).trans_eq (by ring)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem eligible_perimeter_from_nearest_actual_cut (B : Mark L) (x : Point L)
    (e : Bond L)
    (minim : ∀ g ∈ cutBonds B, nativeSquareDistance x e.2 ≤ nativeSquareDistance x g.2) :
    ∃ D : ℕ,(D=0 ∨ cutFreeSquare B x (14*D+2)) ∧
      Real.exp (-(D:ℝ))≤Real.exp 2*Real.exp (-(nativeSquareDistance x e.2:ℝ)/14) := by
  let d := nativeSquareDistance x e.2
  let D := (d-3)/14
  have hp := Nat.mod_add_div (d-3) 14
  change (d-3)%14+14*D=d-3 at hp
  have hlt := Nat.mod_lt (d-3) (show 0<14 by decide)
  refine ⟨D,?_,?_⟩
  · by_cases dz : D=0
    · exact Or.inl dz
    · refine Or.inr fun g hg reach=>?_
      have b : nativeSquareDistance x g.2≤14*D+2 :=
        (native_square_radius_iff _ _ _).mp reach
      have m : d≤nativeSquareDistance x g.2 := minim g hg
      omega
  · have b : d≤14*D+16 := by omega
    have h : (d:ℝ)≤14*(D:ℝ)+16 := by exact_mod_cast b
    rw [←Real.exp_add,Real.exp_le_exp]
    change -(D:ℝ)≤2+(-(d:ℝ)/14)
    linarith

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The prefactor in the pointwise bound for the mixed-background pressure discrepancy. -/
def nativeMixedBoundaryAmplitude (β J t : ℝ) : ℝ :=
  (2*tailSiteConstant*Real.exp 2)*nativeLocalActivation β J t

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem positive_native_mixed_boundary_amplitude (β J t : ℝ) :
    0<nativeMixedBoundaryAmplitude β J t := by
  unfold nativeMixedBoundaryAmplitude tailSiteConstant nativeSiteConstant nativeLocalActivation
  positivity

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_mixed_site_error_over_physical_cut (β J t : ℝ) (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (x : Point L) :
    |nativeAnchoredPressure β J t a B r x-
        nativeAnchoredPressure β J t a (fun _ _=>B x.1 x.2) r x|≤
      ∑ e∈cutBonds B,torusEnvelope (nativeMixedBoundaryAmplitude β J t) (1/28) (x-e.2) := by
  by_cases h : (cutBonds B).Nonempty
  · obtain ⟨e,he,hmin⟩ := (cutBonds B).exists_min_image (fun e=>nativeSquareDistance x e.2) h
    obtain ⟨D,legal,near⟩ := eligible_perimeter_from_nearest_actual_cut B x e hmin
    have A0 := (positive_native_mixed_boundary_amplitude β J t).le
    have p0 : 0≤(2*tailSiteConstant)*nativeLocalActivation β J t := by
      unfold tailSiteConstant nativeSiteConstant nativeLocalActivation
      positivity
    calc
      _≤(2*tailSiteConstant)*nativeLocalActivation β J t*Real.exp (-(D:ℝ)) :=
        actual_mixed_site_pressure_from_perimeter_tails t0 L4 H r poly a B x D legal
      _≤((2*tailSiteConstant)*nativeLocalActivation β J t)*
          (Real.exp 2*Real.exp (-(nativeSquareDistance x e.2:ℝ)/14)) :=
        mul_le_mul_of_nonneg_left near p0
      _=nativeMixedBoundaryAmplitude β J t*Real.exp (-(nativeSquareDistance x e.2:ℝ)/14) := by
        unfold nativeMixedBoundaryAmplitude
        ring
      _≤torusEnvelope (nativeMixedBoundaryAmplitude β J t) (1/28) (x-e.2) :=
        native_spatial_exponential_bounded_by_folded_product A0 x e.2
      _≤_ := single_le_sum (f:=fun g : Bond L=>
        torusEnvelope (nativeMixedBoundaryAmplitude β J t) (1/28) (x-g.2))
        (fun _ _=>mul_nonneg A0 (Real.exp_nonneg _)) he
  · have empty : cutBonds B=∅ := not_nonempty_iff_eq_empty.mp h
    have b : B=(fun _ _=>B x.1 x.2) := by
      funext u v
      obtain ⟨D,inside⟩ := finite_native_square_radius x (u,v)
      have clear : cutFreeSquare B x D := by simp [cutFreeSquare,empty]
      exact identical_background_inside_native_cut_free_square B x (u,v) D clear inside
    rw [←b,sub_self,abs_zero,empty,sum_empty]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The mixed-boundary pressure coefficient after summing the spatial decay envelope. -/
def nativeBoundaryBulk (β J t : ℝ) : ℝ :=
  nativeMixedBoundaryAmplitude β J t*(2/(1-Real.exp (-(1/28:ℝ))))^2

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_global_mixed_pressure_physical_boundary {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (long : longOnly R B) :
    |shortPressure β J t a B r-
        (∑ x : Point L,nativeAnchoredPressure β J t a (fun _ _=>B x.1 x.2) r x)|≤
      nativeBoundaryBulk β J t*((cutBonds B).card:ℝ) := by
  rw [←actual_real_log_anchor_balance_at_scalar_smallness t0 L4 H r poly a B long,←sum_sub_distrib]
  let W : Site L→ℝ := torusEnvelope (nativeMixedBoundaryAmplitude β J t) (1/28)
  have mass : (∑ u : Site L,W u)≤nativeBoundaryBulk β J t :=
    torus_envelope_uniform_mass (positive_native_mixed_boundary_amplitude β J t).le (by norm_num)
  calc
    _≤∑ x : Point L,|nativeAnchoredPressure β J t a B r x-
        nativeAnchoredPressure β J t a (fun _ _=>B x.1 x.2) r x| :=
      abs_sum_le_sum_abs _ _
    _≤∑ x : Point L,∑ e∈cutBonds B,W (x-e.2) :=
      sum_le_sum (fun x _=>actual_mixed_site_error_over_physical_cut β J t t0 L4 H r poly a B x)
    _=∑ e∈cutBonds B,∑ x : Point L,W (x-e.2) := sum_comm
    _≤∑ _e∈cutBonds B,nativeBoundaryBulk β J t := by
      apply sum_le_sum
      intro e _
      rw [translated_sum W e.2]
      exact mass
    _=_ := by simp [nsmul_eq_mul,mul_comm]

end
end C183Mixed

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Screened.Law

/-! Original native homogeneous pressure: on the actual independent
fair Bool law, one finite exceptional event controls the physical
inverse primitive and hence every cut simultaneously. -/

@[expose] public section

namespace C183Screened
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem included_grid_events {p : Site L → I} {P Q : (Site L → Bool) → Prop}
    (h : ∀ a, P a → Q a) : gridEvent p P≤gridEvent p Q := by
  unfold gridEvent gridExpectation
  apply bitExpect_mono
  intro w
  by_cases hw : P (gridWord w)
  · simp [hw,h _ hw]
  · simp only [hw,ite_false]
    split <;> norm_num

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- The uniform mass bound for the folded exponential influence envelope. -/
def foldedEnvelopeMass (β J t : ℝ) : ℝ :=
  screenedAmplitude β J t*(2/(1-Real.exp (-(1/28:ℝ))))^2

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- The screening threshold for the pressure primitive on a torus of side length `L`. -/
def originalPrimitiveThreshold (β J t : ℝ) (L : ℕ) : ℝ :=
  2*foldedEnvelopeMass β J t*(1+Real.log (L:ℝ))

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- Evaluates the horizontal or vertical pressure primitive selected by the Boolean index. -/
def nativePressurePrimitive (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (i : Bool × Site L) (a : Site L → Bool) : ℝ :=
  if i.1 then pressurePrimitiveX (nativePressureField β J t r a) i.2
  else pressurePrimitiveY (nativePressureField β J t r a) i.2

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem screened_actual_centered_primitive_bound {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (p : Site L → I) :
    gridEvent p (fun a=>∃ i : Bool×Site L,
      originalPrimitiveThreshold β J t L≤|nativePressurePrimitive β J t r i a-
        gridExpectation p (nativePressurePrimitive β J t r i)|)≤4/(L:ℝ)^3 := by
  let w : Site L→ℝ := torusEnvelope (screenedAmplitude β J t) (1/28)
  have wpos (x) : 0<w x :=
    mul_pos (positive_screened_amplitude β J t) (Real.exp_pos _)
  have Wpos : 0<∑ x : Site L,w x :=
    sum_pos (fun x _=>wpos x) univ_nonempty
  have h := original_exceptional_gradient_bound p (nativePressureField β J t r) w
    (fun x=>(wpos x).le) Wpos (physical_folded_pressure_influence t0 L4 H r poly)
  refine (included_grid_events (p:=p) ?_).trans h
  intro a ha
  obtain ⟨i,hi⟩ := ha
  refine ⟨i,?_⟩
  apply le_trans _ hi
  have lm : 0≤1+Real.log (L:ℝ) := by
    have hL : (1:ℝ)≤L := by exact_mod_cast NeZero.one_le (n:=L)
    linarith [Real.log_nonneg hL]
  have m : (∑ x : Site L,w x)≤foldedEnvelopeMass β J t :=
    torus_envelope_uniform_mass (positive_screened_amplitude β J t).le (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (by norm_num)) lm

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem exact_native_fair_primitive_center (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (i : Bool × Site L) :
    gridExpectation (fun _=>fairMark) (nativePressurePrimitive β J t r i)=0 := by
  obtain ⟨d,x⟩ := i
  cases d
  · change gridExpectation (fun _=>fairMark)
      (fun a=>∑ y : Site L,realKY (x-y)*nativePressureField β J t r a y)=0
    exact mean_convolution_zero _ _ (native_fair_pressure_coordinate_center β J t r) _ _
  · change gridExpectation (fun _=>fairMark)
      (fun a=>∑ y : Site L,realKX (x-y)*nativePressureField β J t r a y)=0
    exact mean_convolution_zero _ _ (native_fair_pressure_coordinate_center β J t r) _ _

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem actual_fair_native_primitive_exception {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ i : Bool×Site L,
      originalPrimitiveThreshold β J t L≤|nativePressurePrimitive β J t r i a|)≤4/(L:ℝ)^3 := by
  simpa only [exact_native_fair_primitive_center,sub_zero] using
    screened_actual_centered_primitive_bound t0 L4 H r poly (fun _=>fairMark)

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem gradient_cut_count_is_physical (s : Site L → Bool) :
    cutCount s=((cutBonds (curryMarks s)).card:ℝ) := by
  rw [actual_perimeter]
  unfold cutCount totalCut cutX cutY
  simp_rw [cut_indicator_actual]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1 <;> apply sum_congr rfl <;> intro u _ <;> apply sum_congr rfl <;> intro v _ <;>
    simp [east,north,curryMarks,jump] <;> split <;> simp_all

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- The sum of anchored pressures using the homogeneous phase selected at each site. -/
def selectedHomogeneousPressure (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a s : Site L → Bool) : ℝ :=
  ∑ x : Site L,nativeAnchoredPressure β J t (curryMarks a) (fun _ _=>s x) r x

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- The fraction of torus sites in the true phase. -/
def phaseAreaFraction (s : Site L → Bool) : ℝ :=
  (∑ x : Site L,sideBit s x)/(L:ℝ)^2

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
/-- The selected pressure minus the phase-area-weighted homogeneous pressures. -/
def nativeHomogeneousPressureDelta (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a s : Site L → Bool) : ℝ :=
  selectedHomogeneousPressure β J t r a s-
    (phaseAreaFraction s*shortPressure β J t (curryMarks a) (fun _ _=>true) r+
      (1-phaseAreaFraction s)*shortPressure β J t (curryMarks a) (fun _ _=>false) r)

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem physical_homogeneous_area_difference_is_flux {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a s : Site L → Bool) :
    nativeHomogeneousPressureDelta β J t r a s=
      ∑ x : Site L,sideBit s x*(nativePressureField β J t r a x-
        (∑ y : Site L,nativePressureField β J t r a y)/(L:ℝ)^2) := by
  let P (b : Bool) (x : Site L) := nativeAnchoredPressure β J t (curryMarks a) (fun _ _=>b) r x
  let Q := nativePressureField β J t r a
  have q (x : Site L) : Q x=P true x-P false x := rfl
  have p (b : Bool) : (∑ x,P b x)=shortPressure β J t (curryMarks a) (fun _ _=>b) r :=
    actual_real_log_anchor_balance_at_scalar_smallness t0 L4 H r poly _
      _ (constant_spin_long_background b)
  have selected : selectedHomogeneousPressure β J t r a s=∑ x,(P false x+sideBit s x*Q x) := by
    apply sum_congr rfl
    intro x _
    cases hx : s x <;> simp [P,q,sideBit,hx]
  unfold nativeHomogeneousPressureDelta phaseAreaFraction
  change selectedHomogeneousPressure β J t r a s-
      ((∑ x,sideBit s x)/(L:ℝ)^2*shortPressure β J t (curryMarks a) (fun _ _=>true) r+
      (1-(∑ x,sideBit s x)/(L:ℝ)^2)*shortPressure β J t (curryMarks a) (fun _ _=>false) r)=
      ∑ x,sideBit s x*(Q x-(∑ y,Q y)/(L:ℝ)^2)
  rw [selected,←p true,←p false,sum_add_distrib]
  simp only [mul_sub,sum_sub_distrib,←sum_mul]
  have bulk : (∑ x,Q x)=(∑ x,P true x)-(∑ x,P false x) := by
    simp only [q,sum_sub_distrib]
  rw [bulk]
  have n : (L:ℝ)≠0 := by exact_mod_cast (NeZero.ne L)
  field_simp; ring

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem actual_fair_native_simultaneous_cut_exception {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ s : Site L→Bool,
      originalPrimitiveThreshold β J t L*((cutBonds (curryMarks s)).card:ℝ)<
        |nativeHomogeneousPressureDelta β J t r a s|)≤4/(L:ℝ)^3 := by
  refine (included_grid_events ?_).trans (actual_fair_native_primitive_exception t0 L4 H r poly)
  intro a ha
  obtain ⟨s,fail⟩ := ha
  by_contra! no
  have hX (x : Site L) : |pressurePrimitiveX (nativePressureField β J t r a) x|≤
      originalPrimitiveThreshold β J t L := (no (true,x)).le
  have hY (x : Site L) : |pressurePrimitiveY (nativePressureField β J t r a) x|≤
      originalPrimitiveThreshold β J t L := (no (false,x)).le
  apply (not_lt_of_ge _ fail)
  rw [physical_homogeneous_area_difference_is_flux t0 L4 H r poly a s,
    ←gradient_cut_count_is_physical]
  exact native_area_pressure_flux _ _ _ hX hY

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem eventual_native_fair_pressure_screen_uniform {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J) :
    ∀ᶠ β : ℝ in atTop,∀ (L : ℕ) [NeZero L],4≤L →
      ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      (gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ i : Bool×Site L,
        originalPrimitiveThreshold β J t L≤|nativePressurePrimitive β J t r i a|)≤4/(L:ℝ)^3) ∧
      (gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ s : Site L→Bool,
        originalPrimitiveThreshold β J t L*((cutBonds (curryMarks s)).card:ℝ)<
          |nativeHomogeneousPressureDelta β J t r a s|)≤4/(L:ℝ)^3) := by
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5] with β H
  intro L inst L4 R r poly
  exact ⟨actual_fair_native_primitive_exception t0 L4 H r poly,
    actual_fair_native_simultaneous_cut_exception t0 L4 H r poly⟩

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Exp C183Gradient C183Color C183Walls C183Skeleton in
theorem native_screen_threshold_tends_to_zero_on_original_growth {J t K : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 1 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    Tendsto (fun β : ℝ=>originalPrimitiveThreshold β J t (Lβ β)) atTop (𝓝 0) := by
  let E := 8*J-4*t
  let C := (2:ℝ)*(8*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*
    (2/(1-Real.exp (-(1/28:ℝ))))^2
  have Epos : 0<E := by unfold E; linarith
  have C0 : 0≤C := by unfold C nativeSiteConstant; positivity
  have lim : Tendsto (fun β : ℝ=>β*Real.exp (-β*E)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℕ) E Epos
    simpa [Real.rpow_natCast,mul_comm] using h
  have upper : Tendsto (fun β : ℝ=>(C*(1+K))*(β*Real.exp (-β*E))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul lim)
  refine squeeze_zero' ?_ ?_ upper
  · filter_upwards [volume] with β h
    have hh : (1:ℝ)≤Lβ β := by exact_mod_cast h.1
    unfold originalPrimitiveThreshold foldedEnvelopeMass
    apply mul_nonneg
    · exact mul_nonneg (by norm_num)
        (mul_nonneg (positive_screened_amplitude β J t).le (sq_nonneg _))
    · linarith [Real.log_nonneg hh]
  · filter_upwards [volume,eventually_ge_atTop (1:ℝ)] with β h hβ
    have g : 1+Real.log (Lβ β:ℝ)≤(1+K)*β := by linarith [h.2]
    calc
      _=C*Real.exp (-β*E)*(1+Real.log (Lβ β:ℝ)) := by
        unfold originalPrimitiveThreshold foldedEnvelopeMass screenedAmplitude C E
        ring
      _≤C*Real.exp (-β*E)*((1+K)*β) :=
        mul_le_mul_of_nonneg_left g (mul_nonneg C0 (Real.exp_nonneg _))
      _=_ := by ring

end
end C183Screened

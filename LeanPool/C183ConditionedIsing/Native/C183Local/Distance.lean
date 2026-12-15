/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Local.Site

/-! Native least torus square radius, not a distance on an arbitrary
lift. It includes wrapped edges and the zero-distance site in the same bound. -/

@[expose] public section

namespace C183Local
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem finite_native_square_radius (x y : Point L) : ∃ n,squareShift n x y := by
  let a := (y.1-x.1).val
  let b := (y.2-x.2).val
  have ca : ((a:ℕ):ZMod L)=y.1-x.1 := ZMod.natCast_zmod_val _
  have cb : ((b:ℕ):ZMod L)=y.2-x.2 := ZMod.natCast_zmod_val _
  refine ⟨a+b,⟨(a:ℤ),?_,?_⟩,⟨(b:ℤ),?_,?_⟩⟩
  · simp
  · rw [Int.cast_natCast,ca]
    abel
  · simp
  · rw [Int.cast_natCast,cb]
    abel

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
/-- The least square radius for which the second site is reachable from the first. -/
def nativeSquareDistance (x y : Point L) : ℕ := Nat.find (finite_native_square_radius x y)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem native_square_radius_iff (x y : Point L) (n : ℕ) :
    squareShift n x y↔nativeSquareDistance x y≤n := by
  constructor
  · intro h
    exact Nat.find_min' (finite_native_square_radius x y) h
  · intro h
    exact square_shift_mono h (Nat.find_spec (finite_native_square_radius x y))

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem native_distance_symm (x y : Point L) :
    nativeSquareDistance x y=nativeSquareDistance y x := by
  apply le_antisymm
  · exact (native_square_radius_iff _ _ _).mp
      (square_shift_symm (Nat.find_spec (finite_native_square_radius y x)))
  · exact (native_square_radius_iff _ _ _).mp
      (square_shift_symm (Nat.find_spec (finite_native_square_radius x y)))

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem native_distance_eq_zero_iff (x y : Point L) :
    nativeSquareDistance x y=0↔x=y := by
  constructor
  · intro h
    have q := (native_square_radius_iff x y 0).mpr (Nat.le_of_eq h)
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := q
    have za : a=0 := Int.natAbs_eq_zero.mp (by omega)
    have zb : b=0 := Int.natAbs_eq_zero.mp (by omega)
    simp [za,zb] at ea eb
    exact Prod.ext ea.symm eb.symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero ((native_square_radius_iff x x 0).mp (square_shift_refl _ _))

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem distance_exponential_from_reach (x i : Point L) :
    ∃ D : ℕ,(D=0 ∨ ¬squareShift (14*D) x i) ∧
      Real.exp (-(D:ℝ))≤Real.exp 1*Real.exp (-(nativeSquareDistance x i:ℝ)/14) := by
  let n := nativeSquareDistance x i
  let D := (n-1)/14
  have hmod := Nat.mod_lt (n-1) (show 0<14 by decide)
  have hdiv := Nat.mod_add_div (n-1) 14
  change (n-1)%14+14*D=n-1 at hdiv
  refine ⟨D,?_,?_⟩
  · by_cases d0 : D=0
    · exact Or.inl d0
    · refine Or.inr fun q=>?_
      have near : n≤14*D := (native_square_radius_iff _ _ _).mp q
      omega
  · have nn : n≤14*D+14 := by omega
    have h : (n:ℝ)≤14*(D:ℝ)+14 := by exact_mod_cast nn
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by change -(D:ℝ)≤1+(-(n:ℝ)/14); linarith)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem actual_native_distance_oscillation {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a a' B : Mark L) (x i : Point L)
    (agree : ∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2) :
    |nativeAnchoredPressure β J t a B r x-nativeAnchoredPressure β J t a' B r x|≤
      (4*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*
        Real.exp (-(nativeSquareDistance x i:ℝ)/14) := by
  obtain ⟨D,d,ed⟩ := distance_exponential_from_reach x i
  apply (actual_site_one_mark_exponential_oscillation t0 L4 H r poly a a' B x i D agree d).2.trans
  calc
    _≤((4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t)))*
        (Real.exp 1*Real.exp (-(nativeSquareDistance x i:ℝ)/14)) := by
      apply mul_le_mul_of_nonneg_left ed
      unfold nativeSiteConstant
      positivity
    _=_ := by ring

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem centered_homogeneous_site_influence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a a' : Mark L) (x i : Point L)
    (agree : ∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2) :
    |localHomogeneousDifference β J t a r x-localHomogeneousDifference β J t a' r x|≤
      (8*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*
        Real.exp (-(nativeSquareDistance x i:ℝ)/14) := by
  let P (g : Mark L) (s : Bool) := nativeAnchoredPressure β J t g (fun _ _=>s) r x
  change |(P a true-P a false)-(P a' true-P a' false)|≤_
  have eq : (P a true-P a false)-(P a' true-P a' false)
      =(P a true-P a' true)-(P a false-P a' false) := by ring
  rw [eq]
  exact ((abs_sub _ _).trans
    (add_le_add (actual_native_distance_oscillation t0 L4 H r poly a a' (fun _ _=>true) x i agree)
      (actual_native_distance_oscillation t0 L4 H r poly a a' (fun _ _=>false) x i agree))).trans_eq
    (by ring)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem eventual_native_periodic_site_mass_and_mark_oscillation_uniform {J t : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) :
    ∀ᶠ β : ℝ in atTop,∀ (L : ℕ) [NeZero L],4≤L →
      ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      (∀ (a B : Mark L) (x : Point L),
        Summable (fun m=>|anchorCharge β J t a B r x m|) ∧
        (∑' m,|anchorCharge β J t a B r x m|)≤
          (2*Real.exp 1*nativeSiteConstant 0)*Real.exp (-β*(8*J-4*t)) ∧
        |nativeAnchoredPressure β J t a B r x|≤
          (2*Real.exp 1*nativeSiteConstant 0)*Real.exp (-β*(8*J-4*t))) ∧
      (∀ (a a' B : Mark L) (x i : Point L),
        (∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2)→
        |nativeAnchoredPressure β J t a B r x-nativeAnchoredPressure β J t a' B r x|≤
          (4*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*
            Real.exp (-(nativeSquareDistance x i:ℝ)/14)) ∧
      (∀ (a a' : Mark L) (x i : Point L),
        (∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2)→
        |localHomogeneousDifference β J t a r x-localHomogeneousDifference β J t a' r x|≤
          (8*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*
            Real.exp (-(nativeSquareDistance x i:ℝ)/14)) ∧
      (∀ (a B : Mark L),longOnly R B →
        (∑ x : Point L,nativeAnchoredPressure β J t a B r x)=shortPressure β J t a B r) := by
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5] with β H
  intro L inst L4 R r poly
  exact ⟨actual_anchored_absolute_mass t0 L4 H r poly,
    actual_native_distance_oscillation t0 L4 H r poly,
    centered_homogeneous_site_influence t0 L4 H r poly,
    actual_real_log_anchor_balance_at_scalar_smallness t0 L4 H r poly⟩

end
end C183Local

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Reach.Partners
public import LeanPool.C183ConditionedIsing.Native.C183Color.Screen
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The native two-color weights retain the anisotropic single-occurrence
activation cost while reserving exponential perimeter slack. This file
verifies the exact finite weighted partner shells, not a log expansion. -/

@[expose] public section

namespace C183Reach
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
/-- The single-pocket activity selected by the odd or even color bit. -/
def nativeOneActivity (β J t : ℝ) (a B : Mark L) (u : Grid L) (b : Bool) : ℝ :=
  if b then pocketOdd β J t a B u else pocketEven β J t a u

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem flip_sign_abs (x : F₂) : |flipSign x|=1 := by
  unfold flipSign paritySign
  rw [abs_neg]
  exact spin_mag _

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem canonical_native_perimeter {R : ℕ} {r : R ≤ L} {u : Grid L}
    (L4 : 4 ≤ L) (cu : canonicalShort r u) :
    4≤(gridCuts u).card ∧ (gridCuts u).card<R := by
  obtain ⟨s,c,rfl⟩ := cu
  rw [grid_cuts_short]
  exact ⟨wall_at_least_four L4 s c.val,c.property⟩

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem canonical_anisotropic_reserve {J t : ℝ} (t0 : 0 ≤ t)
    {R : ℕ} {r : R ≤ L} {u : Grid L} (cu : canonicalShort r u) :
    (8*J-4*t)+2*(J-t)*((gridCuts u).card-4:ℝ)≤anisotropicCost J t (gridCuts u) := by
  obtain ⟨s,c,rfl⟩ := cu
  rw [grid_cuts_short]
  have h : (2:ℝ)≤verticalSize (wallBonds s c.val) :=
    by exact_mod_cast compact_wall_vertical_two s c.val (c.property.trans_le r)
  unfold anisotropicCost
  nlinarith only [mul_nonneg t0 (sub_nonneg.mpr h)]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem native_one_activity_anisotropic {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a B : Mark L) {R : ℕ} {r : R ≤ L} {u : Grid L} (cu : canonicalShort r u) (b : Bool) :
    |nativeOneActivity β J t a B u b|≤Real.exp (-β*anisotropicCost J t (gridCuts u)) := by
  obtain ⟨s,c,rfl⟩ := cu
  rw [grid_cuts_short]
  have θ : pocketTheta β t a (shortGrid s r c)=shortTheta β t a s r c := by
    unfold pocketTheta shortTheta
    rw [grid_cuts_short]
    rfl
  have wt := native_occurrence_color_bounds (J:=J) β0 t0 a s B r c
  cases b
  · change |pocketEven β J t a (shortGrid s r c)|≤_
    unfold pocketEven
    rw [grid_cuts_short,θ]
    exact wt.1
  · change |pocketOdd β J t a B (shortGrid s r c)|≤_
    unfold pocketOdd
    rw [grid_cuts_short,θ,abs_mul,flip_sign_abs,one_mul]
    unfold oddActivity at wt
    rw [abs_mul,based_sign_abs,one_mul] at wt
    exact wt.2

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem native_weight_with_perimeter_reserve {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a B : Mark L) {R : ℕ} {r : R ≤ L} {u : Grid L} (cu : canonicalShort r u)
    (b : Bool) (ζ : ℝ) :
    Real.exp (ζ*((gridCuts u).card:ℝ))*|nativeOneActivity β J t a B u b|≤
      Real.exp (-β*(8*J-4*t)+ζ*((gridCuts u).card:ℝ)-
        β*(2*(J-t))*((gridCuts u).card-4:ℝ)) := by
  calc
    _≤Real.exp (ζ*((gridCuts u).card:ℝ))*Real.exp (-β*anisotropicCost J t (gridCuts u)) :=
      mul_le_mul_of_nonneg_left (native_one_activity_anisotropic β0 t0 a B cu b) (Real.exp_nonneg _)
    _≤_ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h :=
        mul_le_mul_of_nonpos_left (canonical_anisotropic_reserve (J:=J) t0 cu) (neg_nonpos.mpr β0)
      nlinarith only [h]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem all_pairs_native_mayer_abs_le_two (u v : Grid L) (b c : Bool) :
    |physicalPairFactor u v b c-1|≤2 := by
  rcases physical_pair_mayer_values u v b c with h|h|h <;> norm_num [h]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem native_weight_single_mark_reserve {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a a' B : Mark L) {R : ℕ} {r : R ≤ L} {u : Grid L} (cu : canonicalShort r u)
    (b : Bool) (i : Point L) (agreement : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2) :
    |nativeOneActivity β J t a B u b-nativeOneActivity β J t a' B u b|≤
      if (false,i)∈gridCuts u then
        2*Real.exp (-β*((8*J-4*t)+2*(J-t)*((gridCuts u).card-4:ℝ)))
      else 0 := by
  by_cases hit : (false,i)∈gridCuts u
  · rw [ite_eq_left hit]
    have a1 := native_one_activity_anisotropic (J:=J) β0 t0 a B cu b
    have a2 := native_one_activity_anisotropic (J:=J) β0 t0 a' B cu b
    have slack := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (canonical_anisotropic_reserve (J:=J) t0 cu) (neg_nonpos.mpr β0))
    exact (abs_sub _ _).trans ((add_le_add (a1.trans slack) (a2.trans slack)).trans_eq (by ring))
  · rw [ite_eq_right hit]
    have θ : pocketTheta β t a u=pocketTheta β t a' u := by
      unfold pocketTheta
      congr 1
      apply sum_congr rfl
      intro e me
      obtain ⟨d,x⟩ := e
      cases d
      · have no : x≠i := fun eq=>hit (eq ▸ me)
        simp [bondRead,agreement x no]
      · simp [bondRead]
    cases b <;> simp [nativeOneActivity,pocketEven,pocketOdd,θ]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
/-- The magnitude of the pair factor's deviation from one, multiplied by the partner's tilted
activity magnitude. -/
def weightedPartner {β J t : ℝ} (a B : Mark L) (ζ : ℝ)
    (u : Grid L) (b : Bool) (v : Grid L × Bool) : ℝ :=
  |physicalPairFactor u v.1 b v.2-1| *
    (Real.exp (ζ*((gridCuts v.1).card:ℝ))*|nativeOneActivity β J t a B v.1 v.2|)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem original_weighted_partner_shell {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a B : Mark L) {R : ℕ} {r : R ≤ L} {u : Grid L} (cu : canonicalShort r u)
    (b : Bool) (q : ℕ) (ζ : ℝ) :
    (∑ v∈coloredPartners r u b q,weightedPartner (β:=β) (J:=J) (t:=t) a B ζ u b v)≤
      4*(8*(((gridCuts u).card:ℝ)+q+1)+1)^2*(64:ℝ)^q *
        Real.exp (-β*(8*J-4*t)+ζ*q-β*(2*(J-t))*(q-4:ℝ)) := by
  let z := Real.exp (-β*(8*J-4*t)+ζ*q-β*(2*(J-t))*(q-4:ℝ))
  have each (v : Grid L×Bool) (hv : v∈coloredPartners r u b q) :
      weightedPartner (β:=β) (J:=J) (t:=t) a B ζ u b v≤2*z := by
    obtain ⟨cv,per,_⟩ := (mem_filter.mp hv).2
    have w := native_weight_with_perimeter_reserve (J:=J) β0 t0 a B cv v.2 ζ
    have wz : Real.exp (ζ*((gridCuts v.1).card:ℝ))*|nativeOneActivity β J t a B v.1 v.2|≤z :=
      w.trans_eq (by simp [per,z])
    exact mul_le_mul (all_pairs_native_mayer_abs_le_two u v.1 b v.2) wz
      (by positivity) (by norm_num)
  have cnt : ((coloredPartners r u b q).card:ℝ)≤2*(8*(((gridCuts u).card:ℝ)+q+1)+1)^2*64^q := by
    exact_mod_cast native_colored_partner_count cu b q
  calc
    _≤∑ _v∈coloredPartners r u b q,2*z := sum_le_sum each
    _=((coloredPartners r u b q).card:ℝ)*(2*z) := by simp [nsmul_eq_mul]
    _≤(2*(8*(((gridCuts u).card:ℝ)+q+1)+1)^2*64^q)*(2*z) :=
      mul_le_mul_of_nonneg_right cnt (by positivity)
    _=_ := by unfold z; ring

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem no_partner_shell_outside_physical_cutoff {R : ℕ} (r : R ≤ L) (u : Grid L)
    (b : Bool) {q : ℕ} (large : R ≤ q) :
    coloredPartners r u b q=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨cv,per,_⟩ := (mem_filter.mp hv).2
  have small := ((canonical_iff_intrinsic_compact_contour r v.1).mp cv).2.2.1
  exact (not_lt_of_ge large) (per ▸ small)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem physical_polynomial_cutoff_shells {β : ℝ} (L4 : 4 ≤ L)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (u : Grid L) (b : Bool)
    {q : ℕ} (outside : q < 4 ∨ ⌈β ^ 2⌉₊ ≤ q) :
    coloredPartners r u b q=∅ := by
  rcases outside with small|large
  · apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨cv,per,_⟩ := (mem_filter.mp hv).2
    have h := (canonical_native_perimeter L4 cv).1
    omega
  · exact no_partner_shell_outside_physical_cutoff r u b (poly.trans large)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
/-- The sum of the weighted colored partner contributions over all perimeters below `R`. -/
def weightedPartnerRow {β J t : ℝ} {R : ℕ} (r : R ≤ L) (a B : Mark L) (ζ : ℝ)
    (u : Grid L) (b : Bool) : ℝ :=
  ∑ q∈range R, ∑ v∈coloredPartners r u b q,
    weightedPartner (β:=β) (J:=J) (t:=t) a B ζ u b v

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem bounded_geometric_row {ρ : ℝ} (hn : 0 ≤ ρ) (hs : ρ ≤ 1 / 2) (n : ℕ) :
    (∑ k∈range n,ρ^k)≤2 := by
  have id (j : ℕ) : (∑ k∈range j,(1/2:ℝ)^k)=2-2*(1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih,pow_succ]; ring
  have cmp : (∑ k∈range n,ρ^k)≤∑ k∈range n,(1/2:ℝ)^k :=
    sum_le_sum (fun k _=>pow_le_pow_left₀ hn hs k)
  apply cmp.trans
  rw [id]
  have z : 0≤(1/2:ℝ)^n := by positivity
  linarith

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem native_weighted_polynomial_cutoff_row {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (L4 : 4 ≤ L) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a B : Mark L) (ζ : ℝ) {u : Grid L} (cu : canonicalShort r u) (b : Bool)
    (small : 64 * Real.exp (ζ - β * (2 * (J - t))) ≤ 1 / 2) :
    weightedPartnerRow (β:=β) (J:=J) (t:=t) r a B ζ u b≤
      8*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^4*Real.exp (-β*(8*J-4*t)+ζ*4) := by
  let C := (4:ℝ)*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^4*Real.exp (-β*(8*J-4*t)+ζ*4)
  let ρ := 64*Real.exp (ζ-β*(2*(J-t)))
  let f (q : ℕ) := ∑ v∈coloredPartners r u b q,
    weightedPartner (β:=β) (J:=J) (t:=t) a B ζ u b v
  have cap := (canonical_native_perimeter L4 cu).2
  have minp := (canonical_native_perimeter L4 cu).1
  have vanish : (∑ q∈range 4,f q)=0 := by
    apply sum_eq_zero
    intro q hq
    unfold f
    rw [physical_polynomial_cutoff_shells L4 r poly u b (Or.inl (mem_range.mp hq)),sum_empty]
  have parts : (∑ q∈range R,f q)=∑ k∈range (R-4),f (4+k) := by
    calc
      _=(∑ q∈range (4+(R-4)),f q) := by congr 2; omega
      _=_ := by rw [sum_range_add,vanish,zero_add]
  have ck (k : ℕ) (hk : k∈range (R-4)) : f (4+k)≤C*ρ^k := by
    have kp : 4+k<R := by have := mem_range.mp hk; omega
    have lr : 8*((gridCuts u).card+(4+k)+1)+1≤16*⌈β^2⌉₊+1 := by omega
    have cast : 8*(((gridCuts u).card:ℝ)+(↑(4+k):ℝ)+1)+1≤16*(⌈β^2⌉₊:ℝ)+1 := by
      exact_mod_cast lr
    have sq : (8*(((gridCuts u).card:ℝ)+(↑(4+k):ℝ)+1)+1)^2≤(16*(⌈β^2⌉₊:ℝ)+1)^2 :=
      pow_le_pow_left₀ (by positivity) cast 2
    have ex : -β*(8*J-4*t)+ζ*(↑(4+k):ℝ)-β*(2*(J-t))*(↑(4+k)-4)
        =(-β*(8*J-4*t)+ζ*4)+(k:ℝ)*(ζ-β*(2*(J-t))) := by push_cast; ring
    calc
      _≤4*(8*(((gridCuts u).card:ℝ)+(↑(4+k):ℝ)+1)+1)^2*64^(4+k)*
          Real.exp (-β*(8*J-4*t)+ζ*(↑(4+k):ℝ)-β*(2*(J-t))*(↑(4+k)-4:ℝ)) :=
        original_weighted_partner_shell (J:=J) β0 t0 a B cu b (4+k) ζ
      _≤4*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^(4+k)*
          Real.exp (-β*(8*J-4*t)+ζ*(↑(4+k):ℝ)-β*(2*(J-t))*(↑(4+k)-4:ℝ)) := by
        have zz := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤4 by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right zz (by positivity))
          (by positivity)
      _=C*ρ^k := by
        rw [ex,Real.exp_add,Real.exp_natCast_mul,pow_add]
        unfold C ρ
        rw [mul_pow]
        ring
  change (∑ q∈range R,f q)≤_
  rw [parts]
  calc
    _≤∑ k∈range (R-4),C*ρ^k := sum_le_sum ck
    _=C*(∑ k∈range (R-4),ρ^k) := by rw [mul_sum]
    _≤C*2 := mul_le_mul_of_nonneg_left
      (bounded_geometric_row (ρ:=ρ) (by positivity) small _) (by positivity)
    _=_ := by unfold C; ring

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem scalar_polynomial_reserve_is_eventually_small {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ : ℝ) :
    ∀ᶠ β : ℝ in atTop, 0≤β ∧
      64*Real.exp (ζ-β*(2*(J-t)))≤1/2 ∧
      8*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^4*Real.exp (-β*(8*J-4*t)+ζ*4)≤4 := by
  let d := 2*(J-t)
  let a0 := 8*J-4*t
  let K := (8:ℝ)*33^2*64^4*Real.exp (ζ*4)
  have dp : 0<d := by dsimp [d]; linarith
  have ap : 0<a0 := by dsimp [a0]; linarith
  have lim : Tendsto (fun β : ℝ=>β^4*Real.exp (-β*a0)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) a0 ap
    simpa [Real.rpow_natCast,mul_comm] using h
  have limK : Tendsto (fun β : ℝ=>K*(β^4*Real.exp (-β*a0))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul lim
  have bK : ∀ᶠ β : ℝ in atTop,K*(β^4*Real.exp (-β*a0))<4 :=
    limK.eventually (Iio_mem_nhds (show (0:ℝ)<4 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((ζ+Real.log 128)/d),bK] with β hb1 hb2 hbK
  have bp : 0≤β := by linarith
  have βd : ζ+Real.log 128≤β*d := (div_le_iff₀ dp).mp hb2
  have rate : Real.exp (ζ-β*d)≤1/128 := by
    calc
      _≤Real.exp (-Real.log 128) := Real.exp_le_exp.mpr (by linarith)
      _=_ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  refine ⟨bp,?_,?_⟩
  · change 64*Real.exp (ζ-β*d)≤1/2
    linarith
  · have p2 : 1≤β^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb1) (show 0≤β+1 by linarith)]
    have top := (Nat.ceil_lt_add_one (sq_nonneg β)).le
    have l : 16*(⌈β^2⌉₊:ℝ)+1≤33*β^2 := by linarith
    have sq : (16*(⌈β^2⌉₊:ℝ)+1)^2≤(33*β^2)^2 :=
      pow_le_pow_left₀ (by positivity) l 2
    calc
      _≤8*(33*β^2)^2*64^4*Real.exp (-β*a0+ζ*4) := by
        gcongr
      _=K*(β^4*Real.exp (-β*a0)) := by unfold K; rw [Real.exp_add]; ring
      _≤4 := hbK.le

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Aniso C183Color in
open C183Compat C183X C183Dipole in
theorem uniform_low_temperature_native_mayer_row {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ : ℝ) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L), R≤⌈β^2⌉₊ →
      ∀ (a B : Mark L) (u : Grid L),canonicalShort r u → ∀ b : Bool,
        weightedPartnerRow (β:=β) (J:=J) (t:=t) r a B ζ u b≤(gridCuts u).card := by
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap ζ] with β h
  intro R r poly a B u cu b
  have row := native_weighted_polynomial_cutoff_row h.1 t0 L4 r poly a B ζ cu b h.2.1
  have minp : (4:ℝ)≤(gridCuts u).card := by exact_mod_cast (canonical_native_perimeter L4 cu).1
  exact row.trans (h.2.2.trans minp)

end
end C183Reach

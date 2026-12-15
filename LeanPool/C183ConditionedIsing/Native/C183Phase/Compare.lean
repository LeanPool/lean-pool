/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Phase.Sectors

/-! Native strict/tie probability transfer without any lower bound on
the *relative* weight of either empty sector. -/

@[expose] public section

namespace C183Phase
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The Gibbs probability that magnetization has the strict sign encoded by `b`. -/
def nativeStrictProbability (β J t : ℝ) (a : Mark L) (b : Bool) : ℝ :=
  nativeGibbsProbability β J t a (fun s=>0<spin b*magnet s)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The Gibbs probability of zero magnetization. -/
def nativeTieProbability (β J t : ℝ) (a : Mark L) : ℝ :=
  nativeGibbsProbability β J t a (fun s=>magnet s=0)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The log mass ratio of the positive to the negative empty sector at cutoff `R`. -/
def actualEmptyLogOdds (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  shortPressure β J t a (fun _ _=>true) r-shortPressure β J t a (fun _ _=>false) r

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- Convert log odds `d` to the corresponding probability. -/
def phaseLogistic (d : ℝ) : ℝ := 1/(1+Real.exp (-d))

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem positive_actual_empties {β J t : ℝ} (t0 : 0 ≤ t) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (b : Bool) : 0<emptyMass β J t a r b :=
  zero_lt_one.trans_le (empty_has_ground t0 a r b)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem actual_empty_log_odds_is_two_log_masses (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) :
    actualEmptyLogOdds β J t a r=
      Real.log (emptyMass β J t a r true)-Real.log (emptyMass β J t a r false) := by
  unfold actualEmptyLogOdds shortPressure
  rw [literal_empty_background_agreement,literal_empty_background_agreement]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem exact_actual_empty_ratio_is_logistic {β J t : ℝ} (t0 : 0 ≤ t) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (b : Bool) :
    emptyMass β J t a r b/nativeEmptyTotal β J t a r=
      phaseLogistic (spin b*actualEmptyLogOdds β J t a r) := by
  let P := emptyMass β J t a r true
  let M := emptyMass β J t a r false
  have p : 0<P := positive_actual_empties t0 a r true
  have m : 0<M := positive_actual_empties t0 a r false
  have total : 0<P+M := add_pos p m
  rw [actual_empty_log_odds_is_two_log_masses]
  cases b
  · change M/(P+M)=1/(1+Real.exp (-((-1:ℝ)*(Real.log P-Real.log M))))
    rw [show -((-1:ℝ)*(Real.log P-Real.log M))=Real.log P-Real.log M by ring,
      Real.exp_sub,Real.exp_log p,Real.exp_log m]
    have z : 0<1+P/M := by positivity
    field_simp; ring
  · change P/(P+M)=1/(1+Real.exp (-(1*(Real.log P-Real.log M))))
    rw [show -(1*(Real.log P-Real.log M))=Real.log M-Real.log P by ring,
      Real.exp_sub,Real.exp_log m,Real.exp_log p]
    have z : 0<1+M/P := by positivity
    field_simp

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem literal_gibbs_strict_and_tie_normalizations (β J t : ℝ) (a : Mark L) :
    (∀ b,nativeStrictProbability β J t a b=strictMass β J t a b/nativeColdTotal β J t a) ∧
    nativeTieProbability β J t a=nativeTieMass β J t a/nativeColdTotal β J t a := by
  constructor
  · intro b
    exact actual_gibbs_probability_cold_ratio β J t a _
  · exact actual_gibbs_probability_cold_ratio β J t a _

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem scalar_strict_mass_error {C E V W W' N G w n : ℝ}
    (c : 0 < C) (e : 0 ≤ E) (eC : E ≤ C) (vC : V ≤ C)
    (N0 : 0 ≤ N) (w0 : 0 ≤ w)
    (Wb : W ≤ w * E) (W'b : W' ≤ w * V) (Nb : N ≤ n * C)
    (lower : E - W ≤ G) (upper : G ≤ E + W' + N) :
    |G-E|≤(w+n)*C ∧ |G/(C+N)-E/C|≤w+n := by
  have w1 : W≤w*C := Wb.trans (mul_le_mul_of_nonneg_left eC w0)
  have w2 : W'≤w*C := W'b.trans (mul_le_mul_of_nonneg_left vC w0)
  have mass : |G-E|≤(w+n)*C := by
    apply abs_le.mpr
    constructor <;> linarith only [w1,w2,N0,Nb,lower,upper]
  let p := E/C
  have p0 : 0≤p := div_nonneg e c.le
  have p1 : p≤1 := (div_le_one c).mpr eC
  have Np0 := mul_nonneg p0 N0
  have Np1 : p*N≤N := mul_le_of_le_one_left N0 p1
  have d : 0<C+N := c.trans_le (le_add_of_nonneg_right N0)
  have pC : p*C=E := div_mul_cancel₀ _ c.ne'
  have eq : G/(C+N)-p=(G-E-p*N)/(C+N) := by
    apply (eq_div_iff d.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ d.ne',mul_add,pC]
    ring
  have u0 : 0≤n := nonneg_of_mul_nonneg_left (N0.trans Nb) c
  have mul : (w+n)*C≤(w+n)*(C+N) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right N0) (add_nonneg w0 u0)
  refine ⟨mass,?_⟩
  change |G/(C+N)-p|≤w+n
  rw [eq,abs_div,abs_of_pos d]
  apply (div_le_iff₀ d).mpr
  apply le_trans _ mul
  apply abs_le.mpr
  constructor <;> linarith only [w1,w2,Nb,lower,upper,Np0,Np1]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem native_phase_occupancy_transfer {β J t w n : ℝ} (t0 : 0 ≤ t) (w0 : 0 ≤ w)
    (a : Mark L) {R : ℕ} (r : R ≤ L)
    (wrong : ∀ b, wrongEmptyMass β J t a r b ≤ w * emptyMass β J t a r b)
    (long : longMass β J t a R ≤ n * nativeEmptyTotal β J t a r) :
    nativeTieProbability β J t a≤w+n ∧
    ∀ b,|strictMass β J t a b-emptyMass β J t a r b|≤(w+n)*nativeEmptyTotal β J t a r ∧
      |nativeStrictProbability β J t a b-phaseLogistic (spin b*actualEmptyLogOdds β J t a r)|≤
        w+n := by
  let C := nativeEmptyTotal β J t a r
  let N := longMass β J t a R
  have p := positive_actual_empties t0 (β:=β) (J:=J) a r true
  have m := positive_actual_empties t0 (β:=β) (J:=J) a r false
  have c : 0<C := add_pos p m
  have N0 : 0 ≤ N := by
    unfold N longMass
    exact sum_nonneg (fun s _ => by
      split
      · exact (weight_positive β J t a s).le
      · norm_num)
  have n0 : 0≤n := nonneg_of_mul_nonneg_left (N0.trans long) c
  have d : 0<C+N := c.trans_le (le_add_of_nonneg_right N0)
  obtain ⟨sv,tv⟩ := literal_gibbs_strict_and_tie_normalizations β J t a
  constructor
  · rw [tv,actual_cold_total_is_two_empty_plus_long β J t a r]
    apply (div_le_iff₀ d).mpr
    have tieB := actual_tie_mass_bounded_by_wrong_empties_and_long β J t a r
    have b : wrongEmptyMass β J t a r true+wrongEmptyMass β J t a r false≤w*C := by
      exact (add_le_add (wrong true) (wrong false)).trans_eq (by unfold C nativeEmptyTotal; ring)
    have hi : nativeTieMass β J t a≤(w+n)*C := by linarith only [tieB,b,long]
    exact hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right N0) (add_nonneg w0 n0))
  · intro b
    let E (s : Bool) := emptyMass β J t a r s
    have p0 (s : Bool) : 0≤E s := (positive_actual_empties t0 a r s).le
    have pC (s : Bool) : E s≤C := by cases s <;> exact (by unfold E C nativeEmptyTotal; linarith)
    have bounds := strict_mass_between_actual_empty_errors β J t a r b
    have out := scalar_strict_mass_error c (p0 b) (pC b) (pC (!b)) N0 w0
      (wrong b) (wrong (!b)) long bounds.1 bounds.2
    refine ⟨out.1,?_⟩
    rw [←exact_actual_empty_ratio_is_logistic t0 a r b,sv,
      actual_cold_total_is_two_empty_plus_long β J t a r]
    exact out.2

end
end C183Phase

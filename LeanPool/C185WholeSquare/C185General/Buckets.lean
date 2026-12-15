/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.LeadingCell
public import LeanPool.C185WholeSquare.C185Complete.Information

/-!
# Buckets in general
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter C185Square C185Fine C185Physical
open scoped Topology NNReal
namespace C185General
/-- An atomless probability law for site heights with a linear lower tail. -/
structure Material where
  /-- The probability measure of a single site height. -/
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  atomless : NullSingletonClass μ
  /-- The slope of the lower-tail probability as a function of height. -/
  slope : ℝ
  /-- The endpoint of the interval on which the lower tail is linear. -/
  radius : ℝ
  tail : LinearTail μ slope radius
attribute [instance] Material.prob Material.atomless
/-- Two material laws indexed by the Boolean alternatives. -/
abbrev Pair := Bool→Material
/-- Agreement of the two materials' oriented run coefficients through cost three. -/
def submatch (P : Pair) := MatchTo 3 (P true).μ (P false).μ (P true).slope (P false).slope
/-- The coefficient of degree `j` for the word `y` under material `v`. -/
def coeffAt (P : Pair) (v : Bool) {m} (y : Cell m) (j : ℕ) := (cellPoly (P v).μ (P v).slope
  y).coeff j
/-- All coefficients of the reference cell vanish below degree four. -/
def lowBlank (P : Pair) {m} (y : Cell m) := ∀ j<4,coeffAt P true y j=0
/-- A word has a nonzero lower-order coefficient or agreeing quartic coefficients. -/
def ordinary (P : Pair) {m} (y : Cell m) := ¬(lowBlank P y ∧ coeffAt P true y 4≠coeffAt P false y 4)
noncomputable instance (P : Pair) {m} (y : Cell m) : Decidable (ordinary P y) :=
  Classical.propDecidable _
/-- The nonnegative part of the quartic coefficient for a rare word. -/
def rate (P : Pair) (v : Bool) {m} (y : Rare (ordinary P (m := m))) : ℝ≥0 := Real.toNNReal
  (coeffAt P v y.val 4)
theorem low_transfer (P : Pair) (M : submatch P) (v : Bool) {m} (y : Cell m) (j : ℕ) (hj : j < 4) :
    coeffAt P true y j=coeffAt P v y j := by
  cases v
  · exact cell_low_equal M _ _ hj
  · rfl
private theorem norm_limit (P : Pair) (v : Bool) {m} (y : Cell m) (j : ℕ) (hj : j ≤ 4)
    (hz : ∀ i < j, coeffAt P v y i = 0) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ n in
      atTop, 0 < s n) :
    Tendsto (fun n => cellMass m (P v).μ (s n) y / s n^j) atTop (𝓝 (coeffAt P v y j)) :=
  (leading_cell y (P v).tail j hj hz).comp (tendsto_nhdsWithin_iff.mpr ⟨hs,hp⟩)
theorem rare_limit (P : Pair) (M : submatch P) (v : Bool) {m} (i : Rare (ordinary P (m := m)))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => cellMass m (P v).μ (s n) i/s n^4) atTop (𝓝 (rate P v i:ℝ)) := by
  have h := Classical.not_not.mp i.property
  have hz := fun j (hj : j<4) => (low_transfer P M v i.val j hj).symm.trans (h.1 j hj)
  have non : 0≤coeffAt P v i.val 4 := coeff_nonnegative i.val (P v).tail 4 le_rfl hz
  simpa only [rate,Real.coe_toNNReal _ non] using norm_limit P v i.val 4 le_rfl hz hs hp

theorem ordinary_orders (P : Pair) (M : submatch P) (v : Bool) {m} (i : Ord (ordinary P (m := m)))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < s n) :
    OrdinaryOrder s (fun n => cellMass m (P true).μ (s n) i) (fun n => cellMass m (P v).μ (s n)
      i) := by
  classical
  by_cases hb : lowBlank P i.val
  · have eq : coeffAt P true i.val 4=coeffAt P false i.val 4 := by
      by_contra h
      exact i.property ⟨hb,h⟩
    have hv : coeffAt P true i.val 4=coeffAt P v i.val 4 := by
      cases v
      · exact eq
      · rfl
    refine .inr ⟨_,norm_limit P true i.val 4 le_rfl hb hs hp,?_⟩
    rw [hv];exact norm_limit P v i.val 4 le_rfl (fun j hj => (low_transfer P M v i.val j
      hj).symm.trans (hb j hj)) hs hp
  · have ex : ∃ j, j<4 ∧ coeffAt P true i.val j≠0 := by by_contra! hn;exact hb hn
    let j := Nat.find ex
    obtain ⟨hj,nz⟩ := Nat.find_spec ex
    have hz : ∀ k<j, coeffAt P true i.val k=0 := by
      intro k hk;by_contra hn;exact Nat.find_min ex hk ⟨hk.trans hj,hn⟩
    have pos := lt_of_le_of_ne (coeff_nonnegative i.val (P true).tail j hj.le hz) (Ne.symm nz)
    let a := coeffAt P true i.val j/2
    have lower := (norm_limit P true i.val j hj.le hz hs hp).eventually_const_lt (half_lt_self pos)
    have mat : C185Grade.RunsMatch (P true).μ (P v).μ (P true).slope (P v).slope := by
      cases v
      · exact run_match (by decide) M
      · intro _ _ _ _ _ _;rfl
    obtain ⟨C,hc,g⟩ := C185Grade.fixed_path_tv m (P true).tail (P v).tail mat
    refine .inl ⟨j,hj,a,2*C,half_pos pos,by positivity,?_⟩
    filter_upwards [lower,hp,hs.eventually_lt_const zero_lt_one,
      hs.eventually_lt_const (P true).tail.radius,
      hs.eventually_lt_const (P v).tail.radius] with n lo hp hu hr ht
    refine ⟨((lt_div_iff₀ (pow_pos hp _)).mp lo).le,?_⟩
    have t := (le_abs_self _).trans (g (s n) hp hu.le hr.le ht.le)
    dsimp only at t;rw [C185Poisson.tv,tsum_fintype] at t
    have v := Finset.single_le_sum (f:=fun y => |cellMass m (P true).μ (s n) y-cellMass m (P
      v).μ (s n) y|) (fun y _ => abs_nonneg _) (Finset.mem_univ i.val)
    linarith
theorem complement_positive (P : Pair) (M : submatch P) {m} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < s n) :
    ∀ᶠ n in atTop,0<mass (ordinary P (m:=m)) (cellMass m (P true).μ (s n)) := by
  let O := ordinary P (m:=m)
  have vanish (i : Rare O) : Tendsto (fun n => cellMass m (P true).μ (s n) i) atTop (𝓝 0) := by
    have z := (rare_limit P M true i hs hp).mul (hs.pow 4)
    simp only [zero_pow (by decide : 4≠0),mul_zero] at z
    apply z.congr';filter_upwards [hp] with n h;exact div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
  have z := tendsto_finsetSum Finset.univ (fun i _ => vanish i)
  simp only [Finset.sum_const_zero] at z
  filter_upwards [z.eventually_lt_const zero_lt_one] with n h
  have t := Fintype.sum_subtype_add_sum_subtype O (cellMass m (P true).μ (s n))
  rw [cell_normalized] at t
  change 0<∑ i : Ord O,cellMass m (P true).μ (s n) i
  linarith
end C185General

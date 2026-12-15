/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call33MixedNativeGrid
public import LeanPool.C173.C173HarmonicGraphReadout
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial and finite-grid normalization and square control for the native mixed likelihood -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Finset Set
open scoped NNReal ENNReal BigOperators

namespace C173.Call45
open Call30 Call33
open RootDensity (harmonicGraphMatrix harmonicGraphMatrix_coercive)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- Total absolute entries of the actual change in the stiffness, allowing
either sign in both graph parameters. -/
def stiffnessShiftSize (K₀ K : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, |K i j - K₀ i j|

/-- The original grid product with actual mixed height and moving Gibbs start. -/
def mixedGridDensity (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : Ω → ℝ≥0∞ :=
  Call01.gridWeight (nativeInitialWeight path K u) (fun j ↦ t (j + 1)-t j)
    (fun j ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg)
    (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n

/-- A coordinate bound on the real height; the factor in the denominator is
the single-site noise, even for a moving graph stiffness. -/
def mixedHeightBound (K₀ K : ι → ι → ℝ) (u R T : ℝ) : ℝ :=
  (stiffnessShiftSize K₀ K * R + |u| * R^3) / Real.sqrt (2 * T)

/-- Exact quadratic-to-quartic initial square normalizer. -/
def initialSecondFactor (K₀ K : ι → ι → ℝ) (u T : ℝ) : ℝ :=
  (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T ^ 2) *
    gibbsNormalizer (fun _ ↦ 2*u) 0 (doubledK K₀ K) T

private theorem shift_size_nonneg (K₀ K : ι → ι → ℝ) : 0 ≤ stiffnessShiftSize K₀ K :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem shifted_lower (K₀ K : ι → ι → ℝ) {u : ℝ} (hu : 0 ≤ u) (x : ι → ℝ) :
    -(stiffnessShiftSize K₀ K / 2 * radiusSq x) ≤
      quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x := by
  have hx (i : ι) : (x i)^2 ≤ radiusSq x :=
    single_le_sum (f := fun j ↦ (x j)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have hb (i j : ι) : |x i * x j| ≤ radiusSq x := by
    rw [abs_mul]
    nlinarith only [hx i, hx j, sq_abs (x i), sq_abs (x j), sq_nonneg (|x i|-|x j|)]
  have he (i j : ι) :
      -(|K i j - K₀ i j| * radiusSq x) ≤ (K i j - K₀ i j) * x i * x j := calc
    _ ≤ -(|K i j - K₀ i j| * |x i*x j|) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg _))
    _ = -|(K i j - K₀ i j)*x i*x j| := by simp only [abs_mul, mul_assoc]
    _ ≤ _ := neg_abs_le _
  have hsum : -(stiffnessShiftSize K₀ K * radiusSq x) ≤
      ∑ i, ∑ j, (K i j - K₀ i j)*x i*x j := by
    simp only [stiffnessShiftSize, sum_mul, ← sum_neg_distrib]
    exact sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ he i j))
  have hquad :
      (∑ i, ∑ j, (K i j-K₀ i j)*x i*x j) =
        (∑ i, ∑ j, K i j*x i*x j) - (∑ i, ∑ j, K₀ i j*x i*x j) := by
    simp only [sub_mul, sum_sub_distrib]
  have hc : 0 ≤ ∑ i, u*(x i)^4 := sum_nonneg fun _ _ ↦ mul_nonneg hu (by positivity)
  rw [hquad] at hsum
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_div]
  nlinarith only [hsum, hc]

/-- The true Gibbs starts and their square relation on the original sample
space. The small signed neighborhood is given by a finite, literal matrix
inequality, not by a positivity assumption on either parameter change. -/
theorem native_initial_facts (path : GibbsQuarticPath P K₀ 0 0 T) (K : ι → ι → ℝ)
    {u m : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (hm : 0 < m)
    (hco : ∀ x, m * radiusSq x ≤ quarticPotential 0 0 K₀ x)
    (hsmall : 2 * stiffnessShiftSize K₀ K < m) :
    (P.withDensity (nativeInitialWeight path K u)).map (path.state 0) =
        gibbsMeasure (fun _ ↦ u) 0 K T ∧
    P.withDensity (nativeInitialWeight path K u) univ = 1 ∧
    P.withDensity (nativeInitialWeight path (doubledK K₀ K) (2*u)) univ = 1 ∧
    0 < initialSecondFactor K₀ K u T ∧
    ∀ w, (nativeInitialWeight path K u w)^2 =
      ENNReal.ofReal (initialSecondFactor K₀ K u T) *
        nativeInitialWeight path (doubledK K₀ K) (2*u) w := by
  let η := stiffnessShiftSize K₀ K / 2
  have hη : 0 ≤ η := div_nonneg (shift_size_nonneg K₀ K) (by norm_num)
  have h4η : 4*η < m := by dsimp [η]; linarith only [hsmall]
  have hshift x := shifted_lower K₀ K hu x
  have hshift₂ (x : ι → ℝ) : -(2*η*radiusSq x) ≤
      quarticPotential (fun _ ↦ 2*u) 0 (doubledK K₀ K) x -
        quarticPotential 0 0 K₀ x := by
    rw [doubled_potential]
    nlinarith only [show -(η*radiusSq x) ≤ _ from hshift x]
  obtain ⟨hLaw₁, hm₁, _, _, hMoment⟩ :=
    initial_moving_gibbs K₀ K hT hm hη (by linarith only [hη, h4η]) hco hshift
  obtain ⟨hLaw₂, hm₂, _, _, _⟩ :=
    initial_moving_gibbs K₀ (doubledK K₀ K) hT hm (show 0 ≤ 2*η by positivity)
      (by linarith only [h4η]) hco hshift₂
  obtain ⟨hMap, hMass⟩ := nativeInitialWeight_map path K u hLaw₁ hm₁
  have hMass₂ := (nativeInitialWeight_map path (doubledK K₀ K) (2*u) hLaw₂ hm₂).2
  change 0 < initialSecondFactor K₀ K u T at hMoment
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  let Z₁ := gibbsNormalizer (fun _ ↦ u) 0 K T
  let Z₂ := gibbsNormalizer (fun _ ↦ 2*u) 0 (doubledK K₀ K) T
  have hn (g : ι → ℝ) (M : ι → ι → ℝ) : 0 ≤ gibbsNormalizer g 0 M T :=
    integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hmom : 0 < (Z₀/Z₁^2)*Z₂ := hMoment
  have hz₀ : 0 < Z₀ := by
    by_contra! h
    rw [le_antisymm h (hn 0 K₀), zero_div, zero_mul] at hmom
    exact (lt_irrefl 0) hmom
  have hz₁ : 0 < Z₁ := by
    by_contra! h
    rw [le_antisymm h (hn (fun _ ↦ u) K), zero_pow (by decide : (2 : ℕ) ≠ 0),
      div_zero, zero_mul] at hmom
    exact (lt_irrefl 0) hmom
  have hz₂ : 0 < Z₂ := by
    by_contra! h
    rw [le_antisymm h (hn (fun _ ↦ 2*u) (doubledK K₀ K)), mul_zero] at hmom
    exact (lt_irrefl 0) hmom
  refine ⟨hMap, hMass, hMass₂, hMoment, ?_⟩
  intro w
  unfold nativeInitialWeight
  rw [← ENNReal.ofReal_pow (show 0 ≤ initialRatio K₀ K u T (path.state 0 w) from
      mul_nonneg (div_nonneg hz₀.le hz₁.le) (Real.exp_nonneg _)),
    square_initialRatio_eq_doubled K₀ K u T hz₀ hz₁ hz₂]
  change ENNReal.ofReal (initialSecondFactor K₀ K u T *
      initialRatio K₀ (doubledK K₀ K) (2*u) T (path.state 0 w)) = _
  exact ENNReal.ofReal_mul hMoment.le

/-- Exact original grid rectangles, including unit mass and the normalized
finite initial and increment tests needed for the stopped target-law join. -/
theorem native_mixed_grid_rectangles (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ)
    (hMass : P.withDensity (nativeInitialWeight path K u) univ = 1) :
    let r := nativeInitialWeight path K u
    let θ := fun j ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg
    let v := fun j ↦ t (j + 1)-t j
    let Z := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
    P.withDensity (mixedGridDensity path K u R τ t n) univ = 1 ∧
      ∀ (A : Set Ω) (B : ℕ → Set (ι → ℝ)), MeasurableSet[path.past (t 0)] A →
        (∀ j, MeasurableSet (B j)) →
        P.withDensity (mixedGridDensity path K u R τ t n) (Call01.gridEvent A v θ Z B n) =
          P.withDensity r A * ∏ j ∈ range n, Call01.γ ι (v j) (B j) := by
  have hr : Measurable[path.past (t 0)] (nativeInitialWeight path K u) := by
    rw [show (t 0 : ℝ) = 0 by exact_mod_cast ht0]
    exact nativeInitialWeight_measurable path K u
  exact Call01.native_grid_rectangles path hT ht hr hMass
    (fun j ↦ measurable_mixedStoppedHeight path K (t j).coe_nonneg) n

private theorem doubled_grid_mass (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ)
    (hMass₂ : P.withDensity (nativeInitialWeight path (doubledK K₀ K) (2 * u)) univ = 1) :
    P.withDensity (Call01.gridWeight (nativeInitialWeight path (doubledK K₀ K) (2*u))
      (fun j ↦ t (j + 1)-t j)
      (fun j w i ↦ 2*mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i)
      (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n) univ = 1 := by
  have hr : Measurable[path.past (t 0)]
      (nativeInitialWeight path (doubledK K₀ K) (2*u)) := by
    rw [show (t 0 : ℝ) = 0 by exact_mod_cast ht0]
    exact nativeInitialWeight_measurable path (doubledK K₀ K) (2*u)
  have ha (j : ℕ) : Measurable[path.past (t j)]
      (fun w i ↦ 2*mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i) := by
    have hd : Measurable (fun x : ι → ℝ ↦ fun i ↦ (2 : ℝ) * x i) := by fun_prop
    exact hd.comp (measurable_mixedStoppedHeight path K (t j).coe_nonneg)
  exact (Call01.native_grid_rectangles path hT ht hr hMass₂ ha n).1

private theorem mixed_height_abs_le (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u : ℝ) {R τ s : ℝ} (hR : 0 < R)
    (hs : 0 ≤ s) (w : Ω) (i : ι) :
    |mixedStoppedHeight path K u R τ s hs w i| ≤ mixedHeightBound K₀ K u R T := by
  classical
  have hσ : 0 < Real.sqrt (2 * T) := by positivity
  have hC : 0 ≤ mixedHeightBound K₀ K u R T := by
    unfold mixedHeightBound
    exact div_nonneg (add_nonneg (mul_nonneg (shift_size_nonneg K₀ K) hR.le)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hR.le _))) hσ.le
  by_cases hw : w ∈ Call11.alive path R τ s hs
  · have hstate : ‖path.state s w‖ ≤ R := by
      unfold Call11.alive at hw
      split at hw
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hw
        exact hm.1.trans (sub_le_self _ (by positivity))
      · simp only [Set.notMem_empty] at hw
    let x := path.state s w
    have hx (l : ι) : |x l| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (path.state s w) l).trans hstate
    have hlinear : |deltaForce K₀ K x i| ≤ stiffnessShiftSize K₀ K * R := calc
      _ ≤ ∑ l, |(K i l-K₀ i l)*x l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |K i l-K₀ i l| * R := sum_le_sum fun l _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx l) (abs_nonneg _)
      _ = (∑ l, |K i l-K₀ i l|)*R := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun k ↦ ∑ l, |K k l-K₀ k l|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)) hR.le
    have hcubic : |u*(x i)^3| ≤ |u| * R^3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx i) _) (abs_nonneg _)
    rw [mixedStoppedHeight, ite_eq_left hw]
    change |-(deltaForce K₀ K x i/Real.sqrt (2 * T) +
      (u/Real.sqrt (2 * T))*(x i)^3)| ≤ _
    rw [abs_neg, div_mul_eq_mul_div, ← add_div, abs_div, abs_of_pos hσ, mixedHeightBound]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hlinear hcubic)) hσ.le
  · simpa only [mixedStoppedHeight, ite_eq_right hw, Pi.zero_apply, abs_zero] using hC

private theorem duration_sum (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    (∑ j ∈ range n, ((t (j + 1)-t j : ℝ≥0) : ℝ)) = (t n : ℝ) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, NNReal.coe_sub (ht (Nat.le_succ n))]
    ring

/-- Pointwise grid energy bound for the strict left-alive heights. It is
uniform over all finite grids of the given horizon, not over radii. -/
theorem mixed_grid_energy_le (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u : ℝ) {R τ : ℝ} (hR : 0 < R)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ)
    (hend : (t n : ℝ) = τ) (w : Ω) :
    (∑ j ∈ range n, ∑ i, ((t (j + 1)-t j : ℝ≥0) : ℝ) *
      (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i)^2) ≤
        τ * ((Fintype.card ι : ℝ) * (mixedHeightBound K₀ K u R T)^2) := by
  let M := mixedHeightBound K₀ K u R T
  have hM : 0 ≤ M := by
    dsimp only [M, mixedHeightBound]
    exact div_nonneg (add_nonneg (mul_nonneg (shift_size_nonneg K₀ K) hR.le)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hR.le _))) (Real.sqrt_nonneg _)
  have hpoint (j : ℕ) (i : ι) :
      (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i)^2 ≤ M^2 :=
    sq_le_sq.mpr ((mixed_height_abs_le path K hT u hR (t j).coe_nonneg w i).trans_eq
      (abs_of_nonneg hM).symm)
  have hsum (j : ℕ) : (∑ i, (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i)^2) ≤
      (Fintype.card ι : ℝ) * M^2 := by
    calc
      _ ≤ ∑ _ : ι, M^2 := sum_le_sum fun i _ ↦ hpoint j i
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ range n, ((t (j + 1)-t j : ℝ≥0) : ℝ) * ((Fintype.card ι : ℝ) * M^2) :=
      sum_le_sum fun j _ ↦ by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum j) (NNReal.coe_nonneg _)
    _ = _ := by rw [← sum_mul, duration_sum t ht n, hend, ht0, NNReal.coe_zero, sub_zero]

/-- Uniform second moment from Call33's exact tilted-square comparison.
The doubled-grid mass is discharged on the same native filtration. -/
theorem mixed_grid_second_moment (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u : ℝ) {R τ : ℝ} (hR : 0 < R)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ)
    (hend : (t n : ℝ) = τ)
    (hMass₂ : P.withDensity (nativeInitialWeight path (doubledK K₀ K) (2 * u)) univ = 1)
    (hSquare : ∀ w, (nativeInitialWeight path K u w) ^ 2 =
      ENNReal.ofReal (initialSecondFactor K₀ K u T) *
        nativeInitialWeight path (doubledK K₀ K) (2 * u) w) :
    (∫⁻ w, mixedGridDensity path K u R τ t n w ^ 2 ∂P) ≤
      ENNReal.ofReal (initialSecondFactor K₀ K u T) *
      ENNReal.ofReal (Real.exp (τ * ((Fintype.card ι : ℝ) * (mixedHeightBound K₀ K u R T)^2))) := by
  exact stopped_grid_moment_of_doubled_initial
    (nativeInitialWeight path K u) (nativeInitialWeight path (doubledK K₀ K) (2*u))
    ENNReal.ofReal_ne_top (fun j ↦ t (j + 1)-t j)
    (fun j ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg)
    (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n _
    (Eventually.of_forall hSquare)
    (Eventually.of_forall (mixed_grid_energy_le path K hT u hR ht.monotone ht0 n hend))
    (doubled_grid_mass path K hT u R τ ht ht0 n hMass₂)

/-- Matrix-entry seating of the initial/doubled pair on the printed fixed
graph. The neighborhood includes positive and negative rate changes. -/
theorem native_graph_initial_facts [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ a k u : ℝ} (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u)
    (hnear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k) < α / 4) :
    let K₀ := harmonicGraphMatrix G α κ
    let K := harmonicGraphMatrix G a k
    (P.withDensity (nativeInitialWeight path K u)).map (path.state 0) =
        gibbsMeasure (fun _ ↦ u) 0 K T ∧
    P.withDensity (nativeInitialWeight path K u) univ = 1 ∧
    P.withDensity (nativeInitialWeight path (doubledK K₀ K) (2*u)) univ = 1 ∧
    0 < initialSecondFactor K₀ K u T ∧
    ∀ w, (nativeInitialWeight path K u w)^2 =
      ENNReal.ofReal (initialSecondFactor K₀ K u T) *
        nativeInitialWeight path (doubledK K₀ K) (2*u) w := by
  exact native_initial_facts path _ hT hu (by linarith only [hα])
    (harmonicGraphMatrix_coercive G α hκ) (by linarith only [hnear])

end C173.Call45

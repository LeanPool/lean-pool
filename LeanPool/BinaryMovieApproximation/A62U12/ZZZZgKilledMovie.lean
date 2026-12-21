/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZfMovieStrata
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZdOrderedMesh

/-! Push the stopped movie all the way onto the *microscopic* marked
killed-generator products: summing and integrating all finite histories,
then taking a supremum. No comparison of cylinder measures is assumed. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Palm A62U12.Physical A62U12.Bridge A62U12.Flow
  A62U12.Family A62U12.Mark
open scoped ENNReal NNReal
variable {W : Type*} [Fintype W]
/-- Sum and integrate over routes with at most the given number of positive intervals within the
time budget. -/
def positiveSimplex : ℕ→ℝ→(List (ℝ×W)→ℝ→ℝ≥0∞)→ℝ≥0∞
  | 0,t,F => F [] t
  | n+1,t,F => F [] t + ∫⁻ d in Ioc 0 t,∑ w,positiveSimplex n (t-d) (fun ls r => F ((d,w)::ls) r)
theorem simplex_factor (n : ℕ) (t : ℝ) (F : List (ℝ × W) → ℝ → ℝ≥0∞) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    positiveSimplex n t (fun ls r => q * F ls r) = q * positiveSimplex n t F := by
  induction n generalizing F t with
  | zero => rfl
  | succ n ih =>
    rw [positiveSimplex, positiveSimplex, mul_add]; apply congrArg₂ (· + ·) rfl
    simp_rw [ih, ← Finset.mul_sum, lintegral_const_mul' q _ hq]
/-- Paint each successive register color onto the trace at cumulative end times. -/
def painted (c : W → Bool) (s : ℝ) (m : ℝ → Bool) : List (ℝ×W)→(ℝ→Bool)
  | [] => m
  | (d,w)::ls => painted c (s+d) (paint (s+d) (c w) m) ls
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Extended nonnegative version of the register visit’s exit-time density. -/
def realRow (u : W) (s : ℝ) := ENNReal.ofReal (density A u s)
/-- Extended nonnegative transition weight between two register states. -/
def realMove (u w : W) := ENNReal.ofReal (A.reg u w)
theorem positive_density (u : W) (s : ℝ) (hs : 0 ≤ s) : 0≤density A u s :=
  entrance_nonneg A _ (fun _ => div_nonneg ((A.D _ _).exitNonneg _) ((A.D _ _).pos _).le) u s hs
theorem real_survival (u : W) (s : ℝ) (hs : 0 ≤ s) :
    exitTail (realRow A u) s=ENNReal.ofReal (survive A u s) := by
  have it : IntegrableOn (density A u) (Ioi s) := entrance_integrable A (hazardVec A) (fun _ =>
    div_nonneg ((A.D _ _).exitNonneg _) ((A.D _ _).pos _).le) u s hs
  rw [right_censor A u s hs,ofReal_integral_eq_lintegral_ofReal it]
  · rfl
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi s) measurableSet_Ioi] with x hx
    exact positive_density A u x (hs.trans hx.out.le)
theorem fresh_simplex (c : W → Bool) (T : ℝ) (P : (ℝ → Bool) → ℝ≥0∞) (n : ℕ) (s : ℝ)
    (hs : s ≤ T) (u : W) (m : ℝ → Bool) :
    historyLaw (realMove A) (realRow A) c T P (realRow A u) n s u m =
      positiveSimplex n (T - s)
        (fun ls r => ENNReal.ofReal (visits A r ls u) * P (painted c s m ls)) := by
  induction n generalizing s m u with
  | zero => exact congrArg (· * P m) (real_survival A u _ (sub_nonneg.mpr hs))
  | succ n ih =>
    rw [historyLaw, positiveSimplex]
    apply congrArg₂ (· + ·) (congrArg (· * P m) (real_survival A u _ (sub_nonneg.mpr hs)))
    apply setLIntegral_congr_fun measurableSet_Ioc; intro d hd; dsimp only
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
    have le : s + d ≤ T := by linarith [hd.2]
    rw [ih _ le, ← mul_assoc]
    rw [show T - (s + d) = T - s - d by ring, ←
      simplex_factor _ _ _ _ (ENNReal.mul_ne_top (by simp [realRow]) (by simp [realMove]))]
    congr 1; funext ls r
    simp [visits, painted, realRow, realMove,
      ENNReal.ofReal_mul (positive_density A u d hd.1.le), ENNReal.ofReal_mul (A.reg0 u w),
      mul_assoc]
theorem origin_censor_mass (u : W) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (A.ν u) * exitTail (exitTail (realRow A u)) s =
      ENNReal.ofReal (atOrigin A u (micro A s [])) := by
  rw [stationary_no_boundary A u s hs, ENNReal.ofReal_mul (A.nu0 _)]
  have it : IntegrableOn (survive A u) (Ioi s) :=
    entrance_integrable A _ (fun _ => zero_le_one) u s hs
  congr 1; rw [ofReal_integral_eq_lintegral_ofReal it]
  · apply setLIntegral_congr_fun measurableSet_Ioi; intro t ht;
    exact real_survival A u t (hs.trans ht.out.le)
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi s) measurableSet_Ioi] with x hx
    exact entrance_nonneg A _ (fun _ => zero_le_one) u x (hs.trans hx.out.le)
theorem ordinary_simplex (c : W → Bool) (T : ℝ) (hT : 0 ≤ T) (P : (ℝ → Bool) → ℝ≥0∞) (n : ℕ) (u :
    W) :
    ENNReal.ofReal (A.ν u)*historyLaw (realMove A) (realRow A) c T P (exitTail
      (realRow A u)) n 0 u (fun _ => c u) =
      positiveSimplex n T (fun ls r => ENNReal.ofReal (atOrigin A u (micro A r ls))*P (painted c 0
        (fun _ => c u) ls)) := by
  cases n with
  | zero => simp [historyLaw,positiveSimplex,painted,sub_zero,←mul_assoc,←origin_censor_mass A u T
    hT,exitTail]
  | succ n =>
    rw [historyLaw,positiveSimplex,sub_zero,mul_add,←mul_assoc];apply congrArg₂ (·+·)
    · exact congrArg (·*_) (origin_censor_mass A u T hT)
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioc;intro d hd; dsimp only
    rw [←mul_assoc,Finset.mul_sum];apply Finset.sum_congr rfl;intro w _
    have nn := hd.1.le
    rw [zero_add,fresh_simplex _ _ _ _ n _ hd.2,←mul_assoc,real_survival A u d nn]
    unfold realMove
    rw [←simplex_factor _ _ _ _ (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
    congr 1;funext ls r
    rw [stationary_stratum A u _ d nn w ls,←right_censor A u d nn,painted,zero_add]
    have sn := entrance_nonneg A _ (fun _ => zero_le_one) u d nn
    change 0≤survive A u d at sn
    simp [ENNReal.ofReal_mul sn,ENNReal.ofReal_mul (A.reg0 u w),ENNReal.ofReal_mul
        (A.nu0 u),mul_assoc]
variable [MeasurableSpace W] [MeasurableSingletonClass W]
theorem killed_movie_event (c : W → Bool) (T : ℝ) (hT : 0 ≤ T) (E : Set (Icc 0 T → Bool)) (hm :
    MeasurableSet E) :
    movieEvent (clockBase W) uniformFraction (clockBase W) c
      (draw (fun u => ENNReal.ofReal (A.ν u)) (rawRows (realRow A))) (regDraw (realMove A) (rawRows
        (realRow A))) T E=
    ⨆ n,∑ u,positiveSimplex n T (fun ls r => ENNReal.ofReal (atOrigin A u (micro A r ls))*
      eventPay T E (painted c 0 (fun _ => c u) ls)) := by
  rw [movie_history (realMove A) (realRow A) c T (fun u => ENNReal.ofReal (A.ν u)) (fun u =>
    (density_meas A u).ennreal_ofReal) hT E hm]
  simp_rw [ordinary_simplex _ _ _ hT]
end A62U12.Path

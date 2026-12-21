/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B105.NativeProxy
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Actual native stationary càdlàg proxy, with every strict cylinder
probability obtained by integrating the real grid kernel against
independent Poisson step counts across the spacings. -/

@[expose] public section
namespace U12B105
open A62U12 A62U12.Flow A62U12.Path A62U12.Ideal MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)

theorem poisson_count_integral {h : ℝ} (hh : 0 < h) {d : ℝ} (d0 : 0 ≤ d) (i j : X) :
    ENNReal.ofReal (propM (generatorQ (retimedRival C h hh)) d i j) =
      ∫⁻ n : ℕ, ENNReal.ofReal ((sampledKernel C h^n) i j) ∂poissonMeasure (d/h).toNNReal := by
  rw [lintegral_countable',retimed_rival_transition C hh]
  let u := d/h
  have u0 : 0≤u := div_nonneg d0 hh.le
  have up : ((d/h).toNNReal:ℝ)=u := Real.coe_toNNReal _ u0
  have K (a b : X) : 0≤sampledKernel C h a b := (native_flow C h hh.le a).1 b
  have nneg (n : ℕ) : 0≤poissonW u n := by unfold poissonW; positivity
  have summable : Summable (fun n : ℕ=>poissonW u n*(sampledKernel C h^n) i j) := by
    simp_rw [sampled_kernel_power C h]
    exact (retimed_hasSum C h d i j).summable
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (nneg n) (ppow_nonneg _ K n i j)) summable]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton,up,ENNReal.ofReal_mul (nneg n)]
  simp only [poissonW]
  rw [mul_div_assoc,mul_comm]

/-- Mixture of sampled-kernel powers over the elapsed Poisson count, or the stationary row at
the origin. -/
def countStep (h : ℝ) (p : Option (ℝ × X)) (t : ℝ) (j : X) : ℝ≥0∞ :=
  match p with
  | none => ENNReal.ofReal (C.π j)
  | some (a,i) => ∫⁻ n : ℕ, ENNReal.ofReal ((sampledKernel C h^n) i j)
                    ∂poissonMeasure ((t-a)/h).toNNReal

theorem count_step_agrees {h : ℝ} (hh : 0 < h) (p : Option (ℝ × X)) (t : ℝ) (j : X)
    (prior : ∀ a i, p = some (a, i) → a ≤ t) :
    (rivalSkeleton (retimedRival C h hh)).step p t j=countStep C h p t j := by
  cases p with
  | none => rfl
  | some s =>
    obtain ⟨a,i⟩ := s
    exact poisson_count_integral C hh (sub_nonneg.mpr (prior a i rfl)) i j

open scoped Classical in
/-- Mass of finite frame observations under the Poisson-retimed transitions. -/
def countFrames (h : ℝ) (F : ℝ → Set X) (p : Option (ℝ × X)) : List ℝ→ℝ≥0∞
  | [] => 1
  | t::xs => ∑ j,countStep C h p t j*(if j∈F t then countFrames h F (some (t,j)) xs else 0)

theorem count_frames_agree {h : ℝ} (hh : 0 < h) (F : ℝ → Set X)
    (p : Option (ℝ × X)) (l : List ℝ) (ordered : l.Pairwise (· < ·))
    (prior : ∀ t ∈ l, ∀ a i, p = some (a, i) → a ≤ t) :
    frameWeight (rivalSkeleton (retimedRival C h hh)) F p l=countFrames C h F p l := by
  classical
  induction l generalizing p with
  | nil => rfl
  | cons t ts ih =>
    simp only [frameWeight,countFrames]
    apply Finset.sum_congr rfl
    intro j _
    rw [count_step_agrees C hh p t j (prior t (by simp))]
    rw [ih (some (t,j)) ordered.of_cons]
    intro s ms a i es
    injection es with E
    exact (le_of_lt ((List.pairwise_cons.mp ordered).1 s ms)).trans' (by cases E; rfl)

theorem actual_native_proxy {h : ℝ} (hh : 0 < h) [MeasurableSpace X] [MeasurableSingletonClass X]
    (seed : X) :
    ∃ P : Measure (RegularPath X),IsProbabilityMeasure P ∧
      (∀ d,P.map (timeShift d)=P) ∧
      (∀ (l : List ℝ),l.Pairwise (·<·) → ∀ F : ℝ→Set X,
        (P.map Subtype.val) (coordEvent F l)=countFrames C h F none l) ∧
      (∀ i,exits (retimedRival C h hh) i≤min (1/h) (exits C i)) := by
  obtain ⟨P,prob,law,stat,_⟩ := rival_cadlag_law (retimedRival C h hh) seed
  refine ⟨P,prob,stat,?_,retimed_exit_cap C hh⟩
  intro l ordered F
  rw [law l ordered F]
  apply count_frames_agree C hh F none l ordered
  intro _ _ _ _ impossible
  cases impossible

end
end U12B105

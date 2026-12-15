/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173FiniteGridTilt

/-! Binding the corrected finite-grid laws to the native vector increment laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace C173.Call01

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The unscaled increment of the actual native independent Brownian drivers. -/
def rawIncrement {P : Measure Ω} {K : ι → ι → ℝ} {g h : Vec ι} {T : ℝ}
    (path : GibbsQuarticPath P K g h T) (t s : ℝ≥0) (w : Ω) : Vec ι :=
  fun i ↦ path.noise i s w - path.noise i t w

/-- The grid law for the native process once each raw increment has a measurable
version at its right endpoint. The heights use the actual physical filtration. -/
theorem physical_grid_rectangles {P : Measure Ω} {K : ι → ι → ℝ} {g h : Vec ι} {T : ℝ}
    (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) {r : Ω → ℝ≥0∞} {a Y : ℕ → Ω → Vec ι}
    (hr : Measurable[path.past (t 0)] r) (hr1 : P.withDensity r univ = 1)
    (ha : ∀ j, Measurable[path.past (t j)] (a j))
    (hY : ∀ j, Measurable[path.past (t (j + 1))] (Y j))
    (hversion : ∀ j, rawIncrement path (t j) (t (j + 1)) =ᵐ[P] Y j) :
    let v := fun j ↦ t (j + 1) - t j
    ∀ n, P.withDensity (gridWeight r v a Y n) univ = 1 ∧
      ∀ (A : Set Ω) (B : ℕ → Set (Vec ι)), MeasurableSet[path.past (t 0)] A →
        (∀ j, MeasurableSet (B j)) →
        P.withDensity (gridWeight r v a Y n) (gridEvent A v a Y B n) =
          P.withDensity r A * ∏ j ∈ Finset.range n, γ ι (v j) (B j) := by
  let m := fun j ↦ path.past (t j)
  have hm : Monotone m := by
    intro j k hjk
    exact path.past_mono (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      (by exact_mod_cast ht.monotone hjk)
  have hmP (j : ℕ) : m j ≤ (inferInstance : MeasurableSpace Ω) :=
    path.past_le (t j) (NNReal.coe_nonneg _)
  have hi (j : ℕ) : Indep (m j) (.comap (Y j) inferInstance) P := by
    let s : ℝ := t (j + 1)
    let z : ℝ := t j
    have hd : 0 < s - z := sub_pos.mpr (by exact_mod_cast ht (Nat.lt_succ_self j))
    have hsum : z + (s - z) = s := by ring
    have hraw : Indep (m j) (.comap (rawIncrement path (t j) (t (j + 1))) inferInstance) P := by
      have hbase := independent_native_increment path hT (t := z) (s := s - z)
        (NNReal.coe_nonneg _) hd
      change Indep (path.past (t j)) (.comap
        (fun w i ↦ path.noise i (t (j + 1)) w - path.noise i (t j) w) inferInstance) P
      simpa only [hsum, z, s, Real.toNNReal_coe] using hbase
    have hfun :
        @IndepFun Ω Ω (Vec ι) _ (m j) _ id (rawIncrement path (t j) (t (j + 1))) P := by
      simpa [IndepFun_iff_Indep] using hraw
    simpa [IndepFun_iff_Indep] using hfun.congr Filter.EventuallyEq.rfl (hversion j)
  have hl (j : ℕ) : HasLaw (Y j) (γ ι (t (j + 1) - t j)) P :=
    (native_increment_law path ((ht (Nat.lt_succ_self j)).le)).congr (hversion j).symm
  exact grid_rectangles hm hmP hr hr1 ha hY hi hl

end C173.Call01

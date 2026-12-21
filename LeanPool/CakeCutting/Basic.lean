/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975
Originally released under MIT.

MIT License

Copyright (c) 2026 Lorenzo Coacci

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Cake cutting on [0,1]: basic definitions

* The cake is the unit interval [0,1] in ℝ.
* A valuation is a probability measure on ℝ that puts all its mass on [0,1]
  and is nonatomic: every single point is worth 0 (Mathlib's `NullSingletonClass`).
  On the Borel sets of ℝ this is the usual "nonatomic" hypothesis of cake cutting.
* An allocation of the cake to n agents is a family of measurable pieces,
  pairwise disjoint, whose union is exactly the cake.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Cake

/-- The cake: the unit interval [0,1]. -/
def cake : Set ℝ := Icc 0 1

lemma measurableSet_cake : MeasurableSet cake := measurableSet_Icc

/-- An agent's valuation: an atomless probability measure on ℝ concentrated on the cake. -/
structure Valuation where
  /-- The underlying measure. `μ A` is how much the agent values the piece `A`. -/
  μ : Measure ℝ
  isProb : IsProbabilityMeasure μ
  noAtoms : NullSingletonClass μ
  /-- The whole cake is worth 1 (so everything outside it is worth 0). -/
  cake_eq_one : μ cake = 1

attribute [instance] Valuation.isProb Valuation.noAtoms

/-- `IsPartition S P`: the measurable sets `P i` are pairwise disjoint and their union is `S`. -/
def IsPartition {ι : Type*} (S : Set ℝ) (P : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = S

/-- An allocation of the cake to n agents: agent `i` receives `piece i`;
the pieces are measurable, pairwise disjoint and together form exactly the cake. -/
structure Allocation (n : ℕ) where
  /-- The measurable piece assigned to each agent. -/
  piece : Fin n → Set ℝ
  isPartition : IsPartition cake piece

lemma Allocation.measurable {n : ℕ} (A : Allocation n) (i : Fin n) :
    MeasurableSet (A.piece i) :=
  A.isPartition.1 i

lemma Allocation.subset {n : ℕ} (A : Allocation n) (i : Fin n) : A.piece i ⊆ cake := by
  rw [← A.isPartition.2.2]; exact subset_iUnion _ i

/-- Envy-free: every agent values her own piece at least as much as anyone else's piece. -/
def EnvyFree {n : ℕ} (v : Fin n → Valuation) (A : Allocation n) : Prop :=
  ∀ i j, (v i).μ (A.piece j) ≤ (v i).μ (A.piece i)

/-- Proportional: every agent values her own piece at least 1/n. -/
def Proportional {n : ℕ} (v : Fin n → Valuation) (A : Allocation n) : Prop :=
  ∀ i, (n : ℝ≥0∞)⁻¹ ≤ (v i).μ (A.piece i)

/-! ### Sanity check: the hypotheses are satisfiable (length on [0,1]). -/

/-- The uniform valuation (Lebesgue length on [0,1]), showing `Valuation` is not vacuous. -/
noncomputable def uniform : Valuation where
  μ := volume.restrict cake
  isProb := ⟨by simp [cake]⟩
  noAtoms := inferInstance
  cake_eq_one := by simp [cake]

/-! ### The intermediate value lemma for atomless measures -/

private theorem continuous_measure_Iic (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous fun x => μ (Iic x) := by
  have mono : Monotone (fun x : ℝ => μ (Iic x)) :=
    fun _ _ h => measure_mono (Iic_subset_Iic.2 h)
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
    ← continuousWithinAt_Ioi_iff_Ici, mono.continuousWithinAt_Iio_iff_leftLim_eq,
    mono.continuousWithinAt_Ioi_iff_rightLim_eq]
  obtain ⟨left, hleft, hleft_lt, hleft_lim⟩ := exists_seq_strictMono_tendsto_nhdsWithin x
  obtain ⟨right, hright, hright_gt, hright_lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin x
  have hunion :=
    iUnion_Iic_eq_Iio_of_lt_of_tendsto hleft_lt (hleft_lim.mono_right nhdsWithin_le_nhds)
  have hinter : (⋂ n, Iic (right n)) = Iic x := by
    apply subset_antisymm
    · intro y hy
      exact ge_of_tendsto (hright_lim.mono_right nhdsWithin_le_nhds)
        (Eventually.of_forall fun n => mem_iInter.1 hy n)
    · exact subset_iInter fun n => Iic_subset_Iic.2 (hright_gt n).le
  have hbelow := tendsto_measure_iUnion_atTop (μ := μ) (monotone_Iic.comp hleft.monotone)
  simp only [Function.comp_def] at hbelow
  rw [hunion, (Iio_ae_eq_Iic' (measure_singleton x : μ {x} = 0)).measure_eq] at hbelow
  have habove := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_Iic (a := right n)).nullMeasurableSet)
    (monotone_Iic.comp_antitone hright.antitone) ⟨0, measure_ne_top μ _⟩
  simp only [Function.comp_def] at habove
  rw [hinter] at habove
  exact ⟨tendsto_nhds_unique ((mono.tendsto_leftLim x).comp hleft_lim) hbelow,
    tendsto_nhds_unique ((mono.tendsto_rightLim x).comp hright_lim) habove⟩

/-- **Cutting lemma.** For a finite atomless measure μ and a measurable piece S ⊆ [0,1],
every value c between 0 and μ S is attained by the part of S left of some knife
position x ∈ [0,1]. -/
lemma exists_cut (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set ℝ}
    (hSc : S ⊆ cake) {c : ℝ≥0∞} (hc : c ≤ μ S) :
    ∃ x ∈ cake, μ (S ∩ Iic x) = c := by
  have h0 : μ (S ∩ Iic 0) = 0 := by
    apply measure_mono_null _ (measure_singleton (0 : ℝ))
    intro y hy
    have := hSc hy.1
    simp only [cake, mem_Icc] at this
    simp only [mem_singleton_iff]
    exact le_antisymm hy.2 this.1
  have h1 : μ (S ∩ Iic 1) = μ S := by
    congr 1
    exact inter_eq_left.2 fun y hy => (hSc hy).2
  have hrestrict (x : ℝ) : μ.restrict S (Iic x) = μ (S ∩ Iic x) := by
    rw [Measure.restrict_apply measurableSet_Iic, inter_comm]
  have hcont : Continuous fun x => μ (S ∩ Iic x) := by
    simpa only [hrestrict] using continuous_measure_Iic (μ.restrict S)
  have hmem : c ∈ Icc (μ (S ∩ Iic 0)) (μ (S ∩ Iic 1)) := by
    rw [h0, h1]; exact ⟨bot_le, hc⟩
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn hmem
  exact ⟨x, hx, hxc⟩

end Cake

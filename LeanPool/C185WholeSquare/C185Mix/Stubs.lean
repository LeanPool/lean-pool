/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Blocks

/-!
# Stubs in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Multi C185Square C185Collar
namespace C185Mix
variable {N : ℕ} (C : Finset (Column N))
/-- A ternary word on the internal edges of each antidiagonal slab block. -/
abbrev BlockWords := (j : BlockID N) → EdgesIn C j → Fin 3
/-- Read the words on a selected set of blocks from the full field. -/
def portion (A : Finset (BlockID N)) (w : Field N) (j : {j // j ∈ A}) (e : EdgesIn C j.val) :=
  w e.val
/-- Resample the selected block words from seed heights and retain the other words. -/
def assembleWords (S : Finset (BlockID N)) (s : ℝ)
    (keep : (j : {j // j ∈ Sᶜ}) → EdgesIn C j.val → Fin 3) (seed : Site N → ℝ) : BlockWords C :=
  fun j => if h : j ∈ S then groupWord C s j (sampleGroups C seed j) else keep ⟨j,
    Finset.mem_compl.mpr h⟩
/-- The height event prescribing exact internal words on the selected blocks. -/
def box (A : Finset (BlockID N)) (s : ℝ) (v : BlockWords C) : Set (Site N → ℝ) :=
  (sampleGroups C) ⁻¹' (univ.pi fun j => if j ∈ A then groupWord C s j ⁻¹' {v j} else univ)
private theorem word_meas (s : ℝ) (j : BlockID N) : Measurable (groupWord C s j) := by
  apply Measurable.of_eval; intro e; unfold groupWord C185Square.code
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      measurable_const)
theorem box_mass (A : Finset (BlockID N)) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (v :
  BlockWords C) :
    (grid N μ).real (box C A s v) = ∏ j, if j ∈ A then groupMass C μ s j (v j) else 1 := by
  let T (j : BlockID N) := if j ∈ A then groupWord C s j ⁻¹' {v j} else univ
  have m (j) : MeasurableSet (T j) := by dsimp only [T]; split_ifs
                                         · exact word_meas C s _ (measurableSet_singleton _)
                                         · exact MeasurableSet.univ
  change (grid N μ).real (sampleGroups C ⁻¹' univ.pi T) = _
  rw [(sampled_groups C μ).measureReal_preimage (MeasurableSet.univ_pi m).nullMeasurableSet]
  simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl; intro j _; by_cases h : j∈A <;> simp [T,h,groupMass,measureReal_def]
private theorem box_iff (A : Finset (BlockID N)) (s : ℝ) (v : BlockWords C) (x : Site N → ℝ) :
    x ∈ box C A s v ↔ ∀ j ∈ A, groupWord C s j (sampleGroups C x j)=v j := by
  constructor
  · intro h j hj; have e := h j (mem_univ _); simpa only [hj,↓reduceIte,mem_preimage,
    mem_singleton_iff] using e
  · intro h j _; by_cases hi : j ∈ A
    · simpa only [hi,↓reduceIte,mem_preimage,mem_singleton_iff] using h j hi
    · simp [hi]
/-- The keep record contains no coordinates from S. Independent reference randomness
restores all chosen components jointly. The resulting law factors with exactly the
replaced marginals, including for short or empty physical path pieces. -/
theorem stub_redraw (S : Finset (BlockID N)) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]
    (s : ℝ) (v : BlockWords C) :
    law ((grid N ν).prod (grid N μ)) (fun z => assembleWords C S s
      (portion C Sᶜ (squareField N s z.1)) z.2) v =
      ∏ j, if j∈S then groupMass C μ s j (v j) else groupMass C ν s j (v j) := by
  classical
  let F := fun z : (Site N → ℝ) × (Site N → ℝ) => assembleWords C S s (portion C Sᶜ
    (squareField N s z.1)) z.2
  have E (x j e) : groupWord C s j (sampleGroups C x j) e=squareField N s x e.val := rfl
  have eq : F ⁻¹' {v}=(box C Sᶜ s v) ×ˢ (box C S s v) := by
    ext z; change F z=v ↔ _
    simp only [mem_prod,box_iff]
    constructor
    · intro h; constructor
      · intro j hj; have k := Finset.mem_compl.mp hj
        funext e; have hz := congrFun (congrFun h j) e
        simpa only [F,assembleWords,portion,k,↓reduceDIte,E] using hz
      · intro j hj; have hz := congrFun h j
        simpa only [F,assembleWords,hj,↓reduceDIte] using hz
    · rintro ⟨a,b⟩; funext j e; by_cases hj : j∈S
      · simpa only [F,assembleWords,hj,↓reduceDIte] using congrFun (b j hj) e
      · simpa only [F,assembleWords,portion,hj,↓reduceDIte,
        E] using congrFun (a j (Finset.mem_compl.mpr hj)) e
  change ((grid N ν).prod (grid N μ)).real (F ⁻¹' {v}) = _
  rw [eq,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,←measureReal_def,←measureReal_def,
    box_mass,box_mass,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _; by_cases h : j∈S <;> simp [h]
end C185Mix

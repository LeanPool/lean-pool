/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StoneCodeLimits

/-!
# Stone's nonnormality theorem for arbitrary uncountable powers

The functions with repeated fibres allowed only at zero and those with repeated
fibres allowed only at one are disjoint closed sets. A recursive finite-code
construction shows that any open neighbourhoods of these sets intersect.
No lower bound beyond uncountability is imposed on the index set.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample.StoneProduct

variable {ι : Type*}

/-- The repeated-fibre restriction defines a closed set. -/
theorem isClosed_exceptional (k : ℕ) : IsClosed (exceptional (ι := ι) k) := by
  classical
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x hx
  change ¬∀ i j, x i = x j → x i ≠ k → i = j at hx
  push Not at hx
  obtain ⟨i, j, hij, hik, hne⟩ := hx
  apply Filter.mem_of_superset
    ((DiscreteNaturalsPower.isOpen_cylinder x {i, j}).mem_nhds
      (DiscreteNaturalsPower.mem_cylinder x {i, j}))
  intro y hy hyA
  rw [DiscreteNaturalsPower.mem_cylinder_iff] at hy
  have hiy := hy i (by simp)
  have hjy := hy j (by simp)
  exact hne (hyA i j (hiy.trans (hij.trans hjy.symm)) (hiy ▸ hik))

/-- On an uncountable index set the two exceptional-fibre sets are disjoint. -/
theorem disjoint_exceptional (hι : ¬Countable ι) :
    Disjoint (exceptional (ι := ι) 0) (exceptional 1) := by
  apply disjoint_left.2
  intro x hx hy
  have hinj : Function.Injective x := by
    intro i j hij
    by_cases hi : x i = 0
    · exact hy i j hij (by omega)
    · exact hx i j hij hi
  exact hι (Function.Injective.countable hinj)

/-- Every two open neighbourhoods of the exceptional-fibre sets intersect. -/
theorem exceptional_neighbourhoods_intersect {U V : Set (ι → ℕ)}
    (hU : IsOpen U) (hV : IsOpen V) (hAU : exceptional 0 ⊆ U)
    (hAV : exceptional 1 ⊆ V) : (U ∩ V).Nonempty := by
  classical
  have hex (p : Code ι) := DiscreteNaturalsPower.exists_cylinder hU
    (hAU (p.point_mem_exceptional 0))
  choose F hF using hex
  let next (p : Code ι) := (p.exists_extension (F p)).choose
  have hnext (p : Code ι) : p ≤ next p ∧ F p ⊆ (next p).support :=
    (p.exists_extension (F p)).choose_spec
  let c : ℕ → Code ι := Nat.rec Code.empty (fun _ p ↦ next p)
  have hc : Monotone c := monotone_nat_of_le_succ fun n ↦ (hnext (c n)).1
  have hFc (n : ℕ) : F (c n) ⊆ (c (n + 1)).support := (hnext (c n)).2
  let y := Code.limit c 1
  have hyV : y ∈ V := hAV (Code.limit_mem_exceptional c hc 1)
  obtain ⟨G, hG⟩ := DiscreteNaturalsPower.exists_cylinder hV hyV
  obtain ⟨n, hn⟩ := Code.exists_support_bound c hc G
  let z : ι → ℕ := fun i ↦ if i ∈ F (c n) then (c n).point 0 i else y i
  refine ⟨z, hF (c n) ?_, hG ?_⟩
  · rw [DiscreteNaturalsPower.mem_cylinder_iff]
    intro i hi
    simp only [z, ite_eq_left hi]
  · rw [DiscreteNaturalsPower.mem_cylinder_iff]
    intro i hi
    by_cases hiF : i ∈ F (c n)
    · have hic : i ∈ (c n).support := hn i hi ⟨n + 1, hFc n hiF⟩
      simp only [z, ite_eq_left hiF, Code.point_of_mem _ _ hic]
      exact (Code.limit_of_mem c hc 1 hic).symm
    · simp only [z, ite_eq_right hiF]

/-- **Stone's theorem:** every uncountable power of the discrete naturals is nonnormal. -/
theorem not_normalSpace (hι : ¬Countable ι) : ¬NormalSpace (ι → ℕ) := by
  intro h
  let := h
  obtain ⟨U, V, hU, hV, hAU, hAV, hUV⟩ := normal_separation
    (isClosed_exceptional (ι := ι) 0) (isClosed_exceptional 1) (disjoint_exceptional hι)
  obtain ⟨x, hxU, hxV⟩ := exceptional_neighbourhoods_intersect hU hV hAU hAV
  exact disjoint_left.1 hUV hxU hxV

end TopologyByExample.StoneProduct

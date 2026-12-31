/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WeakGraph

/-!
# Subdivision parameters

The three affine subintervals cover the unit interval. The parameter
of an interior point determines its subinterval uniquely.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.WeakGraph

theorem third_mem (k : Fin 3) (s : I) : ((k.val : ℝ) + (s : ℝ)) / 3 ∈ I := by
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (by norm_num)
  · have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
    linarith [s.property.2]

/-- Rescale the unit interval to the indexed closed third of the interval. -/
def third (k : Fin 3) : C(I,I) :=
  ⟨fun s => ⟨((k.val : ℝ) + (s : ℝ)) / 3,third_mem k s⟩,
    ((continuous_const.add continuous_subtypeVal).div_const _).subtype_mk _⟩

theorem third_onto (s : I) : ∃ k t, third k t = s := by
  by_cases h : 3 * (s : ℝ) ≤ 1
  · refine ⟨0,⟨3 * s,by linarith [s.property.1],h⟩,Subtype.ext ?_⟩
    norm_num [third]
  by_cases g : 3 * (s : ℝ) ≤ 2
  · refine ⟨1,⟨3 * s - 1,by linarith,by linarith⟩,Subtype.ext ?_⟩
    norm_num [third]
  · refine ⟨2,⟨3 * s - 2,by linarith,by linarith [s.property.2]⟩,Subtype.ext ?_⟩
    norm_num [third]

theorem third_quotient : IsQuotientMap (fun p : (Σ _ : Fin 3, I) => third p.1 p.2) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (continuous_sigma_iff.mpr fun k =>
    (third k).continuous)
  intro t
  obtain ⟨k,s,e⟩ := third_onto t
  exact ⟨⟨k,s⟩,e⟩

theorem third_start : third 0 0 = 0 := Subtype.ext (by norm_num [third])
theorem third_end : third 2 1 = 1 := Subtype.ext (by norm_num [third])

/-- The internal subdivision point selected by the flag. -/
def cut (b : Bool) : I := third (if b then 2 else 1) 0

theorem middle_nonempty (b : Bool) : cut b ≠ 0 ∧ cut b ≠ 1 := by
  cases b <;> constructor <;> intro he <;>
    have h := congrArg Subtype.val he <;> norm_num [cut,third] at h

theorem cut_inj : Function.Injective cut := by
  rintro (_|_) (_|_) h <;> try rfl
  all_goals have he := congrArg Subtype.val h; norm_num [cut,third] at he

theorem third_disj (i j : Fin 3) (s t : I) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (he : third i s = third j t) : i = j ∧ s = t := by
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  have h : ((i.val : ℝ) + (s : ℝ)) / 3 = ((j.val : ℝ) + (t : ℝ)) / 3 :=
    congrArg Subtype.val he
  have e : i = j := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h'
      linarith [t.property.1]
    · exact Fin.ext h'
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
      linarith [t.property.2]
  subst j
  exact ⟨rfl,Subtype.ext (by linarith)⟩

theorem third_interior (i : Fin 3) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    third i s ≠ 0 ∧ third i s ≠ 1 := by
  constructor
  · intro h
    exact h0 (third_disj i 0 s 0 h0 h1 (h.trans third_start.symm)).2
  · intro h
    exact h1 (third_disj i 2 s 1 h0 h1 (h.trans third_end.symm)).2

end WhiteheadDirect.WeakGraph

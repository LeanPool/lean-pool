/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Persistence
public import LeanPool.BurnsideX.ART.CubeFree.Infinitude

/-!
# Infinitude

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every n-th power vanishes in the relator quotient. The primitive-root
reduction repairs the application of the primitive-only persistent-power lemma. -/
theorem pow_mem_relatorClosure (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) :
    x ^ n ∈ Subgroup.normalClosure (⋃ r, relators n r) := by
  by_contra hx
  obtain ⟨b, hb, hcyc, hocc, hconj⟩ := exists_persistent_period m n hm hn hbound x hx
  exact hx (pow_mem_of_quotient_isConj _ x b n hconj
    (pow_mem_relatorClosure_of_persistent_power m n hm hn hbound b hb hcyc hocc))

/-- The ranked relators and all n-th powers generate the same normal subgroup. -/
theorem relatorClosure_eq_powerClosure (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) :
    Subgroup.normalClosure (⋃ r, relators (m := m) n r) =
      Subgroup.normalClosure (Set.range fun x : FreeGroup (Fin m) => x ^ n) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    by_cases hzero : r = 0
    · rw [(rankCoreHypotheses m n hm hn hbound r).rel_zero hzero] at hr
      rw [Set.mem_singleton_iff.mp hr]
      exact Subgroup.one_mem _
    · obtain ⟨a, _, _, hpow⟩ :=
        (rankCoreHypotheses m n hm hn hbound r).rel_power (Nat.pos_of_ne_zero hzero) x hr
      exact Subgroup.subset_normalClosure ⟨a, hpow.symm⟩
  · apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, rfl⟩
    exact pow_mem_relatorClosure m n hm hn hbound a

/-- Higher obligation: the paper's final canonical-form classification theorem,
`final_can_of_equivalent_words`, expressed using the existing quotient map. -/
theorem canonicalForm_eq_iff (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x y : FreeGroup (Fin m)) :
    canonicalForm n x = canonicalForm n y ↔
      PresentedGroup.mk (Set.range fun w : FreeGroup (Fin m) => w ^ n) x =
        PresentedGroup.mk (Set.range fun w : FreeGroup (Fin m) => w ^ n) y := by
  rw [canonicalForm_eq_iff_relatorQuotient m n hm hn hbound x y]
  change QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) x =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) y ↔
    QuotientGroup.mk' (Subgroup.normalClosure
      (Set.range fun w : FreeGroup (Fin m) => w ^ n)) x =
    QuotientGroup.mk' (Subgroup.normalClosure
      (Set.range fun w : FreeGroup (Fin m) => w ^ n)) y
  constructor
  · intro hxy
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [← relatorClosure_eq_powerClosure m n hm hn hbound]
    exact QuotientGroup.eq_iff_div_mem.mp hxy
  · intro hxy
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [relatorClosure_eq_powerClosure m n hm hn hbound]
    exact QuotientGroup.eq_iff_div_mem.mp hxy

/-- Higher obligation: cube-free reduced words are fixed by the stabilized
canonical form, using IH 4 and the numerical threshold. -/
theorem canonicalForm_eq_self_of_isCubeFree (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) (hx : IsCubeFree x.toWord) :
    canonicalForm n x = x := by
  have hmem := IsCubeFree.mem_canonicalWords (rankCoreHypotheses m n hm hn hbound) hbound hx
  apply canonicalForm_eq_self_of_rank_fixed m n hm hn hbound x
  intro r
  exact (rankCoreHypotheses m n hm hn hbound r).fixed x (hmem r)

/-- The target statement, using mathlib's existing presented-group construction.
The exponent is the second paper parameter, and the generator type has size `m`.
Its proof follows the supplied argument through three named ingredients. -/
theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  let S := {w : FreeGroup (Fin m) | IsCubeFree w.toWord}
  let : Infinite S := (infinite_cubeFree_freeGroup m hm).to_subtype
  refine Infinite.of_injective
    (f := fun w : S =>
      PresentedGroup.mk (Set.range fun v : FreeGroup (Fin m) => v ^ n) w.val) ?_
  intro x y hxy
  apply Subtype.ext
  have hcan := (canonicalForm_eq_iff m n hm hn hbound x.val y.val).mpr hxy
  rw [canonicalForm_eq_self_of_isCubeFree m n hm hn hbound x.val x.property,
    canonicalForm_eq_self_of_isCubeFree m n hm hn hbound y.val y.property] at hcan
  exact hcan

end BurnsideX.Proof

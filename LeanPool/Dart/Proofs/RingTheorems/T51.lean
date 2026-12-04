/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.RingProperties.P93.Def
public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.LinearAlgebra.FreeModule.PID

/-! # Database of Ring Theory logic entry 000051 -/

@[expose] public section

namespace DartLean

namespace T51Aux

variable {R : Type*} [Ring R]

/-- Over a left Ore domain, a free left ideal has at most one basis vector, hence is principal. -/
theorem T51_isPrincipal_of_free [IsDomain R]
    (hore : Nonempty (OreLocalization.OreSet (nonZeroDivisors R)))
    (hfree : ∀ I : Ideal R, Module.Free R I) (I : Ideal R) : Submodule.IsPrincipal I := by
  have := hfree I
  have := hore.some
  set ι := Module.Free.ChooseBasisIndex R I with hι
  set b : Module.Basis ι R I := Module.Free.chooseBasis R I with hb
  -- Two distinct basis vectors would violate the Ore condition.
  have hsub : Subsingleton ι := by
    refine ⟨fun i j => ?_⟩
    by_contra hij
    have hi : ((b i : I) : R) ≠ 0 := by
      simpa using fun h => (b.ne_zero i) (Subtype.ext h)
    have hj : ((b j : I) : R) ≠ 0 := by
      simpa using fun h => (b.ne_zero j) (Subtype.ext h)
    -- the Ore condition supplies `u * (b i) = v * (b j)` with `u ≠ 0`
    obtain ⟨u, v, hu, huv⟩ : ∃ u v : R, u ≠ 0 ∧ u * ((b i : I) : R) = v * ((b j : I) : R) := by
      refine ⟨(OreLocalization.oreDenom ((b i : I) : R) ⟨((b j : I) : R),
          mem_nonZeroDivisors_of_ne_zero hj⟩ : nonZeroDivisors R),
        OreLocalization.oreNum ((b i : I) : R) ⟨((b j : I) : R),
          mem_nonZeroDivisors_of_ne_zero hj⟩, nonZeroDivisors.coe_ne_zero _, ?_⟩
      exact OreLocalization.ore_eq _ _
    have hsmul : u • b i = v • b j := by
      apply Subtype.ext
      simpa [smul_eq_mul] using huv
    have hrepr : Finsupp.single i u = Finsupp.single j v := by
      have := congrArg b.repr hsmul
      simpa [Module.Basis.repr_self, Finsupp.smul_single] using this
    have h2 := DFunLike.congr_fun hrepr i
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h2
    exact hu h2
  rcases isEmpty_or_nonempty ι with he | hne
  · -- no basis vectors: `I = ⊥`
    refine ⟨0, ?_⟩
    rw [Submodule.span_zero_singleton]
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have : b.repr ⟨x, hx⟩ = 0 := Finsupp.ext fun k => isEmptyElim k
    have hx0 : (⟨x, hx⟩ : I) = 0 := by
      have := congrArg b.repr.symm this
      simpa using this
    exact congrArg Subtype.val hx0
  · -- exactly one basis vector: `I = R ∙ (b i)`
    obtain ⟨i⟩ := hne
    have : Unique ι := uniqueOfSubsingleton i
    refine ⟨((b i : I) : R), ?_⟩
    apply le_antisymm
    · intro x hx
      have hsum := b.sum_repr ⟨x, hx⟩
      rw [Finset.univ_unique] at hsum
      simp only [Finset.sum_singleton] at hsum
      refine Submodule.mem_span_singleton.mpr ⟨b.repr ⟨x, hx⟩ default, ?_⟩
      have := congrArg (fun y : I => (y : R)) hsum
      simpa [Subsingleton.elim (default : ι) i] using this
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (b i).property

end T51Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000051`: a ring is a principal ideal domain iff it is an Ore domain and a free ideal
ring. Stated per this repo's left-handed convention (DART states it on the right); `P65`, `P69`
and `P93` are all plain `RingProperty`s, so the right-handed reading follows by instantiating at
`Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T51 : P65.left R ↔ P69.left R ∧ P93.left R := by
  dsimp [P65, P69, P93]
  constructor
  · rintro ⟨hdom, hpir⟩
    have := hdom
    have := hpir
    have : IsNoetherianRing R := PrincipalIdealRing.isNoetherianRing
    have : StrongRankCondition R := IsNoetherianRing.strongRankCondition R
    exact ⟨⟨hdom, nonempty_oreSet_of_strongRankCondition⟩,
      fun I => Submodule.free_of_isPrincipalIdealRing I, inferInstance⟩
  · rintro ⟨⟨hdom, hore⟩, hfree, _⟩
    have := hdom
    exact ⟨hdom, ⟨fun I => T51Aux.T51_isPrincipal_of_free hore hfree I⟩⟩

end DartLean

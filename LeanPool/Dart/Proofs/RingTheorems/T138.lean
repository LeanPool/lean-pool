/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P109.Def

/-! # Database of Ring Theory logic entry 000138 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type*} [Ring R]

/-- For an idempotent `f`, the principal left ideal `Rf` is a direct summand of `R`, with
complement `R(1 - f)`. -/
theorem isCompl_span_idem (f : R) (hf : IsIdempotentElem f) :
    IsCompl (Ideal.span {f} : Submodule R R) (Ideal.span {1 - f}) := by
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx2
    have h1 : r • f * f = r • f := by
      simp only [smul_eq_mul, mul_assoc, hf.eq]
    have h2 : r • f * f = 0 := by
      rw [← hs]
      simp only [smul_eq_mul, mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero]
    rw [← h1, h2]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.mpr ⟨x * f, ?_, x * (1 - f), ?_, ?_⟩
    · exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
    · exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
    · simp [mul_sub]

/-- DART's `LOG_000138`: "ring is continuous on the right ===> ring is quasi-continuous on the
right".

Both `P92` (continuous) and `P109` (quasi-continuous) are plain `RingProperty`s, so per this
repo's left-handed convention the statement is `P92.left R → P109.left R`. DART states both sides
"on the right" (side code `3` on hypothesis and conclusion alike); that instance is this theorem
at `R := Rᵐᵒᵖ`, since `P.right R` is by definition `P.left Rᵐᵒᵖ`.

Both properties are `CS ∧ (extra condition)` with literally the same CS clause (the shared
`IsCSRing` of `DartLean/Slop/Injectivity/Essential.lean`), so the first conjunct transfers
    unchanged.
The content is the classical implication **C2 ⟹ C3**:

Let `e`, `f` be idempotents with `Re ⊓ Rf = ⊥`. Put `c := f * (1 - e)` and `A := Re`,
`A' := R(1-e)`, `C := Rc`.

* Right multiplication by `1 - e` maps `Rf` onto `C`, and is injective on `Rf`: if
  `x * (1 - e) = 0` then `x = x * e ∈ Re`, so `x ∈ Re ⊓ Rf = ⊥`. Hence `C ≃ₗ[R] Rf`, and `Rf` is
  a direct summand (`isCompl_span_idem`), so **C2** makes `C` a direct summand, say
  `IsCompl C D`.
* `C ≤ A'` (as `c = f • (1 - e)`), and `A ⊔ C = A ⊔ Rf` (because `f = f * e + c` and
  `c = f - f * e`).
* The submodule lattice is modular, so `IsCompl (A ⊔ C) (A' ⊓ D)`:
  `(A ⊔ C) ⊓ A' = C ⊔ (A ⊓ A') = C` gives disjointness against `D`, and
  `C ⊔ (A' ⊓ D) = (C ⊔ D) ⊓ A' = A'` gives `(A ⊔ C) ⊔ (A' ⊓ D) = A ⊔ A' = ⊤`. -/
@[dart_ring_theorem]
theorem T138 : P92.left R → P109.left R := by
  dsimp [P92, P109, RingProperty.left]
  rintro ⟨hcs, hC2⟩
  refine ⟨hcs, ?_⟩
  intro e f he hf hef
  set c : R := f * (1 - e) with hc
  set A : Submodule R R := Ideal.span {e} with hA
  set A' : Submodule R R := Ideal.span {1 - e} with hA'
  set C : Submodule R R := Ideal.span {c} with hC
  -- `Rf` and `Re` are direct summands.
  have hAA' : IsCompl A A' := isCompl_span_idem e he
  have hfsum : ∃ D' : Submodule R R, IsCompl (Ideal.span {f} : Submodule R R) D' :=
    ⟨Ideal.span {1 - f}, isCompl_span_idem f hf⟩
  -- Right multiplication by `1 - e`, restricted to `Rf`.
  set ψ : (Ideal.span {f} : Submodule R R) →ₗ[R] R :=
    (LinearMap.mulRight R (1 - e)).comp (Submodule.subtype _) with hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hzero
    have h0 : x * (1 - e) = 0 := hzero
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    have hxe : x ∈ A := by
      rw [hA, h0]
      exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
    have : x ∈ (⊥ : Submodule R R) := by
      rw [← hef]
      exact Submodule.mem_inf.mpr ⟨hxe, hx⟩
    simpa [Subtype.ext_iff] using this
  have hrange : LinearMap.range ψ = C := by
    rw [hψ, LinearMap.range_comp, Submodule.range_subtype, hC, ← Ideal.submodule_span_eq,
      Submodule.map_span]
    simp [hc]
  have hiso : Nonempty (C ≃ₗ[R] (Ideal.span {f} : Submodule R R)) :=
    ⟨((LinearEquiv.ofInjective ψ hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩
  obtain ⟨D, hD⟩ := hC2 C (Ideal.span {f}) hfsum hiso
  -- `C ≤ A'`.
  have hCA' : C ≤ A' := by
    rw [hC, hA', Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.mem_span_singleton.mpr ⟨f, rfl⟩
  -- `A ⊔ Rf = A ⊔ C`.
  have hsup : A ⊔ (Ideal.span {f} : Submodule R R) = A ⊔ C := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [← Ideal.submodule_span_eq, Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_sup.mpr ⟨f * e, ?_, c, ?_, ?_⟩
      · exact Submodule.mem_span_singleton.mpr ⟨f, rfl⟩
      · exact Submodule.mem_span_singleton_self c
      · simp [hc, mul_sub]
    · refine sup_le le_sup_left ?_
      rw [hC, ← Ideal.submodule_span_eq, Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_sup.mpr ⟨-(f * e), ?_, f, ?_, ?_⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-f, by simp⟩
      · exact Submodule.mem_span_singleton_self f
      · simp [hc, mul_sub, neg_add_eq_sub]
  rw [hsup]
  -- The modular-lattice argument.
  refine ⟨A' ⊓ D, ?_, ?_⟩
  · rw [disjoint_iff, ← inf_assoc, sup_comm A C, sup_inf_assoc_of_le A hCA',
      hAA'.inf_eq_bot, sup_bot_eq]
    exact hD.inf_eq_bot
  · have hA'eq : C ⊔ (A' ⊓ D) = A' := by
      rw [inf_comm A' D, ← sup_inf_assoc_of_le D hCA', hD.sup_eq_top, top_inf_eq]
    rw [codisjoint_iff, sup_assoc, hA'eq, ← codisjoint_iff]
    exact hAA'.codisjoint

end DartLean

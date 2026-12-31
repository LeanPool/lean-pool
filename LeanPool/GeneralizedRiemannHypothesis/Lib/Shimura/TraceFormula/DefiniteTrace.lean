/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Transfer.MarkedPairs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Trace of a Hecke operator on definite algebraic modular forms as orbital sum. -/

@[expose] public section

namespace GRH

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] (𝔑) {W} [AddCommGroup.{0} W]
  [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

/-- The W-valued functions φ on GL_n of the finite adeles with φ(yx) = ξ(y)φ(x) for y in GL_n(E),
right K(𝔑)-invariant, and zero at every x without `IsSignedFrame` x 1. -/
noncomputable abbrev definiteForms :=
  ξ.coindV toFinGL ⊓ .pi {x | ¬IsSignedFrame x 1} ⊥ ⊓ levelSpace (rightRegular ..) (levelGU n 𝔑)

open Set Submodule

attribute [local simp] eigenReflection subset_def countTerm_mk ratConj mul_assoc

/-- The action of the Hecke algebra of level K(𝔑) on `definiteForms` by right translation. -/
noncomputable def definiteForms.rep := Representation.subrepresentation
  ((rightRegular ..).asAlgebraHom.comp (heckeAlgebra n ℂ 𝔑).val).toMonoidHom (definiteForms 𝔑 ξ)
  fun a φ h ↦ ⟨(comap ((rightRegular ..).asAlgebraHom.toLinearMap.flip φ) (_ ⊓ _)).span_le.2
  (by simp_all [↓image_subset_iff, isSignedFrame_mul_iff 1, GUPlus]) a.property.1, a.property.2 h.2⟩

open _root_.Quotient

/-- Trace formula, definite side: for E⁺ ≠ ℚ, 𝔑 neat, W finite-dimensional, the forms are
finite-dimensional and finitely many orbits of definite triples count; if a is regular and
tr ξ(y⁻¹) = ∑_μ w(P, μ) for separable P, then tr a is their orbit sum.

Known result: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish. -/
lemma trace_definiteForms {𝔑} [Module.Finite ℂ W] (hN : IsNeat n 𝔑) a w :
  Module.Finite ℂ (definiteForms 𝔑 ξ) ∧ (countTerm False a w).support.Finite ∧
  (IsRegularHecke a → (∀ y, y.val.charpoly.Separable → (ξ y⁻¹).trace ℂ _ =
  ∑ i, w y.val.charpoly i) → (definiteForms.rep 𝔑 ξ a).trace ℂ _ = ∑ᶠ c,
  countTerm False a w c) := by
  let I := {c : DoubleCosets toFinGL.range (levelGU n 𝔑) // IsSignedFrame c.out 1}
  have finiteFrames : Set.Finite {c : DoubleCosets toFinGL.range (levelGU n 𝔑) |
      IsSignedFrame c.out 1} :=
    (finite_isSignedFrame_classes (isOpen_congruenceGL_span hN.1)).subset
      (fun c hc ↦ ⟨c.out, ⟨1, hc⟩, c.out_eq⟩)
  let : Fintype I := finiteFrames.fintype
  choose c representative e using by
    simpa [← inv_mul_eq_iff_eq_mul, -MonoidHom.coe_range] using
      exists_eq_map_mul_rep_mul (toFinGL (E := E) (n := n)) (levelGU n 𝔑) out_eq
  have D g := by simpa using
    (isSignedFrame_mul_iff (x := (toFinGL (representative g))⁻¹ * g) (ℓ := 1)
      (representative g) (inv_mem (e g).1))
  have i {c} {d : I} := eq_and_eq_one_of_doubleCoset_rep (c := c) out_eq fun _ ↦
    (hN.2 d.property · (by simp))
  refine .imp_right (⟨finite_of_finite_preimage (f := fun ((c : I), y, μ) ↦ ⟦(c.val.out, y⁻¹,
      μ)⟧) ?A
    ?S, fun r hw ↦ .trans · ?_⟩) (trace_eq_weighted_sum (·.val.out) 1 _ (range_subtype _) 1 (s := 1)
    (fun (j : I) g ↦ ite (j = c g) {representative g} ∅) (fun j g y ↦ ?_) (by
    simp +contextual [apply_ite, Subtype.coe_eq_iff, D]) (by tauto) rfl)
  · exact (finite_iUnion fun c : I ↦ (((heckeCosetFn a).hasFiniteSupport.preimage (f :=
      (⟦c.val.out⁻¹ * toFinGL · * c.val.out⟧)) fun y _ z _ h ↦ inv_mul_eq_one.1 (i _ (by
      simpa using QuotientGroup.eq.1 h)).2).prod finite_univ).image (c, ·)).subset (by simp; tauto)
  · use Quotient.ind fun ⟨q, y, μ⟩ ↦ q.inductionOn fun x H ↦ ⟨(⟨_, by simp_all⟩, (_ * _)⁻¹, μ),
      sound
      ⟨(representative x)⁻¹, Prod.ext (QuotientGroup.eq.2 (e x)).symm rfl⟩⟩
  · rw [← indicator_eq_self.2 ?S, ← finsum_mem_def, finsum_mem_range, finsum_curry₃ _ ?A]
    · rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.one_apply, one_mul]
      apply finsum_congr
      intro y
      rw [finsum_eq_sum_of_fintype]
      simp only [countTerm_mk, eigenReflection, ite_false, map_one, ite_eq_left j.property,
        _root_.GRH.γ, inv_inv, MulAut.one_apply, mul_assoc, ← Finset.mul_sum]
      let coefficient : ℂ := heckeCosetFn a (j.val.out⁻¹ * (toFinGL y * j.val.out))
      change coefficient * (ξ y).trace ℂ W = coefficient * ∑ i, w (y⁻¹ : GL n E).val.charpoly i
      by_cases hzero : coefficient = 0
      · rw [hzero, zero_mul, zero_mul]
      · have nonzero : heckeCosetFn a (_root_.GRH.γ y⁻¹ j.val.out) ≠ 0 := by
          simpa only [_root_.GRH.γ, inv_inv, mul_assoc] using hzero
        exact congrArg (coefficient * ·) (by simpa only [inv_inv] using hw y⁻¹ (r nonzero))
    · use fun p q h ↦ (exact h).rec fun g h ↦ by
        grind [i g (by simpa using QuotientGroup.eq.1 congr($h.1).symm), inv_inj, one_smul]
  · constructor
    · by_cases hj : j.val = c g
      · intro hy
        have hy' : y = representative g := by simpa [hj] using hy
        subst y
        convert (levelGU n 𝔑).inv_mem (e g) using 1
        rw [hj]
        group
      · simp [hj]
    · intro member
      let ratio := (representative g)⁻¹ * y
      have productMember : (out (c g))⁻¹ * toFinGL ratio * out j.val ∈ levelGU n 𝔑 := by
        convert (levelGU n 𝔑).mul_mem (e g) member using 1
        simp only [ratio, map_mul, map_inv]
        group
      obtain ⟨sameClass, ratioOne⟩ := i ratio productMember
      have hy : y = representative g := (inv_mul_eq_one.1 ratioOne).symm
      simp [sameClass.symm, hy]

end GRH

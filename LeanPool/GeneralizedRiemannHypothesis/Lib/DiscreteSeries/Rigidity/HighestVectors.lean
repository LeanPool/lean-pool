/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Set.Finite.List
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.CommonEigenvectors
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.CasimirBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Supporting lemmas (textbook or folklore).

Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic vectors
(known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Highest weight vectors exist; filtration steps are spanned by lowering words,
finite-dimensional. -/

@[expose] public section

namespace GRH

open Finset Pi Submodule Module GlModule LinearMap End
variable {n} [Fintype n] {H} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε} {l :
  HCParam ε} {ρ : GlModule n H} {ν x s g} (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]

/-- For a list of index pairs (a, b), the vector ν + Σ (e_a − e_b): the weight of the product of
the E_ab applied to a vector of weight ν. -/
noncomputable def wordWeight (ν : n → ℤ) :=
  List.foldr (fun (a, b) ↦ (· + (single a 1 - single b 1))) ν

attribute [local simp] word wordWeight map_single_mul_single add_smul HCParam.IsKHighest
  hasEigenvalue_iff Submodule.eq_bot_iff
local add_aesop_rules 1% (by rw [apply_apply_eq_swap_add_bracket])

lemma HCParam.exists_highest_vector (W : Submodule ℂ H) [Module.Finite ℂ W] (h0 : W ≠ ⊥)
    (hW : ∀ a b, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule) :
    ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧ (∀ a, ρ.E a a v = μ a • v) ∧ ρ.IsCompactPrimitive l v := by
  let weights : Set (n → ℂ) := {μ | ∃ v ∈ W, v ≠ 0 ∧ ∀ a, ρ.E a a v = μ a • v}
  have finite : weights.Finite := by
    refine (Set.Finite.pi' fun a ↦ finite_hasEigenvalue (restrict _ (hW a a rfl))).subset ?_
    rintro μ ⟨v, hv, hv0, hμ⟩ a
    exact hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩)
      ⟨mem_eigenspace_iff.2 (Subtype.ext (hμ a)), by simpa⟩
  have nonempty : weights.Nonempty := by
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 h0
    exact (exists_eigenvector_of_commute _ (hW · _ rfl) (by aesop) (U := ⊥) bot_ne_top).imp
      fun _ ⟨_, weightVector⟩ ↦ weightVector
  obtain ⟨μ, ⟨v, hv, hv0, hμ⟩, maximal⟩ :=
    weights.exists_max_image (fun μ ↦ ((↑) ∘ l ⬝ᵥ μ).re) finite nonempty
  refine ⟨μ, v, hv, hv0, hμ, fun a b equal increasing ↦ by_contra fun nonzero ↦ ?_⟩
  have member : μ + (single a 1 - single b 1) ∈ weights :=
    ⟨ρ.E a b v, hW a b equal hv, nonzero, by
      intro c
      have distinct : a ≠ b := fun equality ↦ (lt_irrefl (l a)) (equality ▸ increasing)
      have commute :
          ρ.E c c (ρ.E a b v) =
            ρ.E a b (ρ.E c c v) +
              ((if c = a then ρ.E c b else 0) v - (if b = c then ρ.E a c else 0) v) := by
        simpa [map_single_mul_single] using
          ρ.apply_apply_eq_swap_add_bracket (Matrix.single c c 1) (Matrix.single a b 1) (x := v)
      rw [commute, hμ c, map_smul]
      by_cases left : c = a <;> by_cases right : c = b <;>
        simp [left, right, distinct, eq_comm (a := b), add_smul]⟩
  exact (maximal _ member).not_gt (by simpa)

include hx

lemma HCParam.IsKHighest.E_word_eq_wordWeight_smul w a : ρ.E a a (ρ.word w x) =
  (wordWeight ν w a : ℂ) • ρ.word w x ∧
  |wordWeight ν w a - ν a| ≤ w.length := by
  induction w <;> constructor <;> [aesop; aesop; aesop; (simp_all; grind)]

include hg

/-- Let l have distinct entries and x be K-highest. A subspace that is stable under the compact
lowering operators and contains all words of length ≤ s in the E_ab applied to x contains
M_s, where M_0 = U(𝔨)x, M_{s+1} = M_s + 𝔤M_s. -/
lemma HCParam.IsKHighest.filtration_le_of_word_mem : let Q T := ∀ a b, ε a = ε b → l a < l b →
    T ∈ (ρ.E a b).invtSubmodule
  ∀ T, Q T → (∀ w, w.length ≤ s → ρ.word w x ∈ T) → ρ.filtration ε x s ≤ T := by
  intro Q T o g
  have k r {T} : Q T → Q ((pi (Prod.map ε ε ⁻¹' r) fun _ ↦ T).comap (.pi ρ.E.uncurry)) := by aesop
  induction s generalizing T with
  | zero =>
    apply sInf_le_of_le _ (sInf_le (s := {T | Q T ∧ x ∈ T}) (by simp_all))
    simpa using fun a b e y u T o t ↦ u _ (k (.diagonal _) o)
      (by simp_all; grind [smul_mem, zero_mem, HasGap]) (a, b) e
  | succ s inductionHypothesis =>
    simp! only [filtration, sup_le_iff, iSup_le_iff, map_le_iff_le_comap]
    exact ⟨by grind, fun a b _ ↦
      (inductionHypothesis _ (k ⊤ o) (fun w e p _ ↦ g (w.cons p) (by simpa)) · (a, b) ⟨⟩)⟩

lemma HCParam.IsKHighest.finite_filtration (h : IsUnitaryCasimirGe l ρ) s :
  Module.Finite ℂ (ρ.filtration ε x s) := s.rec (.of_fg ((fg_span ((((List.finite_length_le _
  (l ⬝ᵥ (ν + ν + l) + l.casimirKValue ν).toNat).image (ρ.word · x)).insert 0).subset (by
  rintro _ ⟨m, w, _, rfl⟩; by_contra
  obtain ⟨_, t⟩ := dotProduct_self_star_nonneg (l + wordWeight ν w), (sum_le_sum fun a _ ↦
    single_le_sum (a := a) (by aesop) (by simp)).trans congr($(casimirK_eq_smul_of_mem_filtration m
    hx.casimirK_eq_smul ▸ h.inner_casimir _).re).ge
  simp_all [star_trivial, hx.E_word_eq_wordWeight_smul, norm_smul, mul_pow, ← sum_mul,
    ← Complex.ofReal_pow, -word]
  simp_all [dotProduct]; norm_cast at t; grind : ↑(ρ.filtration ε x 0) ∩ (ρ.word · x) ''
  {w | w.length ≤ l ⬝ᵥ (ν - wordWeight ν w)} ⊆ _))).of_le (hx.filtration_le_of_word_mem _ (fun a b e
  c ↦ mapsTo_span fun _ ⟨t, w, _⟩ ↦ ⟨E_mem_filtration t e, w.cons (a, b), by simp_all; lia⟩)
  fun | [], _ => subset_span ⟨self_mem_filtration, [], by simp⟩))) fun _ _ ↦ finite_sup ..

end GRH

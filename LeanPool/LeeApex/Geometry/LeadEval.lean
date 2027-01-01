/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.BezoutMass
public import LeanPool.LeeApex.Geometry.LeadCoords

/-! Evaluation rank bounds for polynomial families restricted to prime components. -/

@[expose] public section

namespace Thresholds.Geo

open Module

variable {K L U V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]

theorem restriction_rank_le (F : U →ₗ[K] V) :
    Set.finrank L (Set.range F) ≤ finrank K F.range := by
  rw [Set.finrank, ← LinearMap.coe_range]
  exact Submodule.finrank_span_le_finrank F.range
    (Module.Finite.iff_fg.mp F.finiteDimensional_range)

variable [Fintype K]

/-- Every nonempty affine fibre has the size of the kernel. Its exact
probability over K is bounded above using the geometric rank over L. -/
theorem restriction_chance (F : U →ₗ[K] V) (z : V) :
    Clean.prob {x | F x = z} ≤ (Fintype.card K : ℝ) ^ (-(Set.finrank L (Set.range F) : ℝ)) := by
  have hf : {x | F x = z}.ncard ≤ Nat.card F.ker := by
    by_cases hz : z ∈ F.range
    · obtain ⟨u, rfl⟩ := hz
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr (F.toAddMonoidHom.fiberEquivKer u)).le
    · have he : {x | F x = z} = ∅ := by
        ext x
        exact iff_false_intro (fun h => hz ⟨x, h⟩)
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  calc
    _ ≤ (Nat.card F.ker : ℝ) / Nat.card U :=
      div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
    _ = (Fintype.card K : ℝ) ^ (-(finrank K F.range : ℝ)) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := F.ker),
        Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card,
        Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_sub (zero_lt_one.trans_le hq), ← F.finrank_range_add_finrank_ker, Nat.cast_add]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq
      (neg_le_neg (by exact_mod_cast restriction_rank_le (L := L) F))

theorem restriction_lower (F : U →ₗ[K] V) (z : V) {r : ℝ}
    (hr : r ≤ (Set.finrank L (Set.range F) : ℝ)) :
    Clean.prob {x | F x = z} ≤ (Fintype.card K : ℝ) ^ (-r) := by
  apply (restriction_chance (L := L) F z).trans
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fintype.one_lt_card (α := K)).le) (neg_le_neg hr)

end Thresholds.Geo

/-! Probability bounds for polynomial families containing all low - degree polynomials
in an algebraically independent coordinate block. -/

noncomputable section
namespace Thresholds.Geo
open Module MvPolynomial

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]
  {u d : ℕ} {p : Ideal (MvPolynomial σ L)} {e : τ → σ}
  {U : Submodule K (MvPolynomial σ K)} [FiniteDimensional K U]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Extend coefficients of a polynomial family and reduce its values modulo `p`. -/
def modIdeal (p : Ideal (MvPolynomial σ L)) (F : V →ₗ[K] MvPolynomial σ K) :
    V →ₗ[K] (MvPolynomial σ L ⧸ p) :=
  ((Ideal.Quotient.mkₐ K p).comp (mapAlgHom (Algebra.ofId K L))).toLinearMap.comp F

theorem modIdeal_apply (p : Ideal (MvPolynomial σ L)) (F : V →ₗ[K] MvPolynomial σ K)
    (x : V) : modIdeal p F x = Ideal.Quotient.mk p (MvPolynomial.map (algebraMap K L) (F x)) :=
  rfl

variable [FiniteDimensional K V]

theorem prob_of_modIdeal_rank [Fintype K] (p : Ideal (MvPolynomial σ L))
    (F : V →ₗ[K] MvPolynomial σ K) {r : ℕ} (hr : r ≤ finrank K (modIdeal p F).range) :
    Clean.prob {x : V | MvPolynomial.map (algebraMap K L) (F x) ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(r : ℝ)) := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  refine restriction_lower (L := K) (modIdeal p F) 0 ?_
  rw [Set.finrank, ← LinearMap.coe_range, Submodule.span_eq]
  exact_mod_cast hr

/-- Independent coordinates preserve the rank of any polynomial subspace in them. -/
theorem modIdeal_rank_of_rename {ι : Type*} {c : ι → σ}
    (F : V →ₗ[K] MvPolynomial σ K) (A : Submodule K (MvPolynomial ι K))
    (hc : AlgebraicIndependent L (fun i => Ideal.Quotient.mk p (X (c i))))
    (hA : ∀ f ∈ A, rename c f ∈ F.range) :
    finrank K A ≤ finrank K (modIdeal p F).range := by
  let E := ((Ideal.Quotient.mkₐ K p).comp (mapAlgHom (Algebra.ofId K L))).comp (rename c)
  have hE : Function.Injective E := by
    have he : E = aeval (fun i => Ideal.Quotient.mk p (X (c i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      change Ideal.Quotient.mk p (MvPolynomial.map (algebraMap K L) (rename c (X i))) = _
      rw [rename_X, map_X]
    rw [he]
    exact algebraicIndependent_iff_injective_aeval.mp
      (hc.restrictScalars (algebraMap K L).injective)
  let G : A →ₗ[K] (modIdeal p F).range := E.toLinearMap.restrict (by
    intro f hf
    obtain ⟨v, hv⟩ := hA f hf
    refine ⟨v, ?_⟩
    rw [modIdeal_apply, hv]
    rfl)
  apply LinearMap.finrank_le_finrank_of_injective (f := G)
  intro f g h
  exact Subtype.ext (hE (congrArg Subtype.val h))

/-- Each independent monomial of degree at most `d` imposes one constraint over `K`. -/
theorem contains_bound [Fintype K] (hi : indepOn p e u)
    (hu : ∀ (c : Fin u → τ) (f : MvPolynomial (Fin u) K), f.totalDegree ≤ d →
      rename (e ∘ c) f ∈ U) :
    Clean.prob {f : U | MvPolynomial.map (algebraMap K L) f.val ∈ p} ≤
      (Fintype.card K : ℝ) ^ (-(((u + d).choose u : ℕ) : ℝ)) := by
  obtain ⟨c, hc⟩ := hi
  refine prob_of_modIdeal_rank p U.subtype ?_
  have hr := modIdeal_rank_of_rename (p := p) (c := e ∘ c) U.subtype
    (restrictTotalDegree (Fin u) K d) hc (by
      intro f hf
      exact ⟨⟨_, hu c f ((mem_restrictTotalDegree _ _ _).mp hf)⟩, rfl⟩)
  rw [Bezout.count_piece, Fintype.card_fin, Nat.add_comm d u] at hr
  exact hr

end Thresholds.Geo
end

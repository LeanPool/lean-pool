/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Reduction.Defs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Transference.MassBasic

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Continuous automorphic functions on definite groups are rapidly decreasing, by compactness. -/

@[expose] public section

namespace GRH

open Function Space EuclideanSpace Matrix.Norms.L2Operator

/-- The shortest vector length, cut off at 1 (`Space.firstMinimum`), of the lattice of V ⊕ W at (g,
h) is at least the minimum of those of V at g and W at h. -/
lemma inf_le_firstMinimum_sum {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {s s' g h} {V :
  Space E n s} {W : Space E n' s'} : (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
  ((V.sum W).move (.sum (g, h))).firstMinimum := by
  simp only [↓le_firstMinimum_iff, min_le_iff, firstMinimum_le_one, or_self, ne_eq, ne_iff,
    Pi.zero_apply, Sum.exists, true_and]
  use fun y a ↦ .imp ?_ ?_ <;> intro <;> grw [firstMinimum_le _ (ne_iff.2 ‹_›)] <;>
    simp_all only [baseLattice, ↓move_vecAtPoint, ← map_inv, Prod.inv_mk, G.mat_sum,
      vecAtPoint, sum,
      val_blockGL_apply, Matrix.coe_units_inv, comp_def, LinearMap.coe_comp, LinearMap.coe_mk,
      AddHom.coe_mk, comp_apply, Matrix.mulVecBilin_apply, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl, Matrix.mulVec_mulVec, Sum.elim_inr,
      Matrix.zero_mul, Sum.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, archCoords, AddMonoidHom.mk'_apply, norm_eq, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Finset.sum_add_distrib, implies_true] <;> gcongr <;>
    simp only [le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;> positivity

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] {s} {V : Space E n s} {F M B K}

lemma one_le_height g : 1 ≤ V.height g := by simp [height, one_le_inv₀, firstMinimum_pos]

@[simp] lemma height_pos g : 0 < V.height g := by grind [one_le_height]

attribute [local simp] le_of_lt mul_assoc

/-- For compact K ⊆ G there is C ≥ 1 with ht(k) ≤ C·ht(g) whenever g⁻¹γk ∈ K for some γ ∈ Γ. -/
lemma exists_height_le_mul (h : IsCompact K) :
    ∃ C ≥ 1, ∀ γ g k, g⁻¹ * V.ratEmbed γ * k ∈ K → V.height k ≤ C * V.height g := by
  obtain ⟨⟨c, hc, H⟩, R, hR⟩ := V.exists_smul_mulVec_mem_latticeBall (h.image_auto (·.2)),
    h.exists_bound_of_continuousOn (f := (·.1 · |>.val.val)) (by fun_prop)
  use 1 ⊔ c * R, by simp, fun γ g k m ↦ inv_le_of_inv_le₀ (by simp) ?_
  simp only [height, mul_inv_rev, inv_inv, le_firstMinimum_iff, fieldLe, le_max_iff,
    firstMinimum_le_one, true_or, ne_eq, true_and]
  use (H ⟨_, m, rfl⟩ (norm_le_pi_norm _) · · |>.elim fun p q b ↦ by grw [firstMinimum_le p (by
    simpa [*] using! (smul_ne_zero_iff_ne γ).2 b), q, hR _ m, ← le_max_right])

lemma exists_mul_height_pow_le (h : IsCompact K) C : ∃ D, ∀ g, ∀ γ ∈ V.Γ, γ * g ∈ K →
  C * V.height g ^ B ≤ D :=
  ⟨_, fun _ _ ⟨γ, _⟩ ↦ by grw [le_abs_self C, (exists_height_le_mul h).choose_spec.2 γ 1] <;> aesop⟩

lemma IsRapid.bounded : V.IsRapid F → ∃ C, ∀ g, ‖F g‖ ≤ C := (by simpa using · 0)

lemma IsRapid.mul : V.IsRapid F → V.IsModerate M → V.IsRapid (M * F)
  | h, ⟨C, _, b⟩, _ => ⟨_, (by
    simp only [Pi.mul_apply, Complex.norm_mul, mul_assoc]
    grw [b ·, le_abs_self C, mul_mul_mul_comm, ← pow_add, mul_assoc, (h _).choose_spec] <;> simp)⟩

lemma IsRapid.comp_mul_right (h : V.IsRapid F) {x} : V.IsRapid (F <| · * x) | B => ⟨_, (by
  grw [(exists_height_le_mul isCompact_singleton).choose_spec.2 1 _ ·, mul_pow, mul_left_comm,
    le_abs_self (_ ^ B), (h B).choose_spec] <;> aesop)⟩

lemma IsRapid.integrable : V.IsRapid F → Continuous F → MeasureTheory.Integrable F V.quotMeasure :=
  (IsBoundedMeasurable.of ·.bounded · |>.memLp_top.integrable le_top)

/-- The automorphic functions of rapid decay for the space V, as a subrepresentation of the
complex functions on G under right translation by G_f. -/
noncomputable def rapidFunctions (V : Space E n s) : Subrepresentation (finRightRep E s) := by
  let carrier : Set (G E s → ℂ) := {f | V.IsAutomorphic f ∧ V.IsRapid f}
  refine ⟨.ofLinearComb carrier ⟨0, isAutomorphic_const .., fun B ↦ ⟨0, by simp⟩⟩ ?_, ?_⟩
  · intro f hf g hg u v
    refine ⟨?_, ?_⟩
    · simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using hf.1.map₂ hg.1 (u * · + v * ·)
    · intro B
      obtain ⟨C, hfBound⟩ := hf.2 B
      obtain ⟨D, hgBound⟩ := hg.2 B
      refine ⟨‖u‖ * C + ‖v‖ * D, fun x ↦ ?_⟩
      calc
        _ ≤ (‖u • f x‖ + ‖v • g x‖) * V.height x ^ B :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (height_pos (V := V) x).le _)
        _ = ‖u‖ * (‖f x‖ * V.height x ^ B) + ‖v‖ * (‖g x‖ * V.height x ^ B) := by
          simp only [norm_smul, add_mul, mul_assoc]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hfBound x) (norm_nonneg u))
          (mul_le_mul_of_nonneg_left (hgBound x) (norm_nonneg v))
  · intro _ _
    exact .imp (·.comp_mul_right _) (·.comp_mul_right)

end Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] {s} {V : Space E n s} {F}

lemma Space.isRapid_of_isCocompact : Continuous F → V.Γ.FixesLeft F → V.Γ.Cocpt → V.IsRapid F
  | c, h, ⟨_, K, H⟩, _ => ⟨_, (H · |>.elim fun γ _ ↦ by grw [← h γ, (K.exists_bound_of_continuousOn
    c.continuousOn).choose_spec,
    (exists_mul_height_pow_le K _).choose_spec _ γ] <;> simp_all [le_of_lt])⟩

lemma Space.IsAutomorphic.mem_rapidFunctions (h : V.IsAutomorphic F) (d : ∀ i j, s i =
  s j := by simp) :
  F ∈ V.rapidFunctions :=
      ⟨h, isRapid_of_isCocompact h.continuous h.rat_mul (V.exists_isCompact_of_definite d)⟩

end GRH

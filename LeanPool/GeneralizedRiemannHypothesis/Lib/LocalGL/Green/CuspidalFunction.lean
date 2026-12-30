/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Green.InductionMean

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: The Brauer lift is a virtual character; cuspidal times Steinberg is induced from a
torus (known result; see Lib.LocalGL.Green.CuspidalInnerProduct).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Adjoint of multiplication; it is a derivation for cuspidal functions (Zelevinsky). Möbius
function (Steinberg) lives on semisimple classes; minus the Brauer lift divided by `constOne` is
cuspidal. -/

@[expose] public section

namespace GRH

attribute [local simp] Finset.mul_sum Hall.IsCuspidal Hall.blockAverage_of_dim_eq_zero
  Hall.rankInner Hall.skew

variable {k} [Field k] [Finite k] {F H c f : Hall k} {d n} {o : SimClass k} (hc :
  c.IsCuspidal) (hd : d ≠ 0)

lemma Hall.rankInner_mul_eq_rankInner_skew (hf : ∀ c, c.dim ≠ d → f c = 0) :
  rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by
  rw [mul_comm, rankInner_mul_eq_sum_skew,
    Finset.sum_eq_single (n, d)] <;> simp +contextual (disch := simp; lia) [*]

omit [Finite k] in
lemma Hall.simClassOf_eq_of_dim_zero (h : o.dim = 0) : o = simClassOf (0 :
  Module.End k (Fin 0 → k)) := simClassOf_out o ▸ simClassOf_eq_of_equiv (h ▸ 1) (by subsingleton)

@[simp] lemma Hall.mul_apply_of_dim_zero (h : o.dim = 0) : (F * H) o = F o * H o := by
  simpa [simClassOf_eq_of_dim_zero, h] using star_inj.2 (rankInner_mul_eq_sum_skew 0 1 F H)

include hc hd

lemma Hall.rankInner_mul_of_isCuspidal : rankInner d c (F * H) =
  rankInner d c F * rankInner 0 constOne H + rankInner 0 constOne F * rankInner d c H := by
  have := star_inj.2 (rankInner_mul_eq_sum_skew d c F H)
  rw [Finset.sum_eq_add (d, 0) (0, d)] at this
  · simpa [← finMean_conj, finMean, Finset.sum_mul, field, _root_.mul_assoc, _root_.mul_comm,
      _root_.mul_left_comm] using this
  all_goals
    first
    | solve | simp_all
    | simp only [Finset.mem_antidiagonal, ne_eq, rankInner, skew, and_imp, Prod.forall,
        Prod.mk.injEq, not_and]
      intro a b sum neqLeft neqRight
      have leftNonzero : a ≠ 0 := by omega
      have rightNonzero : b ≠ 0 := by omega
      have vanishes (g₁ : (Module.End k (Fin a → k))ˣ) (g₂ : (Module.End k (Fin b → k))ˣ) :
          c.blockAverage (simClassOf g₁.val) (simClassOf g₂.val) = 0 :=
        hc _ _ (by simpa using leftNonzero) (by simpa using rightNonzero)
      simp [vanishes]

lemma Hall.skew_of_isCuspidal : skew d f c = rankInner d f c • 1 := by aesop

lemma Hall.skew_mul : skew d c (F * H) = skew d c F * H + F * skew d c H := by
  ext; simp [mul_simClassOf]
  simp [blockAverage_mul, finMean_sum, @id (finMean _ = _) (rankInner_mul_of_isCuspidal hc hd)]

omit hc hd

namespace Hall

open Module Finset StableSubspace Submodule LinearMap ComplexConjugate End Polynomial

-- Crapo; cf. P. Hall, Krasula arXiv 2403.05656, Lemma 23.

lemma crapo_complementation {L} [Lattice L] [BoundedOrder L] [IsModularLattice L] [Fintype L] {μ :
  L → ℂ} (M : ∀ X ≠ ⊥, ∑ U with U ≤ X, μ U = 0) (h : μ ⊤ ≠ 0) (W : L) : IsComplemented W :=
  (exists_maximal_of_wellFoundedGT _ ⟨⊥, by simp⟩).imp fun C ⟨d, m⟩ ↦ ⟨d,
  codisjoint_iff_le_sup.2 (by_contra (h ∘ (wellFounded_lt.1 ⊤).rec fun U _ _ _ ↦ by rw [← M U,
  ← @sum_sdiff L _ {A | A ≤ U ⊓ (W ⊔ C)}, M, sum_eq_single U] <;> grind [Ne.lt_of_le, disjoint_iff,
  le_sup_left, le_sup_right, le_inf_iff, d.disjoint_sup_right_of_disjoint_sup_left (c := U)]))⟩

variable {k : _} {V K} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] {g :
  End k V} {o : SimClass k} (B : Hall k) [Field K] [Algebra k K] (η : K → ℂ)

lemma mu_mul_constOne : moebius * constOne = (1 : Hall k) := by grind [isUnit_constOne]

lemma sum_inverse_constOne : ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) =
  (1 : Hall k) (simClassOf g) := by rw [← mu_mul_constOne]; simp [mul_simClassOf]

attribute [local simp] mul_simClassOf sum_filter projection_apply_of_mem_left greenCuspidal
  aroots_mul charpoly_monic Monic.ne_zero sum_inverse_constOne

lemma isSemisimple_of_mu_ne_zero (h : moebius (simClassOf g) ≠ 0) : g.IsSemisimple :=
  isSemisimple_iff'.2
  (@crapo_complementation _ _ _ ⟨(sup_inf_le_assoc_of_le ·.val)⟩ fintypeStableSubspace _
      (fun X n ↦ by
  simpa +contextual [n, by simpa using sum_comap (g := endOnSub X) X.val.subtype (by aesop)]
    using! sum_inverse_constOne (g := endOnSub X)) (by rwa [simClassOf_eq_of_equiv topEquiv]))

@[simp] lemma mu_apply_of_dim_zero (h : o.dim = 0) :
  moebius o = 1 := by simpa [*] using congr($mu_mul_constOne o)

@[simp↓]
lemma blockAverage_mulMu a b : B.mulMu.blockAverage a b =
  moebius a * moebius b * B (simClassOf (b.out.2.prodMap a.out.2)) := by
  have delta : blockAverage moebius a = moebius a • moebius := by
    apply isUnit_constOne.mul_right_cancel
    simp only [Algebra.smul_mul_assoc]
    ext _ b
    apply congrFun (isUnit_constOne.mul_right_cancel _) a
    ext _ g
    have mackey := blockAverage_mul moebius constOne g b
    simp_all [blockAverage_simClassOf, ite_and]
  have mean : moebius a * moebius b = moebius.blockAverage a b := by
    simp [delta]
  rw [mean]
  change finMean (fun x ↦ B.mulMu (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))) =
    finMean (fun x ↦ moebius (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))) *
      B (simClassOf (b.out.2.prodMap a.out.2))
  conv_rhs => rw [_root_.mul_comm, ← finMean_const_mul]
  apply congrArg finMean
  funext x
  simp only [mulMu, mul_eq_mul_right_iff, or_iff_not_imp_right]
  intro
  obtain ⟨C, c, h⟩ :=
    isSemisimple_iff.1 (isSemisimple_of_mu_ne_zero ‹_›) (.prod ⊥ ⊤) fun _ ↦ by aesop
  rcases projection_apply_mem h, (isIdempotentElem_projection h).ker_mem_invtSubmodule_iff.1
    (by simpa)
  rw [simClassOf_eq_of_equiv (.ofInjectiveEndo (.prod (fst ..) (snd .. ∘ₗ projection _ _ h)) _)
    _] <;> simp_all [injective_iff_map_eq_zero, Prod.ext_iff, ↓mem_prod, DFunLike.ext_iff]

@[simp] lemma conj_mu : ∀ c : SimClass k, conj (moebius c) = moebius c := congrFun
  (isUnit_constOne.mul_right_cancel (ext (by simp [← map_sum])))

@[simp] lemma greenCuspidal_mul_constOne :
  greenCuspidal k η * constOne = -brauerLift k η := by
  suffices key : greenCuspidal k η + moebius * brauerLift k η = 0 by
    grind [mu_mul_constOne]
  ext _ g
  calc
    _ = brauerLift k η (simClassOf g) *
        ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) := by
      suffices terms : ∀ W : StableSubspace g,
          (brauerLift k η).mulMu (simClassOf W.endOnSub) +
              moebius (simClassOf W.endOnSub) * ((W.endOnQuot.charpoly.aroots K).map η).sum =
            ((g.charpoly.aroots K).map η).sum * moebius (simClassOf W.endOnSub) by
        simpa [← sum_add_distrib, mul_sum, greenCuspidal, mul_simClassOf,
          -sum_inverse_constOne] using sum_congr (s₁ := univ) rfl fun W _ ↦ terms W
      intro W
      simp [← charpoly_endOnSub_mul_endOnQuot g W, field, charpoly_monic, Monic.ne_zero,
        aroots_mul]
    _ = 0 := by simp +contextual [← g.charpoly_natDegree, sum_inverse_constOne, charpoly_monic]

lemma greenCuspidal_eq_zero_of_dim_lt_one c : c.dim < 1 →
  greenCuspidal k η c = 0 := by simp_all [simClassOf_eq_of_dim_zero]

lemma isCuspidal_greenCuspidal : (greenCuspidal k η).IsCuspidal := by
  intro a b ha hb
  rw [← simClassOf_out a, ← simClassOf_out b, greenCuspidal, blockAverage_mul]
  simp_all [blockAverage, -simClassOf_out, charpoly_prodMap, mul_add, ← mul_sum, ← sum_mul,
    _root_.mul_assoc, mul_simClassOf, charpoly_monic, Monic.ne_zero, aroots_mul,
    sum_add_distrib, sum_inverse_constOne]

end Hall

end GRH

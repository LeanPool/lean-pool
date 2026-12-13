/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.NotUniversal

-- Modified by Lean Pool contributors for this port.

/-!
# Several code blocks: Eastin and Knill's Corollary 1

Take several code blocks `b`, each with its own code `P b` on its sites `i`, and cut the whole
system into parts: part `i` holds site `i` of every block. A transversal gate acts on each part
separately. The code of the whole system, `blockCode P`, is the tensor product of the block
codes. If each block code detects every error on a single site, the whole code detects every
error on a single part: an operator on a part is a sum of products of single-site operators,
one per block, and each product is sandwiched block by block. So the two theorems apply to the
parts, with one unitary per part.
-/

@[expose] public section

open Matrix

namespace EastinKnill

section

variable {β : Type*} [Fintype β] [DecidableEq β] {W : β → Type*} [∀ b, Fintype (W b)]
  [∀ b, DecidableEq (W b)]

omit [DecidableEq β] [∀ b, Fintype (W b)] [∀ b, DecidableEq (W b)] in
lemma piKron_smul (c : β → ℂ) (A : (b : β) → Matrix (W b) (W b) ℂ) :
    piKron (fun b => c b • A b) = (∏ b, c b) • piKron A := by
  ext x y
  simp [Finset.prod_mul_distrib]

omit [DecidableEq β] [∀ b, Fintype (W b)] in
lemma single_eq_piKron (u v : (b : β) → W b) :
    single u v (1 : ℂ) = piKron fun b => single (u b) (v b) 1 := by
  ext x y
  simp only [piKron_apply, single_apply]
  by_cases h : u = x ∧ v = y
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [h, ite_false]
    have : ∃ b, ¬(u b = x b ∧ v b = y b) := by
      by_contra! hc
      exact h ⟨funext fun b => (hc b).1, funext fun b => (hc b).2⟩
    obtain ⟨b, hb⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])).symm

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)] [∀ b i, DecidableEq (Y b i)]

/-- Regrouping the coordinates of the whole system from parts to blocks. -/
def regroup : ((i : ι) → (b : β) → Y b i) ≃ ((b : β) → (i : ι) → Y b i) :=
  Equiv.piComm _

omit [Fintype ι] [DecidableEq ι] [DecidableEq β]
  [∀ b i, Fintype (Y b i)] [∀ b i, DecidableEq (Y b i)] in
lemma blockCode_eq (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ) :
    blockCode P = (piKron P).submatrix regroup regroup := rfl

omit [∀ b i, DecidableEq (Y b i)] in
lemma isCodeProjector_blockCode {P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ}
    (hP : ∀ b, IsCodeProjector (P b)) : IsCodeProjector (blockCode P) where
  isSelfAdjoint := by
    change (blockCode P)ᴴ = blockCode P
    rw [blockCode_eq, conjTranspose_submatrix, piKron_conjTranspose]
    exact congrArg (fun A => (piKron A).submatrix regroup regroup)
      (funext fun b => (hP b).isSelfAdjoint)
  isIdempotentElem := by
    change blockCode P * blockCode P = blockCode P
    rw [blockCode_eq, submatrix_mul_equiv, piKron_mul]
    exact congrArg (fun A => (piKron A).submatrix regroup regroup)
      (funext fun b => (hP b).isIdempotentElem.eq)

omit [DecidableEq β] [∀ b i, Fintype (Y b i)] in
/-- A product of single-site operators, one per block, on part `i`, is the product over blocks of
those operators on site `i` of each block. -/
lemma onSite_piKron (i : ι) (f : (b : β) → Matrix (Y b i) (Y b i) ℂ) :
    onSite (X := fun i => (b : β) → Y b i) i (piKron f) =
      (piKron fun b => onSite (X := Y b) i (f b)).submatrix regroup regroup := by
  ext x y
  simp only [submatrix_apply, onSite_apply, piKron_apply, regroup, Equiv.piComm_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := congrFun (congrFun (piKron_one (X := fun b => Y b j)) (x j)) (y j)
  rw [piKron_apply] at this
  exact this.symm

lemma detects_blockCode {P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ}
    (hdet : ∀ b, DetectsSingleSiteErrors (P b)) :
    DetectsSingleSiteErrors (X := fun i => (b : β) → Y b i) (blockCode P) := by
  intro i E
  -- products of single-site operators, one per block
  have hprod : ∀ f : (b : β) → Matrix (Y b i) (Y b i) ℂ, ∃ c : ℂ,
      blockCode P * onSite (X := fun i => (b : β) → Y b i) i (piKron f) * blockCode P =
        c • blockCode P := by
    intro f
    choose c hc using fun b => hdet b i (f b)
    refine ⟨∏ b, c b, ?_⟩
    rw [onSite_piKron, blockCode_eq, submatrix_mul_equiv, submatrix_mul_equiv, piKron_mul,
      piKron_mul]
    rw [show (fun b => P b * onSite i (f b) * P b) = fun b => c b • P b from funext hc,
      piKron_smul]
    rfl
  -- every operator on the part is a sum of such products
  choose c hc using fun u v : (b : β) → Y b i => hprod fun b => single (u b) (v b) 1
  refine ⟨∑ u, ∑ v, E u v * c u v, ?_⟩
  conv_lhs => rw [matrix_eq_sum_single E]
  rw [← onSiteHom_apply, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show single u v (E u v) = E u v • single u v (1 : ℂ) by rw [smul_single, smul_eq_mul,
    mul_one], map_smul, onSiteHom_apply, single_eq_piKron, mul_smul_comm, smul_mul_assoc, hc u v,
    smul_smul]

/-- Eastin and Knill's Corollary 1 proves non-universality for several code blocks that detect
single-site errors when the combined code has dimension at least two. Blore's Lean formulation
gives a uniform entrywise gap on the combined code over arbitrary complex rescalings of
logical transversal gates. It also proves finiteness up to scalar for every combined code rank
by applying the phase-corrected finiteness argument to the transversal parts. -/
theorem eastin_knill_transversal (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ)
    (hP : ∀ b, IsCodeProjector (P b)) (hdet : ∀ b, DetectsSingleSiteErrors (P b)) :
    (∃ S : Set ((i : ι) → Matrix.unitaryGroup ((b : β) → Y b i) ℂ), S.Finite ∧
        (∀ g ∈ S, IsLogical (blockCode P) g) ∧
        ∀ g, IsLogical (blockCode P) g →
          ∃ g' ∈ S, ∃ z : ℂ, transversal g * blockCode P = z • (transversal g' * blockCode P)) ∧
      (2 ≤ (blockCode P).rank →
        ∃ V ∈ Matrix.unitaryGroup ((i : ι) → (b : β) → Y b i) ℂ,
          V * blockCode P = blockCode P * V ∧
            ∃ ε > 0, ∀ g, IsLogical (blockCode P) g → ∀ z : ℂ, ∃ x y,
              ε ≤ ‖(z • (transversal g * blockCode P) - V * blockCode P) x y‖) :=
  ⟨finitely_many_logical_gates _ (isCodeProjector_blockCode hP) (detects_blockCode hdet),
    fun hdim => eastin_knill _ (isCodeProjector_blockCode hP) (detects_blockCode hdet) hdim⟩

end EastinKnill

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182LargeR.Floor
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! # Normalized -/

@[expose] public section
noncomputable section

open MeasureTheory Set ContinuousLinearMap RCLike
open scoped InnerProductSpace ComplexConjugate ComplexOrder ComplexStarModule CStarAlgebra
namespace C182LargeR

open C182TriadOp U22V


section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => H →L[ℂ] H

/-- Exact operator-order transfer through the tag-block whitening. -/
theorem whitened_lower_from_raw (p : MarkedBlocks (ι := ι) (H := H)) (K : E)
    (hK : 0 ≤ K) (hn : ‖K‖ < 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : H, c*‖f‖^2 ≤ (⟪f,(1-K) f⟫_ℂ).re) :
    algebraMap ℝ E c ≤ p.normalizedGram K ∧
      ∀ t ∈ spectrum ℝ (p.normalizedGram K), c ≤ t := by
  let D := p.blockDeficiency K
  let W := p.blockInverseRoot K
  let Q := 1-K
  let x := algebraMap ℝ E c
  have hx : IsSelfAdjoint x := IsSelfAdjoint.algebraMap E (IsSelfAdjoint.all c)
  have hQ : IsSelfAdjoint Q := (IsSelfAdjoint.one E).sub (IsSelfAdjoint.of_nonneg hK)
  have hs : x ≤ Q := by
    rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
    refine ⟨hQ.sub hx,?_⟩
    intro f
    rw [reApplyInnerSelf_apply,sub_apply,inner_sub_left,map_sub,sub_nonneg]
    have ex : RCLike.re ⟪x f,f⟫_ℂ = c*‖f‖^2 := by
      change RCLike.re ⟪(algebraMap ℝ E c) f,f⟫_ℂ = _
      rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ c (1 : E), smul_apply,
        one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal, conj_ofReal,
        re_ofReal_mul, inner_self_eq_norm_sq]
    have s := (isSelfAdjoint_iff_isSymmetric.mp hQ) f f
    change ⟪Q f,f⟫_ℂ = ⟪f,Q f⟫_ℂ at s
    rw [ex,s]
    exact h f
  have hD0 : 0 ≤ p.tagDiagonal K := by
    have hmono := p.tagDiagonal_mono hK
    simpa only [MarkedBlocks.tagDiagonal, mul_zero, zero_mul, Finset.sum_const_zero] using hmono
  have hD : D ≤ 1 := by
    change p.blockDeficiency K ≤ 1
    rw [p.blockDeficiency_eq]
    exact sub_le_self _ hD0
  have hD' : c • D ≤ x := by
    dsimp only [x]
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left hD hc
  have hW : IsSelfAdjoint W := by
    change IsSelfAdjoint (p.blockDeficiency K ^ (-(1/2):ℝ))
    exact IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have b := hW.conjugate_le_conjugate (hD'.trans hs)
  have wd : W*D*W = 1 := p.inverseRoot_mul_diag_mul_inverseRoot K (p.blockDeficiency_strict K hK hn)
  have ho : algebraMap ℝ E c ≤ p.normalizedGram K := by
    calc
      algebraMap ℝ E c = W*(c • D)*W := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,wd]
      _ ≤ p.normalizedGram K := b
  exact ⟨ho,(algebraMap_le_iff_le_spectrum (p.normalizedGram_strict K hK hn).isSelfAdjoint).mp ho⟩

end Generic

variable {d : ℕ}
/-- One shape constant before choosing the radius, phase, or tag subset,
for the literal normalized Gram and its real spectrum. No contour,
matched rate, or global measurement premise enters this statement. -/
theorem original_normalized_exponential_spectrum_floor {Ω : Fin 3 → Set (Site d)} {A : Set (Site d)}
    (hd : 0 < d) (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hf : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : TriadExteriorData d, a.Ω = Ω → a.A = A → 1 ≤ a.R →
      ∀ θ : ℝ, algebraMap ℝ (a.Mode →L[ℂ] a.Mode) (Real.exp (-C*a.R)) ≤ a.actualNormalized θ ∧
        ∀ x ∈ spectrum ℝ (a.actualNormalized θ), Real.exp (-C*a.R) ≤ x := by
  obtain ⟨C,hC,hr⟩ := original_native_deficiency_exp_floor hd meas bound sep hf ma abound
  refine ⟨C,hC,?_⟩
  intro a hΩ hA hR θ
  subst Ω
  subst A
  have hr' := hr a.R hR a.pockets θ
  exact whitened_lower_from_raw a.marks (a.covariance θ) (a.covariance_nonneg θ)
    (a.covariance_norm_lt_one θ) (Real.exp_pos _).le hr'

end C182LargeR

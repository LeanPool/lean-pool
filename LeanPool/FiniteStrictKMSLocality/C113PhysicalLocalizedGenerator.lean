/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalThermalRestriction

/-! Literal spatially truncated canonical coherent term and complete-generator
error. Each retained jump has its own source interval and radius. -/

@[expose] public section

noncomputable section
open Matrix Set Finset
open scoped BigOperators Matrix.Norms.L2Operator
namespace C113.ChainGeometry
variable {N : ℕ} {L : Fin N → Type*}
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Nonempty (L i)]
variable {κ : Type*} [Fintype κ]
/-- Membership in a site set is classically decidable. -/
local instance decidableMemLocalizedGeneratorSiteSet (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- A site subset of the finite chain is finite. -/
local instance fintypeLocalizedGeneratorSiteSet (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Restricted configurations admit classical decidable equality. -/
local instance decidableEqCoordsLocalizedGeneratorSiteSet (S : Set (Fin N)) :
    DecidableEq (Coords L S) := Classical.decEq _

/-- Actual B_x: finite sum of completions for the literal R_a−1 windows. -/
def LocalData.localizedCompletion (D : LocalData L) (β : ℝ)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ) :
    Matrix (Config L) (Config L) ℂ :=
  ∑ a, C113.ThermalSpectral.completion
    (D.restrictedH_hermitian (l a - (R a - 1)) (u a + (R a - 1))) β ((K a)ᴴ*K a)

/-- Source E_x, with each term's actual retained Kraus intensity norm. -/
def LocalData.spatialTailError (_D : LocalData L) (β J : ℝ)
    (R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ) : ℝ :=
  ∑ a, ‖(K a)ᴴ*K a‖ * C113.ThermalTail.f (R a) (β*J)

omit [∀ i, Nonempty (L i)] in
/-- Exact source notation for E_x: the operator C*-identity identifies each
retained Kraus intensity norm with the squared jump norm. -/
lemma LocalData.spatialTailError_eq_source (D : LocalData L) (β J : ℝ)
    (R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ) :
    D.spatialTailError β J R K =
      ∑ a, ‖K a‖^2 * C113.ThermalTail.f (R a) (β*J) := by
  unfold LocalData.spatialTailError
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← pow_two]

omit [∀ i, Nonempty (L i)] in
lemma LocalData.localizedCompletion_hermitian (D : LocalData L) (β : ℝ)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ) :
    (D.localizedCompletion β l u R K).IsHermitian := by
  unfold LocalData.localizedCompletion
  apply hermitian_sum
  intro a ha
  exact C113.ThermalSpectral.completion_hermitian _ β
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul])

/-- No completion norm error is assumed: the per-jump physical two-cut theorem
and actual completion linearity derive the source sum E_x. -/
theorem LocalData.localizedCompletion_error (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a)) :
    ‖C113.SchattenOne.canonicalCompletion (D.restrictedH_hermitian 0 N) β K -
      D.localizedCompletion β l u R K‖ ≤ D.spatialTailError β J R K := by
  classical
  have he : C113.SchattenOne.canonicalCompletion (D.restrictedH_hermitian 0 N) β K -
      D.localizedCompletion β l u R K =
      ∑ a, (C113.ThermalSpectral.completion (D.restrictedH_hermitian 0 N) β ((K a)ᴴ*K a) -
        C113.ThermalSpectral.completion
          (D.restrictedH_hermitian (l a - (R a - 1)) (u a + (R a - 1))) β ((K a)ᴴ*K a)) := by
    simp only [C113.SchattenOne.canonicalCompletion, C113.jumpIntensity,
      C113.ThermalRestriction.completion_sum, LocalData.localizedCompletion, sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ a, ‖C113.ThermalSpectral.completion (D.restrictedH_hermitian 0 N) β ((K a)ᴴ*K a) -
        C113.ThermalSpectral.completion
          (D.restrictedH_hermitian (l a - (R a - 1)) (u a + (R a - 1))) β ((K a)ᴴ*K a)‖ :=
      norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun a ha => D.physical_restriction_bound
      (hlu a) (huN a) ((hK a).star L |>.mul L (hK a)) hβ hJ hbound (hR a))

/-- All retained operators, including the actual Hermitian B_x, literally omit x. -/
theorem LocalData.localized_omits_site (D : LocalData L)
    {β : ℝ} (hβ : 0 < β) (l u R : κ → ℕ)
    (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L (interval (l a) (u a)) (K a))
    {x : Fin N} (hx : ∀ a, x ∉ interval (l a - (R a - 1)) (u a + (R a - 1))) :
    Supports L (rest x) (D.localizedCompletion β l u R K) ∧
      ∀ a, Supports L (rest x) (K a) := by
  have hwin (a : κ) : interval (l a - (R a - 1)) (u a + (R a - 1)) ⊆ rest x := by
    intro i hi hix
    subst i
    exact hx a hi
  constructor
  · apply supports_sum L Finset.univ _ (rest x)
    intro a ha
    have hsupport := ((hK a).star L).mul L (hK a) |>.mono L
      (interval_mono (by omega) (by omega) :
        interval (l a) (u a) ⊆ interval (l a - (R a - 1)) (u a + (R a - 1)))
    exact ((D.restrictedH_support _ _).completion hsupport _ hβ).mono L (hwin a)
  · intro a
    exact (hK a).mono L ((interval_mono (by omega) (by omega)).trans (hwin a))

/-- Entire-generator comparison with actual coherent residual, CP error and
proved physical spatial error. The remaining stability substitution is separate. -/
theorem LocalData.physical_generator_error (D : LocalData L)
    {ν : Type*} [Fintype ν] {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hbound : ∀ i, ‖D.bond i‖ ≤ J) (B : Matrix (Config L) (Config L) ℂ)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a)) :
    C113.SchattenOne.diamondNorm (C113.SchattenOne.generatorMap B Lnoise -
      C113.SchattenOne.generatorMap (D.localizedCompletion β l u R K) K) ≤
      C113.SchattenOne.diamondNorm (C113.SchattenOne.generatorMap B Lnoise -
        C113.SchattenOne.generatorMap
          (C113.SchattenOne.canonicalCompletion (D.restrictedH_hermitian 0 N) β Lnoise) Lnoise) +
      2*(1+C113.ThermalNormBound.g
        (β*C113.ThermalNormBound.energyWidth (D.restrictedH_hermitian 0 N).eigenvalues)) *
        C113.SchattenOne.diamondNorm (C113.SchattenOne.noiseDifference Lnoise K) +
      2*D.spatialTailError β J R K := by
  have h := C113.SchattenOne.actual_to_localized_error (D.restrictedH_hermitian 0 N) hβ
    B (D.localizedCompletion β l u R K) Lnoise K
  have he := D.localizedCompletion_error hβ hJ hbound l u R K hlu huN hR hK
  exact h.trans (by linarith)

end C113.ChainGeometry

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.BlockGap

/-! The ordinary finite faithful-helper condition number. The two numbers are
actual eigenvalues, respectively the least and greatest across the full finite
spectrum. The Loewner interval is proved equivalent to their ratio bound. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.HelperConditionNumber
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
variable {tau : Matrix H H ℂ}

/-- An index minimizing the eigenvalues of the Hermitian helper. -/
def minEigenIndex (hTau : tau.IsHermitian) : H :=
  Classical.choose (Finset.exists_min_image Finset.univ hTau.eigenvalues Finset.univ_nonempty)
/-- An index maximizing the eigenvalues of the Hermitian helper. -/
def maxEigenIndex (hTau : tau.IsHermitian) : H :=
  Classical.choose (Finset.exists_max_image Finset.univ hTau.eigenvalues Finset.univ_nonempty)
/-- The smallest eigenvalue of the Hermitian helper. -/
def minEigenvalue (hTau : tau.IsHermitian) : ℝ := hTau.eigenvalues (minEigenIndex hTau)
/-- The largest eigenvalue of the Hermitian helper. -/
def maxEigenvalue (hTau : tau.IsHermitian) : ℝ := hTau.eigenvalues (maxEigenIndex hTau)
/-- Largest eigenvalue divided by smallest eigenvalue; for a faithful helper
the denominator is positive. No Loewner certificate occurs in this definition. -/
def conditionNumber (hTau : tau.IsHermitian) : ℝ := maxEigenvalue hTau/minEigenvalue hTau

lemma minEigenvalue_le (hTau : tau.IsHermitian) (i : H) :
    minEigenvalue hTau ≤ hTau.eigenvalues i :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ hTau.eigenvalues
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)
lemma le_maxEigenvalue (hTau : tau.IsHermitian) (i : H) :
    hTau.eigenvalues i ≤ maxEigenvalue hTau :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ hTau.eigenvalues
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)
lemma minEigenvalue_pos (hTau : tau.PosDef) : 0 < minEigenvalue hTau.isHermitian :=
  hTau.eigenvalues_pos (minEigenIndex hTau.isHermitian)

omit [Nonempty H] in
/-- Any spectral lower bound yields its genuine ambient Loewner bound. -/
lemma lower_order_of_spectrum (hTau : tau.IsHermitian) (l : ℝ)
    (hl : ∀ i, l ≤ hTau.eigenvalues i) : l • (1 : Matrix H H ℂ) ≤ tau := by
  exact sub_nonneg.mp (C003B.BlockGap.spectral_lower_bound hTau l hl).nonneg
omit [Nonempty H] in
/-- Any spectral upper bound yields its genuine ambient Loewner bound. -/
lemma upper_order_of_spectrum (hTau : tau.IsHermitian) (u : ℝ)
    (hu : ∀ i, hTau.eigenvalues i ≤ u) : tau ≤ u • (1 : Matrix H H ℂ) := by
  have hs : ∀ x ∈ spectrum ℝ tau, x ≤ u := by
    intro x hx
    rw [hTau.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hu i
  have hh := (le_algebraMap_iff_spectrum_le (a := tau) hTau.isSelfAdjoint).mpr hs
  simpa only [Algebra.algebraMap_eq_smul_one] using hh

omit [Nonempty H] in
/-- Order intervals bound each actual Hermitian eigenvalue, without a
simultaneous-diagonalization assumption on any comparison blocks. -/
lemma spectrum_of_order (hTau : tau.IsHermitian) (l u : ℝ)
    (hl : l • (1 : Matrix H H ℂ) ≤ tau)
    (hu : tau ≤ u • (1 : Matrix H H ℂ)) :
    ∀ i, l ≤ hTau.eigenvalues i ∧ hTau.eigenvalues i ≤ u := by
  intro i
  constructor
  · have hs := (algebraMap_le_iff_le_spectrum (a := tau) hTau.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hl)
    exact hs _ (hTau.eigenvalues_mem_spectrum_real i)
  · have hs := (le_algebraMap_iff_spectrum_le (a := tau) hTau.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hu)
    exact hs _ (hTau.eigenvalues_mem_spectrum_real i)

/-- Exact bridge from the ordinary spectral ratio to the interval used in
the principal-plane supporting bound. No extra spectral restriction is added.
The proof works for every positive p,q, including the tracial boundary p=q. -/
theorem conditionNumber_le_iff_exists_scale
    (hTau : tau.PosDef) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    conditionNumber hTau.isHermitian ≤ p/q ↔
      ∃ scale : ℝ, 0<scale ∧
        (q*scale) • (1 : Matrix H H ℂ) ≤ tau ∧
        tau ≤ (p*scale) • (1 : Matrix H H ℂ) := by
  have hm := minEigenvalue_pos hTau
  constructor
  · intro hk
    refine ⟨minEigenvalue hTau.isHermitian/q,div_pos hm hq,?_,?_⟩
    · have he : q*(minEigenvalue hTau.isHermitian/q)=minEigenvalue hTau.isHermitian := by
        field_simp
      rw [he]
      exact lower_order_of_spectrum hTau.isHermitian _ (minEigenvalue_le hTau.isHermitian)
    · apply upper_order_of_spectrum hTau.isHermitian
      intro i
      have hmax : maxEigenvalue hTau.isHermitian ≤ (p/q)*minEigenvalue hTau.isHermitian :=
        (div_le_iff₀ hm).mp hk
      calc
        hTau.isHermitian.eigenvalues i ≤ maxEigenvalue hTau.isHermitian := le_maxEigenvalue _ i
        _ ≤ (p/q)*minEigenvalue hTau.isHermitian := hmax
        _ = p*(minEigenvalue hTau.isHermitian/q) := by ring
  · rintro ⟨scale,hscale,hlo,hhi⟩
    have heig := spectrum_of_order hTau.isHermitian (q*scale) (p*scale) hlo hhi
    apply (div_le_iff₀ hm).mpr
    have hl : q*scale ≤ minEigenvalue hTau.isHermitian := (heig (minEigenIndex _)).1
    have hu : maxEigenvalue hTau.isHermitian ≤ p*scale := (heig (maxEigenIndex _)).2
    have he : p*scale = (p/q)*(q*scale) := by field_simp
    calc
      maxEigenvalue hTau.isHermitian ≤ p*scale := hu
      _ = (p/q)*(q*scale) := he
      _ ≤ (p/q)*minEigenvalue hTau.isHermitian :=
        mul_le_mul_of_nonneg_left hl (div_nonneg hp.le hq.le)

end C149.HelperConditionNumber

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ChainLocalityGeometry
public import LeanPool.FiniteStrictKMSLocality.C113SiteFactorGeometry
public import LeanPool.FiniteStrictKMSLocality.C113ThermalRestrictionBound
public import LeanPool.FiniteStrictKMSLocality.C113LocalizedGenerator

/-! Source-faithful thermal restriction for literal heterogeneous finite spin
chains, with arbitrary onsite matrices and the exact retained R-1 window. -/

@[expose] public section

noncomputable section
open Matrix Set Finset
open scoped BigOperators Matrix.Norms.L2Operator
namespace C113.ChainGeometry
variable {N : ℕ} {L : Fin N → Type*}
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Nonempty (L i)]
/-- Membership in a site set is classically decidable. -/
local instance decidableMemThermalRestrictionSiteSet (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- A site subset of the finite chain is finite. -/
local instance fintypeThermalRestrictionSiteSet (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Restricted configurations admit classical decidable equality. -/
local instance decidableEqCoordsThermalRestrictionSiteSet (S : Set (Fin N)) :
    DecidableEq (Coords L S) := Classical.decEq _

omit [∀ i, Nonempty (L i)] in
/-- Transport completion across a Hamiltonian equality without opening its
spectral construction. Hermiticity certificates are proof-irrelevant. -/
lemma completion_congr_hamiltonian
    {H H' : Matrix (Config L) (Config L) ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (he : H = H') (β : ℝ) (Q : Matrix (Config L) (Config L) ℂ) :
    C113.ThermalSpectral.completion hH β Q =
      C113.ThermalSpectral.completion hH' β Q := by
  cases he
  rfl

omit [∀ i, Nonempty (L i)] in
/-- Actual completion remains in the actual finite tensor support algebra. -/
lemma Supports.completion {S : Set (Fin N)} {H Q : Matrix (Config L) (Config L) ℂ}
    (hHS : Supports L S H) (hQS : Supports L S Q)
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Supports L S (C113.ThermalSpectral.completion hH β Q) := by
  have hr (A : Matrix (Config L) (Config L) ℂ) (hA : Supports L S A) :
      A ∈ Set.range (extendHom L S) := by
    obtain ⟨a,ha⟩ := hA
    exact ⟨a,ha.symm⟩
  obtain ⟨a,ha⟩ := C113.ThermalRestriction.completion_mem_range (extendHom L S)
    (fun A => (extend_star L S A).symm) hH hβ (hr H hHS) (hr Q hQS)
  exact ⟨a,ha.symm⟩

/-- DRE11 Eq. (4), discharging both Chain bundles from actual onsite and
nearest-neighbor tensor matrices. The exact two-cut source f_R is retained. -/
theorem LocalData.physical_restriction_bound (D : LocalData L)
    {Q : Matrix (Config L) (Config L) ℂ} {l u R : ℕ}
    (hlu : l < u) (huN : u ≤ N) (hQ : Supports L (interval l u) Q)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hbound : ∀ i, ‖D.bond i‖ ≤ J) (hR : 1 ≤ R) :
    ‖C113.ThermalSpectral.completion (D.restrictedH_hermitian 0 N) β Q -
      C113.ThermalSpectral.completion
        (D.restrictedH_hermitian (l-(R-1)) (u+(R-1))) β Q‖ ≤
      ‖Q‖ * C113.ThermalTail.f R (β*J) := by
  have hQright : Supports L (interval 0 u) Q := hQ.mono L (interval_mono (by omega) le_rfl)
  have hright : 0 < u := by omega
  have hleft : l < u+(R-1) := by omega
  let cr := D.rightChain hright hQright hbound
  let cl := D.leftChain hleft hQ hJ.le hbound
  have hj : cr.H (R-1) = cl.H (max l (R-1)) :=
    (D.rightChain_H hright hQright hbound (R-1)).trans
      (D.leftChain_full hleft hQ hJ.le hbound).symm
  have ht := C113.ThermalRestriction.paired_chains_restriction_bound
    hβ hJ cr cl hR (le_max_right (N-u) (R-1)) (le_max_right l (R-1)) hj
  have hf : cr.H (max (N-u) (R-1)) = D.restrictedH 0 N :=
    D.rightChain_full hright huN hQright hbound
  have hl : cl.H (R-1) = D.restrictedH (l-(R-1)) (u+(R-1)) :=
    D.leftChain_retained hleft hQ hJ.le hbound
  have hfc := completion_congr_hamiltonian
    (cr.hermitian (max (N-u) (R-1))) (D.restrictedH_hermitian 0 N) hf β Q
  have hlc := completion_congr_hamiltonian
    (cl.hermitian (R-1))
    (D.restrictedH_hermitian (l-(R-1)) (u+(R-1))) hl β Q
  rw [hfc, hlc] at ht
  exact ht

/-- The truncated completion is Hermitian and supported in the exact source
window; exclusion of x is consequently a literal identity factor at x. -/
theorem LocalData.truncated_completion_supported (D : LocalData L)
    {Q : Matrix (Config L) (Config L) ℂ} {l u R : ℕ}
    (hQ : Supports L (interval l u) Q) (hQherm : Q.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (C113.ThermalSpectral.completion
      (D.restrictedH_hermitian (l-(R-1)) (u+(R-1))) β Q).IsHermitian ∧
    Supports L (interval (l-(R-1)) (u+(R-1)))
      (C113.ThermalSpectral.completion
        (D.restrictedH_hermitian (l-(R-1)) (u+(R-1))) β Q) := by
  refine ⟨C113.ThermalSpectral.completion_hermitian _ β hQherm, ?_⟩
  exact (D.restrictedH_support _ _).completion
    (hQ.mono L (interval_mono (by omega) (by omega))) _ hβ

end C113.ChainGeometry

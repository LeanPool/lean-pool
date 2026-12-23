/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace

/-! # No Excessp: Zero Extension Representative -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `no-excessp#zero-extension-representative`. The intrinsic
representative of the zero extension agrees with the Dirichlet representative in Ω.
Only containment of Ω in the open neighborhood Q is needed. -/
theorem no_excessp.zero_extension_representative {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (hQ : Ω ≤ Q)
    (u ut wt : (Fin n → ℝ) → ℝ)
    (hu : ∀ (j : ℕ) (hj : (0 : ℝ) < j), ∃ U ∈ zeroTraceSubspace Ω p,
      U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc j hj (u x)) ∧
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL U (fun x => trunc j hj (ut x)))
    (hw : ∀ (j : ℕ) (hj : (0 : ℝ) < j),
      IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (fun x => trunc j hj (wt x)) ∧
      (fun x => trunc j hj (wt x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => trunc j hj ((Ω : Set (Fin n → ℝ)).indicator u x)) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => wt x = ut x) := by
  have hp' : 1 < p := by linarith
  let E := fun j : ℕ => {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧
    trunc (↑j + 1) (by positivity) (wt x) ≠ trunc (↑j + 1) (by positivity) (ut x)}
  have hE : ∀ j, IsPolar p (E j) := by
    intro j
    have hj : (0 : ℝ) < ↑(j + 1) := by positivity
    obtain ⟨U, -, hv, hr⟩ := hu (j + 1) hj
    obtain ⟨hc, he⟩ := hw (j + 1) hj
    have hc' : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ))
        (fun x => trunc _ hj (wt x)) := by
      intro ε hε
      obtain ⟨G, ho, hg, hcont⟩ := hc ε hε
      exact ⟨G, ho, hg, hcont.mono (Set.sdiff_subset_sdiff_left hQ)⟩
    have he' : (fun x => trunc _ hj (wt x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc _ hj (ut x) := by
      refine Filter.EventuallyEq.trans ?_ (hr.2.1.trans hv).symm
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ he,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      simpa only [Set.indicator_of_mem hxΩ] using hx
    simpa only [QuasiEverywhereOn, Nat.cast_add, Nat.cast_one, E] using
      Capacity.qe_eq_of_ae_eq hp' Ω hc' hr.1 he'
  apply isPolar_mono _ (isPolar_iUnion hp' hE)
  rintro x ⟨hx, hne⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (max |wt x| |ut x|)
  refine Set.mem_iUnion.mpr ⟨j, hx, ?_⟩
  have ht (t : ℝ) (h : |t| < j) : trunc (↑j + 1) (by positivity) t = t := by
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact (show max (-(↑j + 1 : ℝ)) (min t (↑j + 1)) = t by
      rw [min_eq_left (by linarith : t ≤ ↑j + 1), max_eq_right (by linarith)])
  rwa [ht _ (lt_of_le_of_lt (le_max_left _ _) hj), ht _ (lt_of_le_of_lt (le_max_right _ _) hj)]

end PLaplace.Paper

end

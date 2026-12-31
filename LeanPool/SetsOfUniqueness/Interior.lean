/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Removable
public import LeanPool.SetsOfUniqueness.CantorLebesgue
public import LeanPool.SetsOfUniqueness.PushOff

/-!
# The Interior theorem (PROOF.md, 8.4)

If every closed subset of `P` is a set of uniqueness, then `P` is a set of uniqueness; this is the
statement of `InteriorChallenge.lean`. In the strong form, `exists_suppIn_of_tendsto`, a nonzero
series that converges to `0` outside `P` gives a nonzero pseudofunction supported in a closed subset
of `P`. If the convergence fails on a set of positive measure, this is 8.2. If not, the series is a
pseudofunction (8.1), and removability (7.2) and the push-off lemma (8.3) apply.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The points at which the partial sums do not tend to `0` form a measurable set. -/
theorem measurableSet_not_tendsto (c : ℤ → ℂ) :
    MeasurableSet {x : 𝕋 | ¬ Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)} := by
  have h : MeasurableSet {x : 𝕋 | Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) fun N => (continuous_partialSum c N).measurable
  have he : {x : 𝕋 | ¬ Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)} =
      {x : 𝕋 | Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)}ᶜ := by ext x; simp
  rw [he]; exact h.compl

/-- Strong form of the Interior theorem: a nonzero series that converges to `0` off `P` yields a
nonzero pseudofunction supported in a closed subset of `P`. -/
theorem exists_suppIn_of_tendsto (c : ℤ → ℂ) (hc : c ≠ 0) (P : Set 𝕋)
    (h : ∀ x ∉ P, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)) :
    ∃ (T : PF) (F : Set 𝕋), T ≠ 0 ∧ IsClosed F ∧ F ⊆ P ∧ SuppIn T F := by
  set Q : Set 𝕋 := {x | ¬ Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)} with hQ
  have hQP : Q ⊆ P := fun x hx => by_contra fun hxP => hx (h x hxP)
  have hQm : MeasurableSet Q := measurableSet_not_tendsto c
  by_cases hpos : volume Q = 0
  · have hae : ∀ᵐ x : 𝕋, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0) := by
      rw [ae_iff]; exact hpos
    obtain ⟨S, hS⟩ := cantor_lebesgue c hae
    have hSc : (S : ℤ → ℂ) = c := funext hS
    have hS0 : S ≠ 0 := by
      rintro rfl; exact hc (by rw [← hSc]; rfl)
    let K : ℕ → Set 𝕋 := fun m => {x | ∀ N : ℕ, ‖partialSum S N x‖ ≤ m}
    have hK : ∀ m, IsClosed (K m) := fun m => by
      have : K m = ⋂ N : ℕ, {x | ‖partialSum S N x‖ ≤ m} := by ext x; simp [K]
      rw [this]
      exact isClosed_iInter fun N => isClosed_le (continuous_partialSum _ N).norm continuous_const
    obtain ⟨T, F, hF, hTF, hTS, hd⟩ := push_off S K
      (fun m v hv => removable S (K m) m (hK m) (fun x hx N => hx N)
        (by rw [hSc]; exact hae.mono fun x hx _ => hx) v hv) (‖S‖ / 2) (by positivity)
    refine ⟨T, F, ?_, hF, fun x hx => hQP ?_, hTF⟩
    · rintro rfl
      rw [zero_sub, norm_neg] at hTS
      linarith [norm_pos_iff.mpr hS0]
    · intro hlim
      rw [← hSc] at hlim
      obtain ⟨m, hm⟩ := hlim.norm.bddAbove_range
      obtain ⟨j, hj⟩ := exists_nat_ge m
      exact Set.disjoint_left.mp (hd j) hx fun N => (hm ⟨N, rfl⟩).trans hj
  · obtain ⟨E, hEQ, hE, hEpos⟩ := hQm.exists_lt_isClosed_of_ne_top (measure_ne_top _ _)
      (pos_iff_ne_zero.mpr hpos)
    obtain ⟨T, hT0, hT⟩ := exists_suppIn_of_measure_pos E hE hEpos
    exact ⟨T, E, hT0, hE, hEQ.trans hQP, hT⟩

/-- A closed set of uniqueness carries no nonzero pseudofunction. -/
theorem eq_zero_of_suppIn (T : PF) (F : Set 𝕋) (hF : IsClosed F) (hU : IsSetOfUniqueness F)
    (hT : SuppIn T F) : T = 0 := by
  have := hU T fun x hx => tendsto_partialSum_of_suppIn T F hF hT x hx
  exact DFunLike.ext _ _ fun n => congrFun this n

/-- The Interior theorem: `P` is a set of uniqueness if all closed subsets of `P` are. -/
theorem isSetOfUniqueness_of_forall_isClosed_subset (P : Set 𝕋)
    (hP : ∀ F : Set 𝕋, IsClosed F → F ⊆ P → IsSetOfUniqueness F) : IsSetOfUniqueness P := by
  intro c h
  by_contra hc
  obtain ⟨T, F, hT0, hF, hFP, hT⟩ := exists_suppIn_of_tendsto c hc P h
  exact hT0 (eq_zero_of_suppIn T F hF (hP F hF hFP) hT)

end Uniq

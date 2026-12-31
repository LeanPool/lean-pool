/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardExitClassification

/-! # Selecting a positive, globally decreasing Choquard shot -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

private abbrev shot (a t₀ : ℝ) :=
  choquardMaximal (choquardLogOrigin a t₀) t₀

private abbrev domain (a t₀ : ℝ) :=
  choquardReachable (choquardLogOrigin a t₀) t₀

private theorem initial_continuous_on_amplitudes (m M t₀ : ℝ) (hm : 0 < m) (hM : 1 ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    Continuous (fun a : Icc m M => choquardLogOrigin (a : ℝ) t₀) := by
  let N := 2 * M ^ 2
  have hN : 1 ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hMN : M ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hNN : N ≤ 2 * N ^ 2 := by nlinarith only [hN, sq_nonneg (N - 1)]
  have ht : M * (Real.exp t₀) ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_right (hMN.trans hNN) (sq_nonneg _)).trans_lt h₀
  have hSubset : Icc m M ⊆ Icc (-M) M := by
    intro a ha
    exact ⟨(show -M ≤ m by linarith only [hm, hM]).trans ha.1, ha.2⟩
  exact ((choquard_log_origin_continuous M t₀ hM ht).mono hSubset).domRestrict

private theorem eventually_in_open_along_compact_times {A : Type*} [TopologicalSpace A]
    {i : A → ChoquardState} (hi : Continuous i) {t₀ : ℝ} {a : A}
    {K : Set ℝ} (hK : IsCompact K) {U : Set ChoquardState} (hU : IsOpen U)
    (hRef : ∀ s ∈ K, s ∈ choquardReachable (i a) t₀ ∧ choquardMaximal (i a) t₀ s ∈ U) :
    ∀ᶠ b in 𝓝 a, ∀ s ∈ K,
      s ∈ choquardReachable (i b) t₀ ∧ choquardMaximal (i b) t₀ s ∈ U := by
  refine hK.eventually_forall_of_forall_eventually ?_
  intro s hs
  let f := fun z : A × ℝ => (i z.1, z.2)
  have hf : ContinuousAt f (a, s) :=
    ((hi.comp continuous_fst).prodMk continuous_snd).continuousAt
  obtain ⟨hR, hC⟩ := choquard_maximal_dependence (hRef s hs).1
  have hC' : ContinuousAt (fun z : A × ℝ => choquardMaximal (i z.1) t₀ z.2) (a, s) :=
    hC.comp (f := f) (x := (a, s)) hf
  have hReach : ∀ᶠ z : A × ℝ in 𝓝 (a, s), z.2 ∈ choquardReachable (i z.1) t₀ :=
    hf.eventually hR
  exact hReach.and (hC'.eventually (hU.mem_nhds (hRef s hs).2))

private theorem isOpen_exit_with_signs {A : Type*} [TopologicalSpace A]
    {i : A → ChoquardState} (hi : Continuous i) (t₀ : ℝ)
    {U V : Set ChoquardState} (hU : IsOpen U) (hV : IsOpen V)
    (hEarly : ∀ a s, s ≤ t₀ → choquardMaximal (i a) t₀ s ∈ U) :
    IsOpen {a : A | ∃ T ∈ choquardReachable (i a) t₀,
      choquardMaximal (i a) t₀ T ∈ V ∧ ∀ s ≤ T, choquardMaximal (i a) t₀ s ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨T, hT, hEnd, hPrefix⟩
  have hCompact : IsCompact (Icc t₀ T) := isCompact_Icc
  have hP : ∀ s ∈ Icc t₀ T, s ∈ choquardReachable (i a) t₀ ∧ choquardMaximal (i a) t₀ s ∈ U :=
    fun s hs => ⟨(choquard_reachable_interval _ _).out (choquard_reachable_initial _ _) hT hs,
      hPrefix s hs.2⟩
  have hOne : ∀ s ∈ ({T} : Set ℝ), s ∈ choquardReachable (i a) t₀ ∧
      choquardMaximal (i a) t₀ s ∈ V := by
    intro s hs
    obtain rfl := mem_singleton_iff.mp hs
    exact ⟨hT, hEnd⟩
  filter_upwards [eventually_in_open_along_compact_times hi hCompact hU hP,
    eventually_in_open_along_compact_times hi isCompact_singleton hV hOne] with b hbP hbEnd
  have he := hbEnd T (mem_singleton T)
  refine ⟨T, he.1, he.2, fun s hs => ?_⟩
  rcases le_total s t₀ with h | h
  · exact hEarly b s h
  · exact (hbP s ⟨h, hs⟩).2

/-- The two first-exit predicates are open in amplitude on a common
    regular launch interval. The strict sign along the entire prefix
    is covered by the uniform origin estimate and compactness. -/
theorem choquard_exit_classes_open (m M t₀ : ℝ) (hm : 0 < m) (hM : 1 ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hEarly : ∀ a ∈ Icc m M, ∀ s ≤ t₀, choquardShotDecreasing a t₀ s) :
    IsOpen {a : Icc m M | choquardZeroExit (a : ℝ) t₀} ∧
      IsOpen {a : Icc m M | choquardTurnExit (a : ℝ) t₀} := by
  have hi := initial_continuous_on_amplitudes m M t₀ hm hM h₀
  have hu : Continuous (fun z : ChoquardState => z.2.1) := continuous_id.snd.fst
  have hp : Continuous (fun z : ChoquardState => z.2.2.1) := continuous_id.snd.snd.fst
  have hz : IsOpen {z : ChoquardState | z.2.1 < 0} := isOpen_lt hu continuous_const
  have hN : IsOpen {z : ChoquardState | z.2.2.1 < 0} := isOpen_lt hp continuous_const
  have ht : IsOpen {z : ChoquardState | 0 < z.2.2.1} := isOpen_lt continuous_const hp
  have hP : IsOpen {z : ChoquardState | 0 < z.2.1} := isOpen_lt continuous_const hu
  exact ⟨isOpen_exit_with_signs hi t₀ hN hz (fun a s hs => (hEarly a a.property s hs).2.2),
    isOpen_exit_with_signs hi t₀ hP ht (fun a s hs => (hEarly a a.property s hs).2.1)⟩

/-- There is a single initialized shot that reaches every logarithmic
    radius, keeps positive matter, and keeps decreasing. -/
theorem choquard_exists_global_decreasing :
    ∃ a ∈ Icc (1 / 2 : ℝ) 501, ∃ t₀ : ℝ, (2 * (2 * (501 : ℝ) ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1 ∧
      ∀ t : ℝ, choquardShotDecreasing a t₀ t := by
  let A := Icc (1 / 2 : ℝ) 501
  obtain ⟨t₀, h₀, hEarly⟩ := choquard_uniform_decreasing_origin (1 / 2) 501 (by norm_num) (by
    norm_num)
  let Z : Set A := {a | choquardZeroExit (a : ℝ) t₀}
  let P : Set A := {a | choquardTurnExit (a : ℝ) t₀}
  obtain ⟨hZ, hP⟩ := choquard_exit_classes_open (1 / 2) 501 t₀ (by norm_num) (by norm_num) h₀ hEarly
  let small : A := ⟨1 / 2, by norm_num [A]⟩
  let large : A := ⟨500, by norm_num [A]⟩
  have hz : small ∈ Z :=
    choquard_small_zero_exit (1 / 2) 501 t₀ (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) h₀
  have hp : large ∈ P :=
    choquard_large_turn_exit 500 501 t₀ le_rfl (by norm_num) (by norm_num) h₀
  have hDis : Disjoint Z P := disjoint_left.mpr
    (fun a hz hp => choquard_exit_exclusive a t₀ hz hp)
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    ((convex_Icc (1 / 2 : ℝ) 501).isPreconnected)
  have hMiddle : ∃ a : A, a ∉ Z ∧ a ∉ P := by
    by_contra hNone
    have hCover : (univ : Set A) ⊆ Z ∪ P := by
      intro a _
      by_cases h : a ∈ Z
      · exact Or.inl h
      · exact Or.inr (by by_contra hn; exact hNone ⟨a, h, hn⟩)
    have hLeft := isPreconnected_univ.subset_left_of_subset_union hZ hP hDis hCover
      ⟨small, mem_univ _, hz⟩
    exact disjoint_left.mp hDis (hLeft (mem_univ large)) hp
  obtain ⟨a, hAz, hAp⟩ := hMiddle
  have ha₀ : 0 < (a : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le a.property.1
  have haM : |(a : ℝ)| ≤ 501 := by rw [abs_of_pos ha₀]; exact a.property.2
  refine ⟨a, a.property, t₀, h₀, ?_⟩
  by_contra hFail
  exact (choquard_exit_of_not_decreasing a 501 t₀ ha₀ (by norm_num) haM h₀
    (hEarly a a.property) hFail).elim hAz hAp

end
end C19SchrodingerPoisson

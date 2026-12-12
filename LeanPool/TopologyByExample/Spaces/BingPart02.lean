/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Spaces.BingPart01
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces
public import LeanPool.TopologyByExample.Spaces.TodorcevicStrongS
public import LeanPool.TopologyByExample.Theorems.CompleteArcSpace
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace
import LeanPool.TopologyByExample.Theorems.DoubleJonesMetacompact
import LeanPool.TopologyByExample.Theorems.FullNormality
import LeanPool.TopologyByExample.Theorems.FullNormalityTransfers
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Bing's Examples G and H and derived spaces (part 2)

Consolidated module combining the following components:
- `BingHConnectedSpaces`: Perfectly normal non-paracompact spaces for the 30-property study
- `BingPositiveCovers`: Positive covering properties of Bing's example and Michael's subspace
- `BingSeparation`: Separation and support strata in Bing's example
- `BingCardinality`: Cardinalities and local bases in Bing's examples
- `BingBasicProperties`: Discrete subsets and separation obstructions in Bing's spaces
- `BingFinalProperties`: Remaining covering obstructions for Bing's space
- `BingExtremal`: Two open colours accumulating at the principal points

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Perfectly normal non-paracompact spaces for the 30-property study -/

noncomputable section
open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

/-! ### Helper: `G_δ` closed subsets in metric spaces as antitone open sequences -/

private theorem exists_antitone_isOpen_iInter_eq {M : Type*} [PseudoMetricSpace M]
    {F : Set M} (hF : IsClosed F) :
    ∃ O : ℕ → Set M, (∀ n, IsOpen (O n)) ∧ Antitone O ∧ (⋂ n, O n) = F := by
  refine ⟨fun n ↦ Metric.thickening (1 / (n + 1 : ℝ)) F,
    fun n ↦ Metric.isOpen_thickening, ?_, ?_⟩
  · intro m n hmn
    exact Metric.thickening_mono (by gcongr) F
  · ext x
    simp only [mem_iInter]
    constructor
    · intro hx
      rw [← hF.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hyF, hxy⟩ := Metric.mem_thickening_iff.mp (hx n)
      exact ⟨y, hyF, hxy.trans hn⟩
    · intro hx n
      exact Metric.self_subset_thickening (by positivity) F hx

/-! ### 1. Perfect normality of `CompleteArcSpace X` under a `G_δ`-diagonal -/

namespace CompleteArcSpace

/-- If `X` is perfectly normal and admits an antitone sequence of open neighbourhood assignments
`N : ℕ → X → Set X` separating every pair of distinct points (a `G_δ`-diagonal witness), then
`CompleteArcSpace X` is perfectly normal. -/
theorem perfectlyNormalSpace_of_gDeltaDiagonal {X : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X]
    (N : ℕ → X → Set X)
    (hN_open : ∀ n x, IsOpen (N n x))
    (hN_mem : ∀ n x, x ∈ N n x)
    (hN_anti : ∀ x, Antitone (fun n ↦ N n x))
    (hN_sep : ∀ u v : X, u ≠ v → ∃ n, ∀ x, ¬(u ∈ N n x ∧ v ∈ N n x)) :
    PerfectlyNormalSpace (CompleteArcSpace X) := by
  have : NormalSpace (CompleteArcSpace X) := inferInstance
  refine ⟨fun F hF ↦ ?_⟩
  have hFX_closed : IsClosed (vertex ⁻¹' F) := hF.preimage continuous_vertex
  obtain ⟨U, hU_open, hU_eq⟩ :=
    (isGδ_iff_eq_iInter_nat.mp hFX_closed.isGδ)
  have hFe_closed : ∀ e : Edge X, IsClosed (edgePt e ⁻¹' F) :=
    fun e ↦ hF.preimage (continuous_edgePt e)
  choose O hO_open hO_anti hO_eq using fun e ↦ exists_antitone_isOpen_iInter_eq (hFe_closed e)
  let W : ℕ → Set (CompleteArcSpace X) := fun n ↦
    halfEdgeNbhd (U n) (fun x ↦ U n ∩ N n x) (fun _ _ ↦ 1 / (n + 1 : ℝ)) ∪
      ⋃ e : Edge X, edgePt e '' O e n
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    (isOpen_halfEdgeNbhd (hU_open n)
      (fun x _ ↦ (hU_open n).inter (hN_open n x))
      (fun x hx ↦ ⟨hx, hN_mem n x⟩)
      (fun _ _ ↦ inter_subset_left)
      (fun _ _ _ _ ↦ by positivity)).union
      (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hO_open e n))
  have hF_eq : F = ⋂ n, W n := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro hz n
      cases z with
      | inl x =>
        left
        have hx : x ∈ ⋂ k, U k := hU_eq ▸ hz
        exact mem_iInter.mp hx n
      | inr p =>
        rcases p with ⟨e, t⟩
        right
        refine mem_iUnion.mpr ⟨e, t, ?_, rfl⟩
        have ht : t ∈ ⋂ k, O e k := (hO_eq e) ▸ hz
        exact mem_iInter.mp ht n
    · intro hz
      cases z with
      | inl x =>
        have hx : x ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
          rcases hz n with h1 | h2
          · exact h1
          · obtain ⟨e, t, _, hteq⟩ := mem_iUnion.mp h2
            exact (vertex_ne_edgePt x e t hteq.symm).elim
        change x ∈ vertex ⁻¹' F
        rwa [hU_eq]
      | inr p =>
        rcases p with ⟨e, t⟩
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt t.property.1
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr t.property.2)
        obtain ⟨n₃, hn₃⟩ := hN_sep e.val.1 e.val.2 e.property
        have ht : t ∈ ⋂ k, O e k := mem_iInter.mpr fun k ↦ by
          let m := max k (max n₁ (max n₂ n₃))
          have hmk : k ≤ m := le_max_left _ _
          have hmn₁ : n₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
          have hmn₂ : n₂ ≤ m :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hmn₃ : n₃ ≤ m :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hm1 : 1 / (m + 1 : ℝ) < t.val :=
            lt_of_le_of_lt (by gcongr) hn₁
          have hm2 : 1 / (m + 1 : ℝ) < 1 - t.val :=
            lt_of_le_of_lt (by gcongr) hn₂
          rcases hz m with h1 | h2
          · rcases h1 with ⟨x, _, h1x, h2x⟩ | ⟨_, hlt⟩ | ⟨_, hgt⟩
            · exact (hn₃ x ⟨hN_anti x hmn₃ h1x.2, hN_anti x hmn₃ h2x.2⟩).elim
            · linarith
            · linarith
          · obtain ⟨e', t', ht', heq⟩ := mem_iUnion.mp h2
            obtain ⟨rfl, rfl⟩ := edgePt_eq_iff.mp heq
            exact hO_anti e' hmk ht'
        change t ∈ edgePt e ⁻¹' F
        rwa [← hO_eq e]
  rw [hF_eq]
  exact IsGδ.iInter_of_isOpen hW_open

end CompleteArcSpace

/-! ### 2. Perfect normality of `CompleteBernsteinSpace X` under a `G_δ`-diagonal -/

namespace CompleteBernsteinSpace

/-- If `X` is perfectly normal and admits an antitone sequence of open neighbourhood assignments
`N : ℕ → X → Set X` separating every pair of distinct points (a `G_δ`-diagonal witness), then
`CompleteBernsteinSpace X` is perfectly normal. -/
theorem perfectlyNormalSpace_of_gDeltaDiagonal {X : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X]
    (N : ℕ → X → Set X)
    (hN_open : ∀ n x, IsOpen (N n x))
    (hN_mem : ∀ n x, x ∈ N n x)
    (hN_anti : ∀ x, Antitone (fun n ↦ N n x))
    (hN_sep : ∀ u v : X, u ≠ v → ∃ n, ∀ x, ¬(u ∈ N n x ∧ v ∈ N n x)) :
    PerfectlyNormalSpace (CompleteBernsteinSpace X) := by
  have : NormalSpace (CompleteBernsteinSpace X) := inferInstance
  refine ⟨fun F hF ↦ ?_⟩
  have hFX_closed : IsClosed (vertex ⁻¹' F) := hF.preimage continuous_vertex
  obtain ⟨U, hU_open, hU_eq⟩ :=
    (isGδ_iff_eq_iInter_nat.mp hFX_closed.isGδ)
  have hFe_closed : ∀ e : Edge X, IsClosed (edgePt e ⁻¹' F) :=
    fun e ↦ hF.preimage (continuous_edgePt e)
  choose O hO_open hO_anti hO_eq using fun e ↦ exists_antitone_isOpen_iInter_eq (hFe_closed e)
  let W : ℕ → Set (CompleteBernsteinSpace X) := fun n ↦
    halfEdgeNbhd (U n) (fun x ↦ U n ∩ N n x) (fun _ _ ↦ 1 / (n + 1 : ℝ)) ∪
      ⋃ e : Edge X, edgePt e '' O e n
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    (isOpen_halfEdgeNbhd (hU_open n)
      (fun x _ ↦ (hU_open n).inter (hN_open n x))
      (fun x hx ↦ ⟨hx, hN_mem n x⟩)
      (fun _ _ ↦ inter_subset_left)
      (fun _ _ _ _ ↦ by positivity)).union
      (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hO_open e n))
  have hF_eq : F = ⋂ n, W n := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro hz n
      cases z with
      | inl x =>
        left
        have hx : x ∈ ⋂ k, U k := hU_eq ▸ hz
        exact mem_iInter.mp hx n
      | inr p =>
        rcases p with ⟨e, s⟩
        right
        refine mem_iUnion.mpr ⟨e, s, ?_, rfl⟩
        have hs : s ∈ ⋂ k, O e k := (hO_eq e) ▸ hz
        exact mem_iInter.mp hs n
    · intro hz
      cases z with
      | inl x =>
        have hx : x ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
          rcases hz n with h1 | h2
          · exact h1
          · obtain ⟨e, s, _, hseq⟩ := mem_iUnion.mp h2
            exact (vertex_ne_edgePt x e s hseq.symm).elim
        change x ∈ vertex ⁻¹' F
        rwa [hU_eq]
      | inr p =>
        rcases p with ⟨e, s⟩
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (dist_pos.mpr s.property.1)
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (dist_pos.mpr s.property.2)
        obtain ⟨n₃, hn₃⟩ := hN_sep e.val.1 e.val.2 e.property
        have hs : s ∈ ⋂ k, O e k := mem_iInter.mpr fun k ↦ by
          let m := max k (max n₁ (max n₂ n₃))
          have hmk : k ≤ m := le_max_left _ _
          have hmn₁ : n₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
          have hmn₂ : n₂ ≤ m :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hmn₃ : n₃ ≤ m :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hm1 : 1 / (m + 1 : ℝ) < dist s.val p₀ :=
            lt_of_le_of_lt (by gcongr) hn₁
          have hm2 : 1 / (m + 1 : ℝ) < dist s.val p₁ :=
            lt_of_le_of_lt (by gcongr) hn₂
          rcases hz m with h1 | h2
          · rcases h1 with ⟨x, _, h1x, h2x⟩ | ⟨_, hlt⟩ | ⟨_, hgt⟩
            · exact (hn₃ x ⟨hN_anti x hmn₃ h1x.2, hN_anti x hmn₃ h2x.2⟩).elim
            · linarith
            · linarith
          · obtain ⟨e', s', hs', heq⟩ := mem_iUnion.mp h2
            obtain ⟨rfl, rfl⟩ := edgePt_eq_iff.mp heq
            exact hO_anti e' hmk hs'
        change s ∈ edgePt e ⁻¹' F
        rwa [← hO_eq e]
  rw [hF_eq]
  exact IsGδ.iInter_of_isOpen hW_open

end CompleteBernsteinSpace

/-! ### 3. Perfect normality of `KnasterDowkerBouquet D` -/

namespace KnasterDowkerBouquet

/-- `KnasterDowkerBouquet D` is perfectly normal whenever `D` is perfectly normal. -/
theorem perfectlyNormalSpace {D : Type*} [TopologicalSpace D] [PerfectlyNormalSpace D] :
    PerfectlyNormalSpace (KnasterDowkerBouquet D) := by
  classical
  have : NormalSpace (KnasterDowkerBouquet D) := inferInstance
  refine ⟨fun F hF ↦ ?_⟩
  have hFD_closed : IsClosed (base ⁻¹' F) := hF.preimage isClosedEmbedding_base.continuous
  obtain ⟨U, hU_open, hU_eq⟩ := isGδ_iff_eq_iInter_nat.mp hFD_closed.isGδ
  have hFd_closed : ∀ d : D, IsClosed (petal d ⁻¹' F) :=
    fun d ↦ hF.preimage (isOpenEmbedding_petal d).continuous
  choose O hO_open hO_anti hO_eq using fun d ↦ exists_antitone_isOpen_iInter_eq (hFd_closed d)
  let W : ℕ → Set (KnasterDowkerBouquet D) := fun n ↦
    (if apex ∈ F then apexBall (1 / (n + 1 : ℝ)) else ∅) ∪
      baseNbhd (U n) (1 / (n + 1 : ℝ)) ∪
      ⋃ d : D, petal d '' O d n
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦ by
    have h1 : IsOpen (if apex ∈ F then apexBall (D := D) (1 / (n + 1 : ℝ)) else ∅) := by
      split_ifs
      · exact isOpen_apexBall (by positivity)
      · exact isOpen_empty
    exact (h1.union (isOpen_baseNbhd (hU_open n) (by positivity))).union
      (isOpen_iUnion fun d ↦ (isOpenEmbedding_petal d).isOpenMap _ (hO_open d n))
  have hF_eq : F = ⋂ n, W n := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx n
      cases x with
      | apex =>
        left; left
        rw [ite_eq_left hx]
        exact mem_apexBall_apex _
      | base d =>
        left; right
        have hd : d ∈ ⋂ k, U k := hU_eq ▸ hx
        exact mem_iInter.mp hd n
      | petal d z =>
        right
        refine mem_iUnion.mpr ⟨d, z, ?_, rfl⟩
        have hz : z ∈ ⋂ k, O d k := (hO_eq d) ▸ hx
        exact mem_iInter.mp hz n
    · intro hx
      cases x with
      | apex =>
        rcases hx 0 with (h1 | h2) | h3
        · by_contra hnot
          rw [ite_eq_right hnot] at h1
          exact h1
        · exact (not_mem_baseNbhd_apex _ _ h2).elim
        · obtain ⟨d, z, _, hdz⟩ := mem_iUnion.mp h3
          cases hdz
      | base d =>
        have hd : d ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
          rcases hx n with (h1 | h2) | h3
          · split_ifs at h1 with hF_apex
            · exact (not_mem_apexBall_base _ d h1).elim
            · exact h1.elim
          · exact h2
          · obtain ⟨d', z, _, hdz⟩ := mem_iUnion.mp h3
            cases hdz
        change d ∈ base ⁻¹' F
        rwa [hU_eq]
      | petal d z =>
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (dist_kApex_pos z)
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (dist_kBase_pos z)
        have hz : z ∈ ⋂ k, O d k := mem_iInter.mpr fun k ↦ by
          let m := max k (max n₁ n₂)
          have hmk : k ≤ m := le_max_left _ _
          have hmn₁ : n₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
          have hmn₂ : n₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
          have hm1 : 1 / (m + 1 : ℝ) < dist z.val kApex := lt_of_le_of_lt (by gcongr) hn₁
          have hm2 : 1 / (m + 1 : ℝ) < dist z.val kBase := lt_of_le_of_lt (by gcongr) hn₂
          rcases hx m with (h1 | h2) | h3
          · split_ifs at h1 with hF_apex
            · exact (not_lt.mpr hm1.le h1).elim
            · exact h1.elim
          · exact (not_lt.mpr hm2.le h2.2).elim
          · obtain ⟨d', z', hz', hdz⟩ := mem_iUnion.mp h3
            injection hdz with hd' hz'eq
            subst hd'
            subst hz'eq
            exact hO_anti d' hmk hz'
        change z ∈ petal d ⁻¹' F
        rwa [← hO_eq d]
  rw [hF_eq]
  exact IsGδ.iInter_of_isOpen hW_open

end KnasterDowkerBouquet

/-! ### 4. Perfect normality of `MillerAttach hCH D` for any separable perfectly normal `D` -/

namespace S2MillerRefinements.MillerAttach

/-- `MillerAttach hCH D` is perfectly normal whenever `D` is separable and perfectly normal. -/
theorem perfectlyNormalSpace {hCH : continuum.{0} = aleph 1} {D : Type*}
    [TopologicalSpace D] [SeparableSpace D] [PerfectlyNormalSpace D] :
    PerfectlyNormalSpace (MillerAttach hCH D) := by
  have : NormalSpace (MillerAttach hCH D) := normalSpace
  refine ⟨fun F hF ↦ ?_⟩
  have hFD_closed : IsClosed (MillerAttach.rem ⁻¹' F) :=
    hF.preimage isClosedEmbedding_rem.continuous
  obtain ⟨U, hU_open, hU_eq⟩ := isGδ_iff_eq_iInter_nat.mp hFD_closed.isGδ
  have hFold_closed : IsClosed (MillerAttach.old ⁻¹' F) :=
    hF.preimage isOpenEmbedding_old.continuous
  obtain ⟨O, hO_open, hO_anti, hO_eq⟩ := exists_antitone_isOpen_iInter_eq hFold_closed
  let W : ℕ → Set (MillerAttach hCH D) := fun n ↦
    collar (hCH := hCH) (U n) (1 / (n + 1 : ℝ)) 1 ∪ MillerAttach.old '' O n
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    (isOpen_collar (hU_open n) (by positivity) zero_lt_one le_rfl).union
      (isOpenEmbedding_old.isOpenMap _ (hO_open n))
  have hF_eq : F = ⋂ n, W n := by
    ext w
    simp only [mem_iInter]
    constructor
    · intro hw n
      cases w with
      | rem d =>
        left
        have hd : d ∈ ⋂ k, U k := hU_eq ▸ hw
        exact mem_iInter.mp hd n
      | old z =>
        right
        refine ⟨z, ?_, rfl⟩
        have hz : z ∈ ⋂ k, O k := hO_eq ▸ hw
        exact mem_iInter.mp hz n
    · intro hw
      cases w with
      | rem d =>
        have hd : d ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
          rcases hw n with h1 | h2
          · exact h1
          · obtain ⟨z, _, hz⟩ := h2
            cases hz
        change d ∈ MillerAttach.rem ⁻¹' F
        rwa [hU_eq]
      | old z =>
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (dist_pos.mpr z.property)
        have hz : z ∈ ⋂ k, O k := mem_iInter.mpr fun k ↦ by
          let m := max k n₁
          have hmk : k ≤ m := le_max_left _ _
          have hmn₁ : n₁ ≤ m := le_max_right _ _
          have hm1 : 1 / (m + 1 : ℝ) < dist z.val (millerOffSeedPoint hCH) :=
            lt_of_le_of_lt (by gcongr) hn₁
          rcases hw m with h1 | h2
          · exact (not_lt.mpr hm1.le (Metric.mem_ball.mp h1.1)).elim
          · obtain ⟨z', hz', hzeq⟩ := h2
            injection hzeq with hzeq'
            subst hzeq'
            exact hO_anti hmk hz'
        change z ∈ MillerAttach.old ⁻¹' F
        rwa [← hO_eq]
  rw [hF_eq]
  exact IsGδ.iInter_of_isOpen hW_open

end S2MillerRefinements.MillerAttach

/-! ### 5. `BingExampleH` has a `G_δ`-diagonal and is not paracompact -/

namespace BingExampleH

/-- Explicit antitone open neighbourhood assignment witnessing a `G_δ`-diagonal on
`BingExampleH.Space`. -/
def diagNbhd (n : ℕ) (x : Space) : Set Space :=
  basic x (∅, n)

theorem isOpen_diagNbhd (n : ℕ) (x : Space) : IsOpen (diagNbhd n x) :=
  isOpen_basic x (∅, n)

theorem mem_diagNbhd_self (n : ℕ) (x : Space) : x ∈ diagNbhd n x :=
  mem_basic_self x (∅, n)

theorem antitone_diagNbhd (x : Space) : Antitone (fun n ↦ diagNbhd n x) :=
  fun _ _ hmn ↦ basic_anti x subset_rfl hmn

theorem diagNbhd_sep (u v : Space) (huv : u ≠ v) :
    ∃ n, ∀ x, ¬(u ∈ diagNbhd n x ∧ v ∈ diagNbhd n x) := by
  by_cases hu : u ∈ range point
  · obtain ⟨p, rfl⟩ := hu
    by_cases hv : v ∈ range point
    · obtain ⟨q, rfl⟩ := hv
      refine ⟨0, fun x ⟨hu', hv'⟩ ↦ ?_⟩
      by_cases hx : x ∈ range point
      · obtain ⟨r, rfl⟩ := hx
        rw [diagNbhd, basic_point] at hu' hv'
        have hp := (point_mem_spike_iff _ _ _ p).mp hu'
        have hq := (point_mem_spike_iff _ _ _ q).mp hv'
        exact huv (hp.trans hq.symm)
      · rw [diagNbhd, basic_other hx] at hu' hv'
        exact huv (hu'.trans hv'.symm)
    · refine ⟨v.value ∅, fun x ⟨hu', hv'⟩ ↦ ?_⟩
      by_cases hx : x ∈ range point
      · obtain ⟨r, rfl⟩ := hx
        rw [diagNbhd, basic_point] at hv'
        rcases hv' with rfl | htail
        · exact hv (mem_range_self r)
        · have := htail.1 ∅
          omega
      · rw [diagNbhd, basic_other hx] at hu' hv'
        exact huv (hu'.trans hv'.symm)
  · refine ⟨u.value ∅, fun x ⟨hu', hv'⟩ ↦ ?_⟩
    by_cases hx : x ∈ range point
    · obtain ⟨r, rfl⟩ := hx
      rw [diagNbhd, basic_point] at hu'
      rcases hu' with rfl | htail
      · exact hu (mem_range_self r)
      · have := htail.1 ∅
        omega
    · rw [diagNbhd, basic_other hx] at hu' hv'
      exact huv (hu'.trans hv'.symm)

/-- `BingExampleH.Space` is not paracompact (since a normal paracompact space is fully T₄). -/
theorem not_paracompactSpace : ¬ParacompactSpace Space := fun h ↦
  not_fullyT4Space (@fullyT4Space_of_normalSpace_of_paracompactSpace Space _ inferInstance h)

end BingExampleH

/-! ### 6. Concrete ZFC spaces over `BingExampleH.Space` -/

/-- The complete arc space over Bing's Example H (ZFC; Row 13). -/
abbrev BingHArcSpace : Type := CompleteArcSpace BingExampleH.Space

namespace BingHArcSpace

/-- `BingHArcSpace` is nonempty. -/
theorem nonempty : Nonempty BingHArcSpace := inferInstance

/-- `BingHArcSpace` is nontrivial. -/
theorem nontrivial : Nontrivial BingHArcSpace := inferInstance

/-- `BingHArcSpace` is Hausdorff. -/
theorem t2Space : T2Space BingHArcSpace := inferInstance

/-- `BingHArcSpace` is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace BingHArcSpace :=
  CompleteArcSpace.perfectlyNormalSpace_of_gDeltaDiagonal
    BingExampleH.diagNbhd BingExampleH.isOpen_diagNbhd BingExampleH.mem_diagNbhd_self
    BingExampleH.antitone_diagNbhd BingExampleH.diagNbhd_sep

/-- `BingHArcSpace` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace BingHArcSpace := fun h ↦ by
  have : ParacompactSpace BingHArcSpace := h
  exact BingExampleH.not_paracompactSpace CompleteArcSpace.isClosedEmbedding_vertex.paracompactSpace

/-- `BingHArcSpace` is connected. -/
theorem connectedSpace : ConnectedSpace BingHArcSpace := inferInstance

/-- `BingHArcSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace BingHArcSpace := inferInstance

/-- `BingHArcSpace` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace BingHArcSpace := inferInstance

/-- `BingHArcSpace` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace BingHArcSpace := inferInstance

/-- `BingHArcSpace` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace BingHArcSpace := inferInstance

end BingHArcSpace

/-- The complete Bernstein space over Bing's Example H (ZFC; Row 11). -/
abbrev BingHBernsteinSpace : Type := CompleteBernsteinSpace BingExampleH.Space

namespace BingHBernsteinSpace

/-- `BingHBernsteinSpace` is nonempty. -/
theorem nonempty : Nonempty BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is nontrivial. -/
theorem nontrivial : Nontrivial BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is Hausdorff. -/
theorem t2Space : T2Space BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace BingHBernsteinSpace :=
  CompleteBernsteinSpace.perfectlyNormalSpace_of_gDeltaDiagonal
    BingExampleH.diagNbhd BingExampleH.isOpen_diagNbhd BingExampleH.mem_diagNbhd_self
    BingExampleH.antitone_diagNbhd BingExampleH.diagNbhd_sep

/-- `BingHBernsteinSpace` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace BingHBernsteinSpace := fun h ↦ by
  have : ParacompactSpace BingHBernsteinSpace := h
  exact BingExampleH.not_paracompactSpace
    CompleteBernsteinSpace.isClosedEmbedding_vertex.paracompactSpace

/-- `BingHBernsteinSpace` is connected. -/
theorem connectedSpace : ConnectedSpace BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace BingHBernsteinSpace := inferInstance

/-- `BingHBernsteinSpace` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace BingHBernsteinSpace :=
  inferInstance

/-- `BingHBernsteinSpace` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace BingHBernsteinSpace :=
  CompleteBernsteinSpace.not_biconnectedSpace

/-- `BingHBernsteinSpace` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace BingHBernsteinSpace :=
  CompleteBernsteinSpace.not_stronglyConnectedSpace

end BingHBernsteinSpace

/-- The Knaster–Kuratowski bouquet over Bing's Example H (ZFC; Row 9). -/
abbrev KnasterBingHBouquet : Type := KnasterDowkerBouquet BingExampleH.Space

namespace KnasterBingHBouquet

/-- `KnasterBingHBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterBingHBouquet := inferInstance

/-- `KnasterBingHBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterBingHBouquet := inferInstance

/-- `KnasterBingHBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterBingHBouquet := inferInstance

/-- `KnasterBingHBouquet` is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace KnasterBingHBouquet :=
  KnasterDowkerBouquet.perfectlyNormalSpace

/-- `KnasterBingHBouquet` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace KnasterBingHBouquet := fun h ↦ by
  have : ParacompactSpace KnasterBingHBouquet := h
  exact BingExampleH.not_paracompactSpace
    KnasterDowkerBouquet.isClosedEmbedding_base.paracompactSpace

/-- `KnasterBingHBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterBingHBouquet := by
  have : TotallySeparatedSpace BingExampleH.Space := inferInstance
  exact inferInstance

/-- `KnasterBingHBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterBingHBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterBingHBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterBingHBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterBingHBouquet

/-! ### 7. Miller attachment of Todorčević's strong S-space under CH (Row 8) -/

namespace S2MillerRefinements

/-- Wrapper carrying the CH-conditional instances of `TodorcevicStrongSSpace`. -/
def TodorcevicStrongSCH (_hCH : continuum.{0} = aleph 1) : Type :=
  TodorcevicStrongSSpace

namespace TodorcevicStrongSCH

variable {hCH : continuum.{0} = aleph 1}

instance instTopologicalSpace : TopologicalSpace (TodorcevicStrongSCH hCH) :=
  inferInstanceAs (TopologicalSpace TodorcevicStrongSSpace)

instance instNonempty : Nonempty (TodorcevicStrongSCH hCH) :=
  inferInstanceAs (Nonempty TodorcevicStrongSSpace)

instance instSeparableSpace : SeparableSpace (TodorcevicStrongSCH hCH) :=
  TodorcevicStrongSSpace.separableSpace (TodorcevicStrongS.boundingNumber_eq_aleph_one_of_ch hCH)

instance instT2Space : T2Space (TodorcevicStrongSCH hCH) :=
  TodorcevicStrongSSpace.t2Space (TodorcevicStrongS.boundingNumber_eq_aleph_one_of_ch hCH)

instance instZeroDimensionalSpace : ZeroDimensionalSpace (TodorcevicStrongSCH hCH) :=
  TodorcevicStrongSSpace.zeroDimensionalSpace
    (TodorcevicStrongS.boundingNumber_eq_aleph_one_of_ch hCH)

instance instPerfectlyNormalSpace : PerfectlyNormalSpace (TodorcevicStrongSCH hCH) :=
  TodorcevicStrongSSpace.perfectlyNormalSpace
    (TodorcevicStrongS.boundingNumber_eq_aleph_one_of_ch hCH)

theorem not_paracompactSpace : ¬ParacompactSpace (TodorcevicStrongSCH hCH) := fun h ↦
  TodorcevicStrongSSpace.not_fullyT4Space (TodorcevicStrongS.boundingNumber_eq_aleph_one_of_ch hCH)
    (@fullyT4Space_of_normalSpace_of_paracompactSpace (TodorcevicStrongSCH hCH) _ inferInstance h)

end TodorcevicStrongSCH

/-- Miller attachment of Todorčević's strong S-space under CH (Row 8). -/
def MillerTodorcevicStrongS (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH (TodorcevicStrongSCH hCH)

namespace MillerTodorcevicStrongS

variable (hCH : continuum.{0} = aleph 1)

instance instTopologicalSpace : TopologicalSpace (MillerTodorcevicStrongS hCH) :=
  inferInstanceAs (TopologicalSpace (MillerAttach hCH (TodorcevicStrongSCH hCH)))

/-- `MillerTodorcevicStrongS` is nonempty. -/
theorem nonempty : Nonempty (MillerTodorcevicStrongS hCH) :=
  MillerAttach.instNonempty

/-- `MillerTodorcevicStrongS` is nontrivial. -/
theorem nontrivial : Nontrivial (MillerTodorcevicStrongS hCH) :=
  MillerAttach.nontrivial

/-- `MillerTodorcevicStrongS` is Hausdorff. -/
theorem t2Space : T2Space (MillerTodorcevicStrongS hCH) :=
  MillerAttach.t2Space

/-- `MillerTodorcevicStrongS` is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace (MillerTodorcevicStrongS hCH) :=
  MillerAttach.perfectlyNormalSpace

/-- `MillerTodorcevicStrongS` is not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace (MillerTodorcevicStrongS hCH) := fun h ↦ by
  have : ParacompactSpace (MillerAttach hCH (TodorcevicStrongSCH hCH)) := h
  exact TodorcevicStrongSCH.not_paracompactSpace (hCH := hCH)
    MillerAttach.isClosedEmbedding_rem.paracompactSpace

/-- `MillerTodorcevicStrongS` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace (MillerTodorcevicStrongS hCH) :=
  MillerAttach.biconnectedSpace

/-- `MillerTodorcevicStrongS` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (MillerTodorcevicStrongS hCH) :=
  MillerAttach.not_hasDispersionPoint

end MillerTodorcevicStrongS

end S2MillerRefinements

end TopologyByExample
end

/-! ## Positive covering properties of Bing's example and Michael's subspace -/

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped Topology
namespace TopologyByExample.BingExampleG

private theorem locallyFinite_partition {X : Type*} [TopologicalSpace X] {V : Set (Set X)}
    (ho : ∀ v ∈ V, IsOpen v) (hc : ⋃₀ V = univ)
    (hp : ∀ u ∈ V, ∀ v ∈ V, (u ∩ v).Nonempty → u = v) :
    LocallyFinite (fun v : V ↦ v.val) := by
  intro x
  obtain ⟨v, hv, hx⟩ := mem_sUnion.1 (hc ▸ mem_univ x)
  refine ⟨v, (ho v hv).mem_nhds hx, (finite_singleton (⟨v, hv⟩ : V)).subset ?_⟩
  exact fun u hu ↦ Subtype.ext (hp u u.property v hv hu)

instance : CountablyParacompactSpace Space := by
  classical
  refine ⟨fun U hcnt ho hc ↦ ?_⟩
  have hcover (x : Space) : ∃ u : U, x ∈ u.val := by
    obtain ⟨u, hu, hx⟩ := mem_sUnion.1 (hc ▸ mem_univ x)
    exact ⟨⟨u, hu⟩, hx⟩
  choose a ha using fun r ↦ hcover (point r)
  have := hcnt.to_subtype
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat U
  let C (n : ℕ) : Coord := {r | code (a r) = n}
  let D (u : U) := (u.val ∩ yes (C (code u))) ∩ ⋂ j ∈ Finset.range (code u), (yes (C j))ᶜ
  have hDo (u : U) : IsOpen (D u) := ((ho _ u.property).inter (isClopen_yes _).isOpen).inter
    (isOpen_biInter_finset fun _ _ ↦ (isClopen_yes _).isClosed.isOpen_compl)
  have hD (r : ℝ) : point r ∈ D (a r) := by
    refine ⟨⟨ha r, rfl⟩, mem_iInter₂.2 fun j hj he ↦ ?_⟩
    exact (Finset.mem_range.1 hj).ne (show code (a r) = j from he).symm
  have hsep {u v : U} {x : Space} (hu : x ∈ D u) (hv : x ∈ D v) : u = v := by
    apply hcode
    rcases lt_trichotomy (code u) (code v) with h | h | h
    · exact ((mem_iInter₂.1 hv.2 _ (Finset.mem_range.2 h)) hu.1.2).elim
    · exact h
    · exact ((mem_iInter₂.1 hu.2 _ (Finset.mem_range.2 h)) hv.1.2).elim
  let Z : Set Space := (⋃ u, D u)ᶜ
  let V : Set (Set Space) := range D ∪ (fun x : Space ↦ {x}) '' Z
  have hVo (v : Set Space) (hv : v ∈ V) : IsOpen v := by
    obtain (⟨u, rfl⟩ | ⟨x, hx, rfl⟩) := hv
    · exact hDo u
    · apply isOpen_singleton_of_not_principal
      rintro ⟨r, rfl⟩
      exact hx (mem_iUnion.2 ⟨a r, hD r⟩)
  have hVc : ⋃₀ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ u, D u
    · obtain ⟨u, hu⟩ := mem_iUnion.1 hx
      exact mem_sUnion.2 ⟨D u, Or.inl (mem_range_self u), hu⟩
    · exact mem_sUnion.2 ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨V, hVo, hVc, locallyFinite_partition hVo hVc ?_, ?_⟩
  · rintro _ (⟨u, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨v, rfl⟩ | ⟨y, hy, rfl⟩) ⟨z, hzu, hzv⟩
    · exact congrArg D (hsep hzu hzv)
    · exact (hy (mem_iUnion.2 ⟨u, (show z = y from hzv) ▸ hzu⟩)).elim
    · exact (hx (mem_iUnion.2 ⟨v, (show z = x from hzu) ▸ hzv⟩)).elim
    · exact congrArg singleton ((show z = x from hzu).symm.trans hzv)
  · rintro _ (⟨u, rfl⟩ | ⟨x, _, rfl⟩)
    · exact ⟨u, u.property, fun _ h ↦ h.1.1⟩
    · obtain ⟨u, hu⟩ := hcover x
      exact ⟨u, u.property, singleton_subset_iff.2 hu⟩

/-- In Michael's subspace each point belongs to the true singleton-coordinate cylinders for only
finitely many real labels. -/
theorem finite_true_singletons (x : Michael) : {r : ℝ | ({r} : Coord) ∈ x.val.support}.Finite := by
  rcases x.property with ⟨r, hr⟩ | h
  · apply (finite_singleton r).subset
    intro s hs
    rw [← hr] at hs
    exact (show r = s from hs).symm
  · exact h.preimage (fun _ _ _ _ he ↦ singleton_injective he)

instance : MetacompactSpace Michael := by
  classical
  let A (x : Michael) := if h : x.val ∈ range point then
    (Subtype.val ⁻¹' yes {h.choose} : Set Michael) else {x}
  apply metacompactSpace_of_closed_image_of_pointFinite_neighbourhoods
    id (fun s hs ↦ by simpa using hs) Function.surjective_id A
  · intro x
    dsimp [A]
    split_ifs with h
    · exact (isClopen_yes _).isOpen.preimage continuous_subtype_val
    · have he : (Subtype.val ⁻¹' {x.val} : Set Michael) = {x} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, Subtype.val_inj]
      rw [← he]
      exact (isOpen_singleton_of_not_principal h).preimage continuous_subtype_val
  · intro x
    dsimp [A]
    split_ifs with h
    · change ({h.choose} : Coord) ∈ x.val.support
      have hp : ({h.choose} : Coord) ∈ (point h.choose).support := rfl
      simpa only [h.choose_spec] using hp
    · rfl
  · intro x
    apply ((finite_singleton x).union ((finite_true_singletons x).image mPoint)).subset
    intro y hy
    change x ∈ A y at hy
    dsimp [A] at hy
    split_ifs at hy with h
    · exact Or.inr ⟨h.choose, hy, Subtype.ext h.choose_spec⟩
    · exact Or.inl (show x = y from hy).symm

end TopologyByExample.BingExampleG
end

/-! ## Separation and support strata in Bing's example -/

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped Topology Cardinal
namespace TopologyByExample.BingExampleG

instance : CompletelyNormalSpace Space := by
  refine ⟨fun {s t} hst hts ↦ SeparatedNhds.disjoint_nhdsSet ?_⟩
  let H := yes (point ⁻¹' s)
  have hH : IsClopen H := isClopen_yes _
  have hd : Disjoint s t := hst.mono_left subset_closure
  refine ⟨(H \ closure t) ∪ (s \ range point), (Hᶜ \ closure s) ∪ (t \ range point),
    (hH.isOpen.sdiff isClosed_closure).union (isOpen_of_disjoint_principals disjoint_sdiff_left),
    (hH.isClosed.isOpen_compl.sdiff isClosed_closure).union
      (isOpen_of_disjoint_principals disjoint_sdiff_left), ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨hx, Set.disjoint_left.1 hts hx⟩
    · exact Or.inr ⟨hx, h⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨Set.disjoint_left.1 hd.symm hx, Set.disjoint_left.1 hst.symm hx⟩
    · exact Or.inr ⟨hx, h⟩
  · apply Set.disjoint_left.2
    intro x h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₂.1 h₁.1
    · exact h₁.2 (subset_closure h₂.1)
    · exact h₂.2 (subset_closure h₁.1)
    · exact Set.disjoint_left.1 hd h₁.1 h₂.1

/-- All binary vectors with at most `n` nonzero coordinates. -/
def level (n : ℕ) : Set Space :=
  {x | ∀ f : Finset Coord, ↑f ⊆ x.support → f.card ≤ n}

/-- A fixed finite support bound excludes all principal evaluations. -/
theorem level_disjoint_principals (n : ℕ) : Disjoint (level n) (range point) := by
  apply Set.disjoint_left.2
  rintro _ hn ⟨r, rfl⟩
  obtain ⟨f, hf, he⟩ := (show (point r).support.Infinite from
    fun h ↦ not_countable_support_point r h.countable).exists_subset_card_eq (n + 1)
  have := hn f hf
  omega

/-- The vectors with a fixed finite bound on their support size form a closed set. -/
theorem isClosed_level (n : ℕ) : IsClosed (level n) := by
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x hx
  change ¬∀ f : Finset Coord, ↑f ⊆ x.support → f.card ≤ n at hx
  push Not at hx
  obtain ⟨f, hf, hn⟩ := hx
  refine (nhds_basis x).mem_iff.2 ⟨f, trivial, fun y hy hyl ↦ hn.not_ge (hyl f ?_)⟩
  exact fun q hq ↦ (basic_subset_cyl x f hy q hq).2 (hf hq)

/-- The vectors with bounded finite support form a discrete subspace. -/
theorem isDiscrete_level (n : ℕ) : IsDiscrete (level n) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  intro x hx
  exact ⟨{x}, isOpen_singleton_of_not_principal
    (Set.disjoint_left.1 (level_disjoint_principals n) hx),
    inter_eq_left.2 (singleton_subset_iff.2 hx)⟩

/-- Every finite support belongs to some bounded support level. -/
theorem finite_mem_level {x : Space} (hx : x.support.Finite) : ∃ n, x ∈ level n := by
  classical
  refine ⟨hx.toFinset.card, fun f hf ↦ Finset.card_le_card fun q hq ↦ ?_⟩
  exact hx.mem_toFinset.2 (hf hq)

/-- Every subset of Michael's space is a countable intersection of open sets. -/
theorem isGδ_michael (s : Set Michael) : IsGδ s := by
  let E := Subtype.val '' sᶜ
  let F := fun n ↦ (E ∩ range point) ∪ (E ∩ level n)
  have hc (n : ℕ) : IsClosed (F n) :=
    (isClosed_of_subset_discrete_closed inter_subset_right isDiscrete_principals
      isClosed_principals).union
      (isClosed_of_subset_discrete_closed inter_subset_right
        (isDiscrete_level n) (isClosed_level n))
  have he : s = ⋂ n, (Subtype.val ⁻¹' (F n)ᶜ : Set Michael) := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx n hn
      have hE : x.val ∈ E := hn.elim And.left And.left
      obtain ⟨y, hy, he⟩ := hE
      exact hy (Subtype.ext he ▸ hx)
    · intro hx
      by_contra h
      have hxE : x.val ∈ E := ⟨x, h, rfl⟩
      rcases x.property with hM | hf
      · exact hx 0 (Or.inl ⟨hxE, hM⟩)
      · obtain ⟨n, hn⟩ := finite_mem_level hf
        exact hx n (Or.inr ⟨hxE, hn⟩)
  rw [he]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hc n).isOpen_compl.preimage continuous_subtype_val

instance : PerfectlyNormalSpace Michael where
  closed_gdelta := fun {_} _ ↦ isGδ_michael _

instance : ScatteredSpace Space := by
  apply scatteredSpace_iff_exists_isolated.2
  intro s hs
  by_cases h : s ⊆ range point
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 isDiscrete_principals x (h hx)
    have hxU : x ∈ U := (show x ∈ U ∩ range point from he ▸ mem_singleton x).1
    exact ⟨x, hx, U, hU.mem_nhds hxU, he ▸ inter_subset_inter_right _ h⟩
  · obtain ⟨x, hx, hM⟩ := not_subset.1 h
    exact ⟨x, hx, {x}, (isOpen_singleton_of_not_principal hM).mem_nhds rfl, inter_subset_left⟩

end TopologyByExample.BingExampleG
end

/-! ## Cardinalities and local bases in Bing's examples -/

noncomputable section
open Set Filter TopologicalSpace Cardinal
open scoped Topology
namespace TopologyByExample.BingExampleG

/-- The full space has the cardinality of the double power set of the reals. -/
theorem cardinality : #Space = 2 ^ ((2 : Cardinal) ^ 𝔠) := by
  let e : Space ≃ Set (Set ℝ) := ⟨Space.support, Space.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa [mk_real] using Cardinal.mk_congr e

/-- Bing's full space exceeds the book's largest cardinality bound. -/
theorem not_cardinality_atMost : ¬ #Space ≤ 2 ^ 𝔠 := by
  rw [cardinality]
  exact (cantor _).not_ge

/-- A finite support, considered as a point of Michael's subspace. -/
def finitePoint (f : Finset Coord) : Michael := ⟨⟨↑f⟩, Or.inr f.finite_toSet⟩

/-- Every point in Michael's space is principal or has a finite support. -/
theorem sum_surjective : Function.Surjective (Sum.elim mPoint finitePoint) := by
  classical
  intro x
  rcases x.property with ⟨r, hr⟩ | hf
  · exact ⟨Sum.inl r, Subtype.ext hr⟩
  · exact ⟨Sum.inr hf.toFinset, Subtype.ext (Space.ext hf.coe_toFinset)⟩

/-- A singleton support determines its unique coordinate. -/
theorem singleton_support_injective : Function.Injective
    (fun q : Coord ↦ finitePoint {q}) := by
  intro q r h
  have h' := congrArg (fun x : Michael ↦ x.val.support) h
  simpa [finitePoint] using h'

/-- Michael's space has cardinality two to the continuum. -/
theorem michael_cardinality : #Michael = 2 ^ 𝔠 := by
  apply le_antisymm
  · have h := mk_le_of_surjective sum_surjective
    have hc : #Coord = 2 ^ 𝔠 := by simp [Coord, mk_real]
    simp only [mk_sum, mk_real, mk_finset_of_infinite, hc, lift_id] at h
    rw [
      add_eq_right (aleph0_le_continuum.trans (cantor 𝔠).le) (cantor 𝔠).le] at h
    exact h
  · simpa [Coord, mk_real] using mk_le_of_injective singleton_support_injective

/-- Michael's space does not have cardinality continuum. -/
theorem michael_not_cardinality_continuum : #Michael ≠ 𝔠 := by
  rw [michael_cardinality]
  exact (cantor 𝔠).ne'

/-- Michael's space satisfies the upper cardinality bound in the charts. -/
theorem michael_cardinality_atMost : #Michael ≤ 2 ^ 𝔠 := michael_cardinality.le

/-- Countably many finite coordinate restrictions cannot form a local basis at a principal point. -/
theorem michael_not_firstCountableTopology : ¬ FirstCountableTopology Michael := by
  classical
  intro h
  let := h
  obtain ⟨U, hU⟩ := (𝓝 (mPoint 0)).exists_antitone_basis
  have hb (n : ℕ) := (nhds_mPoint 0).mem_iff.1 (hU.mem n)
  choose f _ hf using hb
  have hc : (⋃ n, (f n : Set Coord)).Countable :=
    countable_iUnion fun n ↦ (f n).finite_toSet.countable
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ (point 0).support, q ∉ ⋃ n, (f n : Set Coord) := by
    by_contra hn
    push Not at hn
    exact not_countable_support_point 0 (hc.mono hn)
  have hn : (Subtype.val ⁻¹' yes q : Set Michael) ∈ 𝓝 (mPoint 0) :=
    ((isClopen_yes q).isOpen.preimage continuous_subtype_val).mem_nhds hq
  obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.1 hn
  have hy := hn (hf n (truncate_mem_cyl (point 0) (f := f n) (Finset.Subset.refl _)))
  exact hqf (mem_iUnion.2 ⟨n, hy.2⟩)

/-- The full space is not first countable, since Michael's subspace is not. -/
theorem not_firstCountableTopology : ¬ FirstCountableTopology Space := by
  intro h
  let := h
  exact michael_not_firstCountableTopology
    (firstCountableTopology_induced Michael Space Subtype.val)

end TopologyByExample.BingExampleG
end

/-! ## Discrete subsets and separation obstructions in Bing's spaces -/

noncomputable section
open Set Filter TopologicalSpace Cardinal
open scoped Topology
namespace TopologyByExample.BingExampleG

/-- Finite-support points are never principal evaluations. -/
theorem not_principal_of_finite {x : Space} (hx : x.support.Finite) : x ∉ range point := by
  rintro ⟨r, rfl⟩
  exact not_countable_support_point r hx.countable

/-- Every finite-support point is isolated. -/
theorem isOpen_singleton_finite (f : Finset Coord) :
    IsOpen ({(finitePoint f).val} : Set Space) :=
  isOpen_singleton_of_not_principal (not_principal_of_finite f.finite_toSet)

/-- Finite-support points remain isolated in Michael's subspace. -/
theorem michael_isOpen_singleton_finite (f : Finset Coord) :
    IsOpen ({finitePoint f} : Set Michael) := by
  have he : (Subtype.val ⁻¹' {(finitePoint f).val} : Set Michael) = {finitePoint f} := by
    ext x
    exact Subtype.val_inj
  rw [← he]
  exact (isOpen_singleton_finite f).preimage continuous_subtype_val

/-- The principal evaluations form a closed discrete subset of size continuum. -/
theorem closed_discrete_continuum :
    ∃ s : Set Space, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  refine ⟨range point, isClosed_principals, isDiscrete_principals, ?_⟩
  rw [← mk_real]
  exact mk_le_of_injective (f := fun r ↦ (⟨point r, mem_range_self _⟩ : range point))
    (fun _ _ h ↦ point_injective (congrArg Subtype.val h))

/-- The principal evaluations give the same obstruction in Michael's subspace. -/
theorem michael_closed_discrete_continuum :
    ∃ s : Set Michael, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  refine ⟨Subtype.val ⁻¹' range point, isClosed_principals.preimage continuous_subtype_val,
    isDiscrete_principals.preimage continuous_subtype_val.continuousOn Subtype.val_injective, ?_⟩
  rw [← mk_real]
  exact mk_le_of_injective
    (f := fun r ↦ (⟨mPoint r, mem_range_self _⟩ : Subtype.val ⁻¹' range point))
    (fun _ _ h ↦ mPoint_injective (congrArg Subtype.val h))

private theorem not_ccc_of_isolated_reals {X : Type*} [TopologicalSpace X]
    (e : ℝ → X) (he : Function.Injective e) (ho : ∀ r, IsOpen ({e r} : Set X)) :
    ¬ ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  intro h
  let f : ℝ → Set X := fun r ↦ {e r}
  have hf : Function.Injective f := fun _ _ hh ↦ he (singleton_injective hh)
  have hc := h (range f) (by
    rintro _ ⟨r, rfl⟩
    exact ⟨ho r, singleton_nonempty _⟩) (by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact disjoint_singleton.mpr (fun hh ↦ hne (congrArg singleton hh)))
  exact not_countable_univ (countable_of_injective_of_countable_image hf.injOn
    (by simpa only [image_univ] using hc))

/-- Michael's space contains uncountably many isolated points. -/
theorem michael_not_countableChainCondition :
    ¬ ∀ S : Set (Set Michael), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  not_ccc_of_isolated_reals (fun r ↦ finitePoint {({r} : Coord)})
    (singleton_support_injective.comp singleton_injective)
    (fun _ ↦ michael_isOpen_singleton_finite _)

/-- Bing's full space contains uncountably many isolated points. -/
theorem not_countableChainCondition :
    ¬ ∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  not_ccc_of_isolated_reals (fun r ↦ (finitePoint {({r} : Coord)}).val)
    (fun _ _ h ↦ singleton_injective (singleton_support_injective (Subtype.ext h)))
    (fun _ ↦ isOpen_singleton_finite _)

/-- A principal singleton is not a countable intersection of open sets in the full cube. -/
theorem not_isGδ_singleton_point (r : ℝ) : ¬ IsGδ ({point r} : Set Space) := by
  intro h
  obtain ⟨U, ho, he⟩ := h.eq_iInter_nat
  have hp (n : ℕ) : point r ∈ U n := mem_iInter.1 (he ▸ mem_singleton _) n
  have hb (n : ℕ) := (nhds_point r).mem_iff.1 ((ho n).mem_nhds (hp n))
  choose f _ hf using hb
  let x : Space := ⟨(point r).support ∩ ⋃ n, (f n : Set Coord)⟩
  have hx : x ∈ ⋂ n, U n := mem_iInter.2 fun n ↦ hf n (fun q hq ↦
    ⟨And.left, fun hh ↦ ⟨hh, mem_iUnion.2 ⟨n, hq⟩⟩⟩)
  have hxr : x = point r := mem_singleton_iff.1 (he.symm ▸ hx)
  have hc : x.support.Countable :=
    (countable_iUnion fun n ↦ (f n).finite_toSet.countable).mono inter_subset_right
  exact not_countable_support_point r (hxr ▸ hc)

/-- Bing's full space is not perfectly normal. -/
theorem not_perfectlyNormalSpace : ¬ PerfectlyNormalSpace Space := by
  intro h
  let := h
  exact not_isGδ_singleton_point 0 isClosed_singleton.isGδ

instance : ScatteredSpace Michael :=
  ScatteredSpace.of_injective Subtype.val_injective continuous_subtype_val

/-- Both examples have a principal point. -/
instance : Nonempty Space := ⟨point 0⟩

instance : Nonempty Michael := ⟨mPoint 0⟩

instance : Nontrivial Space := point_injective.nontrivial

instance : Nontrivial Michael := mPoint_injective.nontrivial

/-- Michael's cardinality is not smaller than the continuum. -/
theorem michael_not_cardinality_less : ¬ #Michael < 𝔠 := by
  rw [michael_cardinality]
  exact (cantor 𝔠).le.not_gt

end TopologyByExample.BingExampleG
end

/-! ## Remaining covering obstructions for Bing's space -/

noncomputable section
open Set Filter TopologicalSpace Cardinal
open scoped Topology
namespace TopologyByExample.BingExampleG

/-- Michael's space is not weakly locally compact. -/
theorem michael_not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace Michael := by
  intro h
  let := h
  exact michael_not_firstCountableTopology
    firstCountableTopology_of_weaklyLocallyCompactSpace_of_perfectlyNormalSpace

/-- The full space inherits the local compactness obstruction from its closed subspace. -/
theorem not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace Space := by
  intro h
  let := h
  exact michael_not_weaklyLocallyCompactSpace
    isClosed_michael.isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace

/-- Bing's space is not fully T₄, because Michael's closed subspace is not. -/
theorem not_fullyT4Space : ¬ FullyT4Space Space := by
  intro h
  let := h
  exact michael_not_fullyT4Space
    (fullyT4Space_of_isClosedEmbedding isClosed_michael.isClosedEmbedding_subtypeVal)

end TopologyByExample.BingExampleG
end

/-! ## Two open colours accumulating at the principal points -/

noncomputable section
open Set Filter TopologicalSpace Cardinal
open scoped Topology
namespace TopologyByExample.BingExampleG

/-- Finite supports are determined by their points. -/
theorem finitePoint_injective : Function.Injective finitePoint := by
  intro f g h
  exact Finset.coe_injective (congrArg (fun x : Michael ↦ x.val.support) h)

/-- Every finite coordinate specification extends to a finite support of either parity. -/
theorem exists_finitePoint_parity (x : Space) (f : Finset Coord) (b : ℕ) (hb : b < 2) :
    ∃ g : Finset Coord, (finitePoint g).val ∈ cyl x f ∧ g.card % 2 = b := by
  classical
  let a := f.filter (· ∈ x.support)
  have ha : (finitePoint a).val ∈ cyl x f := by
    intro q hq
    simp [finitePoint, a, hq]
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset f
  have hqa : q ∉ a := fun h ↦ hq (Finset.mem_filter.1 h).1
  have hai : (finitePoint (insert q a)).val ∈ cyl x f := by
    intro p hp
    have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
    simpa [finitePoint, hpq] using ha p hp
  by_cases h : a.card % 2 = b
  · exact ⟨a, ha, h⟩
  · refine ⟨insert q a, hai, ?_⟩
    rw [Finset.card_insert_of_notMem hqa]
    omega

/-- Finite-support vectors coloured by the parity of their support size. -/
def colour (b : ℕ) : Set Space :=
  {x | ∃ f : Finset Coord, f.card % 2 = b ∧ (finitePoint f).val = x}

/-- Each colour is open, since it consists of isolated points. -/
theorem isOpen_colour (b : ℕ) : IsOpen (colour b) := by
  apply isOpen_iff_forall_mem_open.2
  rintro x ⟨f, hf, rfl⟩
  exact ⟨_, singleton_subset_iff.2 ⟨f, hf, rfl⟩, isOpen_singleton_finite f, rfl⟩

/-- The two colours are disjoint. -/
theorem disjoint_colours : Disjoint (colour 0) (colour 1) := by
  apply Set.disjoint_left.2
  rintro x ⟨f, hf, hfx⟩ ⟨g, hg, hgx⟩
  have he := finitePoint_injective (Subtype.ext (hfx.trans hgx.symm))
  subst g
  omega

/-- Both colours accumulate at each principal point of the full space. -/
theorem point_mem_closure_colour (r : ℝ) (b : ℕ) (hb : b < 2) :
    point r ∈ closure (colour b) := by
  apply (mem_closure_iff_nhds_basis (nhds_point r)).2
  intro f _
  obtain ⟨g, hg, hgb⟩ := exists_finitePoint_parity (point r) f b hb
  exact ⟨(finitePoint g).val, ⟨g, hgb, rfl⟩, hg⟩

/-- Both colours also accumulate at each principal point inside Michael's subspace. -/
theorem mPoint_mem_closure_colour (r : ℝ) (b : ℕ) (hb : b < 2) :
    mPoint r ∈ closure (Subtype.val ⁻¹' colour b : Set Michael) := by
  apply (mem_closure_iff_nhds_basis (nhds_mPoint r)).2
  intro f _
  obtain ⟨g, hg, hgb⟩ := exists_finitePoint_parity (point r) f b hb
  exact ⟨finitePoint g, ⟨g, hgb, rfl⟩, hg⟩

/-- Bing's full space is not extremally disconnected. -/
theorem not_extremallyDisconnected : ¬ ExtremallyDisconnected Space := by
  intro h
  let := h
  exact Set.disjoint_left.1
    (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen disjoint_colours
      (isOpen_colour 0) (isOpen_colour 1))
    (point_mem_closure_colour 0 0 (by decide)) (point_mem_closure_colour 0 1 (by decide))

/-- Michael's subspace is not extremally disconnected. -/
theorem michael_not_extremallyDisconnected : ¬ ExtremallyDisconnected Michael := by
  intro h
  let := h
  exact Set.disjoint_left.1
    (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen
      (disjoint_colours.preimage Subtype.val)
      ((isOpen_colour 0).preimage continuous_subtype_val)
      ((isOpen_colour 1).preimage continuous_subtype_val))
    (mPoint_mem_closure_colour 0 0 (by decide)) (mPoint_mem_closure_colour 0 1 (by decide))

end TopologyByExample.BingExampleG
end

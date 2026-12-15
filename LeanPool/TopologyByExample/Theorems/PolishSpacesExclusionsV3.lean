/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
public import LeanPool.TopologyByExample.Theorems.DendriteArcs
public import LeanPool.TopologyByExample.Theorems.OnePointCompactification
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum

/-!
# Polish space exclusions v0.3.0: FPP obstruction, Effros, and Ungar's theorems

This file proves structural exclusion theorems for the Polish spaces study:

* `not_fixedPointProperty_of_locallyCompact_locallyConnected_noncompact`: every noncompact
  locally compact locally connected Polish space fails the fixed-point property.
* `connected_locallyCompact_polish_cdh_locallyConnected`: every connected locally compact
  countable-dense-homogeneous Polish space is locally connected (Ungar's theorem).
* `connected_locallyConnected_homogeneous_polish_of_cutPoint_linearlyOrderable` and
  `connected_locallyConnected_homogeneous_polish_of_cutPoint_bihomogeneous`: every connected
  locally connected homogeneous Polish space with a cut point is linearly orderable and
  bihomogeneous.
* `connected_locallyCompact_polish_cdh_bihomogeneous`: every connected locally compact
  countable-dense-homogeneous Polish space is bihomogeneous (Ungar's theorem).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Metric OnePoint

namespace TopologyByExample.PolishSpaces

universe u

/-! ### Section 1: Noncompact locally compact locally connected Polish FPP obstruction -/

section NoncompactFPP

variable {X : Type u} [TopologicalSpace X]

/-- In a connected locally connected space, any connected component of the complement of a
nonempty closed set `A` contained in `interior B` that does not lie inside the closed set `B`
must intersect `frontier B`. -/
private theorem connectedComponentIn_compl_inter_frontier_nonempty
    [PreconnectedSpace X] [LocallyConnectedSpace X]
    {A B : Set X} (hAc : IsClosed A) (hAne : A.Nonempty) (hBc : IsClosed B)
    (hAB : A ⊆ interior B) {x : X} (hx : x ∈ Aᶜ)
    (hnot : ¬connectedComponentIn Aᶜ x ⊆ B) :
    (connectedComponentIn Aᶜ x ∩ frontier B).Nonempty := by
  set U : Set X := connectedComponentIn Aᶜ x
  have hUo : IsOpen U := hAc.isOpen_compl.connectedComponentIn
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUsub : U ⊆ Aᶜ := connectedComponentIn_subset Aᶜ x
  have hUcl_inter : (closure U ∩ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hcl_sub : closure U ⊆ Aᶜ := fun z hz hA ↦
      (eq_empty_iff_forall_notMem.1 hemp) z ⟨hz, hA⟩
    have hUclosed : IsClosed U := by
      rw [← closure_subset_iff_isClosed]
      exact (hUc.closure).subset_connectedComponentIn (subset_closure hxU) hcl_sub
    have hclopen : IsClopen U := ⟨hUclosed, hUo⟩
    have hUuniv : U = univ := hclopen.eq_univ ⟨x, hxU⟩
    obtain ⟨a, ha⟩ := hAne
    exact hUsub (hUuniv ▸ trivial) ha
  obtain ⟨z, hzcl, hzA⟩ := hUcl_inter
  obtain ⟨y₁, hy₁int, hy₁U⟩ := mem_closure_iff.1 hzcl (interior B) isOpen_interior (hAB hzA)
  obtain ⟨y₂, hy₂U, hy₂B⟩ := not_subset.1 hnot
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hcov : U ⊆ interior B ∪ Bᶜ := by
    intro w hw
    by_cases hwB : w ∈ B
    · by_cases hwint : w ∈ interior B
      · exact Or.inl hwint
      · exfalso
        exact (eq_empty_iff_forall_notMem.1 hemp) w ⟨hw, subset_closure hwB, hwint⟩
    · exact Or.inr hwB
  have hdisj : U ∩ (interior B ∩ Bᶜ) = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hwint hwB
    exact hwB (interior_subset hwint)
  rcases isPreconnected_iff_subset_of_disjoint.1 hUc (interior B) Bᶜ
      isOpen_interior hBc.isOpen_compl hcov hdisj with h1 | h2
  · exact hy₂B (interior_subset (h1 hy₂U))
  · exact h2 hy₁U (interior_subset hy₁int)

/-- Two connected components of the same set either coincide or are disjoint. -/
private theorem connectedComponentIn_eq_or_disjoint {S : Set X} {x y : X} :
    connectedComponentIn S x = connectedComponentIn S y ∨
      Disjoint (connectedComponentIn S x) (connectedComponentIn S y) := by
  by_cases h : (connectedComponentIn S x ∩ connectedComponentIn S y).Nonempty
  · left
    obtain ⟨z, hzx, hzy⟩ := h
    exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
  · right
    rwa [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]

/-- Given a compact exhaustion `K` of a noncompact connected locally connected Hausdorff space
with `K 0` nonempty, there exists a nested sequence `U n` of unbounded connected components of
`(K n)ᶜ`. -/
private theorem exists_nested_unbounded_components
    [PreconnectedSpace X] [LocallyConnectedSpace X] [T2Space X]
    (hnc : ¬CompactSpace X) (K : ℕ → Set X) (hK_cmp : ∀ n, IsCompact (K n))
    (hK_mono : Monotone K) (hK_int : ∀ n, K n ⊆ interior (K (n + 1)))
    (hK_ne : ∀ n, (K n).Nonempty) :
    ∃ U : ℕ → Set X,
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ U n ⊆ (K n)ᶜ) ∧
      (∀ n, U (n + 1) ⊆ U n) := by
  classical
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ (hK_cmp n).isClosed
  let Comp (n : ℕ) : Set (Set X) :=
    { U : Set X | ∃ x ∈ (K n)ᶜ, U = connectedComponentIn (K n)ᶜ x }
  let FarComp (n : ℕ) : Set (Set X) := { U ∈ Comp n | ¬U ⊆ K (n + 1) }
  let UnbComp (n : ℕ) : Set (Set X) := { U ∈ Comp n | ∀ m, ¬U ⊆ K m }
  have hComp_open : ∀ n, ∀ U ∈ Comp n, IsOpen U := by
    rintro n U ⟨x, _, rfl⟩
    exact (hK_closed n).isOpen_compl.connectedComponentIn
  have hComp_conn : ∀ n, ∀ U ∈ Comp n, IsConnected U := by
    rintro n U ⟨x, hx, rfl⟩
    exact isConnected_connectedComponentIn_iff.2 hx
  have hComp_sub : ∀ n, ∀ U ∈ Comp n, U ⊆ (K n)ᶜ := by
    rintro n U ⟨x, _, rfl⟩
    exact connectedComponentIn_subset (K n)ᶜ x
  have hComp_disj : ∀ n, ∀ U ∈ Comp n, ∀ V ∈ Comp n, U = V ∨ Disjoint U V := by
    rintro n U ⟨x, _, rfl⟩ V ⟨y, _, rfl⟩
    exact connectedComponentIn_eq_or_disjoint
  have hFar_finite : ∀ n, (FarComp n).Finite := by
    intro n
    have hfr_cmp : IsCompact (frontier (K (n + 1))) :=
      (hK_cmp (n + 1)).of_isClosed_subset isClosed_frontier (by
        rw [frontier_eq_closure_inter_closure, (hK_closed (n + 1)).closure_eq]
        exact inter_subset_left)
    have hfr_cov : frontier (K (n + 1)) ⊆ ⋃ U : Comp n, U.val := by
      intro y hy
      have hy_compl : y ∈ (K n)ᶜ := fun hyKn ↦ hy.2 (hK_int n hyKn)
      exact mem_iUnion.2 ⟨⟨connectedComponentIn (K n)ᶜ y, y, hy_compl, rfl⟩,
        mem_connectedComponentIn hy_compl⟩
    obtain ⟨t, ht⟩ := hfr_cmp.elim_finite_subcover (fun U : Comp n ↦ U.val)
      (fun U ↦ hComp_open n U.val U.property) hfr_cov
    have hsub : FarComp n ⊆ Subtype.val '' (t : Set (Comp n)) := by
      rintro U ⟨⟨x, hx, rfl⟩, hUnot⟩
      obtain ⟨y, hyU, hyfr⟩ := connectedComponentIn_compl_inter_frontier_nonempty
        (hK_closed n) (hK_ne n) (hK_closed (n + 1)) (hK_int n) hx hUnot
      obtain ⟨V, hVt, hyV⟩ := mem_iUnion₂.1 (ht hyfr)
      rcases hComp_disj n _ ⟨x, hx, rfl⟩ V.val V.property with hUV | hdisj
      · exact ⟨V, hVt, hUV.symm⟩
      · exact (Set.disjoint_left.1 hdisj hyU hyV).elim
    exact (t.finite_toSet.image Subtype.val).subset hsub
  have hUnb_finite : ∀ n, (UnbComp n).Finite := fun n ↦
    (hFar_finite n).subset fun _ hU ↦ ⟨hU.1, hU.2 (n + 1)⟩
  have hUnb_ne : ∀ n, (UnbComp n).Nonempty := by
    intro n
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ U ∈ FarComp n, ∃ m, U ⊆ K m := by
      intro U hU
      by_contra hnot
      push Not at hnot
      have : U ∈ UnbComp n := ⟨hU.1, hnot⟩
      rw [hemp] at this
      exact this
    choose m_of hm_of using hall
    let F : Finset (Set X) := (hFar_finite n).toFinset
    let M : ℕ := max (n + 1) (F.sup fun U ↦ if h : U ∈ FarComp n then m_of U h else 0)
    have huniv : (univ : Set X) ⊆ K M := by
      intro x _
      by_cases hx : x ∈ K n
      · exact hK_mono (Nat.le_trans (Nat.le_succ n) (le_max_left _ _)) hx
      · set U := connectedComponentIn (K n)ᶜ x
        by_cases hUsub : U ⊆ K (n + 1)
        · exact hK_mono (le_max_left _ _) (hUsub (mem_connectedComponentIn hx))
        · have hUfar : U ∈ FarComp n := ⟨⟨x, hx, rfl⟩, hUsub⟩
          have hle : m_of U hUfar ≤ M := le_trans (by
            have := Finset.le_sup (f := fun W ↦ if h : W ∈ FarComp n then m_of W h else 0)
              ((hFar_finite n).mem_toFinset.2 hUfar)
            simpa [hUfar] using this) (le_max_right _ _)
          exact hK_mono hle (hm_of U hUfar (mem_connectedComponentIn hx))
    exact hnc (isCompact_univ_iff.1 ((hK_cmp M).of_isClosed_subset isClosed_univ huniv))
  have hparent : ∀ {n m : ℕ}, n ≤ m → ∀ V ∈ UnbComp m, ∃ U ∈ UnbComp n, V ⊆ U := by
    rintro n m hnm V ⟨⟨x, hx, rfl⟩, hVunb⟩
    have hsub : (K m)ᶜ ⊆ (K n)ᶜ := compl_subset_compl.2 (hK_mono hnm)
    have hVU := connectedComponentIn_mono x hsub
    exact ⟨connectedComponentIn (K n)ᶜ x,
      ⟨⟨x, hsub hx, rfl⟩, fun k hs ↦ hVunb k (hVU.trans hs)⟩, hVU⟩
  have hsub_of_meet : ∀ {n m : ℕ}, n ≤ m → ∀ {V : Set X}, V ∈ UnbComp m →
      ∀ {U : Set X}, U ∈ UnbComp n → (V ∩ U).Nonempty → V ⊆ U := by
    rintro n m hnm V hV U ⟨⟨x, _, rfl⟩, _⟩ ⟨w, hwV, hwU⟩
    rw [connectedComponentIn_eq hwU]
    exact (hComp_conn m V hV.1).isPreconnected.subset_connectedComponentIn hwV
      ((hComp_sub m V hV.1).trans (compl_subset_compl.2 (hK_mono hnm)))
  let Good (n : ℕ) (U : Set X) : Prop :=
    U ∈ UnbComp n ∧ ∀ m, n ≤ m → ∃ V ∈ UnbComp m, V ⊆ U
  have hGood_step : ∀ n U, Good n U → ∃ V, Good (n + 1) V ∧ V ⊆ U := by
    intro n U ⟨hUunb, hUdeep⟩
    by_contra hnone
    push Not at hnone
    have hbad : ∀ V ∈ UnbComp (n + 1), V ⊆ U →
        ∃ m, n + 1 ≤ m ∧ ∀ W ∈ UnbComp m, ¬W ⊆ V := by
      intro V hVunb hVU
      by_contra hall
      push Not at hall
      exact hnone V ⟨hVunb, hall⟩ hVU
    choose mb hmb_le hmb_no using hbad
    let F : Finset (Set X) := (hUnb_finite (n + 1)).toFinset
    let M : ℕ := max (n + 1) (F.sup fun V ↦
      if h : V ∈ UnbComp (n + 1) ∧ V ⊆ U then mb V h.1 h.2 else n + 1)
    obtain ⟨W, hWunb, hWU⟩ := hUdeep M (Nat.le_trans (Nat.le_succ n) (le_max_left _ _))
    obtain ⟨V, hVunb, hWV⟩ := hparent (le_max_left _ _) W hWunb
    obtain ⟨w, hwW⟩ := (hComp_conn M W hWunb.1).nonempty
    have hVU : V ⊆ U := hsub_of_meet (Nat.le_succ n) hVunb hUunb ⟨w, hWV hwW, hWU hwW⟩
    have hle : mb V hVunb hVU ≤ M := le_trans (by
      have := Finset.le_sup (f := fun Z ↦
        if h : Z ∈ UnbComp (n + 1) ∧ Z ⊆ U then mb Z h.1 h.2 else n + 1)
        ((hUnb_finite (n + 1)).mem_toFinset.2 hVunb)
      simpa [hVunb, hVU] using this) (le_max_right _ _)
    obtain ⟨W', hW'unb, hWW'⟩ := hparent hle W hWunb
    have hW'V : W' ⊆ V := hsub_of_meet (hmb_le V hVunb hVU) hW'unb hVunb ⟨w, hWW' hwW, hWV hwW⟩
    exact hmb_no V hVunb hVU W' hW'unb hW'V
  have hGood_zero : ∃ U, Good 0 U := by
    by_contra hnone
    push Not at hnone
    have hbad : ∀ U ∈ UnbComp 0, ∃ m, ∀ W ∈ UnbComp m, ¬W ⊆ U := by
      intro U hUunb
      by_contra hall
      push Not at hall
      exact hnone U ⟨hUunb, fun m _ ↦ hall m⟩
    choose mb hmb_no using hbad
    let F : Finset (Set X) := (hUnb_finite 0).toFinset
    let M : ℕ := F.sup fun U ↦ if h : U ∈ UnbComp 0 then mb U h else 0
    obtain ⟨W, hWunb⟩ := hUnb_ne M
    obtain ⟨U, hUunb, hWU⟩ := hparent (Nat.zero_le M) W hWunb
    obtain ⟨w, hwW⟩ := (hComp_conn M W hWunb.1).nonempty
    have hle : mb U hUunb ≤ M := by
      have := Finset.le_sup (f := fun Z ↦ if h : Z ∈ UnbComp 0 then mb Z h else 0)
        ((hUnb_finite 0).mem_toFinset.2 hUunb)
      simpa [hUunb] using this
    obtain ⟨W', hW'unb, hWW'⟩ := hparent hle W hWunb
    have hW'U : W' ⊆ U := hsub_of_meet (Nat.zero_le _) hW'unb hUunb ⟨w, hWW' hwW, hWU hwW⟩
    exact hmb_no U hUunb W' hW'unb hW'U
  let chain : ∀ n : ℕ, { U : Set X // Good n U } := Nat.rec
    ⟨hGood_zero.choose, hGood_zero.choose_spec⟩
    (fun n prev ↦ ⟨(hGood_step n prev.val prev.property).choose,
      (hGood_step n prev.val prev.property).choose_spec.1⟩)
  refine ⟨fun n ↦ (chain n).val, fun n ↦ ?_, fun n ↦
    (hGood_step n (chain n).val (chain n).property).choose_spec.2⟩
  exact ⟨hComp_open n _ (chain n).property.1.1, hComp_conn n _ (chain n).property.1.1,
    hComp_sub n _ (chain n).property.1.1⟩

/-- Concatenate a sequence of paths `α n : Path (x n) (x (n + 1))` into a continuous map
`γ : ℝ → X` that is constant `x 0` for `t ≤ 0` and follows `α ⌊t⌋₊` on `[n, n + 1]`. -/
private theorem exists_concatenated_ray {x : ℕ → X} (α : ∀ n, Path (x n) (x (n + 1))) :
    ∃ γ : ℝ → X, Continuous γ ∧
      ∀ t : ℝ, 0 ≤ t → γ t ∈ range (α ⌊t⌋₊) := by
  let γ : ℝ → X := fun t ↦
    if _ : t ≤ 0 then x 0
    else (α ⌊t⌋₊).extend (t - (⌊t⌋₊ : ℝ))
  have hγ_Iic : EqOn γ (fun _ ↦ x 0) (Iic (0 : ℝ)) := fun _ ht ↦
    dite_eq_left (mem_Iic.1 ht)
  have hγ_Icc : ∀ n : ℕ,
      EqOn γ (fun t ↦ (α n).extend (t - (n : ℝ))) (Icc (n : ℝ) (n + 1)) := by
    intro n t ⟨hnt, htn1⟩
    by_cases ht0 : t ≤ 0
    · have hn0 : n = 0 := by
        by_contra h
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
        linarith
      subst hn0
      have ht_eq : t = 0 := le_antisymm ht0 (by simpa using hnt)
      subst ht_eq
      simp [γ]
    · push Not at ht0
      simp only [γ, not_le.2 ht0, ↓reduceDIte]
      by_cases hlt : t < (n : ℝ) + 1
      · rw [(Nat.floor_eq_iff (le_of_lt ht0)).2 ⟨hnt, hlt⟩]
      · have heq : t = (n : ℝ) + 1 := le_antisymm htn1 (not_lt.1 hlt)
        have hfl : ⌊t⌋₊ = n + 1 := by rw [heq]; exact_mod_cast Nat.floor_natCast (n + 1)
        rw [hfl, heq]
        have h1 : ((n : ℝ) + 1) - ((n + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        have h2 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
        rw [h1, h2]
        simp
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht0 : t₀ < 0
    · exact (continuousAt_const (y := x 0)).congr
        (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht0) fun t ht ↦
          (hγ_Iic (le_of_lt ht)).symm)
    · push Not at ht0
      let n : ℕ := ⌊t₀⌋₊
      have hn_le : (n : ℝ) ≤ t₀ := Nat.floor_le ht0
      have hn_lt : t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one t₀
      have hseg : ∀ k : ℕ, ContinuousOn γ (Icc (k : ℝ) (k + 1)) := fun k ↦
        ((α k).continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn.congr
          (hγ_Icc k)
      by_cases heq : t₀ = (n : ℝ)
      · cases hn : n with
        | zero =>
          have ht₀0 : t₀ = 0 := by rw [heq, hn]; simp
          have hcu : ContinuousOn γ (Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1) :=
            (continuousOn_const.congr hγ_Iic).union_of_isClosed
              (by simpa using hseg 0) isClosed_Iic isClosed_Icc
          have hsub : Iio (1 : ℝ) ⊆ Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1 := fun s hs ↦ by
            by_cases hs0 : s ≤ 0
            · exact Or.inl hs0
            · exact Or.inr ⟨le_of_not_ge hs0, le_of_lt hs⟩
          exact hcu.continuousAt (Filter.mem_of_superset
            (isOpen_Iio.mem_nhds (show t₀ ∈ Iio (1 : ℝ) by rw [ht₀0]; norm_num)) hsub)
        | succ m =>
          have ht₀m : t₀ = (m : ℝ) + 1 := by rw [heq, hn]; push_cast; ring
          have hcu : ContinuousOn γ
              (Icc (m : ℝ) (m + 1) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) + 1)) :=
            (hseg m).union_of_isClosed (hseg (m + 1)) isClosed_Icc isClosed_Icc
          have hsub : Ioo (m : ℝ) ((m : ℝ) + 2) ⊆
              Icc (m : ℝ) (m + 1) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) + 1) :=
            fun s ⟨hs1, hs2⟩ ↦ by
              by_cases hsm : s ≤ (m : ℝ) + 1
              · exact Or.inl ⟨le_of_lt hs1, hsm⟩
              · refine Or.inr ⟨?_, ?_⟩ <;> push_cast <;> linarith
          have ht_mem : t₀ ∈ Ioo (m : ℝ) ((m : ℝ) + 2) := by
            rw [ht₀m]; constructor <;> linarith
          exact hcu.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_mem) hsub)
      · have hgt : (n : ℝ) < t₀ := lt_of_le_of_ne hn_le (Ne.symm heq)
        exact (hseg n).continuousAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, hn_lt⟩) Ioo_subset_Icc_self)
  refine ⟨γ, hγ_cont, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp only [γ, le_refl, ↓reduceDIte]
    rw [Nat.floor_zero]
    exact ⟨0, (α 0).source⟩
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hmem : t - (⌊t⌋₊ : ℝ) ∈ unitInterval :=
      ⟨sub_nonneg.2 (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
    simp only [γ, not_le.2 htpos, ↓reduceDIte]
    rw [(α ⌊t⌋₊).extend_apply hmem]
    exact ⟨⟨t - (⌊t⌋₊ : ℝ), hmem⟩, rfl⟩

/-- Every normal space with a closed exhaustion `K` satisfying `K n ⊆ interior (K (n + 1))`
admits a continuous nonnegative function `g : X → ℝ` with `g z ≥ n` outside `K n`. -/
private theorem exists_continuous_exhaustion_fun [NormalSpace X]
    (K : ℕ → Set X) (hK_closed : ∀ n, IsClosed (K n)) (hK_mono : Monotone K)
    (hK_int : ∀ n, K n ⊆ interior (K (n + 1))) (hK_iUnion : (⋃ n, K n) = univ) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ z, 0 ≤ g z) ∧
      ∀ n : ℕ, ∀ z ∈ (K n)ᶜ, (n : ℝ) ≤ g z := by
  have hex : ∀ k : ℕ, ∃ φ : C(X, ℝ),
      EqOn φ 0 (K k) ∧ EqOn φ 1 (interior (K (k + 1)))ᶜ ∧ ∀ z, φ z ∈ Icc (0 : ℝ) 1 := fun k ↦
    exists_continuous_zero_one_of_isClosed (hK_closed k) isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 (hK_int k))
  choose φ hφ0 hφ1 hφ01 using hex
  let g : X → ℝ := fun z ↦ ∑' k : ℕ, φ k z
  have hg_fin : ∀ m : ℕ, ∀ z ∈ K m, g z = ∑ k ∈ Finset.range m, φ k z := fun m z hz ↦
    tsum_eq_sum fun k hk ↦ hφ0 k (hK_mono (not_lt.1 (Finset.mem_range.not.1 hk)) hz)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hK_iUnion ▸ (mem_univ z))
    have hcont : Continuous (fun w ↦ ∑ k ∈ Finset.range (m + 1), φ k w) := by fun_prop
    exact hcont.continuousAt.congr (Filter.eventuallyEq_of_mem
      (isOpen_interior.mem_nhds (hK_int m hm)) fun w hw ↦
        (hg_fin (m + 1) w (interior_subset hw)).symm)
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hK_iUnion ▸ (mem_univ z))
    rw [hg_fin m z hm]
    exact Finset.sum_nonneg fun k _ ↦ (hφ01 k z).1
  refine ⟨g, hg_cont, hg_nonneg, fun n z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hK_iUnion ▸ (mem_univ z))
  have hle : n ≤ m := by
    by_contra hlt
    exact hz (hK_mono (le_of_lt (not_le.1 hlt)) hm)
  rw [hg_fin m z hm]
  calc (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
    _ = ∑ k ∈ Finset.range n, φ k z := Finset.sum_congr rfl fun k hk ↦
        (hφ1 k fun h ↦ hz (hK_mono (Finset.mem_range.1 hk) (interior_subset h))).symm
    _ ≤ ∑ k ∈ Finset.range m, φ k z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k _ _ ↦ (hφ01 k z).1

/-- Every noncompact locally compact locally connected Polish space fails the fixed-point
property. -/
theorem not_fixedPointProperty_of_locallyCompact_locallyConnected_noncompact
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X]
    (hnc : ¬CompactSpace X) : ¬FixedPointProperty X := by
  intro hFPP
  let _ := upgradeIsCompletelyMetrizable X
  have _ : Nonempty X := nonempty_of_fixedPointProperty
  have _ : PreconnectedSpace X := fixedPointProperty_preconnected
  have _ : SecondCountableTopology X := inferInstance
  have _ : SigmaCompactSpace X := inferInstance
  have _ : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected
  let K₀ : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 (K₀.iUnion_eq ▸ (mem_univ x₀))
  let K : ℕ → Set X := fun n ↦ K₀ (n + n₀)
  have hK_cmp : ∀ n, IsCompact (K n) := fun n ↦ K₀.isCompact (n + n₀)
  have hK_mono : Monotone K := fun _ _ h ↦ K₀.subset (Nat.add_le_add_right h n₀)
  have hK_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n ↦ by
    have : n + 1 + n₀ = (n + n₀) + 1 := by omega
    rw [show K (n + 1) = K₀ ((n + n₀) + 1) by simp [K, this]]
    exact K₀.subset_interior_succ (n + n₀)
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦
    ⟨x₀, hK_mono (Nat.zero_le n) (by simpa [K] using hn₀)⟩
  have hK_iUnion : (⋃ n, K n) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := mem_iUnion.1 (K₀.iUnion_eq ▸ (mem_univ z))
    exact ⟨m, K₀.subset (Nat.le_add_right m n₀) hm⟩
  obtain ⟨U, hU_props, hU_anti⟩ := exists_nested_unbounded_components hnc K hK_cmp hK_mono
    hK_int hK_ne
  let x : ℕ → X := fun n ↦ (hU_props (n + 2)).2.1.nonempty.choose
  have hx_mem : ∀ n, x n ∈ U (n + 2) := fun n ↦ (hU_props (n + 2)).2.1.nonempty.choose_spec
  have hex_path : ∀ n, ∃ p : Path (x n) (x (n + 1)), ∀ t, p t ∈ U (n + 2) := fun n ↦ by
    have hUpc : IsPathConnected (U (n + 2)) :=
      (hU_props (n + 2)).1.isConnected_iff_isPathConnected.1 (hU_props (n + 2)).2.1
    exact hUpc.joinedIn (x n) (hx_mem n) (x (n + 1)) (hU_anti (n + 2) (hx_mem (n + 1)))
  choose α hα using hex_path
  obtain ⟨γ, hγ_cont, hγ_range⟩ := exists_concatenated_ray α
  obtain ⟨g, hg_cont, hg_nonneg, hg_ge⟩ := exists_continuous_exhaustion_fun K
    (fun n ↦ (hK_cmp n).isClosed) hK_mono hK_int hK_iUnion
  obtain ⟨z, hz⟩ := hFPP.out (γ ∘ g) (hγ_cont.comp hg_cont)
  obtain ⟨t, ht⟩ := hγ_range (g z) (hg_nonneg z)
  have hz_out : z ∈ (K (⌊g z⌋₊ + 2))ᶜ := by
    have hmem : (α ⌊g z⌋₊) t ∈ (K (⌊g z⌋₊ + 2))ᶜ :=
      (hU_props (⌊g z⌋₊ + 2)).2.2 (hα ⌊g z⌋₊ t)
    rwa [ht.trans hz] at hmem
  have hge : ((⌊g z⌋₊ + 2 : ℕ) : ℝ) ≤ g z := hg_ge (⌊g z⌋₊ + 2) z hz_out
  have hlt : g z < (⌊g z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (g z)
  push_cast at hge
  linarith

end NoncompactFPP

/-! ### Section 2: Polish homeomorphism group via the one-point compactification -/

section PolishHomeoGroup

/-- The one-point compactification of a locally compact second-countable Hausdorff space is
second-countable. -/
private theorem secondCountableTopology_onePoint_of_locallyCompact
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] :
    SecondCountableTopology (OnePoint X) := by
  have _ : SigmaCompactSpace X := inferInstance
  have _ : NormalSpace (OnePoint X) := inferInstance
  have _ : T1Space (OnePoint X) := inferInstance
  have _ : T2Space (OnePoint X) := inferInstance
  obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
  let K : CompactExhaustion X := CompactExhaustion.choice X
  let S : Set (Set (OnePoint X)) :=
    ((fun U : Set X ↦ ((OnePoint.some : X → OnePoint X) '' U)) '' ℬ) ∪
      range (fun n : ℕ ↦ ((OnePoint.some : X → OnePoint X) '' K n)ᶜ)
  have hSc : S.Countable := (hℬc.image _).union (countable_range _)
  have hSb : IsTopologicalBasis S := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.2 (hℬb.isOpen hU)
      · exact ((K.isCompact n).image OnePoint.continuous_coe).isClosed.isOpen_compl
    · intro a W haW hWo
      cases a with
      | coe x =>
        have hpre_o : IsOpen ((OnePoint.some : X → OnePoint X) ⁻¹' W) :=
          hWo.preimage OnePoint.continuous_coe
        obtain ⟨U, hUℬ, hxU, hUW⟩ := hℬb.isOpen_iff.1 hpre_o x haW
        refine ⟨(OnePoint.some : X → OnePoint X) '' U, Or.inl ⟨U, hUℬ, rfl⟩,
          ⟨x, hxU, rfl⟩, ?_⟩
        rintro _ ⟨y, hyU, rfl⟩
        exact hUW hyU
      | infty =>
        obtain ⟨C, ⟨_, hCk⟩, hCW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 (hWo.mem_nhds haW)
        have hcov : C ⊆ ⋃ n : ℕ, interior (K n) := fun z _ ↦ by
          obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_eq ▸ (mem_univ z))
          exact mem_iUnion.2 ⟨m + 1, K.subset_interior_succ m hm⟩
        obtain ⟨t, ht⟩ := hCk.elim_finite_subcover (fun n ↦ interior (K n))
          (fun _ ↦ isOpen_interior) hcov
        let N : ℕ := t.sup id
        have hCK : C ⊆ K N := fun z hz ↦ by
          obtain ⟨m, hmt, hzm⟩ := mem_iUnion₂.1 (ht hz)
          exact K.subset (Finset.le_sup (f := id) hmt) (interior_subset hzm)
        refine ⟨((OnePoint.some : X → OnePoint X) '' K N)ᶜ, Or.inr ⟨N, rfl⟩, ?_, ?_⟩
        · rintro ⟨x, _, hx⟩
          exact OnePoint.coe_ne_infty x hx
        · intro z hz
          cases z with
          | infty => exact hCW (Or.inr rfl)
          | coe y =>
            have hyC : y ∈ Cᶜ := fun hy ↦ hz ⟨y, hCK hy, rfl⟩
            exact hCW (Or.inl ⟨y, hyC, rfl⟩)
  exact ⟨⟨S, hSc, hSb.eq_generateFrom⟩⟩

/-- Composition of continuous self-maps of a compact metric space is jointly continuous. -/
private theorem continuous_comp_continuousMap {K : Type u} [MetricSpace K] [CompactSpace K] :
    Continuous (fun fg : C(K, K) × C(K, K) ↦ fg.1.comp fg.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨f, g⟩ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, ?_⟩
  rintro ⟨f', g'⟩ hdist
  have hf' : dist f' f < ε / 2 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hg' : dist g' g < δ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [ContinuousMap.dist_lt_iff hε]
  intro z
  calc dist (f' (g' z)) (f (g z))
      ≤ dist (f' (g' z)) (f (g' z)) + dist (f (g' z)) (f (g z)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
        (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (g' z)) hf')
        (huc (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist z) hg'))
    _ = ε := add_halves ε

/-- Continuous evaluation `C(K, K) × K → K` on a compact metric space. -/
private theorem continuous_eval_compact {K : Type u} [MetricSpace K] [CompactSpace K] :
    Continuous (fun p : C(K, K) × K ↦ p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨f, x⟩ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, ?_⟩
  rintro ⟨g, y⟩ hdist
  have hgf : dist g f < ε / 2 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hyx : dist y x < δ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  calc dist (g y) (f x) ≤ dist (g y) (f y) + dist (f y) (f x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
        (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist y) hgf) (hcont hyx)
    _ = ε := add_halves ε

/-- The set of pairs `(f, g)` of continuous self-maps of `K` forming mutually inverse
homeomorphisms fixing a basepoint `p`. -/
private def HomeoSubSet (K : Type u) [TopologicalSpace K] (p : K) : Set (C(K, K) × C(K, K)) :=
  { fg | fg.1.comp fg.2 = ContinuousMap.id K ∧ fg.2.comp fg.1 = ContinuousMap.id K ∧ fg.1 p = p }

/-- The subtype of basepoint-fixing homeomorphisms of `K`, represented inside `C(K, K) × C(K, K)`.
-/
private abbrev HomeoSub (K : Type u) [TopologicalSpace K] (p : K) : Type u :=
  ↥(HomeoSubSet K p)

private theorem isClosed_homeoSubSet {K : Type u} [MetricSpace K] [CompactSpace K] (p : K) :
    IsClosed (HomeoSubSet K p) := by
  have h1 : IsClosed { fg : C(K, K) × C(K, K) | fg.1.comp fg.2 = ContinuousMap.id K } :=
    isClosed_singleton.preimage continuous_comp_continuousMap
  have h2 : IsClosed { fg : C(K, K) × C(K, K) | fg.2.comp fg.1 = ContinuousMap.id K } :=
    isClosed_singleton.preimage (continuous_comp_continuousMap.comp continuous_swap)
  have h3 : IsClosed { fg : C(K, K) × C(K, K) | fg.1 p = p } :=
    isClosed_singleton.preimage
      (continuous_eval_compact.comp (continuous_fst.prodMk continuous_const))
  exact h1.inter (h2.inter h3)

private theorem homeoSub_snd_fix {K : Type u} [TopologicalSpace K] {p : K}
    (a : HomeoSub K p) : a.val.2 p = p := by
  calc a.val.2 p = a.val.2 (a.val.1 p) := by rw [a.property.2.2]
    _ = (a.val.2.comp a.val.1) p := rfl
    _ = p := by rw [a.property.2.1]; rfl

private instance instGroupHomeoSub {K : Type u} [TopologicalSpace K] {p : K} :
    Group (HomeoSub K p) where
  one := ⟨(ContinuousMap.id K, ContinuousMap.id K), by simp [HomeoSubSet]⟩
  mul a b := ⟨(a.val.1.comp b.val.1, b.val.2.comp a.val.2), by
    refine ⟨?_, ?_, ?_⟩
    · ext z
      change a.val.1 (b.val.1 (b.val.2 (a.val.2 z))) = z
      have hb : b.val.1 (b.val.2 (a.val.2 z)) = a.val.2 z :=
        congrArg (fun f : C(K, K) ↦ f (a.val.2 z)) b.property.1
      rw [hb]
      exact congrArg (fun f : C(K, K) ↦ f z) a.property.1
    · ext z
      change b.val.2 (a.val.2 (a.val.1 (b.val.1 z))) = z
      have ha : a.val.2 (a.val.1 (b.val.1 z)) = b.val.1 z :=
        congrArg (fun f : C(K, K) ↦ f (b.val.1 z)) a.property.2.1
      rw [ha]
      exact congrArg (fun f : C(K, K) ↦ f z) b.property.2.1
    · change a.val.1 (b.val.1 p) = p
      rw [b.property.2.2, a.property.2.2]⟩
  inv a := ⟨(a.val.2, a.val.1), ⟨a.property.2.1, a.property.1, homeoSub_snd_fix a⟩⟩
  mul_assoc a b c := Subtype.ext (Prod.ext (by ext z; rfl) (by ext z; rfl))
  one_mul a := Subtype.ext (Prod.ext (by ext z; rfl) (by ext z; rfl))
  mul_one a := Subtype.ext (Prod.ext (by ext z; rfl) (by ext z; rfl))
  inv_mul_cancel a := Subtype.ext (Prod.ext a.property.2.1 a.property.2.1)

private instance instIsTopologicalGroupHomeoSub {K : Type u} [MetricSpace K] [CompactSpace K]
    {p : K} : IsTopologicalGroup (HomeoSub K p) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact continuous_comp_continuousMap.comp
        ((continuous_fst.comp continuous_subtype_val).comp continuous_fst |>.prodMk
          ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))
    · exact continuous_comp_continuousMap.comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd |>.prodMk
          ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)

/-- Extend a homeomorphism of `X` to a continuous map of `OnePoint X` fixing `∞`. -/
private def onePointMapOfHomeo {X : Type u} [TopologicalSpace X] (h : X ≃ₜ X) :
    C(OnePoint X, OnePoint X) where
  toFun := OnePoint.map h
  continuous_toFun := by
    rw [continuous_def]
    intro U hUo
    by_cases hinf : (∞ : OnePoint X) ∈ U
    · have hinf_pre : (∞ : OnePoint X) ∈ OnePoint.map h ⁻¹' U := by simpa using hinf
      rw [OnePoint.isOpen_iff_of_mem hinf_pre]
      have hU' := (OnePoint.isOpen_iff_of_mem hinf).1 hUo
      have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' (OnePoint.map h ⁻¹' U) =
          h ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' U) := by
        ext x; rfl
      rw [hpre]
      refine ⟨hU'.1.preimage h.continuous, ?_⟩
      have hcompl : (h ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' U))ᶜ =
          h.symm '' ((OnePoint.some : X → OnePoint X) ⁻¹' U)ᶜ := by
        ext x
        simp only [mem_compl_iff, mem_preimage, mem_image]
        exact ⟨fun hx ↦ ⟨h x, hx, h.symm_apply_apply x⟩,
          fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
      rw [hcompl]
      exact hU'.2.image h.symm.continuous
    · have hinf_pre : (∞ : OnePoint X) ∉ OnePoint.map h ⁻¹' U := by simpa using hinf
      rw [OnePoint.isOpen_iff_of_notMem hinf_pre]
      have hU' := (OnePoint.isOpen_iff_of_notMem hinf).1 hUo
      have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' (OnePoint.map h ⁻¹' U) =
          h ⁻¹' ((OnePoint.some : X → OnePoint X) ⁻¹' U) := by
        ext x; rfl
      rw [hpre]
      exact hU'.preimage h.continuous

/-- Embed `X ≃ₜ X` into `HomeoSub (OnePoint X) ∞`. -/
private def homeoSubOfHomeo {X : Type u} [TopologicalSpace X] (h : X ≃ₜ X) :
    HomeoSub (OnePoint X) (∞ : OnePoint X) :=
  ⟨(onePointMapOfHomeo h, onePointMapOfHomeo h.symm), by
    refine ⟨?_, ?_, rfl⟩
    · ext z; cases z <;> simp [onePointMapOfHomeo]
    · ext z; cases z <;> simp [onePointMapOfHomeo]⟩

private theorem homeoSub_ne_infty {X : Type u} [TopologicalSpace X]
    (g : HomeoSub (OnePoint X) (∞ : OnePoint X)) (x : X) :
    g.val.1 (OnePoint.some x) ≠ ∞ := fun heq ↦ by
  have h1 : g.val.2 (g.val.1 (OnePoint.some x)) = OnePoint.some x :=
    congrArg (fun f : C(OnePoint X, OnePoint X) ↦ f (OnePoint.some x)) g.property.2.1
  rw [heq, homeoSub_snd_fix g] at h1
  exact OnePoint.coe_ne_infty x h1.symm

/-- Extract the underlying homeomorphism `X ≃ₜ X` from an element of `HomeoSub (OnePoint X) ∞`. -/
private def homeoOfHomeoSub {X : Type u} [TopologicalSpace X]
    (g : HomeoSub (OnePoint X) (∞ : OnePoint X)) : X ≃ₜ X where
  toFun x := (OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g x)).choose
  invFun x := (OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g⁻¹ x)).choose
  left_inv x := OnePoint.coe_injective (by
    rw [(OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g⁻¹ _)).choose_spec]
    change g.val.2 _ = _
    rw [(OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g x)).choose_spec]
    exact congrArg (fun f : C(OnePoint X, OnePoint X) ↦ f (OnePoint.some x)) g.property.2.1)
  right_inv x := OnePoint.coe_injective (by
    rw [(OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g _)).choose_spec]
    rw [(OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g⁻¹ x)).choose_spec]
    exact congrArg (fun f : C(OnePoint X, OnePoint X) ↦ f (OnePoint.some x)) g.property.1)
  continuous_toFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 (by
    exact (g.val.1.continuous.comp OnePoint.continuous_coe).congr fun x ↦
      ((OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g x)).choose_spec).symm)
  continuous_invFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 (by
    exact (g.val.2.continuous.comp OnePoint.continuous_coe).congr fun x ↦
      ((OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g⁻¹ x)).choose_spec).symm)

private theorem coe_homeoOfHomeoSub {X : Type u} [TopologicalSpace X]
    (g : HomeoSub (OnePoint X) (∞ : OnePoint X)) (x : X) :
    OnePoint.some (homeoOfHomeoSub g x) = g.val.1 (OnePoint.some x) :=
  (OnePoint.ne_infty_iff_exists.1 (homeoSub_ne_infty g x)).choose_spec

private theorem homeoOfHomeoSub_one {X : Type u} [TopologicalSpace X] (x : X) :
    homeoOfHomeoSub (1 : HomeoSub (OnePoint X) (∞ : OnePoint X)) x = x :=
  OnePoint.coe_injective (by rw [coe_homeoOfHomeoSub]; rfl)

private theorem homeoOfHomeoSub_mul {X : Type u} [TopologicalSpace X]
    (a b : HomeoSub (OnePoint X) (∞ : OnePoint X)) (x : X) :
    homeoOfHomeoSub (a * b) x = homeoOfHomeoSub a (homeoOfHomeoSub b x) :=
  OnePoint.coe_injective (by
    rw [coe_homeoOfHomeoSub, coe_homeoOfHomeoSub, coe_homeoOfHomeoSub]; rfl)

private theorem homeoOfHomeoSub_ofHomeo {X : Type u} [TopologicalSpace X]
    (h : X ≃ₜ X) (x : X) :
    homeoOfHomeoSub (homeoSubOfHomeo h) x = h x :=
  OnePoint.coe_injective (by rw [coe_homeoOfHomeoSub]; rfl)

private theorem continuous_homeoOfHomeoSub_act {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] :
    Continuous (fun p : HomeoSub (OnePoint X) (∞ : OnePoint X) × X ↦
      homeoOfHomeoSub p.1 p.2) := by
  have _ : NormalSpace (OnePoint X) := inferInstance
  have _ : T1Space (OnePoint X) := inferInstance
  have _ : T2Space (OnePoint X) := inferInstance
  have _ : LocallyCompactSpace (OnePoint X) := inferInstance
  refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
  have heq : (fun p : HomeoSub (OnePoint X) (∞ : OnePoint X) × X ↦
      OnePoint.some (homeoOfHomeoSub p.1 p.2)) =
      (fun p ↦ p.1.val.1 (OnePoint.some p.2)) := by
    ext p
    exact coe_homeoOfHomeoSub p.1 p.2
  change Continuous (fun p : HomeoSub (OnePoint X) (∞ : OnePoint X) × X ↦
    OnePoint.some (homeoOfHomeoSub p.1 p.2))
  rw [heq]
  exact continuous_eval.comp
    (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))

end PolishHomeoGroup

/-! ### Section 3: Effros open mapping and comeager orbit lemmas -/

section Effros

/-- Helper: if a separable topological group `G` acts continuously on `Y` and an orbit `G • y₀`
is not covered by countably many nowhere-dense sets in `Y`, then for every open neighborhood `W`
of `1` in `G`, `y₀ ∈ interior (closure ((fun g ↦ act g y₀) '' W))`. -/
private theorem effros_mem_interior_closure {G Y : Type*}
    [TopologicalSpace G] [SeparableSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace Y] (act : G → Y → Y)
    (hact_cont : Continuous (fun p : G × Y ↦ act p.1 p.2))
    (hact_one : ∀ y, act 1 y = y)
    (hact_mul : ∀ g h y, act (g * h) y = act g (act h y))
    {y₀ : Y}
    (hnonmeager : ¬∃ N : ℕ → Set Y,
      (∀ k, interior (closure (N k)) = ∅) ∧ range (fun g ↦ act g y₀) ⊆ ⋃ k, N k)
    {W : Set G} (hWo : IsOpen W) (hW1 : (1 : G) ∈ W) :
    y₀ ∈ interior (closure ((fun g ↦ act g y₀) '' W)) := by
  let hhomeo : ∀ g : G, Y ≃ₜ Y := fun g ↦
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun y ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
      right_inv := fun y ↦ by rw [← hact_mul, mul_inv_cancel, hact_one]
      continuous_toFun := hact_cont.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hact_cont.comp (continuous_const.prodMk continuous_id) }
  have hmul_cont : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    (continuous_inv.comp continuous_fst).mul continuous_snd
  have hpre : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
    (hWo.preimage hmul_cont).mem_nhds (by simpa using hW1)
  rw [nhds_prod_eq] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := Filter.mem_prod_iff.1 hpre
  let V : Set G := interior V₁ ∩ interior V₂
  have hVo : IsOpen V := isOpen_interior.inter isOpen_interior
  have hV1 : (1 : G) ∈ V := ⟨mem_interior_iff_mem_nhds.2 hV₁, mem_interior_iff_mem_nhds.2 hV₂⟩
  have hVV : ∀ a ∈ V, ∀ b ∈ V, a⁻¹ * b ∈ W := fun a ha b hb ↦
    hV12 (show (a, b) ∈ V₁ ×ˢ V₂ from ⟨interior_subset ha.1, interior_subset hb.2⟩)
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense G
  have hDne : D.Nonempty := hDd.nonempty_iff.2 ⟨1⟩
  obtain ⟨d, hd_range⟩ := hDc.exists_eq_range hDne
  have hGcov : (⋃ k : ℕ, (fun h ↦ d k * h) '' V) = univ := by
    ext g
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hopen : IsOpen ((fun x ↦ x⁻¹ * g) ⁻¹' V) :=
      hVo.preimage (continuous_inv.mul continuous_const)
    have hgmem : g ∈ (fun x ↦ x⁻¹ * g) ⁻¹' V := by simpa using hV1
    obtain ⟨x, hxV, hxD⟩ := hDd.inter_open_nonempty _ hopen ⟨g, hgmem⟩
    rw [hd_range] at hxD
    obtain ⟨k, rfl⟩ := hxD
    exact ⟨k, (d k)⁻¹ * g, hxV, by simp⟩
  have hOcov : range (fun g ↦ act g y₀) ⊆
      ⋃ k : ℕ, (hhomeo (d k)) '' ((fun h ↦ act h y₀) '' V) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 (hGcov ▸ (mem_univ g))
    exact mem_iUnion.2 ⟨k, act v y₀, ⟨v, hv, rfl⟩, (hact_mul (d k) v y₀).symm⟩
  have hex : ∃ k : ℕ,
      (interior (closure ((hhomeo (d k)) '' ((fun h ↦ act h y₀) '' V)))).Nonempty := by
    by_contra hnone
    push Not at hnone
    exact hnonmeager ⟨fun k ↦ (hhomeo (d k)) '' ((fun h ↦ act h y₀) '' V), hnone, hOcov⟩
  obtain ⟨k, z, hz⟩ := hex
  have hneV : (interior (closure ((fun h ↦ act h y₀) '' V))).Nonempty := by
    rw [← (hhomeo (d k)).image_closure, ← (hhomeo (d k)).image_interior] at hz
    obtain ⟨w, hw, _⟩ := hz
    exact ⟨w, hw⟩
  obtain ⟨u, hu⟩ := hneV
  obtain ⟨w, hwint, ⟨v₀, hv₀, rfl⟩⟩ :=
    mem_closure_iff.1 (interior_subset hu) _ isOpen_interior hu
  have hy₀_mem : y₀ ∈ (hhomeo v₀⁻¹) '' interior (closure ((fun h ↦ act h y₀) '' V)) :=
    ⟨act v₀ y₀, hwint, by
      change act v₀⁻¹ (act v₀ y₀) = y₀
      rw [← hact_mul, inv_mul_cancel, hact_one]⟩
  rw [(hhomeo v₀⁻¹).image_interior, (hhomeo v₀⁻¹).image_closure] at hy₀_mem
  refine interior_mono (closure_mono ?_) hy₀_mem
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨v₀⁻¹ * v, hVV v₀ hv₀ v hv, hact_mul v₀⁻¹ v y₀⟩

/-- Back-and-forth Effros open mapping theorem for a transitive continuous action of a complete
separable metric group on a Baire metric space. -/
private theorem effros_nhds_of_transitive {G Z : Type*}
    [MetricSpace G] [CompleteSpace G] [SeparableSpace G] [Group G] [IsTopologicalGroup G]
    [MetricSpace Z] [BaireSpace Z]
    (act : G → Z → Z)
    (hact_cont : Continuous (fun p : G × Z ↦ act p.1 p.2))
    (hact_one : ∀ z, act 1 z = z)
    (hact_mul : ∀ g h z, act (g * h) z = act g (act h z))
    (htrans : ∀ z w : Z, ∃ g : G, act g z = w)
    (z₀ : Z) {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) :
    (fun g ↦ act g z₀) '' U ∈ 𝓝 z₀ := by
  have hclaim : ∀ (z : Z) {W : Set G}, IsOpen W → (1 : G) ∈ W →
      z ∈ interior (closure ((fun g ↦ act g z) '' W)) := fun z W hWo hW1 ↦ by
    refine effros_mem_interior_closure act hact_cont hact_one hact_mul ?_ hWo hW1
    rintro ⟨N, hNnd, hNcov⟩
    have hrange : range (fun g ↦ act g z) = univ :=
      eq_univ_iff_forall.2 fun w ↦ htrans z w
    rw [hrange] at hNcov
    have hdense : Dense (⋂ k : ℕ, (closure (N k))ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_closure.isOpen_compl) fun k ↦ by
        rw [← interior_eq_empty_iff_dense_compl]; exact hNnd k
    obtain ⟨w, hw⟩ := hdense.nonempty_iff.2 ⟨z⟩
    obtain ⟨k, hwk⟩ := mem_iUnion.1 (hNcov (mem_univ w))
    exact (mem_iInter.1 hw k) (subset_closure hwk)
  -- Pick `r > 0` such that `dist q 1 < r` and `dist p 1 < r` imply `q⁻¹ * p ∈ U`.
  have hqp_cont : Continuous (fun pq : G × G ↦ pq.1⁻¹ * pq.2) :=
    (continuous_inv.comp continuous_fst).mul continuous_snd
  obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.1 (hUo.preimage hqp_cont) ((1 : G), (1 : G))
    (by simpa using hU1)
  have hnbhd : ∀ (g : G) (ε : ℝ), 0 < ε →
      ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ h ∈ W, dist (h * g) g < ε := by
    intro g ε hε
    have hcont : Continuous (fun h : G ↦ h * g) := continuous_id.mul continuous_const
    let W : Set G := (fun h : G ↦ h * g) ⁻¹' Metric.ball g ε
    exact ⟨W, Metric.isOpen_ball.preimage hcont, by simp [W, hε], fun h hh ↦ hh⟩
  let W₀ : Set G := Metric.ball (1 : G) (r / 4)
  have hW₀o : IsOpen W₀ := Metric.isOpen_ball
  have hW₀1 : (1 : G) ∈ W₀ := Metric.mem_ball_self (by linarith)
  let N : Set Z := interior (closure ((fun g ↦ act g z₀) '' W₀))
  have hNnhds : N ∈ 𝓝 z₀ := isOpen_interior.mem_nhds (hclaim z₀ hW₀o hW₀1)
  refine Filter.mem_of_superset hNnhds fun y hyN ↦ ?_
  -- Back-and-forth inductive state at stage `n`.
  let State (n : ℕ) : Type _ :=
    { tup : G × G × Set G //
      IsOpen tup.2.2 ∧ (1 : G) ∈ tup.2.2 ∧
      (∀ h ∈ tup.2.2, dist (h * tup.1) tup.1 < (r / 4) * (1 / 2 : ℝ) ^ n) ∧
      act tup.2.1 y ∈ interior (closure ((fun h ↦ act h (act tup.1 z₀)) '' tup.2.2)) }
  have hstep : ∀ n (s : State n), ∃ t : State (n + 1),
      dist t.val.1 s.val.1 < (r / 4) * (1 / 2 : ℝ) ^ n ∧
      dist t.val.2.1 s.val.2.1 < (r / 4) * (1 / 2 : ℝ) ^ n ∧
      dist (act t.val.2.1 y) (act t.val.1 z₀) < (1 / 2 : ℝ) ^ (n + 1) := by
    intro n ⟨⟨p, q, W⟩, hWo, hW1, hWdist, hqmem⟩
    have hεn : (0 : ℝ) < (r / 4) * (1 / 2 : ℝ) ^ n := by positivity
    have hεn1 : (0 : ℝ) < (r / 4) * (1 / 2 : ℝ) ^ (n + 1) := by positivity
    obtain ⟨W', hW'o, hW'1, hW'dist⟩ := hnbhd q ((r / 4) * (1 / 2 : ℝ) ^ n) hεn
    let M : Set Z := interior (closure ((fun h ↦ act h (act q y)) '' W'))
    have hqM : act q y ∈ M := hclaim (act q y) hW'o hW'1
    let O : Set Z := M ∩ interior (closure ((fun h ↦ act h (act p z₀)) '' W))
    have hOo : IsOpen O := isOpen_interior.inter isOpen_interior
    have hqO : act q y ∈ O := ⟨hqM, hqmem⟩
    obtain ⟨_, hmemO, ⟨a, haW, rfl⟩⟩ :=
      mem_closure_iff.1 (interior_subset hqmem) O hOo hqO
    let p' : G := a * p
    have hp'_act : act p' z₀ = act a (act p z₀) := hact_mul a p z₀
    have hp'_M : act p' z₀ ∈ M := hp'_act.symm ▸ hmemO.1
    obtain ⟨W₁, hW₁o, hW₁1, hW₁dist⟩ := hnbhd p' ((r / 4) * (1 / 2 : ℝ) ^ (n + 1)) hεn1
    let M' : Set Z := interior (closure ((fun h ↦ act h (act p' z₀)) '' W₁))
    have hp'_M' : act p' z₀ ∈ M' := hclaim (act p' z₀) hW₁o hW₁1
    let O' : Set Z := M' ∩ M ∩ Metric.ball (act p' z₀) ((1 / 2 : ℝ) ^ (n + 1))
    have hO'o : IsOpen O' := (isOpen_interior.inter isOpen_interior).inter Metric.isOpen_ball
    have hp'_O' : act p' z₀ ∈ O' := ⟨⟨hp'_M', hp'_M⟩, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨_, hmemO', ⟨b, hbW', rfl⟩⟩ :=
      mem_closure_iff.1 (interior_subset hp'_M) O' hO'o hp'_O'
    let q' : G := b * q
    have hq'_act : act q' y = act b (act q y) := hact_mul b q y
    refine ⟨⟨(p', q', W₁), hW₁o, hW₁1, hW₁dist, hq'_act.symm ▸ hmemO'.1.1⟩,
      hWdist a haW, hW'dist b hbW', ?_⟩
    simpa [q', p', hq'_act] using hmemO'.2
  let hs0 : State 0 := ⟨(1, 1, W₀), hW₀o, hW₀1, fun h hh ↦ by
    simpa [W₀, Metric.mem_ball] using hh, by simpa [hact_one] using hyN⟩
  let seq : ∀ n : ℕ, State n := Nat.rec hs0 fun n prev ↦ (hstep n prev).choose
  have hseq_p : ∀ n, dist (seq (n + 1)).val.1 (seq n).val.1 < (r / 4) * (1 / 2 : ℝ) ^ n :=
    fun n ↦ (hstep n (seq n)).choose_spec.1
  have hseq_q : ∀ n, dist (seq (n + 1)).val.2.1 (seq n).val.2.1 < (r / 4) * (1 / 2 : ℝ) ^ n :=
    fun n ↦ (hstep n (seq n)).choose_spec.2.1
  have hseq_close : ∀ n,
      dist (act (seq (n + 1)).val.2.1 y) (act (seq (n + 1)).val.1 z₀) < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ (hstep n (seq n)).choose_spec.2.2
  have hp_cauchy : CauchySeq (fun n ↦ (seq n).val.1) :=
    cauchySeq_of_le_geometric (1 / 2) (r / 4) (by norm_num) fun n ↦ by
      rw [dist_comm]; exact le_of_lt (hseq_p n)
  have hq_cauchy : CauchySeq (fun n ↦ (seq n).val.2.1) :=
    cauchySeq_of_le_geometric (1 / 2) (r / 4) (by norm_num) fun n ↦ by
      rw [dist_comm]; exact le_of_lt (hseq_q n)
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  obtain ⟨q, hq_lim⟩ := cauchySeq_tendsto_of_complete hq_cauchy
  have hp_dist : dist p 1 < r := by
    have hle : dist (seq 0).val.1 p ≤ (r / 4) / (1 - 1 / 2) :=
      dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (r / 4) (by norm_num)
        (fun n ↦ by rw [dist_comm]; exact le_of_lt (hseq_p n)) hp_lim
    have h0 : (seq 0).val.1 = 1 := rfl
    rw [h0, dist_comm] at hle
    have hr2 : (r / 4) / (1 - 1 / 2 : ℝ) = r / 2 := by ring
    linarith
  have hq_dist : dist q 1 < r := by
    have hle : dist (seq 0).val.2.1 q ≤ (r / 4) / (1 - 1 / 2) :=
      dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (r / 4) (by norm_num)
        (fun n ↦ by rw [dist_comm]; exact le_of_lt (hseq_q n)) hq_lim
    have h0 : (seq 0).val.2.1 = 1 := rfl
    rw [h0, dist_comm] at hle
    have hr2 : (r / 4) / (1 - 1 / 2 : ℝ) = r / 2 := by ring
    linarith
  have hqp_mem : q⁻¹ * p ∈ U := hrU (show (q, p) ∈ Metric.ball ((1 : G), (1 : G)) r by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hq_dist hp_dist)
  have hp_act : Tendsto (fun n ↦ act (seq (n + 1)).val.1 z₀) atTop (𝓝 (act p z₀)) :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (hp_lim.comp (tendsto_add_atTop_nat 1))
  have hq_act : Tendsto (fun n ↦ act (seq (n + 1)).val.2.1 y) atTop (𝓝 (act q y)) :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (hq_lim.comp (tendsto_add_atTop_nat 1))
  have hdist_lim : Tendsto
      (fun n ↦ dist (act (seq (n + 1)).val.2.1 y) (act (seq (n + 1)).val.1 z₀))
      atTop (𝓝 (dist (act q y) (act p z₀))) := hq_act.dist hp_act
  have hdist_zero : Tendsto
      (fun n ↦ dist (act (seq (n + 1)).val.2.1 y) (act (seq (n + 1)).val.1 z₀))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ le_of_lt (hseq_close n))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  have heq : act q y = act p z₀ := dist_eq_zero.1 (tendsto_nhds_unique hdist_lim hdist_zero)
  refine ⟨q⁻¹ * p, hqp_mem, ?_⟩
  change act (q⁻¹ * p) z₀ = y
  rw [hact_mul, ← heq, ← hact_mul, inv_mul_cancel, hact_one]

/-- Effros comeager orbit lemma: if a complete separable metric group `G` acts continuously on a
second-countable metric space `Y` and an orbit `G • y₀` is not meager in `Y`, then `G • y₀` is
comeager in some open neighborhood of `y₀` in `Y`. -/
private theorem effros_comeager_orbit {G Y : Type*}
    [MetricSpace G] [CompleteSpace G] [SeparableSpace G] [Group G] [IsTopologicalGroup G]
    [MetricSpace Y] [SecondCountableTopology Y]
    (act : G → Y → Y)
    (hact_cont : Continuous (fun p : G × Y ↦ act p.1 p.2))
    (hact_one : ∀ y, act 1 y = y)
    (hact_mul : ∀ g h y, act (g * h) y = act g (act h y))
    {y₀ : Y}
    (hnonmeager : ¬∃ N : ℕ → Set Y,
      (∀ k, interior (closure (N k)) = ∅) ∧ range (fun g ↦ act g y₀) ⊆ ⋃ k, N k) :
    ∃ M : Set Y, IsOpen M ∧ y₀ ∈ M ∧
      ∃ E : ℕ → Set Y, (∀ k, interior (closure (E k)) = ∅) ∧
        M \ range (fun g ↦ act g y₀) ⊆ ⋃ k, E k := by
  have _ : SecondCountableTopology G := inferInstance
  let hhomeo : ∀ g : G, Y ≃ₜ Y := fun g ↦
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun y ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
      right_inv := fun y ↦ by rw [← hact_mul, mul_inv_cancel, hact_one]
      continuous_toFun := hact_cont.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hact_cont.comp (continuous_const.prodMk continuous_id) }
  have hmem_M : ∀ (g : G) {B : Set G}, IsOpen B → g ∈ B →
      act g y₀ ∈ interior (closure ((fun h ↦ act h y₀) '' B)) := by
    intro g B hBo hgB
    let W : Set G := (fun x : G ↦ g * x) ⁻¹' B
    have hWo : IsOpen W := hBo.preimage (continuous_const.mul continuous_id)
    have hW1 : (1 : G) ∈ W := by simpa [W] using hgB
    have hy₀ : y₀ ∈ interior (closure ((fun x ↦ act x y₀) '' W)) :=
      effros_mem_interior_closure act hact_cont hact_one hact_mul hnonmeager hWo hW1
    have hact_g : act g y₀ ∈ (hhomeo g) '' interior (closure ((fun x ↦ act x y₀) '' W)) :=
      ⟨y₀, hy₀, rfl⟩
    rw [(hhomeo g).image_interior, (hhomeo g).image_closure] at hact_g
    refine interior_mono (closure_mono ?_) hact_g
    rintro _ ⟨_, ⟨x, hxW, rfl⟩, rfl⟩
    exact ⟨g * x, hxW, hact_mul g x y₀⟩
  -- Enumerate countable open bases of `G` and `Y`.
  obtain ⟨ℬG, hℬGc, _, hℬGb⟩ := exists_countable_basis G
  have hℬGne : ℬG.Nonempty := by
    obtain ⟨U, hU, _, _⟩ := hℬGb.isOpen_iff.1 isOpen_univ (1 : G) trivial
    exact ⟨U, hU⟩
  obtain ⟨B, hB_range⟩ := hℬGc.exists_eq_range hℬGne
  have hBo : ∀ k, IsOpen (B k) := fun k ↦ hℬGb.isOpen (hB_range ▸ mem_range_self k)
  obtain ⟨ℬY, hℬYc, _, hℬYb⟩ := exists_countable_basis Y
  have hℬYne : ℬY.Nonempty := by
    obtain ⟨U, hU, _, _⟩ := hℬYb.isOpen_iff.1 isOpen_univ y₀ trivial
    exact ⟨U, hU⟩
  obtain ⟨W, hW_range⟩ := hℬYc.exists_eq_range hℬYne
  have hWo : ∀ m, IsOpen (W m) := fun m ↦ hℬYb.isOpen (hW_range ▸ mem_range_self m)
  let M : ℕ → Set Y := fun k ↦ interior (closure ((fun h ↦ act h y₀) '' B k))
  let A (k m : ℕ) : Set G := B k ∩ (fun h ↦ act h y₀) ⁻¹' W m
  let Iset (k m n : ℕ) : Set ℕ :=
    { j : ℕ | closure (B j) ⊆ A k m ∧ ∀ a ∈ B j, ∀ b ∈ B j, dist a b < (1 / 2 : ℝ) ^ n }
  let Dset (k m n : ℕ) : Set Y := ⋃ j ∈ Iset k m n, M j
  let E3 (k m n : ℕ) : Set Y := (M k ∩ W m) \ Dset k m n
  have hD_open : ∀ k m n, IsOpen (Dset k m n) := fun k m n ↦
    isOpen_biUnion fun _ _ ↦ isOpen_interior
  -- Every `E3 k m n` is nowhere dense in `Y`.
  have hE3_nd : ∀ k m n, interior (closure (E3 k m n)) = ∅ := by
    intro k m n
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    have hUo : IsOpen (M k ∩ W m) := isOpen_interior.inter (hWo m)
    -- Any nonempty open subset of `M k ∩ W m` meets `Dset k m n`.
    have hVne : (interior (closure (E3 k m n)) ∩ (M k ∩ W m)).Nonempty := by
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 (interior_subset hz) _ isOpen_interior hz
      exact ⟨w, hw1, hw2.1⟩
    let V : Set Y := interior (closure (E3 k m n)) ∩ (M k ∩ W m)
    have hVo : IsOpen V := isOpen_interior.inter hUo
    obtain ⟨v, hv⟩ := hVne
    have hv_cl : v ∈ closure ((fun h ↦ act h y₀) '' B k) := interior_subset hv.2.1
    obtain ⟨_, ⟨hgV, hgV2⟩, ⟨g, hgB, rfl⟩⟩ := mem_closure_iff.1 hv_cl V hVo hv
    have hgA : g ∈ A k m := ⟨hgB, hgV2.2⟩
    have hAo : IsOpen (A k m) :=
      (hBo k).inter ((hWo m).preimage (hact_cont.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨r, hrpos, hrA⟩ := Metric.isOpen_iff.1 hAo g hgA
    let r' : ℝ := min (r / 2) ((1 / 2 : ℝ) ^ (n + 2))
    have hr'pos : 0 < r' := lt_min (half_pos hrpos) (by positivity)
    obtain ⟨U, hUℬ, hgU, hUball⟩ := hℬGb.isOpen_iff.1 Metric.isOpen_ball g
      (Metric.mem_ball_self hr'pos)
    rw [hB_range] at hUℬ
    obtain ⟨j, rfl⟩ := hUℬ
    have hjI : j ∈ Iset k m n := by
      refine ⟨?_, fun a ha b hb ↦ ?_⟩
      · refine (closure_minimal (hUball.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall).trans fun x hx ↦ hrA ?_
        rw [Metric.mem_closedBall] at hx
        rw [Metric.mem_ball]
        linarith [min_le_left (r / 2) ((1 / 2 : ℝ) ^ (n + 2))]
      · have ha' : dist a g < (1 / 2 : ℝ) ^ (n + 2) :=
          lt_of_lt_of_le (hUball ha) (min_le_right _ _)
        have hb' : dist b g < (1 / 2 : ℝ) ^ (n + 2) :=
          lt_of_lt_of_le (hUball hb) (min_le_right _ _)
        have htri : dist a b ≤ dist a g + dist b g := dist_triangle_right a b g
        have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ n := by
          have : (1 / 2 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
          have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
          linarith
        linarith
    have hgM : act g y₀ ∈ M j := hmem_M g (hBo j) hgU
    have hgD : act g y₀ ∈ Dset k m n := mem_biUnion hjI hgM
    have hg_int : act g y₀ ∈ interior (closure (E3 k m n)) := hgV
    obtain ⟨w, hwD, hwE⟩ :=
      mem_closure_iff.1 (interior_subset hg_int) (Dset k m n) (hD_open k m n) hgD
    exact hwE.2 hwD
  -- Pick initial basis index `k₀` with `1 ∈ B k₀`.
  obtain ⟨U₀, hU₀ℬ, h1U₀, _⟩ := hℬGb.isOpen_iff.1 isOpen_univ (1 : G) trivial
  rw [hB_range] at hU₀ℬ
  obtain ⟨k₀, rfl⟩ := hU₀ℬ
  have hM0_mem : y₀ ∈ M k₀ := by
    have := hmem_M (1 : G) (hBo k₀) h1U₀
    rwa [hact_one] at this
  -- Reindex `E3 : ℕ × ℕ × ℕ → Set Y` by `ℕ`.
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let E : ℕ → Set Y := fun i ↦ E3 (e i).1 (e i).2.1 (e i).2.2
  refine ⟨M k₀, isOpen_interior, hM0_mem, E, fun i ↦ hE3_nd _ _ _, fun y ⟨hyM0, hy_not_O⟩ ↦ ?_⟩
  by_contra hy_not_E
  have hy_good : ∀ k m n, y ∈ M k ∩ W m → y ∈ Dset k m n := fun k m n hykm ↦ by
    by_contra hnotD
    obtain ⟨i, hi⟩ := he_surj (k, m, n)
    refine hy_not_E (mem_iUnion.2 ⟨i, ?_⟩)
    change y ∈ E3 (e i).1 (e i).2.1 (e i).2.2
    rw [hi]
    exact ⟨hykm, hnotD⟩
  -- Build a nested sequence of basis indices `k n` with `y ∈ M (k n)`.
  let nextIdx (n : ℕ) (k : ℕ) (hyk : y ∈ M k) :
      { j : ℕ // y ∈ M j ∧ closure (B j) ⊆ B k ∧
        (∀ a ∈ B j, ∀ b ∈ B j, dist a b < (1 / 2 : ℝ) ^ (n + 1)) ∧
        ∀ h ∈ B j, dist (act h y₀) y < (1 / 2 : ℝ) ^ (n + 1) } := by
    have hball_o : IsOpen (Metric.ball y ((1 / 2 : ℝ) ^ (n + 1))) := Metric.isOpen_ball
    have hy_ball : y ∈ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) :=
      Metric.mem_ball_self (by positivity)
    have hexW : ∃ m : ℕ, y ∈ W m ∧ W m ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) := by
      obtain ⟨U, hUℬ, hyU, hUsub⟩ := hℬYb.isOpen_iff.1 hball_o y hy_ball
      rw [hW_range] at hUℬ
      obtain ⟨m, rfl⟩ := hUℬ
      exact ⟨m, hyU, hUsub⟩
    let m : ℕ := hexW.choose
    have hm1 : y ∈ W m := hexW.choose_spec.1
    have hm2 : W m ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) := hexW.choose_spec.2
    have hD := hy_good k m (n + 1) ⟨hyk, hm1⟩
    have hexj : ∃ j, j ∈ Iset k m (n + 1) ∧ y ∈ M j := by simpa using mem_iUnion₂.1 hD
    let j : ℕ := hexj.choose
    have hjI : j ∈ Iset k m (n + 1) := hexj.choose_spec.1
    have hjM : y ∈ M j := hexj.choose_spec.2
    exact ⟨j, hjM, hjI.1.trans inter_subset_left, hjI.2, fun h hh ↦
      hm2 ((hjI.1 (subset_closure hh)).2)⟩
  let chain : ∀ n : ℕ, { k : ℕ // y ∈ M k } := Nat.rec ⟨k₀, hyM0⟩ fun n prev ↦
    ⟨(nextIdx n prev.val prev.property).val, (nextIdx n prev.val prev.property).property.1⟩
  have hB_ne : ∀ n, (B (chain n).val).Nonempty := fun n ↦ by
    have hcl : y ∈ closure ((fun h ↦ act h y₀) '' B (chain n).val) :=
      interior_subset (chain n).property
    obtain ⟨_, _, h, hh, _⟩ := mem_closure_iff.1 hcl univ isOpen_univ trivial
    exact ⟨h, hh⟩
  let gseq : ℕ → G := fun n ↦ (hB_ne n).choose
  have hgseq_mem : ∀ n, gseq n ∈ B (chain n).val := fun n ↦ (hB_ne n).choose_spec
  have hB_anti : ∀ n, B (chain (n + 1)).val ⊆ B (chain n).val := fun n ↦
    subset_closure.trans (nextIdx n (chain n).val (chain n).property).property.2.1
  have hB_anti_le : ∀ {a b}, a ≤ b → B (chain b).val ⊆ B (chain a).val := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hB_anti m).trans ih
  have hgseq_cauchy : CauchySeq gseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N + 1, fun i hi j hj ↦ ?_⟩
    have hi_mem : gseq i ∈ B (chain (N + 1)).val := hB_anti_le hi (hgseq_mem i)
    have hj_mem : gseq j ∈ B (chain (N + 1)).val := hB_anti_le hj (hgseq_mem j)
    exact lt_trans ((nextIdx N (chain N).val (chain N).property).property.2.2.1 _ hi_mem _ hj_mem)
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)) hN)
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hgseq_cauchy
  have hg_act : Tendsto (fun n ↦ act (gseq (n + 1)) y₀) atTop (𝓝 (act g y₀)) :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (hg_lim.comp (tendsto_add_atTop_nat 1))
  have hg_to_y : Tendsto (fun n ↦ act (gseq (n + 1)) y₀) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun n hn ↦ lt_trans
      ((nextIdx n (chain n).val (chain n).property).property.2.2.2
        (gseq (n + 1)) (hgseq_mem (n + 1))) ?_⟩
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hN
  exact hy_not_O ⟨g, tendsto_nhds_unique hg_act hg_to_y⟩

end Effros

/-! ### Section 4: Ungar's local connectedness theorem -/

section UngarLocallyConnected

variable {X : Type u} [TopologicalSpace X]

/-- Local boundary bumping in a connected locally compact Hausdorff space: the connected
component of `x₀` in a proper compact closure `closure V` of an open neighborhood `V` of `x₀`
contains a point other than `x₀`. -/
private theorem locallyCompact_boundary_bumping_nondegenerate
    [PreconnectedSpace X] [LocallyCompactSpace X] [T2Space X]
    {x₀ : X} {V : Set X} (hVo : IsOpen V) (hx₀V : x₀ ∈ V)
    (hVcmp : IsCompact (closure V)) (hVne : closure V ≠ univ) :
    ∃ y₀ ∈ connectedComponentIn (closure V) x₀, y₀ ≠ x₀ := by
  by_cases hC : CompactSpace X
  · have hU_open : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
    have hU_ne : (univ ∩ (closure V)ᶜ).Nonempty := by
      rw [univ_inter, nonempty_compl]
      exact hVne
    have hx₀_mem : x₀ ∈ (univ : Set X) \ (closure V)ᶜ := ⟨trivial, not_not.2 (subset_closure hx₀V)⟩
    obtain ⟨y₀, hy₀C, hy₀cl⟩ := connectedComponentIn_diff_inter_closure_nonempty
      isPreconnected_univ isCompact_univ hU_open hU_ne hx₀_mem
    have hdiff : (univ : Set X) \ (closure V)ᶜ = closure V := by ext z; simp
    rw [hdiff] at hy₀C
    refine ⟨y₀, hy₀C, fun heq ↦ ?_⟩
    subst heq
    obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.1 hy₀cl V hVo hx₀V
    exact hwC (subset_closure hwV)
  · have _ : PreconnectedSpace (OnePoint X) := by
      rw [preconnectedSpace_onePoint_iff]
      intro K hKcl hKcmp
      by_cases hemp : K = ∅
      · exact hemp
      · have hKuniv : K = univ := hKcl.eq_univ ((nonempty_iff_ne_empty.symm).1 hemp)
        exact (hC (isCompact_univ_iff.1 (hKuniv ▸ hKcmp))).elim
    have _ : NormalSpace (OnePoint X) := inferInstance
    have _ : T1Space (OnePoint X) := inferInstance
    have _ : T2Space (OnePoint X) := inferInstance
    let KV : Set (OnePoint X) := OnePoint.some '' closure V
    have hKV_cmp : IsCompact KV := hVcmp.image OnePoint.continuous_coe
    have hU_open : IsOpen KVᶜ := hKV_cmp.isClosed.isOpen_compl
    have hU_ne : (univ ∩ KVᶜ).Nonempty :=
      ⟨∞, trivial, by rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw⟩
    have hx₀_mem : (OnePoint.some x₀ : OnePoint X) ∈ (univ : Set (OnePoint X)) \ KVᶜ :=
      ⟨trivial, not_not.2 ⟨x₀, subset_closure hx₀V, rfl⟩⟩
    obtain ⟨z, hzC, hzcl⟩ := connectedComponentIn_diff_inter_closure_nonempty
      isPreconnected_univ isCompact_univ hU_open hU_ne hx₀_mem
    have hdiff : (univ : Set (OnePoint X)) \ KVᶜ = KV := by ext w; simp
    rw [hdiff] at hzC
    have hzKV : z ∈ KV := connectedComponentIn_subset KV (OnePoint.some x₀) hzC
    obtain ⟨y₀, hy₀V, rfl⟩ := hzKV
    have hpre_conn : IsPreconnected
        ((OnePoint.some : X → OnePoint X) ⁻¹' connectedComponentIn KV (OnePoint.some x₀)) := by
      have hsub_range : connectedComponentIn KV (OnePoint.some x₀) ⊆
          range (OnePoint.some : X → OnePoint X) :=
        (connectedComponentIn_subset KV _).trans (image_subset_range _ _)
      have heq_img : (OnePoint.some : X → OnePoint X) ''
          ((OnePoint.some : X → OnePoint X) ⁻¹' connectedComponentIn KV (OnePoint.some x₀)) =
          connectedComponentIn KV (OnePoint.some x₀) := image_preimage_eq_iff.2 hsub_range
      exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isPreconnected_image).1
        (heq_img.symm ▸ isPreconnected_connectedComponentIn)
    have hpre_sub : (OnePoint.some : X → OnePoint X) ⁻¹'
        connectedComponentIn KV (OnePoint.some x₀) ⊆ closure V := fun w hw ↦ by
      obtain ⟨u, hu, huw⟩ := connectedComponentIn_subset KV _ hw
      exact (OnePoint.coe_injective huw) ▸ hu
    have hx₀_pre : x₀ ∈ (OnePoint.some : X → OnePoint X) ⁻¹'
        connectedComponentIn KV (OnePoint.some x₀) :=
      mem_connectedComponentIn ⟨x₀, subset_closure hx₀V, rfl⟩
    have hy₀_comp : y₀ ∈ connectedComponentIn (closure V) x₀ :=
      hpre_conn.subset_connectedComponentIn hx₀_pre hpre_sub hzC
    refine ⟨y₀, hy₀_comp, fun heq ↦ ?_⟩
    subst heq
    obtain ⟨w, ⟨u, huV, rfl⟩, hwC⟩ := mem_closure_iff.1 hzcl (OnePoint.some '' V)
      (OnePoint.isOpen_image_coe.2 hVo) ⟨y₀, hx₀V, rfl⟩
    exact hwC ⟨u, subset_closure huV, rfl⟩

/-- Given a sequence of homeomorphisms `hseq` and a set `W₀` whose closure has only closed
nowhere-dense connected components, there exists a countable dense subset `D₂` whose distinct
points never share a connected component in any `hseq k '' closure W₀`. -/
private theorem exists_countable_dense_avoiding_components
    [SecondCountableTopology X] [BaireSpace X] [Nonempty X]
    {W₀ : Set X} (hseq : ℕ → (X ≃ₜ X))
    (hcomp_nd : ∀ p ∈ closure W₀,
      IsClosed (connectedComponentIn (closure W₀) p) ∧
        interior (connectedComponentIn (closure W₀) p) = ∅) :
    ∃ D₂ : Set X, D₂.Countable ∧ Dense D₂ ∧
      ∀ k : ℕ, ∀ p ∈ D₂, ∀ q ∈ D₂, p ∈ hseq k '' closure W₀ →
        q ∈ connectedComponentIn (hseq k '' closure W₀) p → p = q := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
  let ℬne : Set (Set X) := { B ∈ ℬ | B.Nonempty }
  have hℬne_c : ℬne.Countable := hℬc.mono (sep_subset ℬ _)
  have hℬne_ne : ℬne.Nonempty := by
    obtain ⟨B, hBℬ, hxB, _⟩ := hℬb.isOpen_iff.1 isOpen_univ x₀ trivial
    exact ⟨B, hBℬ, x₀, hxB⟩
  obtain ⟨Bseq, hBseq_range⟩ := hℬne_c.exists_eq_range hℬne_ne
  have hBseq_o : ∀ n, IsOpen (Bseq n) := fun n ↦
    hℬb.isOpen (hBseq_range ▸ mem_range_self n : Bseq n ∈ ℬne).1
  have hBseq_ne : ∀ n, (Bseq n).Nonempty := fun n ↦
    (hBseq_range ▸ mem_range_self n : Bseq n ∈ ℬne).2
  let compAt (k : ℕ) (p : X) : Set X :=
    if p ∈ hseq k '' closure W₀ then connectedComponentIn (hseq k '' closure W₀) p else ∅
  have hcompAt_closed_nd : ∀ k p, IsClosed (compAt k p) ∧ interior (compAt k p) = ∅ := by
    intro k p
    by_cases hp : p ∈ hseq k '' closure W₀
    · simp only [compAt, hp, ↓reduceIte]
      obtain ⟨q, hq, rfl⟩ := hp
      have himg : connectedComponentIn (hseq k '' closure W₀) (hseq k q) =
          hseq k '' connectedComponentIn (closure W₀) q := by
        ext w
        constructor
        · intro hw
          have hpre : hseq k ⁻¹' connectedComponentIn (hseq k '' closure W₀) (hseq k q) ⊆
              closure W₀ := fun u hu ↦ by
            obtain ⟨v, hv, hvu⟩ := connectedComponentIn_subset _ _ hu
            exact (hseq k).injective hvu ▸ hv
          have hpc : IsPreconnected
              (hseq k ⁻¹' connectedComponentIn (hseq k '' closure W₀) (hseq k q)) :=
            (hseq k).isEmbedding.isPreconnected_image.1 (by
              rw [image_preimage_eq _ (hseq k).surjective]
              exact isPreconnected_connectedComponentIn)
          have hq_pre : q ∈ hseq k ⁻¹' connectedComponentIn (hseq k '' closure W₀) (hseq k q) :=
            mem_connectedComponentIn ⟨q, hq, rfl⟩
          exact ⟨(hseq k).symm w,
            hpc.subset_connectedComponentIn hq_pre hpre (by simpa using hw),
            (hseq k).apply_symm_apply w⟩
        · rintro ⟨u, hu, rfl⟩
          have hpc : IsPreconnected (hseq k '' connectedComponentIn (closure W₀) q) :=
            isPreconnected_connectedComponentIn.image _ (hseq k).continuous.continuousOn
          exact hpc.subset_connectedComponentIn ⟨q, mem_connectedComponentIn hq, rfl⟩
            (image_mono (connectedComponentIn_subset _ _)) ⟨u, hu, rfl⟩
      rw [himg]
      refine ⟨(hseq k).isClosed_image.2 (hcomp_nd q hq).1, ?_⟩
      rw [← (hseq k).image_interior, (hcomp_nd q hq).2, image_empty]
    · simp only [compAt, hp, ↓reduceIte]
      exact ⟨isClosed_empty, interior_empty⟩
  have hpick : ∀ (n : ℕ) (prev : Fin n → X),
      ∃ y ∈ Bseq n, ∀ (i : Fin n) (k : ℕ), y ∉ compAt k (prev i) := by
    intro n prev
    have hdense : Dense (⋂ p : Fin n × ℕ, (compAt p.2 (prev p.1))ᶜ) :=
      dense_iInter_of_isOpen (fun p ↦ (hcompAt_closed_nd p.2 (prev p.1)).1.isOpen_compl)
        fun p ↦ by
          rw [← interior_eq_empty_iff_dense_compl]
          exact (hcompAt_closed_nd p.2 (prev p.1)).2
    obtain ⟨y, hyB, hyI⟩ := hdense.inter_open_nonempty (Bseq n) (hBseq_o n) (hBseq_ne n)
    exact ⟨y, hyB, fun i k ↦ mem_iInter.1 hyI (i, k)⟩
  let drec : ∀ n : ℕ, Fin n → X := Nat.rec (fun i ↦ Fin.elim0 i) fun n prev i ↦
    if h : i.val < n then prev ⟨i.val, h⟩ else (hpick n prev).choose
  let d : ℕ → X := fun n ↦ drec (n + 1) ⟨n, Nat.lt_succ_self n⟩
  have hdrec_eq : ∀ {m n : ℕ} (h : m < n), drec n ⟨m, h⟩ = d m := by
    intro m n
    induction n with
    | zero => intro h; exact (Nat.not_lt_zero m h).elim
    | succ k ih =>
      intro h
      by_cases hmk : m < k
      · change (if h' : m < k then drec k ⟨m, h'⟩ else _) = d m
        rw [dite_eq_left hmk]
        exact ih hmk
      · have heq : m = k := by omega
        subst heq
        rfl
  have hd_mem_B : ∀ n, d n ∈ Bseq n := fun n ↦ by
    change (if h : n < n then _ else (hpick n (drec n)).choose) ∈ Bseq n
    rw [dite_eq_right (Nat.lt_irrefl n)]
    exact (hpick n (drec n)).choose_spec.1
  have hd_avoid : ∀ {i j : ℕ}, i < j → ∀ k : ℕ, d j ∉ compAt k (d i) := fun {i j} hij k ↦ by
    have h1 : d j ∉ compAt k (drec j ⟨i, hij⟩) := by
      change (if h : j < j then _ else (hpick j (drec j)).choose) ∉ _
      rw [dite_eq_right (Nat.lt_irrefl j)]
      exact (hpick j (drec j)).choose_spec.2 ⟨i, hij⟩ k
    rwa [hdrec_eq hij] at h1
  refine ⟨range d, countable_range d, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    obtain ⟨B, hBℬ, huB, hBU⟩ := hℬb.isOpen_iff.1 hUo u huU
    have hBne : B ∈ ℬne := ⟨hBℬ, u, huB⟩
    rw [hBseq_range] at hBne
    obtain ⟨n, rfl⟩ := hBne
    exact ⟨d n, hBU (hd_mem_B n), n, rfl⟩
  · rintro k _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hdi hdj
    by_contra hij
    have hne : i ≠ j := fun h ↦ hij (congrArg d h)
    have hdj_cl : d j ∈ hseq k '' closure W₀ := connectedComponentIn_subset _ _ hdj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd_avoid hlt k (by simp only [compAt, hdi, ↓reduceIte]; exact hdj)
    · refine hd_avoid hgt k ?_
      simp only [compAt, hdj_cl, ↓reduceIte]
      rw [← connectedComponentIn_eq hdj]
      exact mem_connectedComponentIn hdi

/-- Every connected locally compact countable-dense-homogeneous Polish space is locally
connected (Ungar's theorem). -/
theorem connected_locallyCompact_polish_cdh_locallyConnected
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X]
    [CountableDenseHomogeneousSpace X] : LocallyConnectedSpace X := by
  by_cases hsub : Subsingleton X
  · rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
    intro x U hU
    refine ⟨univ, fun z _ ↦ ?_, isOpen_univ, trivial, ⟨⟨x, trivial⟩, isPreconnected_univ⟩⟩
    rw [Subsingleton.elim z x]
    exact mem_of_mem_nhds hU
  classical
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
  let _ := upgradeIsCompletelyMetrizable X
  have _ : SecondCountableTopology X := inferInstance
  have _ : BaireSpace X := inferInstance
  have _ : HomogeneousSpace X :=
    connected_secondCountable_baire_countableDenseHomogeneous_homogeneous
  -- Metrize `OnePoint X` so `HomeoSub (OnePoint X) ∞` is a Polish group acting on `X`.
  have _ : SecondCountableTopology (OnePoint X) :=
    secondCountableTopology_onePoint_of_locallyCompact
  have _ : NormalSpace (OnePoint X) := inferInstance
  have _ : T1Space (OnePoint X) := inferInstance
  have _ : T2Space (OnePoint X) := inferInstance
  have _ : MetrizableSpace (OnePoint X) := metrizableSpace_of_t3_secondCountable (OnePoint X)
  let _ : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
  let G := HomeoSub (OnePoint X) (∞ : OnePoint X)
  have _ : CompleteSpace G := (isClosed_homeoSubSet (∞ : OnePoint X)).completeSpace_coe
  have _ : SecondCountableTopology (OnePoint X) := inferInstance
  have _ : SecondCountableTopology C(OnePoint X, OnePoint X) := inferInstance
  have _ : SecondCountableTopology G := inferInstance
  have _ : SeparableSpace G := inferInstance
  have hact_cont : Continuous (fun p : G × X ↦ homeoOfHomeoSub p.1 p.2) :=
    continuous_homeoOfHomeoSub_act
  have htrans : ∀ z w : X, ∃ g : G, homeoOfHomeoSub g z = w := fun z w ↦ by
    obtain ⟨h, hh⟩ := HomogeneousSpace.out z w
    exact ⟨homeoSubOfHomeo h, by rw [homeoOfHomeoSub_ofHomeo, hh]⟩
  -- Suppose for contradiction that `X` is not locally connected.
  by_contra hnlc
  rw [locallyConnectedSpace_iff_connected_basis] at hnlc
  push Not at hnlc
  obtain ⟨x₀, hnot_basis⟩ := hnlc
  have hexU₀ : ∃ U₀ : Set X, IsOpen U₀ ∧ x₀ ∈ U₀ ∧
      ∀ C : Set X, C ∈ 𝓝 x₀ → IsConnected C → ¬C ⊆ U₀ := by
    by_contra hall
    push Not at hall
    apply hnot_basis
    rw [hasBasis_iff]
    intro N
    constructor
    · intro hN
      obtain ⟨U₀, hU₀sub, hU₀o, hx₀U₀⟩ := _root_.mem_nhds_iff.1 hN
      obtain ⟨C, hCnhds, hCc, hCU₀⟩ := hall U₀ hU₀o hx₀U₀
      exact ⟨C, ⟨hCnhds, hCc.isPreconnected⟩, hCU₀.trans hU₀sub⟩
    · rintro ⟨C, ⟨hCnhds, _⟩, hCN⟩
      exact Filter.mem_of_superset hCnhds hCN
  obtain ⟨U₀, hU₀o, hx₀U₀, hU₀_no_conn⟩ := hexU₀
  -- Find open `N ∋ 1` in `G` and open `V₀ ∋ x₀` with `N • V₀ ⊆ U₀`.
  have hpre : (fun p : G × X ↦ homeoOfHomeoSub p.1 p.2) ⁻¹' U₀ ∈ 𝓝 ((1 : G), x₀) :=
    (hU₀o.preimage hact_cont).mem_nhds (by simpa [homeoOfHomeoSub_one] using hx₀U₀)
  rw [nhds_prod_eq] at hpre
  obtain ⟨N₁, hN₁, V₁, hV₁, hNV⟩ := Filter.mem_prod_iff.1 hpre
  let N : Set G := interior N₁
  have hNo : IsOpen N := isOpen_interior
  have hN1 : (1 : G) ∈ N := mem_interior_iff_mem_nhds.2 hN₁
  let V₀ : Set X := interior V₁
  have hV₀o : IsOpen V₀ := isOpen_interior
  have hx₀V₀ : x₀ ∈ V₀ := mem_interior_iff_mem_nhds.2 hV₁
  have hNinv_nhds : (fun g : G ↦ homeoOfHomeoSub g x₀) '' (Inv.inv '' N) ∈ 𝓝 x₀ := by
    refine effros_nhds_of_transitive (fun g x ↦ homeoOfHomeoSub g x) hact_cont
      homeoOfHomeoSub_one homeoOfHomeoSub_mul htrans x₀ ?_ ⟨1, hN1, inv_one⟩
    have : Inv.inv '' N = Inv.inv ⁻¹' N := by ext g; simp
    rw [this]
    exact hNo.preimage continuous_inv
  have hW_nhds : V₀ ∩ interior ((fun g : G ↦ homeoOfHomeoSub g x₀) '' (Inv.inv '' N)) ∈ 𝓝 x₀ :=
    Filter.inter_mem (hV₀o.mem_nhds hx₀V₀)
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hNinv_nhds))
  obtain ⟨K₀, hK₀cmp, hK₀nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨F₀, hF₀nhds, hF₀c, hF₀sub⟩ :=
    exists_mem_nhds_isClosed_subset (Filter.inter_mem hW_nhds hK₀nhds)
  let W₀ : Set X := interior F₀
  have hW₀o : IsOpen W₀ := isOpen_interior
  have hx₀W₀ : x₀ ∈ W₀ := mem_interior_iff_mem_nhds.2 hF₀nhds
  have hclW₀_sub :
      closure W₀ ⊆ V₀ ∩ interior ((fun g : G ↦ homeoOfHomeoSub g x₀) '' (Inv.inv '' N)) :=
    (closure_minimal interior_subset hF₀c).trans (hF₀sub.trans inter_subset_left)
  -- Every component of `closure W₀` is closed and nowhere dense.
  have hcomp_nd : ∀ p ∈ closure W₀,
      IsClosed (connectedComponentIn (closure W₀) p) ∧
        interior (connectedComponentIn (closure W₀) p) = ∅ := by
    intro p hp
    have hcl : IsClosed (connectedComponentIn (closure W₀) p) := by
      rw [← closure_subset_iff_isClosed]
      exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hp))
        (closure_minimal (connectedComponentIn_subset _ _) isClosed_closure)
    refine ⟨hcl, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    have hq_mem : q ∈ closure W₀ := connectedComponentIn_subset _ _ (interior_subset hq)
    obtain ⟨g', ⟨g, hgN, rfl⟩, hgx⟩ := interior_subset (hclW₀_sub hq_mem).2
    have hgq : homeoOfHomeoSub g q = x₀ := by
      rw [← hgx, ← homeoOfHomeoSub_mul, mul_inv_cancel, homeoOfHomeoSub_one]
    have hconn : IsConnected ((homeoOfHomeoSub g) '' connectedComponentIn (closure W₀) p) :=
      (isConnected_connectedComponentIn_iff.2 hp).image _
        (homeoOfHomeoSub g).continuous.continuousOn
    have hnhds : (homeoOfHomeoSub g) '' connectedComponentIn (closure W₀) p ∈ 𝓝 x₀ := by
      rw [← hgq]
      exact Filter.mem_of_superset
        (((homeoOfHomeoSub g).isOpenMap _ isOpen_interior).mem_nhds ⟨q, hq, rfl⟩)
        (image_mono interior_subset)
    have hsubU₀ : (homeoOfHomeoSub g) '' connectedComponentIn (closure W₀) p ⊆ U₀ := by
      rintro _ ⟨z, hz, rfl⟩
      have hzV₀ : z ∈ V₀ := (hclW₀_sub (connectedComponentIn_subset _ _ hz)).1
      exact hNV (show (g, z) ∈ N₁ ×ˢ V₁ from ⟨interior_subset hgN, interior_subset hzV₀⟩)
    exact hU₀_no_conn _ hnhds hconn hsubU₀
  -- Cover `X` by countably many homeomorphic translates `h k '' W₀`.
  have hcov_all : (⋃ h : X ≃ₜ X, h '' W₀) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨h, hh⟩ := HomogeneousSpace.out x₀ z
    exact ⟨h, x₀, hx₀W₀, hh⟩
  obtain ⟨hs_set, hs_cnt, hs_cov⟩ :=
    isOpen_iUnion_countable (fun h : X ≃ₜ X ↦ h '' W₀) (fun h ↦ h.isOpenMap _ hW₀o)
  have hs_ne : hs_set.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have : x₀ ∈ (⋃ h ∈ hs_set, h '' W₀) := by rw [hs_cov, hcov_all]; trivial
    rw [hemp] at this
    simp at this
  obtain ⟨hseq, hhseq_range⟩ := hs_cnt.exists_eq_range hs_ne
  have hhseq_cov : (⋃ k : ℕ, hseq k '' W₀) = univ := by
    rw [← hcov_all, ← hs_cov, hhseq_range]
    ext z
    simp
  -- Build `D₁` containing `x₀` and points `z n ≠ x₀` in arbitrarily small local components of `x₀`.
  obtain ⟨w₀, hw₀ne⟩ := exists_ne x₀
  have hex_zn : ∀ n : ℕ, ∃ z : X, z ≠ x₀ ∧
      z ∈ connectedComponentIn (Metric.ball x₀ (1 / (n + 1 : ℝ))) x₀ := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hU_nhds : Metric.ball x₀ (1 / (n + 1 : ℝ)) ∩ {w₀}ᶜ ∩ K₀ ∈ 𝓝 x₀ :=
      Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds x₀ hpos)
        (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hw₀ne))) hK₀nhds
    obtain ⟨F, hFnhds, hFc, hFsub⟩ := exists_mem_nhds_isClosed_subset hU_nhds
    let V : Set X := interior F
    have hVo : IsOpen V := isOpen_interior
    have hx₀V : x₀ ∈ V := mem_interior_iff_mem_nhds.2 hFnhds
    have hclV_sub : closure V ⊆ F := closure_minimal interior_subset hFc
    have hVcmp : IsCompact (closure V) :=
      hK₀cmp.of_isClosed_subset isClosed_closure (hclV_sub.trans (hFsub.trans inter_subset_right))
    have hVne : closure V ≠ univ := fun heq ↦
      (hFsub (hclV_sub (heq ▸ (mem_univ w₀)))).1.2 rfl
    obtain ⟨y, hyC, hyne⟩ := locallyCompact_boundary_bumping_nondegenerate hVo hx₀V hVcmp hVne
    refine ⟨y, hyne, connectedComponentIn_mono x₀ ?_ hyC⟩
    exact hclV_sub.trans (hFsub.trans (inter_subset_left.trans inter_subset_left))
  choose zseq hz_ne hz_comp using hex_zn
  obtain ⟨D₀, hD₀c, hD₀d⟩ := exists_countable_dense X
  let D₁ : Set X := insert x₀ (D₀ ∪ range zseq)
  have hD₁c : D₁.Countable := (hD₀c.union (countable_range zseq)).insert x₀
  have hD₁d : Dense D₁ := hD₀d.mono (subset_union_left.trans (subset_insert x₀ _))
  -- Build `D₂` avoiding all local components `hseq k '' closure W₀`, then apply CDH.
  obtain ⟨D₂, hD₂c, hD₂d, hD₂_avoid⟩ := exists_countable_dense_avoiding_components hseq hcomp_nd
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  have hhx₀ : h x₀ ∈ D₂ := hh ▸ ⟨x₀, mem_insert x₀ _, rfl⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hhseq_cov ▸ (mem_univ (h x₀)))
  have hpre_open : IsOpen (h ⁻¹' (hseq k '' W₀)) :=
    (hseq k |>.isOpenMap _ hW₀o).preimage h.continuous
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.1 hpre_open x₀ hk
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
  have hhzn_D₂ : h (zseq n) ∈ D₂ := hh ▸ ⟨zseq n, mem_insert_of_mem x₀ (Or.inr ⟨n, rfl⟩), rfl⟩
  have hsub_W₀ : h '' connectedComponentIn (Metric.ball x₀ (1 / (n + 1 : ℝ))) x₀ ⊆
      hseq k '' closure W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have huball : u ∈ Metric.ball x₀ r := lt_trans (connectedComponentIn_subset _ _ hu) hn
    exact image_mono subset_closure (hrsub huball)
  have hconn_img : IsPreconnected
      (h '' connectedComponentIn (Metric.ball x₀ (1 / (n + 1 : ℝ))) x₀) :=
    isPreconnected_connectedComponentIn.image _ h.continuous.continuousOn
  have hmem_comp : h (zseq n) ∈ connectedComponentIn (hseq k '' closure W₀) (h x₀) :=
    hconn_img.subset_connectedComponentIn
      ⟨x₀, mem_connectedComponentIn (Metric.mem_ball_self (by positivity)), rfl⟩
      hsub_W₀ ⟨zseq n, hz_comp n, rfl⟩
  exact hz_ne n (h.injective (hD₂_avoid k (h x₀) hhx₀ (h (zseq n)) hhzn_D₂
    (image_mono subset_closure hk) hmem_comp).symm)

end UngarLocallyConnected

/-! ### Section 5: Cut-point linear orderability and bihomogeneity -/

section CutPointOrder

variable {X : Type u} [TopologicalSpace X]

/-- In a connected locally connected `T₁` space, every connected component `U` of `{p}ᶜ`
has `p ∈ closure U`, so `insert p U` is preconnected. -/
private theorem isPreconnected_insert_component_compl
    [PreconnectedSpace X] [LocallyConnectedSpace X] [T1Space X]
    {p a : X} (ha : a ∈ ({p} : Set X)ᶜ) :
    IsPreconnected (insert p (connectedComponentIn ({p}ᶜ) a)) := by
  set U : Set X := connectedComponentIn ({p}ᶜ) a
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hpcl : p ∈ closure U := by
    by_contra hp
    have hcl_sub : closure U ⊆ ({p} : Set X)ᶜ := fun z hz hzp ↦ hp (mem_singleton_iff.1 hzp ▸ hz)
    have hUclosed : IsClosed U := by
      rw [← closure_subset_iff_isClosed]
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure haU) hcl_sub
    have hclopen : IsClopen U := ⟨hUclosed, hUo⟩
    have hUuniv : U = univ := hclopen.eq_univ ⟨a, haU⟩
    have hpU : p ∈ U := hUuniv ▸ (mem_univ p)
    exact connectedComponentIn_subset ({p}ᶜ) a hpU rfl
  exact isPreconnected_connectedComponentIn.subset_closure (subset_insert p U)
    (insert_subset hpcl subset_closure)

/-- In a connected locally connected separable `T₁` space in which every point is a cut point,
every connected subset `C` has at most countably many non-cut points. -/
private theorem countable_nonCutPoints_of_forall_cutPoint
    [PreconnectedSpace X] [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X]
    (hcut : ∀ p : X, ¬IsPreconnected (({p} : Set X)ᶜ))
    {C : Set X} :
    { p ∈ C | (C \ {p}).Nonempty ∧ IsPreconnected (C \ {p}) }.Countable := by
  let N : Set X := { p ∈ C | (C \ {p}).Nonempty ∧ IsPreconnected (C \ {p}) }
  have hexB : ∀ p ∈ N, ∃ B : Set X, IsOpen B ∧ B.Nonempty ∧
      (∃ b ∈ ({p} : Set X)ᶜ, B = connectedComponentIn ({p}ᶜ) b) ∧
      Disjoint B (C \ {p}) := by
    intro p ⟨_, ⟨c, hcC, hcp⟩, hCp⟩
    have hcp' : c ∈ ({p} : Set X)ᶜ := hcp
    set A : Set X := connectedComponentIn ({p}ᶜ) c
    have hCA : C \ {p} ⊆ A := hCp.subset_connectedComponentIn ⟨hcC, hcp⟩ fun _ hz ↦ hz.2
    have hne : ∃ b ∈ ({p} : Set X)ᶜ, b ∉ A := by
      by_contra hall
      push Not at hall
      have hAeq : A = ({p} : Set X)ᶜ :=
        Subset.antisymm (connectedComponentIn_subset _ _) hall
      exact hcut p (hAeq ▸ isPreconnected_connectedComponentIn)
    obtain ⟨b, hbp, hbA⟩ := hne
    refine ⟨connectedComponentIn ({p}ᶜ) b, isClosed_singleton.isOpen_compl.connectedComponentIn,
      ⟨b, mem_connectedComponentIn hbp⟩, ⟨b, hbp, rfl⟩, ?_⟩
    rcases connectedComponentIn_eq_or_disjoint (S := ({p} : Set X)ᶜ) (x := b) (y := c) with
        heq | hdisj
    · have hbmem : b ∈ connectedComponentIn ({p}ᶜ) c := heq ▸ mem_connectedComponentIn hbp
      exact (hbA hbmem).elim
    · exact hdisj.mono_right hCA
  choose B hBo hBne hBcomp hBdisj using hexB
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have hexD : ∀ p : N, ∃ d ∈ D, d ∈ B p.val p.property := fun p ↦ by
    obtain ⟨d, hdB, hdD⟩ := hDd.inter_open_nonempty (B p.val p.property)
      (hBo p.val p.property) (hBne p.val p.property)
    exact ⟨d, hdD, hdB⟩
  choose f hfD hfB using hexD
  have hfinj : Injective f := by
    intro p q hpq
    by_contra hne
    have hval_ne : p.val ≠ q.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨b, hbp, hBeq⟩ := hBcomp p.val p.property
    have hq_notB : q.val ∉ B p.val p.property := fun hqB ↦
      Set.disjoint_left.1 (hBdisj p.val p.property) hqB ⟨q.property.1, hval_ne.symm⟩
    have hins_conn : IsPreconnected (insert p.val (B p.val p.property)) :=
      hBeq ▸ isPreconnected_insert_component_compl hbp
    have hins_sub : insert p.val (B p.val p.property) ⊆ ({q.val} : Set X)ᶜ := by
      rintro z (rfl | hzB)
      · exact hval_ne
      · exact fun hzq ↦ hq_notB (mem_singleton_iff.1 hzq ▸ hzB)
    obtain ⟨cq, hcqC, hcq_ne⟩ := q.property.2.1
    have hCq_sub : C \ {q.val} ⊆ connectedComponentIn ({q.val}ᶜ) cq :=
      q.property.2.2.subset_connectedComponentIn ⟨hcqC, hcq_ne⟩ fun _ hz ↦ hz.2
    have hp_Aq : p.val ∈ connectedComponentIn ({q.val}ᶜ) cq := hCq_sub ⟨p.property.1, hval_ne⟩
    have hBp_sub : B p.val p.property ⊆ connectedComponentIn ({q.val}ᶜ) cq := by
      rw [connectedComponentIn_eq hp_Aq]
      exact (subset_insert p.val _).trans
        (hins_conn.subset_connectedComponentIn (mem_insert _ _) hins_sub)
    obtain ⟨bq, hbq, hBq_eq⟩ := hBcomp q.val q.property
    have hdisj_Aq : Disjoint (B q.val q.property) (connectedComponentIn ({q.val}ᶜ) cq) := by
      rw [hBq_eq]
      rcases connectedComponentIn_eq_or_disjoint (S := ({q.val} : Set X)ᶜ) (x := bq) (y := cq) with
          heq | hdisj
      · exfalso
        exact Set.disjoint_left.1 (hBdisj q.val q.property)
          (hBq_eq ▸ heq ▸ mem_connectedComponentIn (show cq ∈ ({q.val} : Set X)ᶜ from hcq_ne))
          ⟨hcqC, hcq_ne⟩
      · exact hdisj
    have hf_in_Bp : f p ∈ B p.val p.property := hfB p
    have hf_in_Bq : f p ∈ B q.val q.property := hpq ▸ hfB q
    exact Set.disjoint_left.1 hdisj_Aq hf_in_Bq (hBp_sub hf_in_Bp)
  have _ : Countable D := hDc.to_subtype
  have hsub_cnt : Countable N :=
    Function.Injective.countable (f := fun p : N ↦ (⟨f p, hfD p⟩ : D))
      fun p q h ↦ hfinj (congrArg Subtype.val h)
  exact countable_coe_iff.1 hsub_cnt

/-- Puncturing the circle at a single point leaves a nonempty preconnected set. -/
private theorem isPreconnected_compl_singleton_circle (θ : Circle) :
    (({θ} : Set Circle)ᶜ).Nonempty ∧ IsPreconnected (({θ} : Set Circle)ᶜ) := by
  have hneg1 : (({(-1 : Circle)} : Set Circle)ᶜ) = Circle.exp '' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [mem_compl_iff, mem_singleton_iff, mem_image, mem_Ioo]
    constructor
    · intro hz
      refine ⟨Complex.arg (z : ℂ), ⟨Complex.neg_pi_lt_arg (z : ℂ), ?_⟩, Circle.exp_arg z⟩
      refine lt_of_le_of_ne (Complex.arg_le_pi (z : ℂ)) fun hpi ↦ hz ?_
      rw [← Circle.exp_arg z, hpi]
      exact Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ heq
      have harg : Complex.arg ((Circle.exp t : Circle) : ℂ) = Real.pi := by
        rw [heq]; exact Complex.arg_neg_one
      rw [Circle.arg_exp ht1 (le_of_lt ht2)] at harg
      exact ne_of_lt ht2 harg
  have hbase_conn : IsPreconnected (({(-1 : Circle)} : Set Circle)ᶜ) := by
    rw [hneg1]
    exact isPreconnected_Ioo.image Circle.exp Circle.exp.continuous.continuousOn
  have hbase_ne : (({(-1 : Circle)} : Set Circle)ᶜ).Nonempty := by
    rw [hneg1]
    exact ⟨Circle.exp 0, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, rfl⟩
  let mul : Circle ≃ₜ Circle := Homeomorph.mulLeft (-θ)
  have himg : mul '' ({(-1 : Circle)} : Set Circle)ᶜ = ({θ} : Set Circle)ᶜ := by
    ext z
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩ heq
      apply hw
      change (-θ) * w = θ at heq
      have h1 : (-θ) * w = (-θ) * (-1 : Circle) := by simpa using heq
      exact mul_left_cancel h1
    · intro hz
      refine ⟨(-θ)⁻¹ * z, fun heq ↦ hz ?_, by change (-θ) * ((-θ)⁻¹ * z) = z; simp⟩
      have h1 : (-θ) * ((-θ)⁻¹ * z) = (-θ) * (-1 : Circle) := congrArg (fun u ↦ (-θ) * u) heq
      simpa using h1
  rw [← himg]
  exact ⟨hbase_ne.image mul, hbase_conn.image mul mul.continuous.continuousOn⟩

/-- A connected locally connected separable `T₁` space in which every point is a cut point
contains no simple closed curve. -/
private theorem noSimpleClosedCurve_of_forall_cutPoint
    [PreconnectedSpace X] [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X]
    (hcut : ∀ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)) : NoSimpleClosedCurve X := by
  intro f hf
  have hcnt := countable_nonCutPoints_of_forall_cutPoint hcut (C := range f)
  have hsub : range f ⊆
      { p ∈ range f | (range f \ {p}).Nonempty ∧ IsPreconnected (range f \ {p}) } := by
    rintro _ ⟨θ, rfl⟩
    have hdiff : range f \ {f θ} = f '' ({θ} : Set Circle)ᶜ := by
      ext z
      simp only [Set.mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_compl_iff]
      constructor
      · rintro ⟨⟨φ, rfl⟩, hne⟩
        exact ⟨φ, fun h ↦ hne (congrArg f h), rfl⟩
      · rintro ⟨φ, hne, rfl⟩
        exact ⟨⟨φ, rfl⟩, fun h ↦ hne (hf h)⟩
    obtain ⟨hne, hconn⟩ := isPreconnected_compl_singleton_circle θ
    exact ⟨⟨θ, rfl⟩, hdiff ▸ hne.image f, hdiff ▸ hconn.image f f.continuous.continuousOn⟩
  have hrc : (range f).Countable := hcnt.mono hsub
  have _ : Countable (range f) := hrc.to_subtype
  have hC_cnt : Countable Circle :=
    Function.Injective.countable (f := fun θ : Circle ↦ (⟨f θ, ⟨θ, rfl⟩⟩ : range f))
      fun a b h ↦ hf (congrArg Subtype.val h)
  have hIoo_cnt : Countable (Ioo (0 : ℝ) 1) := by
    refine Function.Injective.countable
      (f := fun t : Ioo (0 : ℝ) 1 ↦ Circle.exp t.val) fun a b h ↦ Subtype.ext ?_
    have ha1 : -Real.pi < a.val := by linarith [a.property.1, Real.pi_pos]
    have ha2 : a.val ≤ Real.pi := by linarith [a.property.2, Real.two_le_pi]
    have hb1 : -Real.pi < b.val := by linarith [b.property.1, Real.pi_pos]
    have hb2 : b.val ≤ Real.pi := by linarith [b.property.2, Real.two_le_pi]
    have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) h
    rwa [Circle.arg_exp ha1 ha2, Circle.arg_exp hb1 hb2] at harg
  have hcard : Cardinal.mk (Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at hcard
  exact not_lt_of_ge hcard Cardinal.aleph0_lt_continuum

/-- In a connected locally connected second-countable `T₁` space, at most countably many points
disconnect the space into three or more connected components. -/
private theorem countable_cutPoints_ge_three
    [PreconnectedSpace X] [LocallyConnectedSpace X] [T1Space X] [SecondCountableTopology X] :
    { x : X | ∃ a b c : X, a ∈ ({x} : Set X)ᶜ ∧ b ∈ ({x} : Set X)ᶜ ∧ c ∈ ({x} : Set X)ᶜ ∧
      Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) ∧
      Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) ∧
      Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) }.Countable := by
  let S : Set X := { x : X | ∃ a b c : X,
    a ∈ ({x} : Set X)ᶜ ∧ b ∈ ({x} : Set X)ᶜ ∧ c ∈ ({x} : Set X)ᶜ ∧
    Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) ∧
    Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) ∧
    Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) }
  by_cases hSne : S.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hSne
    obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
    have hℬne : ℬ.Nonempty := by
      obtain ⟨B, hB, _, _⟩ := hℬb.isOpen_iff.1 isOpen_univ x₁ trivial
      exact ⟨B, hB⟩
    obtain ⟨Bseq, hBseq_range⟩ := hℬc.exists_eq_range hℬne
    have hpick : ∀ x ∈ S, ∃ t : ℕ × ℕ × ℕ,
        ∃ a b c : X, a ∈ ({x} : Set X)ᶜ ∧ b ∈ ({x} : Set X)ᶜ ∧ c ∈ ({x} : Set X)ᶜ ∧
        Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) ∧
        Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) ∧
        Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) ∧
        (Bseq t.1).Nonempty ∧ Bseq t.1 ⊆ connectedComponentIn ({x}ᶜ) a ∧
        (Bseq t.2.1).Nonempty ∧ Bseq t.2.1 ⊆ connectedComponentIn ({x}ᶜ) b ∧
        (Bseq t.2.2).Nonempty ∧ Bseq t.2.2 ⊆ connectedComponentIn ({x}ᶜ) c := by
      intro x ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
      have hUa : IsOpen (connectedComponentIn ({x}ᶜ) a) :=
        isClosed_singleton.isOpen_compl.connectedComponentIn
      have hUb : IsOpen (connectedComponentIn ({x}ᶜ) b) :=
        isClosed_singleton.isOpen_compl.connectedComponentIn
      have hUc : IsOpen (connectedComponentIn ({x}ᶜ) c) :=
        isClosed_singleton.isOpen_compl.connectedComponentIn
      obtain ⟨Ba, hBaℬ, haBa, hBaSub⟩ := hℬb.isOpen_iff.1 hUa a (mem_connectedComponentIn ha)
      obtain ⟨Bb, hBbℬ, hbBb, hBbSub⟩ := hℬb.isOpen_iff.1 hUb b (mem_connectedComponentIn hb)
      obtain ⟨Bc, hBcℬ, hcBc, hBcSub⟩ := hℬb.isOpen_iff.1 hUc c (mem_connectedComponentIn hc)
      rw [hBseq_range] at hBaℬ hBbℬ hBcℬ
      obtain ⟨ia, rfl⟩ := hBaℬ
      obtain ⟨ib, rfl⟩ := hBbℬ
      obtain ⟨ic, rfl⟩ := hBcℬ
      exact ⟨(ia, ib, ic), a, b, c, ha, hb, hc, hab, hac, hbc,
        ⟨a, haBa⟩, hBaSub, ⟨b, hbBb⟩, hBbSub, ⟨c, hcBc⟩, hBcSub⟩
    choose idx a b c ha hb hc hab hac hbc hBa_ne hBa_sub hBb_ne hBb_sub hBc_ne hBc_sub using hpick
    have hinj : Injective (fun x : S ↦ idx x.val x.property) := by
      intro x y hxy
      by_contra hne
      have hval_ne : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
      set Ua := connectedComponentIn ({x.val}ᶜ) (a x.val x.property)
      set Ub := connectedComponentIn ({x.val}ᶜ) (b x.val x.property)
      set Uc := connectedComponentIn ({x.val}ᶜ) (c x.val x.property)
      set Va := connectedComponentIn ({y.val}ᶜ) (a y.val y.property)
      set Vb := connectedComponentIn ({y.val}ᶜ) (b y.val y.property)
      set Vc := connectedComponentIn ({y.val}ᶜ) (c y.val y.property)
      have hmiss : ∀ {u : X} (hu : u ∈ ({x.val} : Set X)ᶜ),
          y.val ∉ connectedComponentIn ({x.val}ᶜ) u →
          connectedComponentIn ({x.val}ᶜ) u ⊆ connectedComponentIn ({y.val}ᶜ) x.val :=
        fun {u} hu hyu ↦ by
        have hins := isPreconnected_insert_component_compl hu
        have hsub : insert x.val (connectedComponentIn ({x.val}ᶜ) u) ⊆ ({y.val} : Set X)ᶜ := by
          rintro z (rfl | hz)
          · exact hval_ne
          · exact fun hzy ↦ hyu (mem_singleton_iff.1 hzy ▸ hz)
        exact (subset_insert x.val _).trans
          (hins.subset_connectedComponentIn (mem_insert _ _) hsub)
      have hcontra : ∀ {U₁ U₂ V₁ V₂ : Set X} {B₁ B₂ : Set X},
          U₁ ⊆ connectedComponentIn ({y.val}ᶜ) x.val →
          U₂ ⊆ connectedComponentIn ({y.val}ᶜ) x.val →
          B₁.Nonempty → B₁ ⊆ U₁ → B₁ ⊆ V₁ →
          B₂.Nonempty → B₂ ⊆ U₂ → B₂ ⊆ V₂ →
          (∃ v₁, V₁ = connectedComponentIn ({y.val}ᶜ) v₁) →
          (∃ v₂, V₂ = connectedComponentIn ({y.val}ᶜ) v₂) →
          Disjoint V₁ V₂ → False := by
        rintro U₁ U₂ V₁ V₂ B₁ B₂ hU₁ hU₂ ⟨z₁, hz₁⟩ hB₁U hB₁V ⟨z₂, hz₂⟩ hB₂U hB₂V
          ⟨v₁, rfl⟩ ⟨v₂, rfl⟩ hdisj
        have heq1 :
            connectedComponentIn ({y.val}ᶜ) v₁ = connectedComponentIn ({y.val}ᶜ) x.val := by
          rcases connectedComponentIn_eq_or_disjoint
              (S := ({y.val} : Set X)ᶜ) (x := v₁) (y := x.val) with h | hd
          · exact h
          · exact (Set.disjoint_left.1 hd (hB₁V hz₁) (hU₁ (hB₁U hz₁))).elim
        have heq2 :
            connectedComponentIn ({y.val}ᶜ) v₂ = connectedComponentIn ({y.val}ᶜ) x.val := by
          rcases connectedComponentIn_eq_or_disjoint
              (S := ({y.val} : Set X)ᶜ) (x := v₂) (y := x.val) with h | hd
          · exact h
          · exact (Set.disjoint_left.1 hd (hB₂V hz₂) (hU₂ (hB₂U hz₂))).elim
        rw [heq1, heq2] at hdisj
        exact Set.disjoint_left.1 hdisj (hU₁ (hB₁U hz₁)) (hU₁ (hB₁U hz₁))
      have hi1 : (idx x.val x.property).1 = (idx y.val y.property).1 := congrArg Prod.fst hxy
      have hi2 : (idx x.val x.property).2.1 = (idx y.val y.property).2.1 :=
        congrArg (fun p ↦ p.2.1) hxy
      have hi3 : (idx x.val x.property).2.2 = (idx y.val y.property).2.2 :=
        congrArg (fun p ↦ p.2.2) hxy
      by_cases hya : y.val ∈ Ua
      · have hyb : y.val ∉ Ub := fun h ↦ Set.disjoint_left.1 (hab x.val x.property) hya h
        have hyc : y.val ∉ Uc := fun h ↦ Set.disjoint_left.1 (hac x.val x.property) hya h
        exact hcontra (hmiss (hb x.val x.property) hyb) (hmiss (hc x.val x.property) hyc)
          (hBb_ne x.val x.property) (hBb_sub x.val x.property) (hi2 ▸ hBb_sub y.val y.property)
          (hBc_ne x.val x.property) (hBc_sub x.val x.property) (hi3 ▸ hBc_sub y.val y.property)
          ⟨_, rfl⟩ ⟨_, rfl⟩ (hbc y.val y.property)
      · by_cases hyb : y.val ∈ Ub
        · have hyc : y.val ∉ Uc := fun h ↦ Set.disjoint_left.1 (hbc x.val x.property) hyb h
          exact hcontra (hmiss (ha x.val x.property) hya) (hmiss (hc x.val x.property) hyc)
            (hBa_ne x.val x.property) (hBa_sub x.val x.property) (hi1 ▸ hBa_sub y.val y.property)
            (hBc_ne x.val x.property) (hBc_sub x.val x.property) (hi3 ▸ hBc_sub y.val y.property)
            ⟨_, rfl⟩ ⟨_, rfl⟩ (hac y.val y.property)
        · exact hcontra (hmiss (ha x.val x.property) hya) (hmiss (hb x.val x.property) hyb)
            (hBa_ne x.val x.property) (hBa_sub x.val x.property) (hi1 ▸ hBa_sub y.val y.property)
            (hBb_ne x.val x.property) (hBb_sub x.val x.property) (hi2 ▸ hBb_sub y.val y.property)
            ⟨_, rfl⟩ ⟨_, rfl⟩ (hab y.val y.property)
    exact countable_coe_iff.1 (Function.Injective.countable hinj)
  · change S.Countable
    rw [not_nonempty_iff_eq_empty.1 hSne]
    exact countable_empty

/-- If every point of a nontrivial connected locally connected homogeneous Polish space is a cut
point, then every point disconnects the space into exactly two connected components. -/
private theorem exists_exact_two_components_of_cutPoint
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X] [Nontrivial X]
    (hcut_one : ∃ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)) :
    (∀ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)) ∧
    (∀ x : X, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = ({x} : Set X)ᶜ) := by
  let _ := upgradeIsCompletelyMetrizable X
  have _ : SecondCountableTopology X := inferInstance
  have _ : BaireSpace X := inferInstance
  have hcut : ∀ p : X, ¬IsPreconnected (({p} : Set X)ᶜ) := by
    intro p hconn
    obtain ⟨q, hq⟩ := hcut_one
    obtain ⟨h, hh⟩ := HomogeneousSpace.out p q
    have himg : h '' ({p} : Set X)ᶜ = ({q} : Set X)ᶜ := by
      ext z
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun ⟨w, hwp, hweq⟩ hzq ↦ hwp (h.injective (hweq.trans (hzq.trans hh.symm))),
        fun hzq ↦ ⟨h.symm z, fun hwp ↦ hzq (by rw [← h.apply_symm_apply z, hwp, hh]),
          h.apply_symm_apply z⟩⟩
    exact hq (himg ▸ hconn.image h h.continuous.continuousOn)
  -- `X` is uncountable (no isolated points + Baire).
  have hunc : ¬Countable X := by
    intro hcnt
    have hno_iso : ∀ x : X, interior ({x} : Set X) = ∅ := fun x ↦ by
      by_contra hne
      obtain ⟨z, hz⟩ := (nonempty_iff_ne_empty.symm).1 hne
      have hzx : z = x := mem_singleton_iff.1 (interior_subset hz)
      have hopen : IsOpen ({x} : Set X) := by
        rw [← interior_eq_iff_isOpen]
        exact Subset.antisymm interior_subset (singleton_subset_iff.2 (hzx ▸ hz))
      have _ : HasIsolatedPoint X := ⟨⟨x, hopen⟩⟩
      exact not_subsingleton X connected_t1_hasIsolatedPoint_subsingleton
    have hdense : Dense (⋂ x : X, ({x} : Set X)ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) fun x ↦ by
        rw [← interior_eq_empty_iff_dense_compl]
        exact hno_iso x
    obtain ⟨z, hz⟩ := hdense.nonempty_iff.2 inferInstance
    exact mem_iInter.1 hz z rfl
  have hS_cnt := countable_cutPoints_ge_three (X := X)
  have hex_good : ∃ x₀ : X, ¬∃ a b c : X,
      a ∈ ({x₀} : Set X)ᶜ ∧ b ∈ ({x₀} : Set X)ᶜ ∧ c ∈ ({x₀} : Set X)ᶜ ∧
      Disjoint (connectedComponentIn ({x₀}ᶜ) a) (connectedComponentIn ({x₀}ᶜ) b) ∧
      Disjoint (connectedComponentIn ({x₀}ᶜ) a) (connectedComponentIn ({x₀}ᶜ) c) ∧
      Disjoint (connectedComponentIn ({x₀}ᶜ) b) (connectedComponentIn ({x₀}ᶜ) c) := by
    by_contra hall
    push Not at hall
    have huniv : { x : X | ∃ a b c : X,
        a ∈ ({x} : Set X)ᶜ ∧ b ∈ ({x} : Set X)ᶜ ∧ c ∈ ({x} : Set X)ᶜ ∧
        Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) ∧
        Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) ∧
        Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) } = univ :=
      eq_univ_iff_forall.2 hall
    rw [huniv] at hS_cnt
    exact hunc (countable_univ_iff.1 hS_cnt)
  obtain ⟨x₀, hx₀⟩ := hex_good
  refine ⟨hcut, fun x ↦ ?_⟩
  have hnot3 : ¬∃ a b c : X,
      a ∈ ({x} : Set X)ᶜ ∧ b ∈ ({x} : Set X)ᶜ ∧ c ∈ ({x} : Set X)ᶜ ∧
      Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) ∧
      Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) ∧
      Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) := by
    rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    obtain ⟨h, hh⟩ := HomogeneousSpace.out x x₀
    have himg_comp : ∀ u ∈ ({x} : Set X)ᶜ,
        h '' connectedComponentIn ({x}ᶜ) u = connectedComponentIn ({x₀}ᶜ) (h u) := fun u hu ↦ by
      have hcompl : h '' ({x} : Set X)ᶜ = ({x₀} : Set X)ᶜ := by
        ext z
        simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun ⟨w, hwx, hweq⟩ hzx₀ ↦ hwx (h.injective (hweq.trans (hzx₀.trans hh.symm))),
          fun hzx₀ ↦ ⟨h.symm z, fun hwx ↦ hzx₀ (by rw [← h.apply_symm_apply z, hwx, hh]),
            h.apply_symm_apply z⟩⟩
      apply Subset.antisymm
      · exact (isPreconnected_connectedComponentIn.image h
            h.continuous.continuousOn).subset_connectedComponentIn
          ⟨u, mem_connectedComponentIn hu, rfl⟩
          ((image_mono (connectedComponentIn_subset _ _)).trans hcompl.subset)
      · intro z hz
        have hpre_sub : h ⁻¹' connectedComponentIn ({x₀}ᶜ) (h u) ⊆ ({x} : Set X)ᶜ :=
          fun w hw hwx ↦ connectedComponentIn_subset _ _ hw
            (mem_singleton_iff.2 (by rw [mem_singleton_iff.1 hwx, hh]))
        have hpre_conn : IsPreconnected (h ⁻¹' connectedComponentIn ({x₀}ᶜ) (h u)) :=
          h.isEmbedding.isPreconnected_image.1
            (by rw [image_preimage_eq _ h.surjective]; exact isPreconnected_connectedComponentIn)
        have hhu_mem : h u ∈ ({x₀} : Set X)ᶜ :=
          hcompl ▸ (show h u ∈ h '' ({x} : Set X)ᶜ from ⟨u, hu, rfl⟩)
        have hu_pre : u ∈ h ⁻¹' connectedComponentIn ({x₀}ᶜ) (h u) :=
          mem_connectedComponentIn hhu_mem
        exact ⟨h.symm z, hpre_conn.subset_connectedComponentIn hu_pre hpre_sub (by simpa using hz),
          h.apply_symm_apply z⟩
    have hdisj_img : ∀ {S T : Set X}, Disjoint S T → Disjoint (h '' S) (h '' T) := by
      intro S T hd
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact Set.disjoint_left.1 hd hu (h.injective huv ▸ hv)
    refine hx₀ ⟨h a, h b, h c, fun h1 ↦ ha (h.injective (h1.trans hh.symm)),
      fun h1 ↦ hb (h.injective (h1.trans hh.symm)), fun h1 ↦ hc (h.injective (h1.trans hh.symm)),
      ?_, ?_, ?_⟩
    · rw [← himg_comp a ha, ← himg_comp b hb]; exact hdisj_img hab
    · rw [← himg_comp a ha, ← himg_comp c hc]; exact hdisj_img hac
    · rw [← himg_comp b hb, ← himg_comp c hc]; exact hdisj_img hbc
  obtain ⟨a, ha⟩ := exists_ne x
  have ha' : a ∈ ({x} : Set X)ᶜ := ha
  have hex_b : ∃ b ∈ ({x} : Set X)ᶜ, b ∉ connectedComponentIn ({x}ᶜ) a := by
    by_contra hall
    push Not at hall
    have heq : connectedComponentIn ({x}ᶜ) a = ({x} : Set X)ᶜ :=
      Subset.antisymm (connectedComponentIn_subset _ _) hall
    exact hcut x (heq ▸ isPreconnected_connectedComponentIn)
  obtain ⟨b, hb, hba⟩ := hex_b
  have hab : Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) b) := by
    rcases connectedComponentIn_eq_or_disjoint (S := ({x} : Set X)ᶜ) (x := a) (y := b) with
        heq | hdisj
    · exact (hba (heq ▸ mem_connectedComponentIn hb)).elim
    · exact hdisj
  refine ⟨connectedComponentIn ({x}ᶜ) a, connectedComponentIn ({x}ᶜ) b,
    isClosed_singleton.isOpen_compl.connectedComponentIn,
    isClosed_singleton.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 ha',
    isConnected_connectedComponentIn_iff.2 hb, hab, Subset.antisymm ?_ ?_⟩
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  · intro c hc
    by_cases hca : c ∈ connectedComponentIn ({x}ᶜ) a
    · exact Or.inl hca
    · by_cases hcb : c ∈ connectedComponentIn ({x}ᶜ) b
      · exact Or.inr hcb
      · exfalso
        have hac : Disjoint (connectedComponentIn ({x}ᶜ) a) (connectedComponentIn ({x}ᶜ) c) := by
          rcases connectedComponentIn_eq_or_disjoint (S := ({x} : Set X)ᶜ) (x := a) (y := c) with
              heq | hdisj
          · exact (hca (heq ▸ mem_connectedComponentIn hc)).elim
          · exact hdisj
        have hbc : Disjoint (connectedComponentIn ({x}ᶜ) b) (connectedComponentIn ({x}ᶜ) c) := by
          rcases connectedComponentIn_eq_or_disjoint (S := ({x} : Set X)ᶜ) (x := b) (y := c) with
              heq | hdisj
          · exact (hcb (heq ▸ mem_connectedComponentIn hc)).elim
          · exact hdisj
        exact hnot3 ⟨a, b, c, ha', hb, hc, hab, hac, hbc⟩

/-- Key no-branching lemma: in a connected locally connected arc-connected Hausdorff space without
simple closed curves where every point has at most two complementary components, three points
cannot pairwise lie in each other's connected complements. -/
private theorem not_mutual_branch_of_two_components
    [T2Space X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
    (hnscc : NoSimpleClosedCurve X)
    (htwo : ∀ x : X, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = ({x} : Set X)ᶜ)
    {x₀ x y : X} {S₁ S₂ S₃ : Set X}
    (hS₁c : IsPreconnected S₁) (hx₀₁ : x₀ ∈ S₁) (hy₁ : y ∈ S₁) (hx_not₁ : x ∉ S₁)
    (hS₂c : IsPreconnected S₂) (hx₀₂ : x₀ ∈ S₂) (hx₂ : x ∈ S₂) (hy_not₂ : y ∉ S₂)
    (hS₃c : IsPreconnected S₃) (hx₃ : x ∈ S₃) (hy₃ : y ∈ S₃) (hx₀_not₃ : x₀ ∉ S₃) : False := by
  have hx₀x : x₀ ≠ x := fun h ↦ hx_not₁ (h ▸ hx₀₁)
  have hx₀y : x₀ ≠ y := fun h ↦ hx₀_not₃ (h ▸ hy₃)
  have hxy : x ≠ y := fun h ↦ hy_not₂ (h ▸ hx₂)
  let K : Set X := DendriteTheory.arcHull x₀ y
  have hKcl : IsClosed K := (DendriteTheory.isCompact_arcHull hnscc x₀ y).isClosed
  have hKne : K.Nonempty := ⟨x₀, DendriteTheory.left_mem_arcHull x₀ y⟩
  obtain ⟨p, hpK, hgate⟩ := DendriteTheory.exists_gate hKcl hKne x
  have hKsub₁ : K ⊆ S₁ := DendriteTheory.arcHull_subset hS₁c hx₀₁ hy₁
  have hpx : p ≠ x := fun h ↦ hx_not₁ (h ▸ hKsub₁ hpK)
  -- Helper: if `z ∉ arcHull u v`, `arcHull u v` cannot be covered by two closed sets meeting only
  -- at `z`.
  have hmem_of_gate : ∀ {u v w : X},
      DendriteTheory.arcHull u w ∩ DendriteTheory.arcHull w v = {w} →
      u ≠ w → v ≠ w → w ∈ DendriteTheory.arcHull u v := by
    intro u v w hcap huw hvw
    by_contra hw_not
    have htri : DendriteTheory.arcHull u v ⊆
        DendriteTheory.arcHull u w ∪ DendriteTheory.arcHull w v :=
      DendriteTheory.arcHull_triangle_subset hnscc u w v
    have hcl1 : IsClosed (DendriteTheory.arcHull u w) :=
      (DendriteTheory.isCompact_arcHull hnscc u w).isClosed
    have hcl2 : IsClosed (DendriteTheory.arcHull w v) :=
      (DendriteTheory.isCompact_arcHull hnscc w v).isClosed
    have hcov : DendriteTheory.arcHull u v ⊆
        (DendriteTheory.arcHull u w)ᶜ ∪ (DendriteTheory.arcHull w v)ᶜ := fun z hz ↦ by
      by_cases h1 : z ∈ DendriteTheory.arcHull u w
      · right
        intro h2
        have hzw : z ∈ ({w} : Set X) := by
          rw [← hcap]
          exact ⟨h1, h2⟩
        exact hw_not (mem_singleton_iff.1 hzw ▸ hz)
      · exact Or.inl h1
    have hdisj : DendriteTheory.arcHull u v ∩
        ((DendriteTheory.arcHull u w)ᶜ ∩ (DendriteTheory.arcHull w v)ᶜ) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hz, h1, h2⟩
      rcases htri hz with h | h
      · exact h1 h
      · exact h2 h
    rcases isPreconnected_iff_subset_of_disjoint.1 (DendriteTheory.isPreconnected_arcHull hnscc u v)
        _ _ hcl1.isOpen_compl hcl2.isOpen_compl hcov hdisj with hsub1 | hsub2
    · exact hsub1 (DendriteTheory.left_mem_arcHull u v) (DendriteTheory.left_mem_arcHull u w)
    · exact hsub2 (DendriteTheory.right_mem_arcHull u v) (DendriteTheory.right_mem_arcHull w v)
  have hcap_x₀ : DendriteTheory.arcHull x₀ p ∩ DendriteTheory.arcHull p x = {p} := by
    apply Subset.antisymm
    · intro z ⟨hz1, hz2⟩
      have hzK : z ∈ K := DendriteTheory.arcHull_subset_arcHull hnscc
        (DendriteTheory.left_mem_arcHull x₀ y) hpK hz1
      rw [DendriteTheory.arcHull_comm] at hz2
      exact hgate ▸ ⟨hz2, hzK⟩
    · exact singleton_subset_iff.2
        ⟨DendriteTheory.right_mem_arcHull x₀ p, DendriteTheory.left_mem_arcHull p x⟩
  have hcap_y : DendriteTheory.arcHull x p ∩ DendriteTheory.arcHull p y = {p} := by
    apply Subset.antisymm
    · intro z ⟨hz1, hz2⟩
      have hzK : z ∈ K := DendriteTheory.arcHull_subset_arcHull hnscc
        hpK (DendriteTheory.right_mem_arcHull x₀ y) hz2
      exact hgate ▸ ⟨hz1, hzK⟩
    · exact singleton_subset_iff.2
        ⟨DendriteTheory.right_mem_arcHull x p, DendriteTheory.left_mem_arcHull p y⟩
  have hpx₀ : p ≠ x₀ := by
    intro h
    subst h
    have hx₀_in : p ∈ DendriteTheory.arcHull x y := hmem_of_gate hcap_y hx₀x.symm hx₀y.symm
    exact hx₀_not₃ (DendriteTheory.arcHull_subset hS₃c hx₃ hy₃ hx₀_in)
  have hpy : p ≠ y := by
    intro h
    subst h
    have hy_in : p ∈ DendriteTheory.arcHull x₀ x := hmem_of_gate hcap_x₀ hx₀y hxy
    exact hy_not₂ (DendriteTheory.arcHull_subset hS₂c hx₀₂ hx₂ hy_in)
  have hp_x₀x : p ∈ DendriteTheory.arcHull x₀ x := hmem_of_gate hcap_x₀ hpx₀.symm hpx.symm
  have hp_xy : p ∈ DendriteTheory.arcHull x y := hmem_of_gate hcap_y hpx.symm hpy.symm
  -- Now `x₀`, `x`, `y` cannot share a component of `{p}ᶜ`, contradicting `htwo p`.
  obtain ⟨A, B, _, _, hAc, hBc, _, hAB⟩ := htwo p
  have hx₀_mem : x₀ ∈ A ∪ B := hAB ▸ hpx₀.symm
  have hx_mem : x ∈ A ∪ B := hAB ▸ hpx.symm
  have hy_mem : y ∈ A ∪ B := hAB ▸ hpy.symm
  have hp_notA : p ∉ A := fun hpA ↦ (hAB.subset (Or.inl hpA)) rfl
  have hp_notB : p ∉ B := fun hpB ↦ (hAB.subset (Or.inr hpB)) rfl
  rcases hx₀_mem with hx₀A | hx₀B <;> rcases hx_mem with hxA | hxB <;> rcases hy_mem with hyA | hyB
  · exact hp_notA (DendriteTheory.arcHull_subset hAc.isPreconnected hx₀A hxA hp_x₀x)
  · exact hp_notA (DendriteTheory.arcHull_subset hAc.isPreconnected hx₀A hxA hp_x₀x)
  · exact hp_notA (DendriteTheory.arcHull_subset hAc.isPreconnected hx₀A hyA hpK)
  · exact hp_notB (DendriteTheory.arcHull_subset hBc.isPreconnected hxB hyB hp_xy)
  · exact hp_notA (DendriteTheory.arcHull_subset hAc.isPreconnected hxA hyA hp_xy)
  · exact hp_notB (DendriteTheory.arcHull_subset hBc.isPreconnected hx₀B hyB hpK)
  · exact hp_notB (DendriteTheory.arcHull_subset hBc.isPreconnected hx₀B hxB hp_x₀x)
  · exact hp_notB (DendriteTheory.arcHull_subset hBc.isPreconnected hx₀B hxB hp_x₀x)

/-- Build a `LinearOrder X` with `OrderTopology X` from a consistent orientation `L, R` of the
two open connected complementary components of every point. -/
private theorem linearOrder_orderTopology_of_LR
    [PreconnectedSpace X] [LocallyConnectedSpace X]
    (L R : X → Set X)
    (hLo : ∀ x, IsOpen (L x)) (hRo : ∀ x, IsOpen (R x))
    (hLc : ∀ x, IsConnected (L x)) (hRc : ∀ x, IsConnected (R x))
    (hLR : ∀ x, Disjoint (L x) (R x)) (hLRu : ∀ x, L x ∪ R x = ({x} : Set X)ᶜ)
    (hcomp_eq : ∀ {x a : X} {U V : Set X}, IsOpen U → IsOpen V → IsConnected U → IsConnected V →
      Disjoint U V → U ∪ V = ({x} : Set X)ᶜ → a ∈ U → connectedComponentIn ({x}ᶜ) a = U)
    (hsub_of_conn : ∀ {x : X} {S : Set X}, IsPreconnected S → x ∉ S →
      (∀ u ∈ S, u ∈ L x → S ⊆ L x) ∧ (∀ u ∈ S, u ∈ R x → S ⊆ R x))
    (hmem_iff : ∀ {x y : X}, x ≠ y → (x ∈ L y ↔ y ∈ R x))
    (hL_trans : ∀ {x y z : X}, x ∈ L y → y ∈ L z → x ∈ L z) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  classical
  have hL_irrefl : ∀ x : X, x ∉ L x := fun x hx ↦ (hLRu x).subset (Or.inl hx) rfl
  have hL_asymm : ∀ {x y : X}, x ∈ L y → y ∉ L x := fun {x y} hxy hyx ↦
    hL_irrefl x (hL_trans hxy hyx)
  let o : LinearOrder X :=
    { le := fun x y ↦ x = y ∨ x ∈ L y
      lt := fun x y ↦ x ∈ L y
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ h1 h2 ↦ by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hL_trans h1 h2)
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          rintro (rfl | hba)
          · exact hL_irrefl b hab
          · exact hL_asymm hab hba
        · rintro ⟨rfl | hab, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact hab
      le_antisymm := fun a b h1 h2 ↦ by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact (hL_asymm h1 h2).elim
      le_total := fun a b ↦ by
        by_cases hab : a = b
        · exact Or.inl (Or.inl hab)
        · have hab_mem : a ∈ L b ∪ R b := (hLRu b) ▸ hab
          rcases hab_mem with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr ((hmem_iff (Ne.symm hab)).2 h1))
      toDecidableLE := fun _ _ ↦ Classical.dec _ }
  refine ⟨o, ?_⟩
  let _ : LinearOrder X := o
  have hIio_eq : ∀ a : X, Iio a = L a := fun _ ↦ rfl
  have hIoi_eq : ∀ a : X, Ioi a = R a := fun a ↦ by
    ext x
    change a ∈ L x ↔ x ∈ R a
    by_cases hax : a = x
    · rw [← hax]
      exact ⟨fun h ↦ (hL_irrefl a h).elim, fun h ↦ ((hLRu a).subset (Or.inr h) rfl).elim⟩
    · exact hmem_iff hax
  refine @OrderTopology.mk X _ o.toPreorder ?_
  apply le_antisymm
  · change _ ≤ generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro U ⟨a, rfl | rfl⟩
    · rw [hIoi_eq a]; exact hRo a
    · rw [hIio_eq a]; exact hLo a
  · refine le_of_nhds_le_nhds fun x ↦ ?_
    intro U hU
    rw [_root_.mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVo, hxV⟩ := hU
    obtain ⟨W, ⟨hWo, hxW, hWc⟩, hWV⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (hVo.mem_nhds hxV)
    have hx_clL : x ∈ closure (L x) := by
      by_contra h
      have hcl_sub : closure (L x) ⊆ ({x} : Set X)ᶜ := fun z hz hzx ↦
        h (mem_singleton_iff.1 hzx ▸ hz)
      have hclosed : IsClosed (L x) := by
        rw [← closure_subset_iff_isClosed]
        obtain ⟨a, ha⟩ := (hLc x).nonempty
        have hEq := hcomp_eq (hLo x) (hRo x) (hLc x) (hRc x) (hLR x) (hLRu x) ha
        exact hEq ▸ (hLc x).isPreconnected.closure.subset_connectedComponentIn
          (subset_closure ha) hcl_sub
      have hclopen : IsClopen (L x) := ⟨hclosed, hLo x⟩
      have huniv : L x = univ := hclopen.eq_univ (hLc x).nonempty
      exact hL_irrefl x (huniv ▸ trivial)
    have hx_clR : x ∈ closure (R x) := by
      by_contra h
      have hcl_sub : closure (R x) ⊆ ({x} : Set X)ᶜ := fun z hz hzx ↦
        h (mem_singleton_iff.1 hzx ▸ hz)
      have hclosed : IsClosed (R x) := by
        rw [← closure_subset_iff_isClosed]
        obtain ⟨a, ha⟩ := (hRc x).nonempty
        have hEq := hcomp_eq (hRo x) (hLo x) (hRc x) (hLc x) (hLR x).symm
          (by rw [union_comm, hLRu x]) ha
        exact hEq ▸ (hRc x).isPreconnected.closure.subset_connectedComponentIn
          (subset_closure ha) hcl_sub
      have hclopen : IsClopen (R x) := ⟨hclosed, hRo x⟩
      have huniv : R x = univ := hclopen.eq_univ (hRc x).nonempty
      exact (hLRu x).subset (Or.inr (huniv ▸ trivial)) rfl
    obtain ⟨a, haW, haL⟩ := mem_closure_iff.1 hx_clL W hWo hxW
    obtain ⟨b, hbW, hbR⟩ := mem_closure_iff.1 hx_clR W hWo hxW
    have hIoo_sub : Ioo a b ⊆ W := fun z ⟨haz, hzb⟩ ↦ by
      by_contra hzW
      have haz' : a ∈ L z := haz
      have hbz' : b ∈ R z := (hIoi_eq z) ▸ hzb
      have hW_sub : W ⊆ L z := (hsub_of_conn hWc.isPreconnected hzW).1 a haW haz'
      exact Set.disjoint_left.1 (hLR z) (hW_sub hbW) hbz'
    let τ_ord : TopologicalSpace X := generateFrom { s : Set X | ∃ c : X, s = Ioi c ∨ s = Iio c }
    have hIoo_open : IsOpen[τ_ord] (Ioo a b) := by
      rw [← Ioi_inter_Iio]
      exact (@IsOpen.inter X τ_ord _ _
        (isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩)
        (isOpen_generateFrom_of_mem ⟨b, Or.inr rfl⟩))
    have hx_Ioo : x ∈ Ioo a b := by
      refine ⟨?_, ?_⟩
      · change a ∈ L x; exact haL
      · change x ∈ L b
        exact (hmem_iff fun h ↦ (hLRu x).subset (Or.inr (h ▸ hbR)) rfl).2 hbR
    have hIoo_nhds : Ioo a b ∈ @nhds X τ_ord x := @IsOpen.mem_nhds X τ_ord _ _ hIoo_open hx_Ioo
    exact Filter.mem_of_superset hIoo_nhds (hIoo_sub.trans (hWV.trans hVU))

/-- Every nontrivial connected locally connected homogeneous Polish space with a cut point is
linearly orderable. -/
theorem connected_locallyConnected_homogeneous_polish_of_cutPoint_linearlyOrderable
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X] [Nontrivial X]
    (hcut_one : ∃ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  have _ : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected
  have _ : PathPreconnectedSpace X :=
    pathPreconnectedSpace_iff_preconnectedSpace.2 inferInstance
  have _ : ArcConnectedSpace X := arcConnectedSpace_of_t2_pathPreconnected
  obtain ⟨hcut, htwo⟩ := exists_exact_two_components_of_cutPoint hcut_one
  have hnscc : NoSimpleClosedCurve X := noSimpleClosedCurve_of_forall_cutPoint hcut
  -- Choose a basepoint `x₀` and its two components `L₀, R₀`.
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨L₀, R₀, hL₀o, hR₀o, hL₀c, hR₀c, hL₀R₀, hL₀R₀u⟩ := htwo x₀
  -- For each `x`, orient the two components of `{x}ᶜ` as `L x` and `R x`.
  have horient : ∀ x : X, ∃ L R : Set X,
      IsOpen L ∧ IsOpen R ∧ IsConnected L ∧ IsConnected R ∧
      Disjoint L R ∧ L ∪ R = ({x} : Set X)ᶜ ∧
      (x = x₀ → L = L₀ ∧ R = R₀) ∧
      (x ∈ L₀ → x₀ ∈ R) ∧ (x ∈ R₀ → x₀ ∈ L) := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      exact ⟨L₀, R₀, hL₀o, hR₀o, hL₀c, hR₀c, hL₀R₀, hL₀R₀u, fun _ ↦ ⟨rfl, rfl⟩,
        fun h ↦ ((hL₀R₀u.subset (Or.inl h)) rfl).elim,
        fun h ↦ ((hL₀R₀u.subset (Or.inr h)) rfl).elim⟩
    · obtain ⟨A, B, hAo, hBo, hAc, hBc, hAB, hABu⟩ := htwo x
      have hx₀_mem : x₀ ∈ A ∪ B := hABu ▸ Ne.symm hx
      have hx_mem : x ∈ L₀ ∪ R₀ := hL₀R₀u ▸ hx
      rcases hx_mem with hxL | hxR
      · rcases hx₀_mem with hx₀A | hx₀B
        · exact ⟨B, A, hBo, hAo, hBc, hAc, hAB.symm, by rw [union_comm, hABu],
            fun h ↦ (hx h).elim, fun _ ↦ hx₀A,
            fun h ↦ (Set.disjoint_left.1 hL₀R₀ hxL h).elim⟩
        · exact ⟨A, B, hAo, hBo, hAc, hBc, hAB, hABu,
            fun h ↦ (hx h).elim, fun _ ↦ hx₀B,
            fun h ↦ (Set.disjoint_left.1 hL₀R₀ hxL h).elim⟩
      · rcases hx₀_mem with hx₀A | hx₀B
        · exact ⟨A, B, hAo, hBo, hAc, hBc, hAB, hABu,
            fun h ↦ (hx h).elim,
            fun h ↦ (Set.disjoint_left.1 hL₀R₀ h hxR).elim, fun _ ↦ hx₀A⟩
        · exact ⟨B, A, hBo, hAo, hBc, hAc, hAB.symm, by rw [union_comm, hABu],
            fun h ↦ (hx h).elim,
            fun h ↦ (Set.disjoint_left.1 hL₀R₀ h hxR).elim, fun _ ↦ hx₀B⟩
  choose L R hLo hRo hLc hRc hLR hLRu hLR0 hL_right hR_left using horient
  have hcomp_eq : ∀ {x a : X} {U V : Set X}, IsOpen U → IsOpen V → IsConnected U → IsConnected V →
      Disjoint U V → U ∪ V = ({x} : Set X)ᶜ → a ∈ U → connectedComponentIn ({x}ᶜ) a = U := by
    intro x a U V hUo hVo hUc _ hUV hUVu haU
    apply Subset.antisymm
    · have hcov : connectedComponentIn ({x}ᶜ) a ⊆ U ∪ V :=
        (connectedComponentIn_subset _ _).trans hUVu.symm.subset
      have hdisj : connectedComponentIn ({x}ᶜ) a ∩ (U ∩ V) = ∅ := by
        rw [Set.disjoint_iff_inter_eq_empty.1 hUV, inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn
          U V hUo hVo hcov hdisj with hsubU | hsubV
      · exact hsubU
      · exact (Set.disjoint_left.1 hUV haU
          (hsubV (mem_connectedComponentIn (hUVu.subset (Or.inl haU))))).elim
    · exact hUc.isPreconnected.subset_connectedComponentIn haU (subset_union_left.trans hUVu.subset)
  have hins_L : ∀ x : X, IsPreconnected (insert x (L x)) := fun x ↦ by
    obtain ⟨a, ha⟩ := (hLc x).nonempty
    have ha_compl : a ∈ ({x} : Set X)ᶜ := (hLRu x).subset (Or.inl ha)
    have hEq := hcomp_eq (hLo x) (hRo x) (hLc x) (hRc x) (hLR x) (hLRu x) ha
    exact hEq ▸ isPreconnected_insert_component_compl ha_compl
  have hins_R : ∀ x : X, IsPreconnected (insert x (R x)) := fun x ↦ by
    obtain ⟨a, ha⟩ := (hRc x).nonempty
    have ha_compl : a ∈ ({x} : Set X)ᶜ := (hLRu x).subset (Or.inr ha)
    have hEq := hcomp_eq (hRo x) (hLo x) (hRc x) (hLc x) (hLR x).symm
      (by rw [union_comm, hLRu x]) ha
    exact hEq ▸ isPreconnected_insert_component_compl ha_compl
  have hsub_of_conn : ∀ {x : X} {S : Set X}, IsPreconnected S → x ∉ S →
      (∀ u ∈ S, u ∈ L x → S ⊆ L x) ∧ (∀ u ∈ S, u ∈ R x → S ⊆ R x) := fun {x S} hSc hxS ↦ by
    have hSsub : S ⊆ ({x} : Set X)ᶜ := fun z hz hzx ↦ hxS (mem_singleton_iff.1 hzx ▸ hz)
    refine ⟨fun u huS huL ↦ ?_, fun u huS huR ↦ ?_⟩
    · have hEq := hcomp_eq (hLo x) (hRo x) (hLc x) (hRc x) (hLR x) (hLRu x) huL
      exact hEq ▸ hSc.subset_connectedComponentIn huS hSsub
    · have hEq := hcomp_eq (hRo x) (hLo x) (hRc x) (hLc x) (hLR x).symm
        (by rw [union_comm, hLRu x]) huR
      exact hEq ▸ hSc.subset_connectedComponentIn huS hSsub
  have hmem_iff : ∀ {x y : X}, x ≠ y → (x ∈ L y ↔ y ∈ R x) := by
    intro x y hxy
    by_cases hx : x = x₀
    · rw [hx, (hLR0 x₀ rfl).2]
      have hy_mem : y ∈ L₀ ∪ R₀ := hL₀R₀u ▸ (hx ▸ hxy).symm
      rcases hy_mem with hyL | hyR
      · constructor
        · intro hx₀L
          exact (Set.disjoint_left.1 (hLR y) hx₀L (hL_right y hyL)).elim
        · intro hyR
          exact (Set.disjoint_left.1 hL₀R₀ hyL hyR).elim
      · exact ⟨fun _ ↦ hyR, fun _ ↦ hR_left y hyR⟩
    · by_cases hy : y = x₀
      · rw [hy, (hLR0 x₀ rfl).1]
        have hx_mem : x ∈ L₀ ∪ R₀ := hL₀R₀u ▸ hx
        rcases hx_mem with hxL | hxR
        · exact ⟨fun _ ↦ hL_right x hxL, fun _ ↦ hxL⟩
        · constructor
          · intro hxL
            exact (Set.disjoint_left.1 hL₀R₀ hxL hxR).elim
          · intro hx₀R
            exact (Set.disjoint_left.1 (hLR x) (hR_left x hxR) hx₀R).elim
      · have hx_mem : x ∈ L₀ ∪ R₀ := hL₀R₀u ▸ hx
        have hy_mem : y ∈ L₀ ∪ R₀ := hL₀R₀u ▸ hy
        rcases hx_mem with hxL | hxR <;> rcases hy_mem with hyL | hyR
        · -- Both `x, y ∈ L₀`.
          have hx_in : x ∈ L y ∪ R y := (hLRu y) ▸ hxy
          have hy_in : y ∈ L x ∪ R x := (hLRu x) ▸ hxy.symm
          have hnot_RR : ¬(x ∈ R y ∧ y ∈ R x) := fun ⟨hxyR, hyxR⟩ ↦
            not_mutual_branch_of_two_components hnscc htwo
              (hRc x).isPreconnected (hL_right x hxL) hyxR (fun h ↦ (hLRu x).subset (Or.inr h) rfl)
              (hRc y).isPreconnected (hL_right y hyL) hxyR (fun h ↦ (hLRu y).subset (Or.inr h) rfl)
              hL₀c.isPreconnected hxL hyL (fun h ↦ (hL₀R₀u.subset (Or.inl h)) rfl)
          have hnot_LL : ¬(x ∈ L y ∧ y ∈ L x) := fun ⟨hxyL, hyxL⟩ ↦ by
            have hy_notR : y ∉ insert x (R x) := fun h ↦ by
              rcases h with rfl | hyR
              · exact hxy rfl
              · exact Set.disjoint_left.1 (hLR x) hyxL hyR
            have hsub : insert x (R x) ⊆ R y :=
              (hsub_of_conn (hins_R x) hy_notR).2 x₀ (Or.inr (hL_right x hxL)) (hL_right y hyL)
            exact Set.disjoint_left.1 (hLR y) hxyL (hsub (mem_insert x _))
          rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
          · exact (hnot_LL ⟨h1, h2⟩).elim
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · exact ⟨fun h ↦ (Set.disjoint_left.1 (hLR y) h h1).elim,
              fun h ↦ (Set.disjoint_left.1 (hLR x) h2 h).elim⟩
          · exact (hnot_RR ⟨h1, h2⟩).elim
        · -- `x ∈ L₀`, `y ∈ R₀`: both `x ∈ L y` and `y ∈ R x` hold.
          have hy_not : y ∉ insert x₀ L₀ := fun h ↦ by
            rcases h with rfl | hyL
            · exact hy rfl
            · exact Set.disjoint_left.1 hL₀R₀ hyL hyR
          have h1 : x ∈ L y := (hsub_of_conn ((hLR0 x₀ rfl).1 ▸ hins_L x₀) hy_not).1
            x₀ (mem_insert _ _) (hR_left y hyR) (Or.inr hxL)
          have hx_not : x ∉ insert x₀ R₀ := fun h ↦ by
            rcases h with rfl | hxR
            · exact hx rfl
            · exact Set.disjoint_left.1 hL₀R₀ hxL hxR
          have h2 : y ∈ R x := (hsub_of_conn ((hLR0 x₀ rfl).2 ▸ hins_R x₀) hx_not).2
            x₀ (mem_insert _ _) (hL_right x hxL) (Or.inr hyR)
          exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · -- `x ∈ R₀`, `y ∈ L₀`: neither `x ∈ L y` nor `y ∈ R x` holds.
          have hx_not : x ∉ insert x₀ L₀ := fun h ↦ by
            rcases h with rfl | hxL
            · exact hx rfl
            · exact Set.disjoint_left.1 hL₀R₀ hxL hxR
          have h1 : y ∈ L x := (hsub_of_conn ((hLR0 x₀ rfl).1 ▸ hins_L x₀) hx_not).1
            x₀ (mem_insert _ _) (hR_left x hxR) (Or.inr hyL)
          have hy_not : y ∉ insert x₀ R₀ := fun h ↦ by
            rcases h with rfl | hyR
            · exact hy rfl
            · exact Set.disjoint_left.1 hL₀R₀ hyL hyR
          have h2 : x ∈ R y := (hsub_of_conn ((hLR0 x₀ rfl).2 ▸ hins_R x₀) hy_not).2
            x₀ (mem_insert _ _) (hL_right y hyL) (Or.inr hxR)
          exact ⟨fun h ↦ (Set.disjoint_left.1 (hLR y) h h2).elim,
            fun h ↦ (Set.disjoint_left.1 (hLR x) h1 h).elim⟩
        · -- Both `x, y ∈ R₀`.
          have hx_in : x ∈ L y ∪ R y := (hLRu y) ▸ hxy
          have hy_in : y ∈ L x ∪ R x := (hLRu x) ▸ hxy.symm
          have hnot_LL : ¬(x ∈ L y ∧ y ∈ L x) := fun ⟨hxyL, hyxL⟩ ↦
            not_mutual_branch_of_two_components hnscc htwo
              (hLc x).isPreconnected (hR_left x hxR) hyxL (fun h ↦ (hLRu x).subset (Or.inl h) rfl)
              (hLc y).isPreconnected (hR_left y hyR) hxyL (fun h ↦ (hLRu y).subset (Or.inl h) rfl)
              hR₀c.isPreconnected hxR hyR (fun h ↦ (hL₀R₀u.subset (Or.inr h)) rfl)
          have hnot_RR : ¬(x ∈ R y ∧ y ∈ R x) := fun ⟨hxyR, hyxR⟩ ↦ by
            have hy_notL : y ∉ insert x (L x) := fun h ↦ by
              rcases h with rfl | hyL
              · exact hxy rfl
              · exact Set.disjoint_left.1 (hLR x) hyL hyxR
            have hsub : insert x (L x) ⊆ L y :=
              (hsub_of_conn (hins_L x) hy_notL).1 x₀ (Or.inr (hR_left x hxR)) (hR_left y hyR)
            exact Set.disjoint_left.1 (hLR y) (hsub (mem_insert x _)) hxyR
          rcases hx_in with h1 | h1 <;> rcases hy_in with h2 | h2
          · exact (hnot_LL ⟨h1, h2⟩).elim
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · exact ⟨fun h ↦ (Set.disjoint_left.1 (hLR y) h h1).elim,
              fun h ↦ (Set.disjoint_left.1 (hLR x) h2 h).elim⟩
          · exact (hnot_RR ⟨h1, h2⟩).elim
  -- Transitivity and antisymmetry of `L`.
  have hL_irrefl : ∀ x : X, x ∉ L x := fun x hx ↦ (hLRu x).subset (Or.inl hx) rfl
  have hL_trans : ∀ {x y z : X}, x ∈ L y → y ∈ L z → x ∈ L z := by
    intro x y z hxy hyz
    have hyz_ne : y ≠ z := fun h ↦ hL_irrefl z (h ▸ hyz)
    have hzyR : z ∈ R y := (hmem_iff hyz_ne).1 hyz
    have hz_not : z ∉ insert y (L y) := fun h ↦ by
      rcases h with rfl | hzL
      · exact hyz_ne rfl
      · exact Set.disjoint_left.1 (hLR y) hzL hzyR
    exact (hsub_of_conn (hins_L y) hz_not).1 y (mem_insert _ _) hyz (Or.inr hxy)
  exact linearOrder_orderTopology_of_LR L R hLo hRo hLc hRc hLR hLRu hcomp_eq hsub_of_conn
    hmem_iff hL_trans

/-- Every connected locally connected homogeneous Polish space with a cut point is bihomogeneous. -/
theorem connected_locallyConnected_homogeneous_polish_of_cutPoint_bihomogeneous
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [HomogeneousSpace X]
    (hcut_one : ∃ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)) :
    BihomogeneousSpace X := by
  by_cases hsub : Subsingleton X
  · exact bihomogeneous_of_subsingleton
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
  have hlo := connected_locallyConnected_homogeneous_polish_of_cutPoint_linearlyOrderable hcut_one
  have _ : EmbeddableInRealLine X := connected_linearlyOrderable_separable_embeddableInRealLine hlo
  have hnot_td : ¬TotallyDisconnectedSpace X := fun htd ↦ by
    have hsub' : (univ : Set X).Subsingleton :=
      htd.isTotallyDisconnected_univ univ (subset_refl _) isPreconnected_univ
    exact hsub ⟨fun a b ↦ hsub' trivial trivial⟩
  have _ : AdmitsTopologicalGroupStructure X :=
    admitsTopologicalGroupStructure_of_embeddableInRealLine_homogeneous hnot_td
  exact admitsTopologicalGroupStructure_bihomogeneous

end CutPointOrder

/-! ### Section 6: Ungar's bihomogeneity theorem -/

section UngarBihomogeneous

variable {X : Type u} [TopologicalSpace X]

/-- The off-diagonal subspace `{(a, b) ∈ X × X | a ≠ b}`. -/
private abbrev OffDiag (X : Type u) : Type u := { p : X × X // p.1 ≠ p.2 }

/-- Diagonal action of a homeomorphism of `X` on `OffDiag X`. -/
private def offDiagMap (h : X ≃ₜ X) : OffDiag X ≃ₜ OffDiag X where
  toFun p := ⟨(h p.val.1, h p.val.2), h.injective.ne p.property⟩
  invFun p := ⟨(h.symm p.val.1, h.symm p.val.2), h.symm.injective.ne p.property⟩
  left_inv _ := Subtype.ext (Prod.ext (h.symm_apply_apply _) (h.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext (h.apply_symm_apply _) (h.apply_symm_apply _))
  continuous_toFun :=
    ((h.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (h.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((h.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (h.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- If a connected nontrivial `T₁` space has no cut points, then its off-diagonal `X² \ Δ` is
connected. -/
private theorem preconnectedSpace_offDiag_of_no_cutPoint
    [PreconnectedSpace X] [T1Space X] [Nontrivial X]
    (hno : ∀ p : X, IsPreconnected (({p} : Set X)ᶜ)) :
    PreconnectedSpace (OffDiag X) := by
  -- A connected nontrivial `T₁` space has at least three points (hence for any `a, c` there is
  -- `e ∉ {a, c}`).
  have hthird : ∀ a c : X, ∃ e : X, e ≠ a ∧ e ≠ c := by
    intro a c
    by_contra hnone
    push Not at hnone
    have hfin : ∀ z : X, z = a ∨ z = c := fun z ↦ by
      by_cases hza : z = a
      · exact Or.inl hza
      · exact Or.inr (hnone z hza)
    obtain ⟨b, hba⟩ := exists_ne a
    have hbc : b = c := (hfin b).resolve_left hba
    subst hbc
    have ha_open : IsOpen ({a} : Set X) := by
      have heq : ({a} : Set X) = ({b} : Set X)ᶜ := by
        ext z
        simp only [mem_singleton_iff, mem_compl_iff]
        constructor
        · rintro rfl; exact Ne.symm hba
        · intro hzb; exact (hfin z).resolve_right hzb
      rw [heq]
      exact isClosed_singleton.isOpen_compl
    have _ : HasIsolatedPoint X := ⟨⟨a, ha_open⟩⟩
    exact not_subsingleton X connected_t1_hasIsolatedPoint_subsingleton
  -- Horizontal and vertical punctured slices in `OffDiag X` are preconnected.
  have hhoriz : ∀ a : X, IsPreconnected { p : OffDiag X | p.val.1 = a } := by
    intro a
    let f : (({a} : Set X)ᶜ : Set X) → OffDiag X := fun z ↦ ⟨(a, z.val), Ne.symm z.property⟩
    have hf_cont : Continuous f :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hrange : range f = { p : OffDiag X | p.val.1 = a } := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [mem_range, mem_ofPred_eq, f]
      constructor
      · rintro ⟨z, hz⟩
        exact (congrArg (fun p : OffDiag X ↦ p.val.1) hz).symm
      · intro hu
        subst hu
        exact ⟨⟨v, Ne.symm huv⟩, Subtype.ext rfl⟩
    rw [← hrange]
    have _ : PreconnectedSpace (({a} : Set X)ᶜ : Set X) :=
      isPreconnected_iff_preconnectedSpace.1 (hno a)
    simpa [image_univ] using (isPreconnected_univ (α := (({a} : Set X)ᶜ : Set X))).image
      f hf_cont.continuousOn
  have hvert : ∀ b : X, IsPreconnected { p : OffDiag X | p.val.2 = b } := by
    intro b
    let f : (({b} : Set X)ᶜ : Set X) → OffDiag X := fun z ↦ ⟨(z.val, b), z.property⟩
    have hf_cont : Continuous f :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have hrange : range f = { p : OffDiag X | p.val.2 = b } := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [mem_range, mem_ofPred_eq, f]
      constructor
      · rintro ⟨z, hz⟩
        exact (congrArg (fun p : OffDiag X ↦ p.val.2) hz).symm
      · intro hv
        subst hv
        exact ⟨⟨u, huv⟩, Subtype.ext rfl⟩
    rw [← hrange]
    have _ : PreconnectedSpace (({b} : Set X)ᶜ : Set X) :=
      isPreconnected_iff_preconnectedSpace.1 (hno b)
    simpa [image_univ] using (isPreconnected_univ (α := (({b} : Set X)ᶜ : Set X))).image
      f hf_cont.continuousOn
  rw [preconnectedSpace_iff_univ]
  refine isPreconnected_of_forall_pair fun p _ q _ ↦ ?_
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  by_cases hda : d = a
  · obtain ⟨e, hea, hec⟩ := hthird a c
    let S₁ : Set (OffDiag X) := { p : OffDiag X | p.val.1 = a }
    let S₂ : Set (OffDiag X) := { p : OffDiag X | p.val.2 = e }
    let S₃ : Set (OffDiag X) := { p : OffDiag X | p.val.1 = c }
    have h12 : IsPreconnected (S₁ ∪ S₂) :=
      (hhoriz a).union ⟨(a, e), hea.symm⟩ rfl rfl (hvert e)
    have h123 : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) :=
      h12.union ⟨(c, e), hec.symm⟩ (Or.inr rfl) rfl (hhoriz c)
    exact ⟨(S₁ ∪ S₂) ∪ S₃, subset_univ _, Or.inl (Or.inl rfl), Or.inr rfl, h123⟩
  · let S₁ : Set (OffDiag X) := { p : OffDiag X | p.val.1 = a }
    let S₂ : Set (OffDiag X) := { p : OffDiag X | p.val.2 = d }
    have h12 : IsPreconnected (S₁ ∪ S₂) :=
      (hhoriz a).union ⟨(a, d), Ne.symm hda⟩ rfl rfl (hvert d)
    exact ⟨S₁ ∪ S₂, subset_univ _, Or.inl rfl, Or.inr rfl, h12⟩

/-- Kuratowski–Ulam for homeomorphism-invariant meager subsets of `OffDiag X`: if `E ⊆ OffDiag X`
is invariant under `offDiagMap h` for all `h : X ≃ₜ X` and is meager in `OffDiag X`, then every
horizontal and vertical slice of `E` is meager in `X`. -/
private theorem kuratowski_ulam_slice_meager
    [PreconnectedSpace X] [T2Space X] [SecondCountableTopology X] [BaireSpace X]
    [HomogeneousSpace X] [Nontrivial X]
    {E : Set (OffDiag X)}
    (hE_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ E ↔ p ∈ E)
    (hE_meager : ∃ F : ℕ → Set (OffDiag X),
      (∀ k, interior (closure (F k)) = ∅) ∧ E ⊆ ⋃ k, F k) :
    ∀ x : X,
      (∃ N : ℕ → Set X, (∀ k, interior (closure (N k)) = ∅) ∧
        { z : X | ∃ h : x ≠ z, (⟨(x, z), h⟩ : OffDiag X) ∈ E } ⊆ ⋃ k, N k) ∧
      (∃ N : ℕ → Set X, (∀ k, interior (closure (N k)) = ∅) ∧
        { z : X | ∃ h : z ≠ x, (⟨(z, x), h⟩ : OffDiag X) ∈ E } ⊆ ⋃ k, N k) := by
  have hno_iso : ∀ x : X, ¬IsOpen ({x} : Set X) := fun x hopen ↦ by
    have _ : HasIsolatedPoint X := ⟨⟨x, hopen⟩⟩
    exact not_subsingleton X connected_t1_hasIsolatedPoint_subsingleton
  -- Prove the right-slice half for any invariant meager `E'`; apply it to `E` and `swap E`.
  have hright : ∀ {E' : Set (OffDiag X)},
      (∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ E' ↔ p ∈ E') →
      (∃ F : ℕ → Set (OffDiag X), (∀ k, interior (closure (F k)) = ∅) ∧ E' ⊆ ⋃ k, F k) →
      ∀ x : X, ∃ N : ℕ → Set X, (∀ k, interior (closure (N k)) = ∅) ∧
        { z : X | ∃ h : x ≠ z, (⟨(x, z), h⟩ : OffDiag X) ∈ E' } ⊆ ⋃ k, N k := by
    intro E' hE'_inv ⟨F, hFnd, hFcov⟩
    let C : ℕ → Set (OffDiag X) := fun k ↦ closure (F k)
    have hCc : ∀ k, IsClosed (C k) := fun _ ↦ isClosed_closure
    have hCnd : ∀ k, interior (C k) = ∅ := hFnd
    obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
    let ℬne : Set (Set X) := { B ∈ ℬ | B.Nonempty }
    have hℬne_c : ℬne.Countable := hℬc.mono (sep_subset ℬ _)
    obtain ⟨x_init⟩ := (inferInstance : Nonempty X)
    have hℬne_ne : ℬne.Nonempty := by
      obtain ⟨B, hB, hxB, _⟩ := hℬb.isOpen_iff.1 isOpen_univ x_init trivial
      exact ⟨B, hB, x_init, hxB⟩
    obtain ⟨Bseq, hBseq_range⟩ := hℬne_c.exists_eq_range hℬne_ne
    have hBseq_o : ∀ m, IsOpen (Bseq m) := fun m ↦
      hℬb.isOpen (hBseq_range ▸ mem_range_self m : Bseq m ∈ ℬne).1
    have hBseq_ne : ∀ m, (Bseq m).Nonempty := fun m ↦
      (hBseq_range ▸ mem_range_self m : Bseq m ∈ ℬne).2
    let S (k m : ℕ) : Set X :=
      { x : X | ∀ b ∈ Bseq m, ∀ h : x ≠ b, (⟨(x, b), h⟩ : OffDiag X) ∈ C k }
    have hS_closed : ∀ k m, IsClosed (S k m) := by
      intro k m
      rw [← closure_subset_iff_isClosed]
      intro x hxcl b hbB hxb
      rw [← (hCc k).closure_eq, _root_.mem_closure_iff]
      intro W hWo hxbW
      obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.1 hWo
      have hpre : (fun u : X ↦ (u, b)) ⁻¹' W' ∈ 𝓝 x :=
        (hW'o.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxbW
      have hnhds : ((fun u : X ↦ (u, b)) ⁻¹' W') ∩ ({b} : Set X)ᶜ ∈ 𝓝 x :=
        Filter.inter_mem hpre (isClosed_singleton.isOpen_compl.mem_nhds hxb)
      obtain ⟨U, hUsub, hUo, hxU⟩ := _root_.mem_nhds_iff.1 hnhds
      obtain ⟨x', hx'U, hx'S⟩ := mem_closure_iff.1 hxcl U hUo hxU
      have hx'b : x' ≠ b := (hUsub hx'U).2
      exact ⟨⟨(x', b), hx'b⟩, (hUsub hx'U).1, hx'S b hbB hx'b⟩
    have hS_nd : ∀ k m, interior (S k m) = ∅ := by
      intro k m
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨b₀, hb₀⟩ := hBseq_ne m
      have hex_b : ∃ b ∈ Bseq m, b ≠ a := by
        by_cases hba : b₀ = a
        · by_contra hall
          push Not at hall
          have heq : Bseq m = {a} := Subset.antisymm (fun z hz ↦ hall z hz)
            (singleton_subset_iff.2 (hba ▸ hb₀))
          exact hno_iso a (heq ▸ hBseq_o m)
        · exact ⟨b₀, hb₀, hba⟩
      obtain ⟨b, hbB, hba⟩ := hex_b
      obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hba.symm
      let U' : Set X := U ∩ interior (S k m)
      let V' : Set X := V ∩ Bseq m
      let W : Set (OffDiag X) := Subtype.val ⁻¹' (U' ×ˢ V')
      have hWo : IsOpen W :=
        ((hUo.inter isOpen_interior).prod (hVo.inter (hBseq_o m))).preimage continuous_subtype_val
      have hWsub : W ⊆ C k := by
        rintro ⟨⟨u, v⟩, huv⟩ ⟨⟨_, huS⟩, ⟨_, hvB⟩⟩
        exact interior_subset huS v hvB huv
      have habW : (⟨(a, b), hba.symm⟩ : OffDiag X) ∈ W := ⟨⟨haU, ha⟩, ⟨hbV, hbB⟩⟩
      have hab_int : (⟨(a, b), hba.symm⟩ : OffDiag X) ∈ interior (C k) :=
        interior_maximal hWsub hWo habW
      rw [hCnd k] at hab_int
      exact hab_int
    have hdense : Dense (⋂ p : ℕ × ℕ, (S p.1 p.2)ᶜ) :=
      dense_iInter_of_isOpen (fun p ↦ (hS_closed p.1 p.2).isOpen_compl) fun p ↦ by
        rw [← interior_eq_empty_iff_dense_compl]
        exact hS_nd p.1 p.2
    obtain ⟨x₀, hx₀⟩ := hdense.nonempty_iff.2 inferInstance
    have hx₀_slice : ∀ k : ℕ,
        let N₀ : Set X := insert x₀ { z : X | ∃ h : x₀ ≠ z, (⟨(x₀, z), h⟩ : OffDiag X) ∈ C k }
        IsClosed N₀ ∧ interior N₀ = ∅ := by
      intro k N₀
      have hclosed : IsClosed N₀ := by
        rw [← closure_subset_iff_isClosed]
        intro z hzcl
        by_cases hzx₀ : z = x₀
        · exact Or.inl hzx₀
        · right
          refine ⟨Ne.symm hzx₀, ?_⟩
          rw [← (hCc k).closure_eq, _root_.mem_closure_iff]
          intro W hWo hmemW
          obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.1 hWo
          have hnhds : ((fun v : X ↦ (x₀, v)) ⁻¹' W') ∩ ({x₀} : Set X)ᶜ ∈ 𝓝 z :=
            Filter.inter_mem
              ((hW'o.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmemW)
              (isClosed_singleton.isOpen_compl.mem_nhds hzx₀)
          obtain ⟨U, hUsub, hUo, hzU⟩ := _root_.mem_nhds_iff.1 hnhds
          obtain ⟨z', hz'U, hz'N⟩ := mem_closure_iff.1 hzcl U hUo hzU
          rcases hz'N with rfl | ⟨h', hz'C⟩
          · exact ((hUsub hz'U).2 rfl).elim
          · exact ⟨⟨(x₀, z'), h'⟩, (hUsub hz'U).1, hz'C⟩
      refine ⟨hclosed, ?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨B, hBℬ, hzB, hBsub⟩ := hℬb.isOpen_iff.1 isOpen_interior z hz
      have hBne : B ∈ ℬne := ⟨hBℬ, z, hzB⟩
      rw [hBseq_range] at hBne
      obtain ⟨m, rfl⟩ := hBne
      have hx₀S : x₀ ∈ S k m := fun b hbB hx₀b ↦ by
        rcases interior_subset (hBsub hbB) with rfl | ⟨_, hbC⟩
        · exact (hx₀b rfl).elim
        · exact hbC
      exact mem_iInter.1 hx₀ (k, m) hx₀S
    intro x
    obtain ⟨h, hh⟩ := HomogeneousSpace.out x₀ x
    refine ⟨fun k ↦ h '' insert x₀ { z : X | ∃ h' : x₀ ≠ z, (⟨(x₀, z), h'⟩ : OffDiag X) ∈ C k },
      fun k ↦ ?_, ?_⟩
    · rw [(h.isClosed_image.2 (hx₀_slice k).1).closure_eq, ← h.image_interior, (hx₀_slice k).2,
        image_empty]
    · rintro z ⟨hxz, hzE⟩
      have hpre_ne : x₀ ≠ h.symm z := fun heq ↦ hxz (by rw [← hh, heq, h.apply_symm_apply])
      have hpre_E : (⟨(x₀, h.symm z), hpre_ne⟩ : OffDiag X) ∈ E' := by
        have h1 : offDiagMap h ⟨(x₀, h.symm z), hpre_ne⟩ = ⟨(x, z), hxz⟩ :=
          Subtype.ext (Prod.ext hh (h.apply_symm_apply z))
        exact (hE'_inv h _).1 (h1.symm ▸ hzE)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hFcov hpre_E)
      exact mem_iUnion.2 ⟨k, h.symm z, Or.inr ⟨hpre_ne, subset_closure hk⟩, h.apply_symm_apply z⟩
  -- Swap coordinates to handle `E_left`.
  let swapMap : OffDiag X ≃ₜ OffDiag X :=
    { toFun := fun p ↦ ⟨(p.val.2, p.val.1), p.property.symm⟩
      invFun := fun p ↦ ⟨(p.val.2, p.val.1), p.property.symm⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      continuous_toFun :=
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _ }
  have hswap_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X),
      offDiagMap h p ∈ swapMap '' E ↔ p ∈ swapMap '' E := by
    intro h p
    constructor
    · rintro ⟨q, hqE, hqp⟩
      refine ⟨offDiagMap h.symm q, (hE_inv h.symm q).2 hqE, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (fun r : OffDiag X ↦ r.val.1) hqp
      have h2 := congrArg (fun r : OffDiag X ↦ r.val.2) hqp
      change q.val.2 = h p.val.1 at h1
      change q.val.1 = h p.val.2 at h2
      exact Prod.ext (by change h.symm q.val.2 = p.val.1; rw [h1, h.symm_apply_apply])
        (by change h.symm q.val.1 = p.val.2; rw [h2, h.symm_apply_apply])
    · rintro ⟨q, hqE, rfl⟩
      refine ⟨offDiagMap h q, (hE_inv h q).2 hqE, Subtype.ext (Prod.ext rfl rfl)⟩
  have hswap_meager : ∃ F : ℕ → Set (OffDiag X),
      (∀ k, interior (closure (F k)) = ∅) ∧ swapMap '' E ⊆ ⋃ k, F k := by
    obtain ⟨F, hFnd, hFcov⟩ := hE_meager
    refine ⟨fun k ↦ swapMap '' F k, fun k ↦ ?_, ?_⟩
    · rw [← swapMap.image_closure, ← swapMap.image_interior, hFnd k, image_empty]
    · rintro _ ⟨p, hpE, rfl⟩
      obtain ⟨k, hpk⟩ := mem_iUnion.1 (hFcov hpE)
      exact mem_iUnion.2 ⟨k, p, hpk, rfl⟩
  intro x
  refine ⟨hright hE_inv hE_meager x, ?_⟩
  obtain ⟨N, hNnd, hNcov⟩ := hright hswap_inv hswap_meager x
  refine ⟨N, hNnd, fun z ⟨hzx, hzE⟩ ↦ hNcov ⟨hzx.symm, ⟨(z, x), hzx⟩, hzE, Subtype.ext rfl⟩⟩

/-- The off-diagonal `OffDiag X` is an open subspace of `X × X`, hence a Baire space whenever
`X × X` is a Baire space and `X` is Hausdorff. -/
private theorem baireSpace_offDiag [T2Space X] [BaireSpace (X × X)] :
    BaireSpace (OffDiag X) := by
  have hopen : IsOpen { p : X × X | p.1 ≠ p.2 } := isClosed_diagonal.isOpen_compl
  refine ⟨fun f hfo hfd ↦ ?_⟩
  let U : Set (X × X) := { p : X × X | p.1 ≠ p.2 }
  let g : ℕ → Set (X × X) := fun n ↦ (Subtype.val '' f n) ∪ (closure U)ᶜ
  have hgo : ∀ n, IsOpen (g n) := fun n ↦
    (hopen.isOpenMap_subtype_val _ (hfo n)).union isClosed_closure.isOpen_compl
  have hgd : ∀ n, Dense (g n) := fun n ↦ by
    rw [dense_iff_inter_open]
    intro W hWo ⟨p, hpW⟩
    by_cases hWU : (W ∩ U).Nonempty
    · obtain ⟨q, hqW, hqU⟩ := hWU
      obtain ⟨r, hrW, hrf⟩ := (hfd n).inter_open_nonempty (Subtype.val ⁻¹' W)
        (hWo.preimage continuous_subtype_val) ⟨⟨q, hqU⟩, hqW⟩
      exact ⟨r.val, hrW, Or.inl ⟨r, hrf, rfl⟩⟩
    · refine ⟨p, hpW, Or.inr fun hpcl ↦ ?_⟩
      obtain ⟨q, hqW, hqU⟩ := _root_.mem_closure_iff.1 hpcl W hWo hpW
      exact hWU ⟨q, hqW, hqU⟩
  have hdense : Dense (⋂ n, g n) := dense_iInter_of_isOpen hgo hgd
  rw [dense_iff_inter_open]
  intro V hVo ⟨y₀, hy₀⟩
  obtain ⟨p, ⟨y, hyV, rfl⟩, hpint⟩ := hdense.inter_open_nonempty (Subtype.val '' V)
    (hopen.isOpenMap_subtype_val _ hVo) ⟨y₀.val, y₀, hy₀, rfl⟩
  refine ⟨y, hyV, mem_iInter.2 fun n ↦ ?_⟩
  rcases mem_iInter.1 hpint n with ⟨z, hzf, hzy⟩ | hnotcl
  · exact Subtype.ext hzy ▸ hzf
  · exact (hnotcl (subset_closure y.property)).elim

/-- Given an invariant meager set `E ⊆ OffDiag X` in a connected homogeneous second-countable
Hausdorff Baire space, there exists a countable dense subset `D ⊆ X` avoiding `E` on all pairs of
distinct points. -/
private theorem exists_countable_dense_avoiding_offDiag
    [PreconnectedSpace X] [T2Space X] [SecondCountableTopology X] [BaireSpace X]
    [HomogeneousSpace X] [Nontrivial X]
    {E : Set (OffDiag X)}
    (hE_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ E ↔ p ∈ E)
    (hE_meager : ∃ F : ℕ → Set (OffDiag X),
      (∀ k, interior (closure (F k)) = ∅) ∧ E ⊆ ⋃ k, F k) :
    ∃ D : Set X, D.Countable ∧ Dense D ∧
      ∀ a ∈ D, ∀ b ∈ D, ∀ hab : a ≠ b, (⟨(a, b), hab⟩ : OffDiag X) ∉ E := by
  have hslice := kuratowski_ulam_slice_meager hE_inv hE_meager
  obtain ⟨ℬ, hℬc, _, hℬb⟩ := exists_countable_basis X
  let ℬne : Set (Set X) := { B ∈ ℬ | B.Nonempty }
  have hℬne_c : ℬne.Countable := hℬc.mono (sep_subset ℬ _)
  obtain ⟨x_init⟩ := (inferInstance : Nonempty X)
  have hℬne_ne : ℬne.Nonempty := by
    obtain ⟨B, hB, hxB, _⟩ := hℬb.isOpen_iff.1 isOpen_univ x_init trivial
    exact ⟨B, hB, x_init, hxB⟩
  obtain ⟨Bseq, hBseq_range⟩ := hℬne_c.exists_eq_range hℬne_ne
  have hBseq_o : ∀ n, IsOpen (Bseq n) := fun n ↦
    hℬb.isOpen (hBseq_range ▸ mem_range_self n : Bseq n ∈ ℬne).1
  have hBseq_ne : ∀ n, (Bseq n).Nonempty := fun n ↦
    (hBseq_range ▸ mem_range_self n : Bseq n ∈ ℬne).2
  have hno_iso : ∀ x : X, interior ({x} : Set X) = ∅ := fun x ↦ by
    by_contra hne
    obtain ⟨z, hz⟩ := (nonempty_iff_ne_empty.symm).1 hne
    have hzx : z = x := mem_singleton_iff.1 (interior_subset hz)
    have hopen : IsOpen ({x} : Set X) := by
      rw [← interior_eq_iff_isOpen]
      exact Subset.antisymm interior_subset (singleton_subset_iff.2 (hzx ▸ hz))
    have _ : HasIsolatedPoint X := ⟨⟨x, hopen⟩⟩
    exact not_subsingleton X connected_t1_hasIsolatedPoint_subsingleton
  have hpick : ∀ (n : ℕ) (prev : Fin n → X), ∃ y ∈ Bseq n,
      ∀ i : Fin n, y ≠ prev i ∧
        (∀ h : prev i ≠ y, (⟨(prev i, y), h⟩ : OffDiag X) ∉ E) ∧
        (∀ h : y ≠ prev i, (⟨(y, prev i), h⟩ : OffDiag X) ∉ E) := by
    intro n prev
    choose NR hNR_nd hNR_cov using fun i : Fin n ↦ (hslice (prev i)).1
    choose NL hNL_nd hNL_cov using fun i : Fin n ↦ (hslice (prev i)).2
    let Q : (Fin n ⊕ (Fin n × ℕ) ⊕ (Fin n × ℕ)) → Set X := fun q ↦
      match q with
      | Sum.inl i => ({prev i} : Set X)ᶜ
      | Sum.inr (Sum.inl p) => (closure (NR p.1 p.2))ᶜ
      | Sum.inr (Sum.inr p) => (closure (NL p.1 p.2))ᶜ
    have hQo : ∀ q, IsOpen (Q q) := fun q ↦ by
      rcases q with i | p | p <;> simp [Q, isClosed_singleton.isOpen_compl,
        isClosed_closure.isOpen_compl]
    have hQd : ∀ q, Dense (Q q) := fun q ↦ by
      rcases q with i | p | p
      · simp only [Q]; rw [← interior_eq_empty_iff_dense_compl]; exact hno_iso (prev i)
      · simp only [Q]; rw [← interior_eq_empty_iff_dense_compl]; exact hNR_nd p.1 p.2
      · simp only [Q]; rw [← interior_eq_empty_iff_dense_compl]; exact hNL_nd p.1 p.2
    have hdense : Dense (⋂ q, Q q) := dense_iInter_of_isOpen hQo hQd
    obtain ⟨y, hyB, hyQ⟩ := hdense.inter_open_nonempty (Bseq n) (hBseq_o n) (hBseq_ne n)
    refine ⟨y, hyB, fun i ↦ ⟨?_, fun h1 hE1 ↦ ?_, fun h2 hE2 ↦ ?_⟩⟩
    · exact mem_iInter.1 hyQ (Sum.inl i)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hNR_cov i ⟨h1, hE1⟩)
      exact mem_iInter.1 hyQ (Sum.inr (Sum.inl (i, k))) (subset_closure hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hNL_cov i ⟨h2, hE2⟩)
      exact mem_iInter.1 hyQ (Sum.inr (Sum.inr (i, k))) (subset_closure hk)
  let drec : ∀ n : ℕ, Fin n → X := Nat.rec (fun i ↦ Fin.elim0 i) fun n prev i ↦
    if h : i.val < n then prev ⟨i.val, h⟩ else (hpick n prev).choose
  let d : ℕ → X := fun n ↦ drec (n + 1) ⟨n, Nat.lt_succ_self n⟩
  have hdrec_eq : ∀ {m n : ℕ} (h : m < n), drec n ⟨m, h⟩ = d m := by
    intro m n
    induction n with
    | zero => intro h; exact (Nat.not_lt_zero m h).elim
    | succ k ih =>
      intro h
      by_cases hmk : m < k
      · change (if h' : m < k then drec k ⟨m, h'⟩ else _) = d m
        rw [dite_eq_left hmk]
        exact ih hmk
      · have heq : m = k := by omega
        subst heq
        rfl
  have hd_mem_B : ∀ n, d n ∈ Bseq n := fun n ↦ by
    change (if h : n < n then _ else (hpick n (drec n)).choose) ∈ Bseq n
    rw [dite_eq_right (Nat.lt_irrefl n)]
    exact (hpick n (drec n)).choose_spec.1
  refine ⟨range d, countable_range d, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    obtain ⟨B, hBℬ, huB, hBU⟩ := hℬb.isOpen_iff.1 hUo u huU
    have hBne : B ∈ ℬne := ⟨hBℬ, u, huB⟩
    rw [hBseq_range] at hBne
    obtain ⟨n, rfl⟩ := hBne
    exact ⟨d n, hBU (hd_mem_B n), n, rfl⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun h ↦ hij (congrArg d h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hpick j (drec j)).choose_spec.2 ⟨i, hlt⟩
      have hd_eq : d j = (hpick j (drec j)).choose := by
        change (if h : j < j then _ else _) = _
        rw [dite_eq_right (Nat.lt_irrefl j)]
      have h2 := h1.2.1
      rw [hdrec_eq hlt, ← hd_eq] at h2
      exact h2 hij
    · have h1 := (hpick i (drec i)).choose_spec.2 ⟨j, hgt⟩
      have hd_eq : d i = (hpick i (drec i)).choose := by
        change (if h : i < i then _ else _) = _
        rw [dite_eq_right (Nat.lt_irrefl i)]
      have h2 := h1.2.2
      rw [hdrec_eq hgt, ← hd_eq] at h2
      exact h2 hij

/-- If a `Homeo`-invariant orbit `O ⊆ OffDiag X` is comeager in an open neighborhood `M` of a
point `y₀ ∈ O`, then `O` lies in a `Homeo`-invariant open set `W ⊆ closure O` and `closure O \ O`
is `Homeo`-invariant and meager in `OffDiag X`. -/
private theorem isMeager_closure_sdiff_of_comeager_nbhd
    [SecondCountableTopology X] [BaireSpace (OffDiag X)]
    {O M : Set (OffDiag X)} {y₀ : OffDiag X}
    (hO_orbit : ∀ y ∈ O, ∃ h : X ≃ₜ X, offDiagMap h y₀ = y)
    (hO_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ O ↔ p ∈ O)
    (hMo : IsOpen M) (hy₀M : y₀ ∈ M)
    {EM : ℕ → Set (OffDiag X)} (hEM_nd : ∀ k, interior (closure (EM k)) = ∅)
    (hEM_cov : M \ O ⊆ ⋃ k, EM k) :
    ∃ W : Set (OffDiag X), IsOpen W ∧ O ⊆ W ∧ W ⊆ closure O ∧
      (∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ closure O \ O ↔ p ∈ closure O \ O) ∧
      ∃ F : ℕ → Set (OffDiag X), (∀ k, interior (closure (F k)) = ∅) ∧
        closure O \ O ⊆ ⋃ k, F k := by
  have _ : SecondCountableTopology (OffDiag X) :=
    (Topology.IsInducing.mk (f := (Subtype.val : OffDiag X → X × X)) rfl).secondCountableTopology
  have hcl_img : ∀ h : X ≃ₜ X, offDiagMap h '' closure O = closure O := fun h ↦ by
    rw [(offDiagMap h).image_closure]
    congr 1
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩; exact (hO_inv h r).2 hr
    · intro hq
      exact ⟨(offDiagMap h).symm q, (hO_inv h _).1 (by simp [hq]),
        (offDiagMap h).apply_symm_apply q⟩
  let W : Set (OffDiag X) := ⋃ h : X ≃ₜ X, (offDiagMap h) '' M
  have hWo : IsOpen W := isOpen_iUnion fun h ↦ (offDiagMap h).isOpenMap M hMo
  have hMsub : M ⊆ closure O := fun w hwM ↦ by
    rw [_root_.mem_closure_iff]
    intro V hVo hwV
    have hdense : Dense (⋂ k : ℕ, (closure (EM k))ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_closure.isOpen_compl) fun k ↦ by
        rw [← interior_eq_empty_iff_dense_compl]; exact hEM_nd k
    obtain ⟨u, ⟨huV, huM⟩, huD⟩ :=
      hdense.inter_open_nonempty (V ∩ M) (hVo.inter hMo) ⟨w, hwV, hwM⟩
    refine ⟨u, huV, ?_⟩
    by_contra huO
    obtain ⟨k, huk⟩ := mem_iUnion.1 (hEM_cov ⟨huM, huO⟩)
    exact mem_iInter.1 huD k (subset_closure huk)
  have hWsubclO : W ⊆ closure O := by
    rintro z hz
    obtain ⟨h, w, hwM, rfl⟩ := mem_iUnion.1 hz
    rw [← hcl_img h]
    exact ⟨w, hMsub hwM, rfl⟩
  have hOsubW : O ⊆ W := fun y hy ↦ by
    obtain ⟨h, rfl⟩ := hO_orbit y hy
    exact mem_iUnion.2 ⟨h, y₀, hy₀M, rfl⟩
  have hE_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X),
      offDiagMap h p ∈ closure O \ O ↔ p ∈ closure O \ O := by
    intro h p
    have hcl_iff : offDiagMap h p ∈ closure O ↔ p ∈ closure O := by
      constructor
      · intro hp
        rw [← hcl_img h] at hp
        obtain ⟨r, hr, hrp⟩ := hp
        exact (offDiagMap h).injective hrp ▸ hr
      · intro hp
        rw [← hcl_img h]
        exact ⟨p, hp, rfl⟩
    exact and_congr hcl_iff (not_congr (hO_inv h p))
  obtain ⟨hs, hs_cnt, hs_cov⟩ :=
    isOpen_iUnion_countable (fun h : X ≃ₜ X ↦ (offDiagMap h) '' M)
      fun h ↦ (offDiagMap h).isOpenMap M hMo
  have hs_ne : hs.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have : y₀ ∈ ⋃ h ∈ hs, (offDiagMap h) '' M := by
      rw [hs_cov]
      exact mem_iUnion.2 ⟨Homeomorph.refl X, y₀, hy₀M, Subtype.ext rfl⟩
    rw [hemp] at this
    simp at this
  obtain ⟨hseq, hhseq_range⟩ := hs_cnt.exists_eq_range hs_ne
  have hW_eq : W = ⋃ i : ℕ, (offDiagMap (hseq i)) '' M := by
    change (⋃ h : X ≃ₜ X, _) = _
    rw [← hs_cov, hhseq_range]
    ext z
    simp
  have hcl_diff_nd : interior (closure (closure O \ W)) = ∅ := by
    rw [(isClosed_closure.sdiff hWo).closure_eq, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨w, hwint, hwO⟩ := _root_.mem_closure_iff.1 (interior_subset hz).1 _ isOpen_interior hz
    exact (interior_subset hwint).2 (hOsubW hwO)
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (Option (ℕ × ℕ))
  let F : ℕ → Set (OffDiag X) := fun n ↦
    match e n with
    | Option.none => closure O \ W
    | Option.some (i, k) => (offDiagMap (hseq i)) '' EM k
  refine ⟨W, hWo, hOsubW, hWsubclO, hE_inv, F, fun n ↦ ?_, fun z ⟨hzcl, hzO⟩ ↦ ?_⟩
  · cases hn : e n with
    | none => simp only [F, hn]; exact hcl_diff_nd
    | some ik =>
      simp only [F, hn]
      rw [← (offDiagMap (hseq ik.1)).image_closure, ← (offDiagMap (hseq ik.1)).image_interior,
        hEM_nd ik.2, image_empty]
  · by_cases hzW : z ∈ W
    · rw [hW_eq] at hzW
      obtain ⟨i, w, hwM, rfl⟩ := mem_iUnion.1 hzW
      have hwO : w ∉ O := fun hw ↦ hzO ((hO_inv _ w).2 hw)
      obtain ⟨k, hwk⟩ := mem_iUnion.1 (hEM_cov ⟨hwM, hwO⟩)
      obtain ⟨n, hn⟩ := he_surj (Option.some (i, k))
      exact mem_iUnion.2 ⟨n, by simp only [F, hn]; exact ⟨w, hwk, rfl⟩⟩
    · obtain ⟨n, hn⟩ := he_surj Option.none
      exact mem_iUnion.2 ⟨n, by simp only [F, hn]; exact ⟨hzcl, hzW⟩⟩

/-- Every connected locally compact countable-dense-homogeneous Polish space is bihomogeneous
(Ungar's theorem). -/
theorem connected_locallyCompact_polish_cdh_bihomogeneous
    [IsCompletelyMetrizableSpace X] [SeparableSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X]
    [CountableDenseHomogeneousSpace X] : BihomogeneousSpace X := by
  by_cases hsub : Subsingleton X
  · exact bihomogeneous_of_subsingleton
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
  let _ := upgradeIsCompletelyMetrizable X
  have _ : SecondCountableTopology X := inferInstance
  have _ : BaireSpace X := inferInstance
  have _ : HomogeneousSpace X :=
    connected_secondCountable_baire_countableDenseHomogeneous_homogeneous
  have _ : LocallyConnectedSpace X := connected_locallyCompact_polish_cdh_locallyConnected
  -- Split on whether `X` has a cut point.
  by_cases hcut : ∃ p : X, ¬IsPreconnected (({p} : Set X)ᶜ)
  · exact connected_locallyConnected_homogeneous_polish_of_cutPoint_bihomogeneous hcut
  push Not at hcut
  -- Case A: `X` has no cut points, so `OffDiag X` is connected and a Baire space.
  have _ : PreconnectedSpace (OffDiag X) := preconnectedSpace_offDiag_of_no_cutPoint hcut
  have _ : BaireSpace (OffDiag X) := baireSpace_offDiag
  have _ : SecondCountableTopology (OnePoint X) :=
    secondCountableTopology_onePoint_of_locallyCompact
  have _ : NormalSpace (OnePoint X) := inferInstance
  have _ : T1Space (OnePoint X) := inferInstance
  have _ : T2Space (OnePoint X) := inferInstance
  have _ : MetrizableSpace (OnePoint X) := metrizableSpace_of_t3_secondCountable (OnePoint X)
  let _ : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
  let G := HomeoSub (OnePoint X) (∞ : OnePoint X)
  have _ : CompleteSpace G := (isClosed_homeoSubSet (∞ : OnePoint X)).completeSpace_coe
  have _ : SecondCountableTopology C(OnePoint X, OnePoint X) := inferInstance
  have _ : SecondCountableTopology G := inferInstance
  have _ : SeparableSpace G := inferInstance
  let actY : G → OffDiag X → OffDiag X := fun g p ↦ offDiagMap (homeoOfHomeoSub g) p
  have hactY_cont : Continuous (fun gp : G × OffDiag X ↦ actY gp.1 gp.2) := by
    have hactX : Continuous (fun p : G × X ↦ homeoOfHomeoSub p.1 p.2) :=
      continuous_homeoOfHomeoSub_act
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact hactX.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · exact hactX.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have hactY_one : ∀ p : OffDiag X, actY 1 p = p := fun p ↦
    Subtype.ext (Prod.ext (homeoOfHomeoSub_one _) (homeoOfHomeoSub_one _))
  have hactY_mul : ∀ g₁ g₂ p, actY (g₁ * g₂) p = actY g₁ (actY g₂ p) := fun g₁ g₂ p ↦
    Subtype.ext (Prod.ext (homeoOfHomeoSub_mul _ _ _) (homeoOfHomeoSub_mul _ _ _))
  -- By CDH, `OffDiag X` is covered by countably many `G`-orbits, so one orbit `O` is non-meager.
  obtain ⟨D₀, hD₀c, hD₀d⟩ := exists_countable_dense X
  let P₀ : Set (OffDiag X) := { p : OffDiag X | p.val.1 ∈ D₀ ∧ p.val.2 ∈ D₀ }
  have hP₀c : P₀.Countable := (hD₀c.prod hD₀c).preimage Subtype.val_injective
  have hOcov : (⋃ p ∈ P₀, range (fun g : G ↦ actY g p)) = univ := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert a (insert b D₀)) D₀
      ((hD₀c.insert b).insert a) (hD₀d.mono ((subset_insert b D₀).trans (subset_insert a _)))
      hD₀c hD₀d
    refine ⟨⟨(h a, h b), h.injective.ne hab⟩,
      ⟨hh ▸ ⟨a, mem_insert a _, rfl⟩, hh ▸ ⟨b, mem_insert_of_mem a (mem_insert b D₀), rfl⟩⟩,
      homeoSubOfHomeo h.symm, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change homeoOfHomeoSub (homeoSubOfHomeo h.symm) (h a) = a
      rw [homeoOfHomeoSub_ofHomeo, h.symm_apply_apply]
    · change homeoOfHomeoSub (homeoSubOfHomeo h.symm) (h b) = b
      rw [homeoOfHomeoSub_ofHomeo, h.symm_apply_apply]
  have hYne : Nonempty (OffDiag X) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    exact ⟨⟨(a, b), hab⟩⟩
  have hex_nm : ∃ y₀ : OffDiag X, ¬∃ N : ℕ → Set (OffDiag X),
      (∀ k, interior (closure (N k)) = ∅) ∧ range (fun g : G ↦ actY g y₀) ⊆ ⋃ k, N k := by
    by_contra hall
    push Not at hall
    choose N hNnd hNcov using hall
    have _ : Countable P₀ := hP₀c.to_subtype
    have hdense : Dense (⋂ q : P₀ × ℕ, (closure (N q.1.val q.2))ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_closure.isOpen_compl) fun q ↦ by
        rw [← interior_eq_empty_iff_dense_compl]; exact hNnd q.1.val q.2
    obtain ⟨z, hz⟩ := hdense.nonempty_iff.2 hYne
    obtain ⟨p, hpP₀, hzp⟩ := mem_iUnion₂.1 (hOcov ▸ (mem_univ z))
    obtain ⟨k, hzk⟩ := mem_iUnion.1 (hNcov p hzp)
    exact mem_iInter.1 hz (⟨p, hpP₀⟩, k) (subset_closure hzk)
  obtain ⟨y₀, hy₀_nm⟩ := hex_nm
  let O : Set (OffDiag X) := range (fun g : G ↦ actY g y₀)
  have hO_inv : ∀ (h : X ≃ₜ X) (p : OffDiag X), offDiagMap h p ∈ O ↔ p ∈ O := by
    intro h p
    have hact_eq : ∀ (h' : X ≃ₜ X) (g : G),
        offDiagMap h' (actY g y₀) = actY (homeoSubOfHomeo h' * g) y₀ := fun h' g ↦
      Subtype.ext (Prod.ext
        (by change h' (homeoOfHomeoSub g y₀.val.1) =
              homeoOfHomeoSub (homeoSubOfHomeo h' * g) y₀.val.1
            rw [homeoOfHomeoSub_mul, homeoOfHomeoSub_ofHomeo])
        (by change h' (homeoOfHomeoSub g y₀.val.2) =
              homeoOfHomeoSub (homeoSubOfHomeo h' * g) y₀.val.2
            rw [homeoOfHomeoSub_mul, homeoOfHomeoSub_ofHomeo]))
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨homeoSubOfHomeo h.symm * g, ?_⟩
      rw [← (offDiagMap h).symm_apply_apply p, ← hg]
      exact (hact_eq h.symm g).symm
    · rintro ⟨g, rfl⟩
      exact ⟨homeoSubOfHomeo h * g, (hact_eq h g).symm⟩
  -- Effros comeager orbit + Kuratowski–Ulam + CDH show `O` is clopen, hence `O = univ`.
  obtain ⟨M, hMo, hy₀M, EM, hEM_nd, hEM_cov⟩ :=
    effros_comeager_orbit actY hactY_cont hactY_one hactY_mul hy₀_nm
  obtain ⟨W, hWo, hOsubW, hWsubclO, hE_inv, hE_meager⟩ :=
    isMeager_closure_sdiff_of_comeager_nbhd (O := O) (fun _ ⟨g, hg⟩ ↦ ⟨homeoOfHomeoSub g, hg⟩)
      hO_inv hMo hy₀M hEM_nd hEM_cov
  obtain ⟨D, hDc, hDd, hD_avoid⟩ := exists_countable_dense_avoiding_offDiag hE_inv hE_meager
  have hclO_sub_O : closure O ⊆ O := by
    rintro ⟨⟨a, b⟩, hab⟩ hcl
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert a (insert b D)) D
      ((hDc.insert b).insert a) (hDd.mono ((subset_insert b D).trans (subset_insert a _))) hDc hDd
    have hha : h a ∈ D := hh ▸ ⟨a, mem_insert a _, rfl⟩
    have hhb : h b ∈ D := hh ▸ ⟨b, mem_insert_of_mem a (mem_insert b D), rfl⟩
    have hmem_cl : offDiagMap h ⟨(a, b), hab⟩ ∈ closure O := by
      have himg : offDiagMap h '' closure O = closure O := by
        rw [(offDiagMap h).image_closure]
        congr 1
        ext q
        constructor
        · rintro ⟨r, hr, rfl⟩; exact (hO_inv h r).2 hr
        · intro hq
          exact ⟨(offDiagMap h).symm q, (hO_inv h _).1 (by simp [hq]),
            (offDiagMap h).apply_symm_apply q⟩
      rw [← himg]
      exact ⟨_, hcl, rfl⟩
    have hmem_O : offDiagMap h ⟨(a, b), hab⟩ ∈ O := by
      by_contra hno
      have hmemE : (⟨(h a, h b), h.injective.ne hab⟩ : OffDiag X) ∈ closure O \ O := ⟨hmem_cl, hno⟩
      exact hD_avoid (h a) hha (h b) hhb (h.injective.ne hab) hmemE
    exact (hO_inv h _).1 hmem_O
  have hOclopen : IsClopen O :=
    ⟨Subset.antisymm subset_closure hclO_sub_O ▸ isClosed_closure,
      Subset.antisymm hOsubW (hWsubclO.trans hclO_sub_O) ▸ hWo⟩
  have hOuniv : O = univ := hOclopen.eq_univ ⟨y₀, 1, hactY_one y₀⟩
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨Homeomorph.refl X, rfl, rfl⟩
  · obtain ⟨g₁, hg₁⟩ : (⟨(x, y), hxy⟩ : OffDiag X) ∈ O := hOuniv ▸ trivial
    obtain ⟨g₂, hg₂⟩ : (⟨(y, x), Ne.symm hxy⟩ : OffDiag X) ∈ O := hOuniv ▸ trivial
    refine ⟨(homeoOfHomeoSub g₁).symm.trans (homeoOfHomeoSub g₂), ?_, ?_⟩
    · have h1x : homeoOfHomeoSub g₁ y₀.val.1 = x := congrArg (fun p : OffDiag X ↦ p.val.1) hg₁
      have h2x : homeoOfHomeoSub g₂ y₀.val.1 = y := congrArg (fun p : OffDiag X ↦ p.val.1) hg₂
      simp [← h1x, h2x]
    · have h1y : homeoOfHomeoSub g₁ y₀.val.2 = y := congrArg (fun p : OffDiag X ↦ p.val.2) hg₁
      have h2y : homeoOfHomeoSub g₂ y₀.val.2 = x := congrArg (fun p : OffDiag X ↦ p.val.2) hg₂
      simp [← h1y, h2y]

end UngarBihomogeneous

end TopologyByExample.PolishSpaces

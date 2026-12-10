/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected

/-!
# The dispersion tail construction

Given any topological space `R`, `TopologyByExample.DispersionTail R` adjoins an isolated tail
`R × ℕ` converging coordinatewise to a closed copy of `R`, together with a single closed
dispersion point `apex` whose open neighbourhoods contain the entire isolated tail `R × ℕ`.

For every nonempty `T₁`, totally separated space `R`, `DispersionTail R` is a `T₀`, non-`T₁`,
non-normal, strongly connected space with a closed dispersion point that is neither locally
connected nor path connected. Moreover:

* `DispersionTail R` is scattered if and only if `R` is scattered.
* `DispersionTail R` is compact (hence countably metacompact) whenever `R` is compact.
* `DispersionTail R` fails to be countably metacompact whenever `R` fails to be countably
  metacompact (since `R` embeds as a closed subspace).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace TopologyByExample

universe u

/-- The dispersion tail over a topological space `R`: an isolated tail `iso r n`, a closed copy
`lim r` of `R`, and a closed dispersion point `apex` lying in the closure of every `iso r n`. -/
inductive DispersionTail (R : Type u) : Type u where
  /-- Isolated tail point `(r, n)` converging to `lim r` as `n → ∞`. -/
  | iso (r : R) (n : ℕ)
  /-- Limit copy of `r ∈ R`. -/
  | lim (r : R)
  /-- The closed dispersion point. -/
  | apex

namespace DispersionTail

section Pure

variable {R : Type u}

instance : Nonempty (DispersionTail R) := ⟨apex⟩

instance [Nonempty R] : Nontrivial (DispersionTail R) :=
  ⟨⟨apex, lim (Classical.arbitrary R), fun h ↦ by cases h⟩⟩

/-- Lifting a subset `A ⊆ R` to `{lim r | r ∈ A} ∪ {iso r n | r ∈ A}`. -/
def liftSet (A : Set R) : Set (DispersionTail R) :=
  {x | match x with
    | iso r _ => r ∈ A
    | lim r => r ∈ A
    | apex => False}

/-- The preimage of `liftSet A` under `lim` is `A`. -/
@[simp]
theorem preimage_lim_liftSet (A : Set R) : lim ⁻¹' liftSet A = A := by
  ext r; rfl

/-- `lim : R → DispersionTail R` is injective. -/
theorem lim_injective : Function.Injective (lim : R → DispersionTail R) :=
  fun _ _ h ↦ by cases h; rfl

end Pure

variable {R : Type u} [TopologicalSpace R]

/-- The dispersion tail topology on `DispersionTail R`. -/
instance instTopologicalSpace : TopologicalSpace (DispersionTail R) where
  IsOpen U :=
    (∀ r : R, lim r ∈ U →
      ∃ V : Set R, IsOpen V ∧ r ∈ V ∧ (∀ r' ∈ V, lim r' ∈ U) ∧
        ∃ m : ℕ, ∀ r' ∈ V, ∀ k ≥ m, iso r' k ∈ U) ∧
    (apex ∈ U → ∀ (r : R) (n : ℕ), iso r n ∈ U)
  isOpen_univ :=
    ⟨fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ ↦ mem_univ _,
      0, fun _ _ _ _ ↦ mem_univ _⟩,
     fun _ _ _ ↦ mem_univ _⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun r hr ↦ ?_, fun h r n ↦ ⟨h₁.2 h.1 r n, h₂.2 h.2 r n⟩⟩
    obtain ⟨V₁, hV₁, hr₁, hlim₁, m₁, hiso₁⟩ := h₁.1 r hr.1
    obtain ⟨V₂, hV₂, hr₂, hlim₂, m₂, hiso₂⟩ := h₂.1 r hr.2
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hr₁, hr₂⟩,
      fun r' hr' ↦ ⟨hlim₁ r' hr'.1, hlim₂ r' hr'.2⟩, max m₁ m₂, fun r' hr' k hk ↦
        ⟨hiso₁ r' hr'.1 k ((le_max_left _ _).trans hk),
         hiso₂ r' hr'.2 k ((le_max_right _ _).trans hk)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun r ⟨U, hUS, hrU⟩ ↦ ?_, fun ⟨U, hUS, hapexU⟩ r n ↦ ⟨U, hUS, (hS U hUS).2 hapexU r n⟩⟩
    obtain ⟨V, hV, hrV, hlim, m, hiso⟩ := (hS U hUS).1 r hrU
    exact ⟨V, hV, hrV, fun r' hr' ↦ ⟨U, hUS, hlim r' hr'⟩, m,
      fun r' hr' k hk ↦ ⟨U, hUS, hiso r' hr' k hk⟩⟩

/-- Characterisation of open sets in `DispersionTail R`. -/
theorem isOpen_iff {U : Set (DispersionTail R)} :
    IsOpen U ↔
      (∀ r : R, lim r ∈ U →
        ∃ V : Set R, IsOpen V ∧ r ∈ V ∧ (∀ r' ∈ V, lim r' ∈ U) ∧
          ∃ m : ℕ, ∀ r' ∈ V, ∀ k ≥ m, iso r' k ∈ U) ∧
      (apex ∈ U → ∀ (r : R) (n : ℕ), iso r n ∈ U) :=
  Iff.rfl

/-- Every tail point `iso r n` is isolated. -/
theorem isOpen_singleton_iso (r : R) (n : ℕ) :
    IsOpen ({iso r n} : Set (DispersionTail R)) := by
  rw [isOpen_iff]
  exact ⟨(fun _ h ↦ by cases h), (fun h ↦ by cases h)⟩

/-- The complement of `{apex}` is open, so `{apex}` is closed. -/
theorem isClosed_singleton_apex : IsClosed ({apex} : Set (DispersionTail R)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨fun r _ ↦ ⟨univ, isOpen_univ, mem_univ r,
    (fun _ _ h ↦ by cases h), 0, (fun _ _ _ _ h ↦ by cases h)⟩,
    fun h ↦ (h rfl).elim⟩

/-- `DispersionTail R` always has a closed point (`apex`). -/
instance hasClosedPoint : HasClosedPoint (DispersionTail R) :=
  ⟨apex, isClosed_singleton_apex⟩

/-- Lifting an open set of `R` yields an open set of `DispersionTail R`. -/
theorem isOpen_liftSet {A : Set R} (hA : IsOpen A) : IsOpen (liftSet A) := by
  rw [isOpen_iff]
  exact ⟨fun r hr ↦ ⟨A, hA, hr, fun _ h ↦ h, 0, fun _ h _ _ ↦ h⟩, False.elim⟩

/-- The complement of `range lim` is open, so `range lim` is closed. -/
theorem isClosed_range_lim : IsClosed (range (lim : R → DispersionTail R)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  exact ⟨fun r hr ↦ (hr ⟨r, rfl⟩).elim, fun _ r n ⟨r', h⟩ ↦ by cases h⟩

/-- `lim : R → DispersionTail R` is a closed embedding. -/
theorem isClosedEmbedding_lim : IsClosedEmbedding (lim : R → DispersionTail R) := by
  refine ⟨⟨?_, lim_injective⟩, isClosed_range_lim⟩
  refine ⟨?_⟩
  ext U
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    exact ⟨liftSet U, isOpen_liftSet hU, preimage_lim_liftSet U⟩
  · rintro ⟨W, hW, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro r hr
    obtain ⟨V, hV, hrV, hlim, _⟩ := (isOpen_iff.mp hW).1 r hr
    exact ⟨V, fun r' hr' ↦ hlim r' hr', hV, hrV⟩

/-- `DispersionTail R` is `T₀` whenever `R` is `T₀`. -/
instance t0Space [T0Space R] : T0Space (DispersionTail R) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hiff := inseparable_iff_forall_isOpen.mp hxy
  cases x with
  | iso r n =>
    have hmem : iso r n ∈ ({iso r n} : Set (DispersionTail R)) := rfl
    exact ((hiff _ (isOpen_singleton_iso r n)).mp hmem).symm
  | apex =>
    cases y with
    | iso r n =>
      have hmem : iso r n ∈ ({iso r n} : Set (DispersionTail R)) := rfl
      exact (hiff _ (isOpen_singleton_iso r n)).mpr hmem
    | apex => rfl
    | lim r =>
      have hopen : IsOpen ((range (lim : R → DispersionTail R))ᶜ) :=
        isClosed_range_lim.isOpen_compl
      have hapex : apex ∈ (range (lim : R → DispersionTail R))ᶜ := fun ⟨_, h⟩ ↦ by cases h
      exact False.elim (((hiff _ hopen).mp hapex) ⟨r, rfl⟩)
  | lim r₁ =>
    cases y with
    | iso r n =>
      have hmem : iso r n ∈ ({iso r n} : Set (DispersionTail R)) := rfl
      exact (hiff _ (isOpen_singleton_iso r n)).mpr hmem
    | apex =>
      have hopen : IsOpen ((range (lim : R → DispersionTail R))ᶜ) :=
        isClosed_range_lim.isOpen_compl
      have hapex : apex ∈ (range (lim : R → DispersionTail R))ᶜ := fun ⟨_, h⟩ ↦ by cases h
      exact False.elim (((hiff _ hopen).mpr hapex) ⟨r₁, rfl⟩)
    | lim r₂ =>
      have hr : Inseparable r₁ r₂ := by
        rw [inseparable_iff_forall_isOpen]
        intro A hA
        exact hiff (liftSet A) (isOpen_liftSet hA)
      exact congrArg lim hr.eq

/-- Every open neighbourhood of `apex` contains `iso r n`, so `iso r n` specialises to `apex`. -/
theorem specializes_iso_apex (r : R) (n : ℕ) : iso r n ⤳ (apex : DispersionTail R) := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro U hU hapex
  exact ⟨iso r n, (isOpen_iff.mp hU).2 hapex r n, rfl⟩

/-- Whenever `R` is nonempty, `DispersionTail R` is not `T₁`. -/
theorem not_t1Space [Nonempty R] : ¬T1Space (DispersionTail R) := by
  intro hT1
  let r₀ := Classical.arbitrary R
  have hopen : IsOpen (({iso r₀ 0} : Set (DispersionTail R))ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hapex : (apex : DispersionTail R) ∈ ({iso r₀ 0} : Set (DispersionTail R))ᶜ :=
    fun h ↦ by cases h
  exact (isOpen_iff.mp hopen).2 hapex r₀ 0 rfl

/-- Whenever `R` is nonempty, `DispersionTail R` is not normal: the disjoint closed sets `{apex}`
and `range lim` cannot be separated by disjoint open sets. -/
theorem not_normalSpace [Nonempty R] : ¬NormalSpace (DispersionTail R) := by
  intro hNorm
  have hdisj : Disjoint ({apex} : Set (DispersionTail R)) (range lim) := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨_, h⟩
    cases h
  obtain ⟨U, W, hU, hW, hapexU, hlimW, hUW⟩ :=
    normal_separation isClosed_singleton_apex isClosed_range_lim hdisj
  let r₀ := Classical.arbitrary R
  obtain ⟨V, _, hr₀V, _, m, hiso⟩ := (isOpen_iff.mp hW).1 r₀ (hlimW ⟨r₀, rfl⟩)
  have hmemU : iso r₀ m ∈ U := (isOpen_iff.mp hU).2 (hapexU rfl) r₀ m
  have hmemW : iso r₀ m ∈ W := hiso r₀ hr₀V m le_rfl
  exact Set.disjoint_left.mp hUW hmemU hmemW

/-- For each `r : R`, the sequence `n ↦ iso r n` converges to `lim r`. -/
theorem tendsto_iso_lim (r : R) :
    Tendsto (fun n : ℕ ↦ iso r n) atTop (𝓝 (lim r)) := by
  rw [tendsto_nhds]
  intro U hU hrU
  obtain ⟨V, _, hrV, _, m, hiso⟩ := (isOpen_iff.mp hU).1 r hrU
  exact Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ hiso r hrV k hk⟩

/-- `DispersionTail R` is strongly connected (for any `R`). -/
instance stronglyConnectedSpace : StronglyConnectedSpace (DispersionTail R) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hiso (r : R) (n : ℕ) : f (iso r n) = f apex :=
    ((specializes_iso_apex r n).map f.continuous).eq
  have hlim (r : R) : f (lim r) = f apex := by
    have ht1 : Tendsto (fun n : ℕ ↦ f (iso r n)) atTop (𝓝 (f (lim r))) :=
      (f.continuous.tendsto (lim r)).comp (tendsto_iso_lim r)
    have ht2 : Tendsto (fun n : ℕ ↦ f (iso r n)) atTop (𝓝 (f apex)) := by
      simp [hiso]
    exact tendsto_nhds_unique ht1 ht2
  have hconst (z : DispersionTail R) : f z = f apex := by
    cases z with
    | iso r n => exact hiso r n
    | lim r => exact hlim r
    | apex => rfl
  exact (hconst x).trans (hconst y).symm

/-- `DispersionTail R` is preconnected. -/
instance preconnectedSpace : PreconnectedSpace (DispersionTail R) := by
  refine ⟨fun U V hU hV hcov hneU hneV ↦ ?_⟩
  by_contra hdisj
  have hUV : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext z
    simp only [mem_empty_iff_false, iff_false]
    intro hz
    exact hdisj ⟨z, mem_univ z, hz⟩
  classical
  let fFun : DispersionTail R → ℝ := fun z ↦ if z ∈ U then (0 : ℝ) else 1
  have hcont : Continuous fFun := by
    rw [continuous_def]
    intro S _
    by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1 : (1 : ℝ) ∈ S
    · have : fFun ⁻¹' S = univ := by
        ext z; simp only [mem_preimage, mem_univ, iff_true, fFun]; split_ifs <;> assumption
      rw [this]; exact isOpen_univ
    · have : fFun ⁻¹' S = U := by
        ext z; simp only [mem_preimage, fFun]; split_ifs with hz <;> simp [h0, h1, hz]
      rw [this]; exact hU
    · have : fFun ⁻¹' S = V := by
        ext z; simp only [mem_preimage, fFun]
        by_cases hz : z ∈ U
        · have hzV : z ∉ V := Set.disjoint_left.mp hUV hz
          simp [hz, hzV, h0]
        · have hzV : z ∈ V := (hcov (mem_univ z)).resolve_left hz
          simp [hz, hzV, h1]
      rw [this]; exact hV
    · have : fFun ⁻¹' S = ∅ := by
        ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false, fFun]
        split_ifs <;> assumption
      rw [this]; exact isOpen_empty
  obtain ⟨x, _, hxU⟩ := hneU
  obtain ⟨y, _, hyV⟩ := hneV
  have hyU : y ∉ U := Set.disjoint_right.mp hUV hyV
  have heq := stronglyConnectedSpace.apply_eq_apply ⟨fFun, hcont⟩ x y
  change fFun x = fFun y at heq
  simp [fFun, hxU, hyU] at heq

/-- Removing `apex` and a single tail point `iso r n` leaves an open subset of
`DispersionTail R`. -/
theorem isOpen_compl_apex_and_iso (r : R) (n : ℕ) :
    IsOpen ({x : DispersionTail R | x ≠ apex ∧ x ≠ iso r n}) := by
  rw [isOpen_iff]
  refine ⟨fun r' _ ↦ ⟨univ, isOpen_univ, mem_univ r',
    fun _ _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩,
    n + 1, fun _ _ k hk ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h; omega)⟩⟩,
    fun h ↦ (h.1 rfl).elim⟩

/-- When `R` is totally separated, the complement of `{apex}` is totally disconnected. -/
theorem isTotallyDisconnected_compl_apex [TotallySeparatedSpace R] :
    IsTotallyDisconnected (({apex} : Set (DispersionTail R))ᶜ) := by
  intro s hs hconn x hx y hy
  by_contra hxy
  have sep_iso (r : R) (n : ℕ) (h1 : iso r n ∈ s) (h2 : ∃ z ∈ s, z ≠ iso r n) : False := by
    let U : Set (DispersionTail R) := {iso r n}
    let V : Set (DispersionTail R) := {z | z ≠ apex ∧ z ≠ iso r n}
    have hsub : s ⊆ U ∪ V := fun z hz ↦ by
      by_cases h : z = iso r n
      · exact Or.inl h
      · exact Or.inr ⟨hs hz, h⟩
    obtain ⟨z, hzs, hzne⟩ := h2
    obtain ⟨w, _, hwU, hwV⟩ := hconn U V (isOpen_singleton_iso r n)
      (isOpen_compl_apex_and_iso r n) hsub ⟨iso r n, h1, rfl⟩ ⟨z, hzs, hs hzs, hzne⟩
    exact hwV.2 hwU
  cases x with
  | apex => exact (hs hx rfl).elim
  | iso r n => exact sep_iso r n hx ⟨y, hy, Ne.symm hxy⟩
  | lim r₁ =>
    cases y with
    | apex => exact (hs hy rfl).elim
    | iso r n => exact sep_iso r n hy ⟨lim r₁, hx, hxy⟩
    | lim r₂ =>
      have hr : r₁ ≠ r₂ := fun h ↦ hxy (congrArg lim h)
      obtain ⟨A, B, hA, hB, hr₁A, hr₂B, hcov, hdisj⟩ :=
        TotallySeparatedSpace.isTotallySeparated_univ (mem_univ r₁) (mem_univ r₂) hr
      have hsub : s ⊆ liftSet A ∪ liftSet B := fun z hz ↦ by
        cases z with
        | apex => exact (hs hz rfl).elim
        | iso r _ => exact hcov (mem_univ r)
        | lim r => exact hcov (mem_univ r)
      obtain ⟨w, _, hwA, hwB⟩ := hconn (liftSet A) (liftSet B) (isOpen_liftSet hA)
        (isOpen_liftSet hB) hsub ⟨lim r₁, hx, hr₁A⟩ ⟨lim r₂, hy, hr₂B⟩
      cases w with
      | apex => exact hwA
      | iso r _ => exact Set.disjoint_left.mp hdisj hwA hwB
      | lim r => exact Set.disjoint_left.mp hdisj hwA hwB

/-- When `R` is totally separated, `apex` is a dispersion point of `DispersionTail R`. -/
instance hasDispersionPoint [TotallySeparatedSpace R] :
    HasDispersionPoint (DispersionTail R) where
  exists_point := ⟨apex, isTotallyDisconnected_compl_apex⟩

/-- When `R` is nonempty and totally separated, `DispersionTail R` is not locally connected
(failing at every `lim r₀`). -/
theorem not_locallyConnectedSpace [Nonempty R] [TotallySeparatedSpace R] :
    ¬LocallyConnectedSpace (DispersionTail R) := by
  intro hLC
  let r₀ := Classical.arbitrary R
  have hopen : IsOpen (({apex} : Set (DispersionTail R))ᶜ) :=
    isClosed_singleton_apex.isOpen_compl
  have hmem : lim r₀ ∈ ({apex} : Set (DispersionTail R))ᶜ := fun h ↦ by cases h
  obtain ⟨U, hU_sub, hU_open, hr₀U, hU_conn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hLC (lim r₀) _ (hopen.mem_nhds hmem)
  obtain ⟨V, _, hr₀V, _, m, hiso⟩ := (isOpen_iff.mp hU_open).1 r₀ hr₀U
  have hisoU : iso r₀ m ∈ U := hiso r₀ hr₀V m le_rfl
  have hEq := isTotallyDisconnected_compl_apex U hU_sub hU_conn.isPreconnected hr₀U hisoU
  cases hEq

/-- When `R` is nonempty, `T₁`, and totally separated, `DispersionTail R` is not path connected
(no continuous path joins `lim r₀` to `apex`). -/
theorem not_pathPreconnectedSpace [Nonempty R] [T1Space R] [TotallySeparatedSpace R] :
    ¬PathPreconnectedSpace (DispersionTail R) := by
  intro hPC
  let r₀ := Classical.arbitrary R
  obtain ⟨γ⟩ := hPC.joined (lim r₀) apex
  let A : Set unitInterval := {t | γ t = lim r₀}
  have hcl_lim : IsClosed ({lim r₀} : Set (DispersionTail R)) := by
    have hEq : ({lim r₀} : Set (DispersionTail R)) = lim '' ({r₀} : Set R) := by simp
    rw [hEq]
    exact isClosedEmbedding_lim.isClosedMap _ isClosed_singleton
  have hA_closed : IsClosed A := hcl_lim.preimage γ.continuous
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    have hpre_open : IsOpen (γ ⁻¹' ({apex} : Set (DispersionTail R))ᶜ) :=
      isClosed_singleton_apex.isOpen_compl.preimage γ.continuous
    have ht_mem : t ∈ γ ⁻¹' ({apex} : Set (DispersionTail R))ᶜ := by
      change γ t ≠ apex
      rw [ht]
      intro h; cases h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open t ht_mem
    refine ⟨Metric.ball t ε, fun s hs ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
    have hball_conn : IsPreconnected (Metric.ball t ε) := by
      have hconv : Convex ℝ ((Subtype.val : unitInterval → ℝ) '' Metric.ball t ε) := by
        intro a ha b hb u v hu hv huv
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        have hxI : (x : ℝ) ∈ Icc (0 : ℝ) 1 := x.property
        have hyI : (y : ℝ) ∈ Icc (0 : ℝ) 1 := y.property
        have hcomb_I : u • (x : ℝ) + v • (y : ℝ) ∈ Icc (0 : ℝ) 1 :=
          convex_Icc (0 : ℝ) 1 hxI hyI hu hv huv
        refine ⟨⟨u • (x : ℝ) + v • (y : ℝ), hcomb_I⟩, ?_, rfl⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hx hy ⊢
        have heq : u • (x : ℝ) + v • (y : ℝ) - (t : ℝ) =
            u * ((x : ℝ) - (t : ℝ)) + v * ((y : ℝ) - (t : ℝ)) := by
          simp only [smul_eq_mul]
          calc u * (x : ℝ) + v * (y : ℝ) - (t : ℝ)
              = u * (x : ℝ) + v * (y : ℝ) - (u + v) * (t : ℝ) := by rw [huv, one_mul]
            _ = u * ((x : ℝ) - (t : ℝ)) + v * ((y : ℝ) - (t : ℝ)) := by ring
        rw [heq]
        calc |u * ((x : ℝ) - (t : ℝ)) + v * ((y : ℝ) - (t : ℝ))|
            ≤ |u * ((x : ℝ) - (t : ℝ))| + |v * ((y : ℝ) - (t : ℝ))| := abs_add_le _ _
          _ = u * |(x : ℝ) - (t : ℝ)| + v * |(y : ℝ) - (t : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
          _ < u * ε + v * ε := by
              rcases eq_or_lt_of_le hu with hu0 | hu_pos
              · have hv1 : v = 1 := by linarith
                rw [← hu0, hv1]; linarith
              · rcases eq_or_lt_of_le hv with hv0 | hv_pos
                · have hu1 : u = 1 := by linarith
                  rw [← hv0, hu1]; linarith
                · nlinarith
          _ = ε := by rw [← add_mul, huv, one_mul]
      have himg : IsPreconnected ((Subtype.val : unitInterval → ℝ) '' Metric.ball t ε) :=
        hconv.isPreconnected
      exact IsInducing.subtypeVal.isPreconnected_image.mp himg
    have hγ_conn : IsPreconnected (γ '' Metric.ball t ε) :=
      hball_conn.image γ γ.continuous.continuousOn
    have hγ_sub : γ '' Metric.ball t ε ⊆ ({apex} : Set (DispersionTail R))ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hball hw
    have hEq := isTotallyDisconnected_compl_apex _ hγ_sub hγ_conn
      ⟨s, hs, rfl⟩ ⟨t, Metric.mem_ball_self hε, rfl⟩
    exact hEq.trans ht
  have hclopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have hA_ne : A.Nonempty := ⟨0, γ.source⟩
  have hA_univ : A = univ := hclopen.eq_univ hA_ne
  have h1 : (1 : unitInterval) ∈ A := hA_univ ▸ mem_univ 1
  have hEq : (apex : DispersionTail R) = lim r₀ := γ.target.symm.trans h1
  cases hEq

/-- `DispersionTail R` is scattered if and only if `R` is scattered. -/
theorem scatteredSpace_iff : ScatteredSpace (DispersionTail R) ↔ ScatteredSpace R := by
  constructor
  · intro hS
    refine ⟨fun t ht ↦ ?_⟩
    have himg : Preperfect (lim '' t) := by
      rintro _ ⟨r, hr, rfl⟩
      rw [accPt_iff_nhds]
      intro U hU
      have hpre : lim ⁻¹' U ∈ 𝓝 r := isClosedEmbedding_lim.continuous.continuousAt hU
      obtain ⟨r', ⟨hr'U, hr't⟩, hr'ne⟩ := (accPt_iff_nhds.mp (ht r hr)) (lim ⁻¹' U) hpre
      exact ⟨lim r', ⟨hr'U, r', hr't, rfl⟩, fun h ↦ hr'ne (lim_injective h)⟩
    have hempty : lim '' t = ∅ := hS.eq_empty_of_preperfect _ himg
    exact image_eq_empty.mp hempty
  · intro hS
    refine ⟨fun s hs ↦ ?_⟩
    have hno_iso : ∀ r n, iso r n ∉ s := by
      intro r n hmem
      obtain ⟨y, ⟨hyU, _⟩, hyne⟩ :=
        (accPt_iff_nhds.mp (hs _ hmem)) {iso r n}
          ((isOpen_singleton_iso r n).mem_nhds rfl)
      exact hyne hyU
    have hno_apex : (apex : DispersionTail R) ∉ s := by
      intro hmem
      have hopen : IsOpen ((range (lim : R → DispersionTail R))ᶜ) :=
        isClosed_range_lim.isOpen_compl
      have hapex : (apex : DispersionTail R) ∈ (range (lim : R → DispersionTail R))ᶜ :=
        fun ⟨_, h⟩ ↦ by cases h
      obtain ⟨y, ⟨hyU, hys⟩, hyne⟩ :=
        (accPt_iff_nhds.mp (hs _ hmem)) _ (hopen.mem_nhds hapex)
      cases y with
      | iso r n => exact hno_iso r n hys
      | apex => exact hyne rfl
      | lim r => exact hyU ⟨r, rfl⟩
    let t : Set R := lim ⁻¹' s
    have ht : Preperfect t := by
      intro r hr
      rw [accPt_iff_nhds]
      intro V hV
      obtain ⟨O, hOV, hO, hrO⟩ := mem_nhds_iff.mp hV
      obtain ⟨y, ⟨hyO, hys⟩, hyne⟩ :=
        (accPt_iff_nhds.mp (hs _ hr)) (liftSet O) ((isOpen_liftSet hO).mem_nhds hrO)
      cases y with
      | iso r' n => exact (hno_iso r' n hys).elim
      | apex => exact (hno_apex hys).elim
      | lim r' => exact ⟨r', ⟨hOV hyO, hys⟩, fun h ↦ hyne (congrArg lim h)⟩
    have ht_empty : t = ∅ := hS.eq_empty_of_preperfect t ht
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    cases x with
    | iso r n => exact hno_iso r n hx
    | apex => exact hno_apex hx
    | lim r =>
      have : r ∈ t := hx
      rw [ht_empty] at this
      exact this

/-- When `R` is compact, `DispersionTail R` is compact. -/
instance compactSpace [CompactSpace R] : CompactSpace (DispersionTail R) := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ (apex : DispersionTail R)))
  have hRcov : univ ⊆ ⋃ i, lim ⁻¹' U i := fun r _ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcov (mem_univ (lim r)))
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ lim ⁻¹' U i)
    (fun i ↦ (hUo i).preimage isClosedEmbedding_lim.continuous) hRcov
  classical
  refine ⟨insert i₀ F, fun x _ ↦ ?_⟩
  cases x with
  | apex => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | iso r n =>
    exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, (isOpen_iff.mp (hUo i₀)).2 hi₀ r n⟩
  | lim r =>
    obtain ⟨i, hiF, hri⟩ := mem_iUnion₂.mp (hF (mem_univ r))
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hiF, hri⟩

/-- When `R` is compact, `DispersionTail R` is countably metacompact. -/
theorem countablyMetacompactSpace [CompactSpace R] :
    CountablyMetacompactSpace (DispersionTail R) := by
  refine ⟨fun U _ hUo hUcov ↦ ?_⟩
  obtain ⟨F, hFU, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun u hu ↦ hUo u hu) (by rw [← sUnion_eq_biUnion]; exact hUcov.symm.subset)
  refine ⟨F, fun u hu ↦ hUo u (hFU hu), ?_, ?_, fun u hu ↦ ⟨u, hFU hu, Subset.rfl⟩⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨u, huF, hxu⟩ := mem_iUnion₂.mp (hFcov (mem_univ x))
    exact mem_sUnion.mpr ⟨u, huF, hxu⟩
  · intro x
    have : Finite F := hFfin.to_subtype
    exact Set.toFinite _

/-- If `R` is not countably metacompact, neither is `DispersionTail R`. -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace R) :
    ¬CountablyMetacompactSpace (DispersionTail R) := fun hCM ↦ by
  let _ := hCM
  exact h isClosedEmbedding_lim.countablyMetacompactSpace

end DispersionTail

end TopologyByExample

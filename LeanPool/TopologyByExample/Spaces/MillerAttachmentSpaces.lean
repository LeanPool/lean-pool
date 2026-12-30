/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Pairing
public import LeanPool.TopologyByExample.Spaces.KModifiedMiller
public import LeanPool.TopologyByExample.Spaces.ArensFort
public import LeanPool.TopologyByExample.Spaces.ArensSquare
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPower
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct

/-!
# The Miller separable-remainder attachment functor

Given `hCH : continuum.{0} = aleph 1` and a nonempty separable topological space `D`,
`MillerAttach hCH D` replaces the distinguished off-seed point `p₀ = millerOffSeedPoint hCH`
of `MillerBiconnectedSet` with a closed embedded copy of `D`. Using a dense sequence
`denseSeq D : ℕ → D` and the concentric open annuli `MetricAnnuli` around `p₀`, each pair
`(n, k) : ℕ × ℕ` is assigned a pairwise disjoint open ball `B(c_{pair n k}, r_{pair n k})`
inside the `Nat.pair n k`-th annulus. Basic collar neighbourhoods of `rem d` (`d : D`) have
the form `collar U ε s`, taking `U ⊆ D` together with all balls of scaled radius `s * r`
belonging to indices `n` with `denseSeq D n ∈ U` inside `B(p₀, ε)`.

## Main properties of `MillerAttach hCH D`

* `isOpenEmbedding_old`, `isClosedEmbedding_rem`, `denseRange_old`: the punctured Miller set
  embeds as an open dense metrizable subspace with closed complement homeomorphic to `D`.
* `connectedSpace`, `not_hasDispersionPoint`, `not_stronglyConnectedSpace`: always hold.
* `biconnectedSpace`, `totallyPathDisconnectedSpace`: hold whenever `D` is totally disconnected
  (using strong biconnectedness of `MillerBiconnectedSet` off `MillerCH.seed`).
* Exact preservation and reflection of the separation hierarchy: `T2Space`, `T25Space`,
  `FunctionallyHausdorffSpace`, `RegularSpace`, `CompletelyRegularSpace`, `NormalSpace`,
  `CompletelyNormalSpace`, and `PerfectlyNormalSpace` (for countable regular `D`).
* `countablyMetacompactSpace`: holds whenever `D` is countably metacompact.

## Concrete instantiations (all under CH, dispersion-free biconnected TPD countably metacompact)

* `MillerArensFort`: perfectly normal, non-metrizable (`D = ArensFort`).
* `MillerFranklinPower`: normal, non-completely-normal (`D = ℕ → FranklinRajagopalan`).
* `MillerMADPsi`: completely regular, non-normal (`D = MADPsiSpace`).
* `MillerScottArens`: Urysohn, non-functionally-Hausdorff, non-regular (`D = ScottArensSquare`).
* `MillerArensSquare`: Hausdorff, non-Urysohn (`D = ArensSquare`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample.S2MillerRefinements

/-- Every countable T₁ space is countably metacompact. -/
theorem countablyMetacompactSpace_of_countable_t1 {X : Type*} [TopologicalSpace X]
    [Countable X] [T1Space X] : CountablyMetacompactSpace X := by
  classical
  refine ⟨fun U _ hUo hU ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨∅, fun _ h ↦ h.elim, ?_, fun x ↦ isEmptyElim x, fun _ h ↦ h.elim⟩
    ext x
    exact isEmptyElim x
  obtain ⟨e, he⟩ := exists_surjective_nat X
  have hex (k : ℕ) : ∃ u ∈ U, e k ∈ u := mem_sUnion.mp (hU ▸ mem_univ (e k))
  let chosen (k : ℕ) : Set X := (hex k).choose
  have hchosen_mem (k : ℕ) : chosen k ∈ U := (hex k).choose_spec.1
  have hchosen_pt (k : ℕ) : e k ∈ chosen k := (hex k).choose_spec.2
  let V (k : ℕ) : Set X := chosen k \ (e '' (Finset.range k : Set ℕ))
  have hVo (k : ℕ) : IsOpen (V k) :=
    (hUo _ (hchosen_mem k)).sdiff ((Finset.finite_toSet (Finset.range k)).image e).isClosed
  refine ⟨range V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hVo k
  · apply eq_univ_of_forall
    intro x
    let k := Nat.find (he x)
    have hk : e k = x := Nat.find_spec (he x)
    refine mem_sUnion.mpr ⟨V k, mem_range_self k, hk ▸ hchosen_pt k, ?_⟩
    rintro ⟨j, hj, hje⟩
    have hjlt : j < k := Finset.mem_range.mp hj
    exact Nat.find_min (he x) hjlt hje
  · intro x
    obtain ⟨m, hm⟩ := he x
    let g : ℕ → range V := fun k ↦ ⟨V k, mem_range_self k⟩
    have hsub : {v : range V | x ∈ (v : Set X)} ⊆
        g '' (Finset.range (m + 1) : Set ℕ) := by
      rintro ⟨v, ⟨k, rfl⟩⟩ hxv
      have hkm : k ≤ m := by
        by_contra hlt
        have hmlt : m < k := Nat.lt_of_not_ge hlt
        exact hxv.2 ⟨m, Finset.mem_range.mpr hmlt, hm⟩
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), rfl⟩
    exact ((Finset.finite_toSet (Finset.range (m + 1))).image g).subset hsub
  · rintro _ ⟨k, rfl⟩
    exact ⟨chosen k, hchosen_mem k, Set.sdiff_subset⟩

/-! ### The punctured Miller set and the `MillerAttach` carrier -/

/-- `MillerBiconnectedSet` with `millerOffSeedPoint hCH` removed. -/
abbrev Punctured (hCH : continuum.{0} = aleph 1) : Type :=
  {x : MillerBiconnectedSet // x ≠ millerOffSeedPoint hCH}

/-- The carrier of the Miller separable-remainder attachment over `D`: the punctured Miller set
together with a copy of `D`. -/
inductive MillerAttach (hCH : continuum.{0} = aleph 1) (D : Type*) : Type _
  | old (x : Punctured hCH)
  | rem (d : D)

namespace MillerAttach

variable {hCH : continuum.{0} = aleph 1} {D : Type*}

/-- The concentric annuli around `millerOffSeedPoint hCH` used to attach `D`. -/
def ann (hCH : continuum.{0} = aleph 1) : MetricAnnuli MillerBiconnectedSet :=
  KModifiedMiller.annuli hCH

@[simp]
theorem ann_base (hCH : continuum.{0} = aleph 1) :
    (ann hCH).base = millerOffSeedPoint hCH := rfl

/-- A fixed dense sequence in a separable space `D`, returning `Option D` (`none` when `D` is
empty) so `TopologicalSpace (MillerAttach hCH D)` requires no `[Nonempty D]` instance. -/
def denseSeq (D : Type*) [TopologicalSpace D] [SeparableSpace D] : ℕ → Option D := by
  classical
  exact if h : Nonempty D then fun n ↦ some ((TopologicalSpace.exists_dense_seq D).choose n)
    else fun _ ↦ none

/-- Every nonempty open set in a separable space `D` contains `some d` for some term of
`denseSeq D`. -/
theorem exists_denseSeq_mem_open {D : Type*} [TopologicalSpace D] [SeparableSpace D]
    {U : Set D} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ n : ℕ, ∃ d ∈ U, denseSeq D n = some d := by
  classical
  have hne : Nonempty D := ⟨hUne.some⟩
  obtain ⟨n, hnU⟩ :=
    (TopologicalSpace.exists_dense_seq D).choose_spec.exists_mem_open hU hUne
  refine ⟨n, (TopologicalSpace.exists_dense_seq D).choose n, hnU, ?_⟩
  unfold denseSeq
  rw [dite_eq_left hne]

/-- The open ball in `MillerBiconnectedSet` assigned to `(n, k)` at scale `s`. -/
def slotBall (hCH : continuum.{0} = aleph 1) (n k : ℕ) (s : ℝ) : Set MillerBiconnectedSet :=
  Metric.ball ((ann hCH).center (Nat.pair n k)) (s * (ann hCH).rad (Nat.pair n k))

/-- The closed ball in `MillerBiconnectedSet` assigned to `(n, k)` at scale `s`. -/
def slotClosedBall (hCH : continuum.{0} = aleph 1) (n k : ℕ) (s : ℝ) : Set MillerBiconnectedSet :=
  Metric.closedBall ((ann hCH).center (Nat.pair n k)) (s * (ann hCH).rad (Nat.pair n k))

theorem slotBall_subset_annulus {n k : ℕ} {s : ℝ} (hs : s ≤ 2) :
    slotBall hCH n k s ⊆ (ann hCH).annulus (Nat.pair n k) := by
  have hle : s * (ann hCH).rad (Nat.pair n k) ≤ 2 * (ann hCH).rad (Nat.pair n k) :=
    mul_le_mul_of_nonneg_right hs ((ann hCH).rad_pos _).le
  exact (Metric.ball_subset_ball hle).trans ((ann hCH).ball_two_rad_subset_annulus _)

theorem slotClosedBall_subset_annulus {n k : ℕ} {s : ℝ} (hs : s ≤ 2) :
    slotClosedBall hCH n k s ⊆ (ann hCH).annulus (Nat.pair n k) := by
  have hle : s * (ann hCH).rad (Nat.pair n k) ≤ 2 * (ann hCH).rad (Nat.pair n k) :=
    mul_le_mul_of_nonneg_right hs ((ann hCH).rad_pos _).le
  exact (Metric.closedBall_subset_closedBall hle).trans
    ((ann hCH).closedBall_two_rad_subset_annulus _)

theorem eq_of_mem_annulus_pair {n₁ k₁ n₂ k₂ : ℕ} {z : MillerBiconnectedSet}
    (h1 : z ∈ (ann hCH).annulus (Nat.pair n₁ k₁))
    (h2 : z ∈ (ann hCH).annulus (Nat.pair n₂ k₂)) :
    n₁ = n₂ ∧ k₁ = k₂ := by
  have hpair : Nat.pair n₁ k₁ = Nat.pair n₂ k₂ := by
    by_contra hne
    exact disjoint_left.mp ((ann hCH).pairwise_disjoint_annulus hne) h1 h2
  have hunp := congrArg Nat.unpair hpair
  simpa only [Nat.unpair_pair, Prod.mk.injEq] using hunp

section TopologyDef

variable [TopologicalSpace D] [SeparableSpace D]

/-- Membership of the `n`-th dense sequence term in `U ⊆ D`. -/
def denseMem (U : Set D) (n : ℕ) : Prop :=
  ∃ d ∈ U, denseSeq D n = some d

/-- Evaluate `f : D → ℝ` on the `n`-th dense sequence term (or `0` when `D` is empty). -/
def evalDense (f : D → ℝ) (n : ℕ) : ℝ :=
  match denseSeq D n with
  | some d => f d
  | none => 0

/-- The collar set around `U ⊆ D` with ambient radius `ε` and ball scale `s`. -/
def collar (U : Set D) (ε s : ℝ) : Set (MillerAttach hCH D) :=
  {w | match w with
    | .rem d => d ∈ U
    | .old z =>
        z.val ∈ Metric.ball (millerOffSeedPoint hCH) ε ∧
        ∃ n k : ℕ, denseMem U n ∧ z.val ∈ slotBall hCH n k s}

theorem mem_collar_rem {U : Set D} {ε s : ℝ} {d : D} :
    MillerAttach.rem d ∈ collar (hCH := hCH) U ε s ↔ d ∈ U := Iff.rfl

theorem mem_collar_old {U : Set D} {ε s : ℝ} {z : Punctured hCH} :
    MillerAttach.old z ∈ collar (hCH := hCH) U ε s ↔
      z.val ∈ Metric.ball (millerOffSeedPoint hCH) ε ∧
        ∃ n k : ℕ, denseMem U n ∧ z.val ∈ slotBall hCH n k s := Iff.rfl

theorem collar_mono {U₁ U₂ : Set D} {ε₁ ε₂ s₁ s₂ : ℝ}
    (hU : U₁ ⊆ U₂) (hε : ε₁ ≤ ε₂) (hs : s₁ ≤ s₂) :
    collar (hCH := hCH) U₁ ε₁ s₁ ⊆ collar (hCH := hCH) U₂ ε₂ s₂ := by
  intro w hw
  cases w with
  | rem d => exact hU hw
  | old z =>
    obtain ⟨hzB, n, k, ⟨d, hdU, hseq⟩, hzb⟩ := hw
    refine ⟨Metric.ball_subset_ball hε hzB, n, k, ⟨d, hU hdU, hseq⟩, ?_⟩
    exact Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right hs ((ann hCH).rad_pos _).le) hzb

theorem collar_inter {U₁ U₂ : Set D} {ε₁ ε₂ s₁ s₂ : ℝ}
    (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1) :
    collar (hCH := hCH) U₁ ε₁ s₁ ∩ collar (hCH := hCH) U₂ ε₂ s₂ =
      collar (hCH := hCH) (U₁ ∩ U₂) (min ε₁ ε₂) (min s₁ s₂) := by
  ext w
  cases w with
  | rem d => simp [collar]
  | old z =>
    simp only [mem_inter_iff, mem_collar_old, Metric.mem_ball, lt_min_iff]
    constructor
    · rintro ⟨⟨hε1, n₁, k₁, ⟨d₁, hd1, hs1⟩, hb1⟩, ⟨hε2, n₂, k₂, ⟨d₂, hd2, hs2⟩, hb2⟩⟩
      obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair
        (slotBall_subset_annulus (hs₁.trans (by norm_num)) hb1)
        (slotBall_subset_annulus (hs₂.trans (by norm_num)) hb2)
      have hd12 : d₁ = d₂ := Option.some.inj (hs1.symm.trans hs2)
      subst hd12
      refine ⟨⟨hε1, hε2⟩, n₁, k₁, ⟨d₁, ⟨hd1, hd2⟩, hs1⟩, ?_⟩
      change dist z.val _ < min s₁ s₂ * (ann hCH).rad (Nat.pair n₁ k₁)
      rw [min_mul_of_nonneg _ _ ((ann hCH).rad_pos _).le]
      exact lt_min hb1 hb2
    · rintro ⟨⟨hε1, hε2⟩, n, k, ⟨d, ⟨hd1, hd2⟩, hseq⟩, hb⟩
      change dist z.val _ < min s₁ s₂ * (ann hCH).rad (Nat.pair n k) at hb
      rw [min_mul_of_nonneg _ _ ((ann hCH).rad_pos _).le, lt_min_iff] at hb
      exact ⟨⟨hε1, n, k, ⟨d, hd1, hseq⟩, hb.1⟩, ⟨hε2, n, k, ⟨d, hd2, hseq⟩, hb.2⟩⟩

theorem isOpen_old_preimage_collar (U : Set D) (ε s : ℝ) :
    IsOpen (MillerAttach.old ⁻¹' collar (hCH := hCH) U ε s) := by
  have heq : MillerAttach.old ⁻¹' collar (hCH := hCH) U ε s =
      Subtype.val ⁻¹' (Metric.ball (millerOffSeedPoint hCH) ε ∩
        ⋃ n : ℕ, ⋃ (_ : denseMem U n), ⋃ k : ℕ, slotBall hCH n k s) := by
    ext z
    simp [collar, mem_iUnion]
  rw [heq]
  refine (Metric.isOpen_ball.inter ?_).preimage continuous_subtypeVal
  exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun k ↦ Metric.isOpen_ball

/-- The open sets of `MillerAttach hCH D`: the trace on the punctured Miller set is open, and
every remainder point has a collar inside the set. -/
abbrev IsOpenSet (W : Set (MillerAttach hCH D)) : Prop :=
  IsOpen (MillerAttach.old ⁻¹' W) ∧
  ∀ d : D, MillerAttach.rem d ∈ W →
    ∃ (U : Set D) (ε s : ℝ), IsOpen U ∧ d ∈ U ∧ 0 < ε ∧ 0 < s ∧ s ≤ 1 ∧
      collar (hCH := hCH) U ε s ⊆ W

theorem IsOpenSet.inter {W₁ W₂ : Set (MillerAttach hCH D)} (h₁ : IsOpenSet W₁)
    (h₂ : IsOpenSet W₂) : IsOpenSet (W₁ ∩ W₂) := by
  refine ⟨h₁.1.inter h₂.1, fun d ⟨hd₁, hd₂⟩ ↦ ?_⟩
  obtain ⟨U₁, ε₁, s₁, hU₁, hdU₁, hε₁, hs₁, hs₁le, hsub₁⟩ := h₁.2 d hd₁
  obtain ⟨U₂, ε₂, s₂, hU₂, hdU₂, hε₂, hs₂, hs₂le, hsub₂⟩ := h₂.2 d hd₂
  refine ⟨U₁ ∩ U₂, min ε₁ ε₂, min s₁ s₂, hU₁.inter hU₂, ⟨hdU₁, hdU₂⟩,
    lt_min hε₁ hε₂, lt_min hs₁ hs₂, (min_le_left _ _).trans hs₁le, ?_⟩
  rw [← collar_inter hs₁le hs₂le]
  exact inter_subset_inter hsub₁ hsub₂

theorem isOpenSet_sUnion {S : Set (Set (MillerAttach hCH D))} (hS : ∀ W ∈ S, IsOpenSet W) :
    IsOpenSet (⋃₀ S) := by
  refine ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun W hW ↦ (hS W hW).1, ?_⟩
  rintro d ⟨W, hWS, hdW⟩
  obtain ⟨U, ε, s, hU, hdU, hε, hs, hsle, hsub⟩ := (hS W hWS).2 d hdW
  exact ⟨U, ε, s, hU, hdU, hε, hs, hsle, hsub.trans (subset_sUnion_of_mem hWS)⟩

instance instTopologicalSpace : TopologicalSpace (MillerAttach hCH D) where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦
    ⟨Set.univ, 1, 1, isOpen_univ, trivial, zero_lt_one, zero_lt_one, le_rfl, subset_univ _⟩⟩
  isOpen_inter _ _ := IsOpenSet.inter
  isOpen_sUnion _ := isOpenSet_sUnion

/-- Characterisation of open sets in `MillerAttach hCH D`. -/
theorem isOpen_iff {W : Set (MillerAttach hCH D)} :
    IsOpen W ↔
      IsOpen (MillerAttach.old ⁻¹' W) ∧
      ∀ d : D, MillerAttach.rem d ∈ W →
        ∃ (U : Set D) (ε s : ℝ), IsOpen U ∧ d ∈ U ∧ 0 < ε ∧ 0 < s ∧ s ≤ 1 ∧
          collar (hCH := hCH) U ε s ⊆ W := Iff.rfl

/-- Every collar `collar U ε s` with `U` open, `0 < ε`, `0 < s ≤ 1` is open. -/
theorem isOpen_collar {U : Set D} {ε s : ℝ}
    (hU : IsOpen U) (hε : 0 < ε) (hs : 0 < s) (hsle : s ≤ 1) :
    IsOpen (collar (hCH := hCH) U ε s) :=
  isOpen_iff.mpr ⟨isOpen_old_preimage_collar U ε s,
    fun _ hd ↦ ⟨U, ε, s, hU, hd, hε, hs, hsle, subset_rfl⟩⟩

/-- `MillerAttach.old` is an open embedding of `Punctured hCH`. -/
theorem isOpenEmbedding_old : IsOpenEmbedding (MillerAttach.old (hCH := hCH) (D := D)) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_def.mpr fun _ hW ↦ (isOpen_iff.mp hW).1
  · intro x y h; cases h; rfl
  · intro V hV
    refine isOpen_iff.mpr ⟨?_, fun _ hd ↦ by rcases hd with ⟨x, -, hx⟩; cases hx⟩
    convert hV
    ext x; simp

/-- `MillerAttach.rem` is a closed embedding of `D`. -/
theorem isClosedEmbedding_rem : IsClosedEmbedding (MillerAttach.rem (hCH := hCH) (D := D)) := by
  have hinj : Function.Injective (MillerAttach.rem (hCH := hCH) (D := D)) := by
    intro a b h; cases h; rfl
  have hind : IsInducing (MillerAttach.rem (hCH := hCH) (D := D)) := by
    rw [isInducing_iff]
    ext V
    constructor
    · intro hV
      refine ⟨collar (hCH := hCH) V 1 1, isOpen_collar hV zero_lt_one zero_lt_one le_rfl, ?_⟩
      ext _; rfl
    · rintro ⟨W, hW, rfl⟩
      rw [isOpen_iff_forall_mem_open]
      intro d hd
      obtain ⟨U, ε, s, hU, hdU, -, -, -, hsub⟩ := (isOpen_iff.mp hW).2 d hd
      exact ⟨U, fun y hy ↦ hsub (show MillerAttach.rem y ∈ collar U ε s from hy), hU, hdU⟩
  refine ⟨⟨hind, hinj⟩, ?_⟩
  have hcompl : (range (MillerAttach.rem (hCH := hCH) (D := D)))ᶜ =
      range (MillerAttach.old (hCH := hCH) (D := D)) := by
    ext w
    cases w <;> simp
  rw [← isOpen_compl_iff, hcompl]
  exact isOpenEmbedding_old.isOpen_range

theorem continuous_old : Continuous (MillerAttach.old (hCH := hCH) (D := D)) :=
  isOpenEmbedding_old.continuous

theorem continuous_rem : Continuous (MillerAttach.rem (hCH := hCH) (D := D)) :=
  isClosedEmbedding_rem.continuous

/-- Every nonempty collar meets `range MillerAttach.old`. -/
theorem exists_old_mem_collar {U : Set D} {ε s : ℝ}
    (hU : IsOpen U) (hUne : U.Nonempty) (hε : 0 < ε) (hs : 0 < s) :
    ∃ z : Punctured hCH, MillerAttach.old z ∈ collar (hCH := hCH) U ε s := by
  obtain ⟨n, d, hdU, hseq⟩ := exists_denseSeq_mem_open hU hUne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ann hCH).tendsto_outerRad ε hε
  have hmem_ball : (ann hCH).center (Nat.pair n N) ∈ Metric.ball (millerOffSeedPoint hCH) ε := by
    have hout : (ann hCH).outerRad (Nat.pair n N) < ε := by
      have h := hN (Nat.pair n N) (Nat.right_le_pair n N)
      rwa [Real.dist_eq, sub_zero, abs_of_pos ((ann hCH).outerRad_pos _)] at h
    exact Metric.mem_ball.mpr (((ann hCH).center_mem_annulus _).2.trans hout)
  let z : Punctured hCH := ⟨(ann hCH).center (Nat.pair n N), (ann hCH).center_ne_base _⟩
  refine ⟨z, hmem_ball, n, N, ⟨d, hdU, hseq⟩, ?_⟩
  exact Metric.mem_ball_self (mul_pos hs ((ann hCH).rad_pos _))

/-- `range MillerAttach.old` is dense in `MillerAttach hCH D`. -/
theorem denseRange_old : DenseRange (MillerAttach.old (hCH := hCH) (D := D)) := by
  refine dense_iff_inter_open.mpr fun W hW ⟨w, hwW⟩ ↦ ?_
  cases w with
  | old z => exact ⟨MillerAttach.old z, hwW, z, rfl⟩
  | rem d =>
    obtain ⟨U, ε, s, hU, hdU, hε, hs, -, hsub⟩ := (isOpen_iff.mp hW).2 d hwW
    obtain ⟨z, hzC⟩ := exists_old_mem_collar hU ⟨d, hdU⟩ hε hs
    exact ⟨MillerAttach.old z, hsub hzC, z, rfl⟩

/-- `MillerAttach hCH D` is nonempty. -/
instance instNonempty : Nonempty (MillerAttach hCH D) :=
  ⟨MillerAttach.old ⟨(ann hCH).center 0, (ann hCH).center_ne_base 0⟩⟩

omit [TopologicalSpace D] [SeparableSpace D] in
/-- `MillerAttach hCH D` is nontrivial. -/
theorem nontrivial : Nontrivial (MillerAttach hCH D) :=
  ⟨⟨MillerAttach.old ⟨(ann hCH).center 0, (ann hCH).center_ne_base 0⟩,
    MillerAttach.old ⟨(ann hCH).center 1, (ann hCH).center_ne_base 1⟩,
    fun h ↦ by
      have h01 : (ann hCH).center 0 = (ann hCH).center 1 := by
        injection h with h'
        exact congrArg Subtype.val h'
      exact Nat.zero_ne_one ((ann hCH).center_injective h01)⟩⟩

/-! ### Projection to `MillerBiconnectedSet`, connectedness, biconnectedness, TPD, `¬SC` -/

/-- The canonical projection collapsing `D` to `millerOffSeedPoint hCH`. -/
def proj : MillerAttach hCH D → MillerBiconnectedSet
  | .old x => x.val
  | .rem _ => millerOffSeedPoint hCH

/-- `proj` is continuous. -/
theorem continuous_proj : Continuous (proj (hCH := hCH) (D := D)) := by
  refine continuous_def.mpr fun V hV ↦ isOpen_iff.mpr ⟨?_, fun d hd ↦ ?_⟩
  · exact hV.preimage continuous_subtypeVal
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (millerOffSeedPoint hCH) hd
    refine ⟨Set.univ, ε, 1, isOpen_univ, trivial, hε, zero_lt_one, le_rfl, fun w hw ↦ ?_⟩
    cases w with
    | rem _ => exact hd
    | old z => exact hball hw.1

/-- `MillerAttach hCH D` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace (MillerAttach hCH D) := by
  let _ : BiconnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.biconnectedSpace hCH
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  have hcomp : IsPreconnected ({millerOffSeedPoint hCH}ᶜ : Set MillerBiconnectedSet) :=
    isPreconnected_compl_singleton_of_biconnected_not_dispersion
      (MillerBiconnectedSet.not_hasDispersionPoint hCH) (millerOffSeedPoint hCH)
  let _ : PreconnectedSpace (Punctured hCH) := isPreconnected_iff_preconnectedSpace.mp hcomp
  have hrange : IsPreconnected (range (MillerAttach.old (hCH := hCH) (D := D))) :=
    isPreconnected_range continuous_old
  refine ⟨?_⟩
  rw [← denseRange_old.closure_eq]
  exact hrange.closure

/-- `MillerAttach hCH D` is connected. -/
theorem connectedSpace : ConnectedSpace (MillerAttach hCH D) :=
  let _ := preconnectedSpace (hCH := hCH) (D := D)
  ⟨instNonempty⟩

/-- `MillerAttach hCH D` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (MillerAttach hCH D) := by
  intro hd
  obtain ⟨p, hp⟩ := hd.exists_point
  let _ : BiconnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.biconnectedSpace hCH
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  let _ : PreconnectedSpace MillerBiconnectedSet :=
    (MillerBiconnectedSet.connectedSpace hCH).toPreconnectedSpace
  have hinf : Infinite MillerBiconnectedSet := infinite_of_t1_nontrivial_preconnected
  cases p with
  | rem d =>
    have hcomp : IsPreconnected ({millerOffSeedPoint hCH}ᶜ : Set MillerBiconnectedSet) :=
      isPreconnected_compl_singleton_of_biconnected_not_dispersion
        (MillerBiconnectedSet.not_hasDispersionPoint hCH) (millerOffSeedPoint hCH)
    let _ : PreconnectedSpace (Punctured hCH) := isPreconnected_iff_preconnectedSpace.mp hcomp
    have hsub : range (MillerAttach.old (hCH := hCH) (D := D)) ⊆ {MillerAttach.rem d}ᶜ := by
      rintro _ ⟨x, rfl⟩ h
      cases h
    have hconn : IsPreconnected (range (MillerAttach.old (hCH := hCH) (D := D))) :=
      isPreconnected_range continuous_old
    have hnt : (range (MillerAttach.old (hCH := hCH) (D := D))).Nontrivial := by
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        (Set.finite_singleton (millerOffSeedPoint hCH)).infinite_compl.nontrivial
      exact ⟨MillerAttach.old ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, MillerAttach.old ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩,
        fun h ↦ hxy (by cases h; rfl)⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    exact huv (hp _ hsub hconn hu hv)
  | old z =>
    let F : Set MillerBiconnectedSet := {millerOffSeedPoint hCH, z.val}
    have hFfin : F.Finite := (Set.finite_singleton z.val).insert _
    have hFconn : IsPreconnected Fᶜ :=
      isPreconnected_compl_finite_of_t1_nontrivial_biconnected_not_dispersion
        (MillerBiconnectedSet.not_hasDispersionPoint hCH) hFfin
    let S : Set (Punctured hCH) := {w : Punctured hCH | w ≠ z}
    have hSconn : IsPreconnected S := by
      have himg : Subtype.val '' S = Fᶜ := by
        ext x
        simp only [mem_image, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff, F, S]
        constructor
        · rintro ⟨w, hw, rfl⟩ (h1 | h2)
          · exact w.property h1
          · exact hw (Subtype.ext h2)
        · intro hx
          push Not at hx
          exact ⟨⟨x, hx.1⟩, fun h ↦ hx.2 (congrArg Subtype.val h), rfl⟩
      have hind : IsInducing (Subtype.val : Punctured hCH → MillerBiconnectedSet) := ⟨rfl⟩
      exact hind.isPreconnected_image.mp (himg ▸ hFconn)
    have himg_conn : IsPreconnected (MillerAttach.old '' S : Set (MillerAttach hCH D)) :=
      hSconn.image MillerAttach.old continuous_old.continuousOn
    have himg_sub : (MillerAttach.old '' S : Set (MillerAttach hCH D)) ⊆ {MillerAttach.old z}ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ h
      cases h
      exact hw rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := hFfin.infinite_compl.nontrivial
    have hx' : x ≠ millerOffSeedPoint hCH ∧ x ≠ z.val := by
      simpa [F, not_or] using hx
    have hy' : y ≠ millerOffSeedPoint hCH ∧ y ≠ z.val := by
      simpa [F, not_or] using hy
    have hux : MillerAttach.old ⟨x, hx'.1⟩ ∈ (MillerAttach.old '' S : Set (MillerAttach hCH D)) :=
      ⟨⟨x, hx'.1⟩, fun h ↦ hx'.2 (congrArg Subtype.val h), rfl⟩
    have huy : MillerAttach.old ⟨y, hy'.1⟩ ∈ (MillerAttach.old '' S : Set (MillerAttach hCH D)) :=
      ⟨⟨y, hy'.1⟩, fun h ↦ hy'.2 (congrArg Subtype.val h), rfl⟩
    exact hxy (by
      have heq := hp _ himg_sub himg_conn hux huy
      cases heq
      rfl)

/-- `MillerAttach hCH D` is never strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (MillerAttach hCH D) := by
  have hnt : (range (proj (hCH := hCH) (D := D))).Nontrivial :=
    ⟨(ann hCH).center 0, ⟨MillerAttach.old ⟨(ann hCH).center 0, (ann hCH).center_ne_base 0⟩, rfl⟩,
      (ann hCH).center 1, ⟨MillerAttach.old ⟨(ann hCH).center 1, (ann hCH).center_ne_base 1⟩, rfl⟩,
      fun h ↦ Nat.zero_ne_one ((ann hCH).center_injective h)⟩
  exact not_stronglyConnectedSpace_of_nontrivial_range_to_miller continuous_proj hnt

/-- Fibres of `proj` are totally disconnected whenever `D` is totally disconnected. -/
theorem isTotallyDisconnected_proj_fiber [TotallyDisconnectedSpace D] (m : MillerBiconnectedSet) :
    IsTotallyDisconnected (proj (hCH := hCH) (D := D) ⁻¹' {m}) := by
  by_cases hm : m = millerOffSeedPoint hCH
  · subst hm
    have hfib : proj (hCH := hCH) (D := D) ⁻¹' {millerOffSeedPoint hCH} =
        range MillerAttach.rem := by
      ext w
      cases w with
      | old x => simp [proj, x.property]
      | rem _ => simp [proj]
    rw [hfib]
    intro s hs hsc x hx y hy
    let t : Set D := MillerAttach.rem ⁻¹' s
    have htc : IsPreconnected t := by
      have himg : MillerAttach.rem '' t = s := image_preimage_eq_of_subset hs
      exact isClosedEmbedding_rem.isInducing.isPreconnected_image.mp (himg ▸ hsc)
    obtain ⟨dx, rfl⟩ := hs hx
    obtain ⟨dy, rfl⟩ := hs hy
    exact congrArg MillerAttach.rem
      (TotallyDisconnectedSpace.isTotallyDisconnected_univ t (subset_univ t) htc hx hy)
  · intro s hs _ x hx y hy
    have hx' : proj x = m := hs hx
    have hy' : proj y = m := hs hy
    cases x with
    | rem _ => exact (hm hx'.symm).elim
    | old x =>
      cases y with
      | rem _ => exact (hm hy'.symm).elim
      | old y =>
        exact congrArg MillerAttach.old (Subtype.ext (hx'.trans hy'.symm))

/-- `MillerAttach hCH D` is biconnected whenever `D` is totally disconnected. -/
theorem biconnectedSpace [TotallyDisconnectedSpace D] :
    BiconnectedSpace (MillerAttach hCH D) := by
  let _ : PreconnectedSpace (MillerAttach hCH D) := preconnectedSpace
  refine biconnectedSpace_of_continuous_to_miller hCH continuous_proj ?_
    isTotallyDisconnected_proj_fiber
  intro x y hxy hseed
  cases x with
  | rem _ => exact (millerOffSeedPoint_notMem_seed hCH hseed).elim
  | old x =>
    cases y with
    | rem _ =>
      rw [hxy] at hseed
      exact (millerOffSeedPoint_notMem_seed hCH hseed).elim
    | old y => exact congrArg MillerAttach.old (Subtype.ext hxy)

/-- `MillerAttach hCH D` is totally path disconnected whenever `D` is totally disconnected. -/
theorem totallyPathDisconnectedSpace [TotallyDisconnectedSpace D] :
    TotallyPathDisconnectedSpace (MillerAttach hCH D) :=
  totallyPathDisconnectedSpace_of_continuous_to_miller hCH continuous_proj
    isTotallyDisconnected_proj_fiber

/-! ### Closure formulas for collars -/

theorem preimage_rem_closure_collar {U : Set D} {ε s : ℝ} (hsle : s ≤ 1) :
    MillerAttach.rem ⁻¹' closure (collar (hCH := hCH) U ε s) = closure U := by
  ext d
  simp only [mem_preimage, mem_closure_iff]
  constructor
  · intro hd V hV hdV
    obtain ⟨w, hwV, hwC⟩ := hd (collar (hCH := hCH) V 1 1)
      (isOpen_collar hV zero_lt_one zero_lt_one le_rfl) hdV
    cases w with
    | rem y => exact ⟨y, hwV, hwC⟩
    | old z =>
      obtain ⟨-, n, k, ⟨d₁, hd1, hs1⟩, hzb1⟩ := hwV
      obtain ⟨-, n', k', ⟨d₂, hd2, hs2⟩, hzb2⟩ := hwC
      obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair
        (slotBall_subset_annulus (by norm_num) hzb1)
        (slotBall_subset_annulus (hsle.trans (by norm_num)) hzb2)
      have h12 : d₁ = d₂ := Option.some.inj (hs1.symm.trans hs2)
      exact ⟨d₁, hd1, h12 ▸ hd2⟩
  · intro hd W hW hdW
    obtain ⟨V, δ, t, hV, hdV, hδ, ht, htle, hsub⟩ := (isOpen_iff.mp hW).2 d hdW
    obtain ⟨y, hyV, hyU⟩ := hd V hV hdV
    exact ⟨MillerAttach.rem y, hsub (show MillerAttach.rem y ∈ collar V δ t from hyV), hyU⟩

theorem old_mem_closure_collar {U : Set D} {ε s : ℝ}
    (hsle : s ≤ 1) {z : Punctured hCH}
    (hz : MillerAttach.old z ∈ closure (collar (hCH := hCH) U ε s)) :
    dist z.val (millerOffSeedPoint hCH) ≤ ε ∧
      ∃ n k : ℕ, denseMem U n ∧ z.val ∈ slotClosedBall hCH n k s := by
  have hdist : dist z.val (millerOffSeedPoint hCH) ≤ ε := by
    by_contra hgt
    push Not at hgt
    let G : Set (Punctured hCH) :=
      Subtype.val ⁻¹' {w : MillerBiconnectedSet | ε < dist w (millerOffSeedPoint hCH)}
    have hGo : IsOpen G :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).preimage
        continuous_subtypeVal
    obtain ⟨w, ⟨v, hvG, rfl⟩, hvC⟩ :=
      mem_closure_iff.mp hz (MillerAttach.old '' G) (isOpenEmbedding_old.isOpenMap _ hGo)
        ⟨z, hgt, rfl⟩
    exact not_lt_of_gt hvG (Metric.mem_ball.mp hvC.1)
  refine ⟨hdist, ?_⟩
  obtain ⟨δ, hδ, N, hN⟩ := (ann hCH).eventually_disjoint_annulus z.property
  let I : Finset ℕ := Finset.range N
  have hex : ∃ m ∈ I, z.val ∈ closure
      (⋃ (n : ℕ) (k : ℕ) (_ : Nat.pair n k = m) (_ : denseMem U n), slotBall hCH n k s) := by
    by_contra hnone
    push Not at hnone
    let F : Set MillerBiconnectedSet :=
      ⋃ m ∈ I, closure
        (⋃ (n : ℕ) (k : ℕ) (_ : Nat.pair n k = m) (_ : denseMem U n), slotBall hCH n k s)
    have hFcl : IsClosed F :=
      (Finset.finite_toSet I).isClosed_biUnion fun _ _ ↦ isClosed_closure
    let G : Set (Punctured hCH) :=
      Subtype.val ⁻¹' (Metric.ball z.val δ \ F)
    have hGo : IsOpen G := (Metric.isOpen_ball.sdiff hFcl).preimage continuous_subtypeVal
    have hzG : z ∈ G := by
      refine ⟨Metric.mem_ball_self hδ, ?_⟩
      simp only [F, mem_iUnion, exists_prop, not_exists, not_and]
      exact hnone
    obtain ⟨w, ⟨v, hvG, rfl⟩, hvC⟩ :=
      mem_closure_iff.mp hz (MillerAttach.old '' G) (isOpenEmbedding_old.isOpenMap _ hGo)
        ⟨z, hzG, rfl⟩
    obtain ⟨-, n, k, hnU, hvb⟩ := hvC
    by_cases hlt : Nat.pair n k < N
    · apply hvG.2
      refine mem_iUnion₂.mpr ⟨Nat.pair n k, Finset.mem_range.mpr hlt, subset_closure ?_⟩
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨rfl, mem_iUnion.mpr ⟨hnU, hvb⟩⟩⟩⟩
    · exact disjoint_left.mp (hN (Nat.pair n k) (Nat.le_of_not_lt hlt)) hvG.1
        (slotBall_subset_annulus (hsle.trans (by norm_num)) hvb)
  obtain ⟨m, -, hm⟩ := hex
  let nk := Nat.unpair m
  refine ⟨nk.1, nk.2, ?_⟩
  have hsub : (⋃ (n : ℕ) (k : ℕ) (_ : Nat.pair n k = m) (_ : denseMem U n),
      slotBall hCH n k s) ⊆
      ⋃ (_ : denseMem U nk.1), slotBall hCH nk.1 nk.2 s := by
    intro w hw
    simp only [mem_iUnion, exists_prop] at hw ⊢
    obtain ⟨n, k, hnk, hnU, hwb⟩ := hw
    have hunp : (n, k) = nk := by
      simpa only [nk, Nat.unpair_pair] using congrArg Nat.unpair hnk
    have h1 : n = nk.1 := congrArg Prod.fst hunp
    have h2 : k = nk.2 := congrArg Prod.snd hunp
    subst h1; subst h2
    exact ⟨hnU, hwb⟩
  have hm' := closure_mono hsub hm
  by_cases hnU : denseMem U nk.1
  · refine ⟨hnU, ?_⟩
    have heq : (⋃ (_ : denseMem U nk.1), slotBall hCH nk.1 nk.2 s) =
        slotBall hCH nk.1 nk.2 s := by simp [hnU]
    rw [heq] at hm'
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hm'
  · have hemp : (⋃ (_ : denseMem U nk.1), slotBall hCH nk.1 nk.2 s) = ∅ := by simp [hnU]
    rw [hemp, closure_empty] at hm'
    exact hm'.elim

/-! ### Separation axioms: T₂, T₂½, FH, Regular, Completely Regular, Normal, CN, PN -/

/-- `MillerAttach hCH D` is Hausdorff whenever `D` is Hausdorff. -/
theorem t2Space [T2Space D] : T2Space (MillerAttach hCH D) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hsep_old_rem (z : Punctured hCH) (d : D) :
      ∃ U V : Set (MillerAttach hCH D), IsOpen U ∧ IsOpen V ∧
        MillerAttach.old z ∈ U ∧ MillerAttach.rem d ∈ V ∧ Disjoint U V := by
    let ε : ℝ := dist z.val (millerOffSeedPoint hCH) / 2
    have hε : 0 < ε := half_pos (dist_pos.mpr z.property)
    let U : Set (MillerAttach hCH D) :=
      MillerAttach.old '' (Subtype.val ⁻¹' Metric.ball z.val ε)
    let V : Set (MillerAttach hCH D) := collar (hCH := hCH) Set.univ ε 1
    refine ⟨U, V,
      isOpenEmbedding_old.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtypeVal),
      isOpen_collar isOpen_univ hε zero_lt_one le_rfl,
      ⟨z, Metric.mem_ball_self hε, rfl⟩, trivial, ?_⟩
    refine disjoint_left.mpr fun w hwU hwV ↦ ?_
    obtain ⟨v, hvB, rfl⟩ := hwU
    have htri := dist_triangle z.val v.val (millerOffSeedPoint hCH)
    have h1 : dist z.val v.val < ε := by
      have hv : dist v.val z.val < ε := Metric.mem_ball.mp hvB
      rwa [dist_comm] at hv
    have h2 : dist v.val (millerOffSeedPoint hCH) < ε := Metric.mem_ball.mp hwV.1
    dsimp [ε] at h1 h2
    linarith
  cases x with
  | old z₁ =>
    cases y with
    | old z₂ =>
      have hne : z₁ ≠ z₂ := fun h ↦ hxy (congrArg MillerAttach.old h)
      obtain ⟨U, V, hU, hV, hz₁, hz₂, hdis⟩ := t2_separation hne
      exact ⟨MillerAttach.old '' U, MillerAttach.old '' V,
        isOpenEmbedding_old.isOpenMap _ hU, isOpenEmbedding_old.isOpenMap _ hV,
        ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩,
        disjoint_image_of_injective isOpenEmbedding_old.injective hdis⟩
    | rem d => exact hsep_old_rem z₁ d
  | rem d₁ =>
    cases y with
    | old z₂ =>
      obtain ⟨U, V, hU, hV, hz, hd, hdis⟩ := hsep_old_rem z₂ d₁
      exact ⟨V, U, hV, hU, hd, hz, hdis.symm⟩
    | rem d₂ =>
      have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg MillerAttach.rem h)
      obtain ⟨U, V, hU, hV, hd₁, hd₂, hdis⟩ := t2_separation hne
      refine ⟨collar (hCH := hCH) U 1 1, collar (hCH := hCH) V 1 1,
        isOpen_collar hU zero_lt_one zero_lt_one le_rfl,
        isOpen_collar hV zero_lt_one zero_lt_one le_rfl, hd₁, hd₂, ?_⟩
      rw [Set.disjoint_iff_inter_eq_empty, collar_inter le_rfl le_rfl, hdis.inter_eq]
      ext w
      cases w with
      | rem d => simp [collar]
      | old z => simp [collar, denseMem]

/-- `MillerAttach hCH D` is Urysohn whenever `D` is Urysohn. -/
theorem t25Space [T25Space D] : T25Space (MillerAttach hCH D) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hdisj_of {U V : Set (MillerAttach hCH D)} (hUo : IsOpen U) (hVo : IsOpen V)
      (hx : x ∈ U) (hy : y ∈ V) (hdis : Disjoint (closure U) (closure V)) :
      Disjoint ((𝓝 x).lift' closure) ((𝓝 y).lift' closure) :=
    Filter.disjoint_iff.mpr ⟨closure U, Filter.mem_lift' (hUo.mem_nhds hx),
      closure V, Filter.mem_lift' (hVo.mem_nhds hy), hdis⟩
  have hsep_old_rem (z : Punctured hCH) (d : D) :
      ∃ U V : Set (MillerAttach hCH D), IsOpen U ∧ IsOpen V ∧
        MillerAttach.old z ∈ U ∧ MillerAttach.rem d ∈ V ∧
        Disjoint (closure U) (closure V) := by
    let ε : ℝ := dist z.val (millerOffSeedPoint hCH) / 3
    have hε : 0 < ε := by positivity [dist_pos.mpr z.property]
    let U : Set (MillerAttach hCH D) :=
      MillerAttach.old '' (Subtype.val ⁻¹' Metric.ball z.val ε)
    let V : Set (MillerAttach hCH D) := collar (hCH := hCH) Set.univ ε 1
    refine ⟨U, V,
      isOpenEmbedding_old.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtypeVal),
      isOpen_collar isOpen_univ hε zero_lt_one le_rfl,
      ⟨z, Metric.mem_ball_self hε, rfl⟩, trivial, ?_⟩
    refine disjoint_left.mpr fun w hwU hwV ↦ ?_
    cases w with
    | rem d' =>
      obtain ⟨v, hvC, ⟨u, huB, rfl⟩⟩ :=
        mem_closure_iff.mp hwU (collar (hCH := hCH) Set.univ ε 1)
          (isOpen_collar isOpen_univ hε zero_lt_one le_rfl) trivial
      have htri := dist_triangle z.val u.val (millerOffSeedPoint hCH)
      have h1 : dist z.val u.val < ε := by
        have hu : dist u.val z.val < ε := Metric.mem_ball.mp huB
        rwa [dist_comm] at hu
      have h2 : dist u.val (millerOffSeedPoint hCH) < ε := Metric.mem_ball.mp hvC.1
      dsimp [ε] at h1 h2
      linarith [dist_pos.mpr z.property]
    | old v =>
      have hvV : dist v.val (millerOffSeedPoint hCH) ≤ ε :=
        (old_mem_closure_collar le_rfl hwV).1
      have hvU : dist v.val z.val ≤ ε := by
        by_contra hgt
        push Not at hgt
        let G : Set (Punctured hCH) :=
          Subtype.val ⁻¹' {u : MillerBiconnectedSet | ε < dist u z.val}
        have hGo : IsOpen G :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).preimage
            continuous_subtypeVal
        obtain ⟨w, ⟨u, huG, rfl⟩, ⟨u', hu'B, hu'eq⟩⟩ :=
          mem_closure_iff.mp hwU (MillerAttach.old '' G)
            (isOpenEmbedding_old.isOpenMap _ hGo) ⟨v, hgt, rfl⟩
        cases hu'eq
        exact not_lt_of_gt huG (Metric.mem_ball.mp hu'B)
      have htri := dist_triangle z.val v.val (millerOffSeedPoint hCH)
      rw [dist_comm z.val v.val] at htri
      dsimp [ε] at hvU hvV
      linarith [dist_pos.mpr z.property]
  cases x with
  | old z₁ =>
    cases y with
    | old z₂ =>
      have hne : z₁ ≠ z₂ := fun h ↦ hxy (congrArg MillerAttach.old h)
      have hne' : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
      have hdisj : Disjoint ((𝓝 z₁.val).lift' closure) ((𝓝 z₂.val).lift' closure) :=
        disjoint_lift'_closure_nhds.mpr hne'
      exact (tendsto_lift'_closure_nhds continuous_proj (MillerAttach.old z₁)).disjoint hdisj
        (tendsto_lift'_closure_nhds continuous_proj (MillerAttach.old z₂))
    | rem d =>
      obtain ⟨U, V, hU, hV, hz, hd, hdis⟩ := hsep_old_rem z₁ d
      exact hdisj_of hU hV hz hd hdis
  | rem d₁ =>
    cases y with
    | old z₂ =>
      obtain ⟨U, V, hU, hV, hz, hd, hdis⟩ := hsep_old_rem z₂ d₁
      exact hdisj_of hV hU hd hz hdis.symm
    | rem d₂ =>
      have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg MillerAttach.rem h)
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.mp (disjoint_lift'_closure_nhds.mpr hne)
      obtain ⟨U₀, hU₀nhds, hU₀cl⟩ := (Filter.mem_lift'_sets (monotone_closure D)).mp hA
      obtain ⟨V₀, hV₀nhds, hV₀cl⟩ := (Filter.mem_lift'_sets (monotone_closure D)).mp hB
      obtain ⟨U, hUU₀, hUo, hd₁U⟩ := mem_nhds_iff.mp hU₀nhds
      obtain ⟨V, hVV₀, hVo, hd₂V⟩ := mem_nhds_iff.mp hV₀nhds
      have hclUV : Disjoint (closure U) (closure V) :=
        hAB.mono ((closure_mono hUU₀).trans hU₀cl) ((closure_mono hVV₀).trans hV₀cl)
      have hUV : Disjoint U V := hclUV.mono subset_closure subset_closure
      refine hdisj_of (isOpen_collar hUo zero_lt_one zero_lt_one le_rfl)
        (isOpen_collar hVo zero_lt_one zero_lt_one le_rfl) hd₁U hd₂V ?_
      refine disjoint_left.mpr fun w hwU hwV ↦ ?_
      cases w with
      | rem d =>
        have h1 : d ∈ closure U := by
          rwa [← preimage_rem_closure_collar (hCH := hCH) (ε := 1) le_rfl]
        have h2 : d ∈ closure V := by
          rwa [← preimage_rem_closure_collar (hCH := hCH) (ε := 1) le_rfl]
        exact disjoint_left.mp hclUV h1 h2
      | old z =>
        obtain ⟨-, n₁, k₁, ⟨d₁, hd1, hs1⟩, hzb₁⟩ := old_mem_closure_collar le_rfl hwU
        obtain ⟨-, n₂, k₂, ⟨d₂, hd2, hs2⟩, hzb₂⟩ := old_mem_closure_collar le_rfl hwV
        obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair
          (slotClosedBall_subset_annulus (by norm_num) hzb₁)
          (slotClosedBall_subset_annulus (by norm_num) hzb₂)
        have h12 : d₁ = d₂ := Option.some.inj (hs1.symm.trans hs2)
        exact disjoint_left.mp hUV hd1 (h12 ▸ hd2)

/-- `MillerAttach hCH D` is regular whenever `D` is regular. -/
theorem regularSpace [RegularSpace D] : RegularSpace (MillerAttach hCH D) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun w U hU ↦ ?_
  obtain ⟨W, hWU, hWo, hwW⟩ := mem_nhds_iff.mp hU
  cases w with
  | old z =>
    have hzW : z ∈ MillerAttach.old ⁻¹' W := hwW
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (isOpen_iff.mp hWo).1
    have hzO : z.val ∈ O := by
      have : z ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ hzW
      exact this
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hOo z.val hzO
    let r : ℝ := min (δ / 2) (dist z.val (millerOffSeedPoint hCH) / 3)
    have hr : 0 < r := lt_min (half_pos hδ) (by positivity [dist_pos.mpr z.property])
    let B : Set (MillerAttach hCH D) :=
      MillerAttach.old '' (Subtype.val ⁻¹' Metric.ball z.val r)
    have hBo : IsOpen B :=
      isOpenEmbedding_old.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtypeVal)
    have hBnhds : B ∈ 𝓝 (MillerAttach.old z) := hBo.mem_nhds ⟨z, Metric.mem_ball_self hr, rfl⟩
    refine ⟨closure B, Filter.mem_of_superset hBnhds subset_closure, isClosed_closure, ?_⟩
    intro x hx
    apply hWU
    cases x with
    | rem d =>
      exfalso
      obtain ⟨v, hvC, ⟨u, huB, rfl⟩⟩ :=
        mem_closure_iff.mp hx (collar (hCH := hCH) Set.univ r 1)
          (isOpen_collar isOpen_univ hr zero_lt_one le_rfl) trivial
      have htri := dist_triangle z.val u.val (millerOffSeedPoint hCH)
      have h1 : dist z.val u.val < r := by
        have hu : dist u.val z.val < r := Metric.mem_ball.mp huB
        rwa [dist_comm] at hu
      have h2 : dist u.val (millerOffSeedPoint hCH) < r := Metric.mem_ball.mp hvC.1
      have hrle : r ≤ dist z.val (millerOffSeedPoint hCH) / 3 := min_le_right _ _
      linarith [dist_pos.mpr z.property]
    | old v =>
      have hv_le : dist v.val z.val ≤ r := by
        by_contra hgt
        push Not at hgt
        let G : Set (Punctured hCH) :=
          Subtype.val ⁻¹' {u : MillerBiconnectedSet | r < dist u z.val}
        have hGo : IsOpen G :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).preimage
            continuous_subtypeVal
        obtain ⟨w', ⟨u, huG, rfl⟩, ⟨u', hu'B, hu'eq⟩⟩ :=
          mem_closure_iff.mp hx (MillerAttach.old '' G)
            (isOpenEmbedding_old.isOpenMap _ hGo) ⟨v, hgt, rfl⟩
        cases hu'eq
        exact not_lt_of_gt huG (Metric.mem_ball.mp hu'B)
      have hvδ : dist v.val z.val < δ :=
        hv_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
      have hvO := hδO (Metric.mem_ball.mpr hvδ)
      exact (Set.ext_iff.mp hOeq v).mp hvO
  | rem d =>
    obtain ⟨V, ε, s, hVo, hdV, hε, hs, hsle, hsub⟩ := (isOpen_iff.mp hWo).2 d hwW
    obtain ⟨C, hCnhds, hCcl, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hdV)
    obtain ⟨V', hV'C, hV'o, hdV'⟩ := mem_nhds_iff.mp hCnhds
    have hV'cl : closure V' ⊆ V := (closure_minimal hV'C hCcl).trans hCV
    let B : Set (MillerAttach hCH D) := collar (hCH := hCH) V' (ε / 2) (s / 2)
    have hBo : IsOpen B :=
      isOpen_collar hV'o (half_pos hε) (half_pos hs) ((half_le_self hs.le).trans hsle)
    refine ⟨closure B, Filter.mem_of_superset (hBo.mem_nhds hdV') subset_closure,
      isClosed_closure, ?_⟩
    intro x hx
    apply hWU
    apply hsub
    cases x with
    | rem y =>
      have hy : y ∈ closure V' := by
        rwa [← preimage_rem_closure_collar (hCH := hCH) (ε := ε / 2)
          ((half_le_self hs.le).trans hsle)]
      exact hV'cl hy
    | old z =>
      obtain ⟨hdle, n, k, ⟨y, hyV', hseq⟩, hzb⟩ :=
        old_mem_closure_collar ((half_le_self hs.le).trans hsle) hx
      refine ⟨Metric.mem_ball.mpr (hdle.trans_lt (half_lt_self hε)), n, k,
        ⟨y, hV'cl (subset_closure hyV'), hseq⟩, ?_⟩
      have hlt : (s / 2) * (ann hCH).rad (Nat.pair n k) < s * (ann hCH).rad (Nat.pair n k) :=
        mul_lt_mul_of_pos_right (half_lt_self hs) ((ann hCH).rad_pos _)
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hzb).trans_lt hlt)

/-- Extend a continuous bounded function `f : D → ℝ` to a continuous function on
`MillerAttach hCH D`, vanishing outside `collar Set.univ ε s` and agreeing with `f` on `D`. -/
def bumpLift (f : C(D, ℝ)) (ε s : ℝ) : MillerAttach hCH D → ℝ
  | .rem d => f d
  | .old z => by
    classical
    exact if h : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k) then
      let n := h.choose
      let k := h.choose_spec.choose
      let r := s * (ann hCH).rad (Nat.pair n k)
      let bump := max 0 (min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) / r))
      let radCut := max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε)
      evalDense f n * bump * radCut
    else 0

omit [SeparableSpace D] in
theorem bumpLift_rem [SeparableSpace D] (f : C(D, ℝ)) (ε s : ℝ) (d : D) :
    bumpLift (hCH := hCH) f ε s (MillerAttach.rem d) = f d := rfl

theorem bumpLift_old_of_mem_annulus (f : C(D, ℝ)) (ε s : ℝ) {z : Punctured hCH} {n k : ℕ}
    (hz : z.val ∈ (ann hCH).annulus (Nat.pair n k)) :
    bumpLift (hCH := hCH) f ε s (MillerAttach.old z) =
      evalDense f n *
        max 0 (min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
          (s * (ann hCH).rad (Nat.pair n k)))) *
        max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε) := by
  classical
  have hex : ∃ n' k' : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n' k') := ⟨n, k, hz⟩
  dsimp only [bumpLift]
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := eq_of_mem_annulus_pair hex.choose_spec.choose_spec hz
  rw [h2, h1]

theorem bumpLift_old_of_not_annulus (f : C(D, ℝ)) (ε s : ℝ) {z : Punctured hCH}
    (hnot : ∀ n k : ℕ, z.val ∉ (ann hCH).annulus (Nat.pair n k)) :
    bumpLift (hCH := hCH) f ε s (MillerAttach.old z) = 0 := by
  classical
  dsimp only [bumpLift]
  apply dite_eq_right
  rintro ⟨n, k, h⟩
  exact hnot n k h

theorem bumpLift_old_eq_zero_of_not_slotBall (f : C(D, ℝ)) (ε s : ℝ) (hs : 0 < s)
    {z : Punctured hCH} (hnot : ∀ n k : ℕ, z.val ∉ slotBall hCH n k s) :
    bumpLift (hCH := hCH) f ε s (MillerAttach.old z) = 0 := by
  by_cases hex : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k)
  · obtain ⟨n, k, hzA⟩ := hex
    rw [bumpLift_old_of_mem_annulus f ε s hzA]
    have hge : s * (ann hCH).rad (Nat.pair n k) ≤
        dist z.val ((ann hCH).center (Nat.pair n k)) := by
      have h := hnot n k
      exact not_lt.mp h
    have hrpos : 0 < s * (ann hCH).rad (Nat.pair n k) := mul_pos hs ((ann hCH).rad_pos _)
    have hdiv : 2 ≤ 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
        (s * (ann hCH).rad (Nat.pair n k)) := by
      rw [le_div_iff₀ hrpos]
      linarith
    have hle0 : 2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
        (s * (ann hCH).rad (Nat.pair n k)) ≤ 0 := by linarith
    have hmin : min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
        (s * (ann hCH).rad (Nat.pair n k))) ≤ 0 := (min_le_right _ _).trans hle0
    rw [max_eq_left hmin, mul_zero, zero_mul]
  · push Not at hex
    exact bumpLift_old_of_not_annulus f ε s hex

theorem continuous_bumpLift (f : C(D, ℝ)) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hsle : s ≤ 1) :
    Continuous (bumpLift (hCH := hCH) f ε s) := by
  rw [continuous_iff_continuousAt]
  intro w
  cases w with
  | old z =>
    by_cases hex : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k)
    · obtain ⟨n, k, hzA⟩ := hex
      let G : Set (MillerAttach hCH D) :=
        MillerAttach.old '' (Subtype.val ⁻¹' (ann hCH).annulus (Nat.pair n k))
      have hGo : IsOpen G := isOpenEmbedding_old.isOpenMap _
        (((ann hCH).isOpen_annulus _).preimage continuous_subtypeVal)
      have hzG : MillerAttach.old z ∈ G := ⟨z, hzA, rfl⟩
      let g : MillerAttach hCH D → ℝ := fun u ↦
        evalDense f n *
          max 0 (min 1 (2 - 2 * dist (proj u) ((ann hCH).center (Nat.pair n k)) /
            (s * (ann hCH).rad (Nat.pair n k)))) *
          max 0 (1 - dist (proj u) (millerOffSeedPoint hCH) / ε)
      have hg : Continuous g := by
        unfold g
        refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
        · exact continuous_const.max (continuous_const.min (continuous_const.sub
            ((continuous_const.mul (continuous_proj.dist continuous_const)).div_const _)))
        · exact continuous_const.max (continuous_const.sub
            ((continuous_proj.dist continuous_const).div_const _))
      refine hg.continuousAt.congr (Filter.eventuallyEq_of_mem (hGo.mem_nhds hzG) ?_)
      rintro _ ⟨v, hvA, rfl⟩
      exact (bumpLift_old_of_mem_annulus f ε s hvA).symm
    · push Not at hex
      obtain ⟨δ, hδ, N, hN⟩ := (ann hCH).eventually_disjoint_annulus z.property
      let F : Set MillerBiconnectedSet :=
        ⋃ m ∈ Finset.range N, Metric.closedBall ((ann hCH).center m) (s * (ann hCH).rad m)
      have hFcl : IsClosed F :=
        (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
      have hzF : z.val ∉ F := by
        intro hmem
        obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp hmem
        have hA : z.val ∈ (ann hCH).annulus m :=
          (ann hCH).closedBall_two_rad_subset_annulus m
            (Metric.closedBall_subset_closedBall
              (mul_le_mul_of_nonneg_right (hsle.trans (by norm_num)) ((ann hCH).rad_pos m).le) hm)
        exact hex (Nat.unpair m).1 (Nat.unpair m).2 (by simpa [Nat.pair_unpair] using hA)
      let G : Set (MillerAttach hCH D) :=
        MillerAttach.old '' (Subtype.val ⁻¹' (Metric.ball z.val δ \ F))
      have hGo : IsOpen G := isOpenEmbedding_old.isOpenMap _
        ((Metric.isOpen_ball.sdiff hFcl).preimage continuous_subtypeVal)
      have hzG : MillerAttach.old z ∈ G := ⟨z, ⟨Metric.mem_ball_self hδ, hzF⟩, rfl⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventuallyEq_of_mem (hGo.mem_nhds hzG) ?_)
      rintro _ ⟨v, ⟨hvδ, hvF⟩, rfl⟩
      symm
      apply bumpLift_old_eq_zero_of_not_slotBall f ε s hs
      intro n k hvb
      by_cases hlt : Nat.pair n k < N
      · exact hvF (mem_iUnion₂.mpr ⟨Nat.pair n k, Finset.mem_range.mpr hlt,
          Metric.ball_subset_closedBall hvb⟩)
      · exact disjoint_left.mp (hN (Nat.pair n k) (Nat.le_of_not_lt hlt)) hvδ
          (slotBall_subset_annulus (hsle.trans (by norm_num)) hvb)
  | rem d =>
    rw [Metric.continuousAt_iff']
    intro η hη
    have hVopen : IsOpen (f ⁻¹' Metric.ball (f d) (η / 2)) :=
      Metric.isOpen_ball.preimage f.continuous
    have hdV : d ∈ f ⁻¹' Metric.ball (f d) (η / 2) := Metric.mem_ball_self (half_pos hη)
    let M : ℝ := |f d| + η / 2 + 1
    have hMpos : 0 < M := by positivity
    let δ : ℝ := min ε (ε * (η / (2 * M)))
    have hδ : 0 < δ := lt_min hε (mul_pos hε (div_pos hη (mul_pos two_pos hMpos)))
    let C : Set (MillerAttach hCH D) :=
      collar (hCH := hCH) (f ⁻¹' Metric.ball (f d) (η / 2)) δ (s / 2)
    have hCo : IsOpen C :=
      isOpen_collar hVopen hδ (half_pos hs) ((half_le_self hs.le).trans hsle)
    refine Filter.mem_of_superset (hCo.mem_nhds hdV) fun w hw ↦ ?_
    cases w with
    | rem y =>
      have hy : dist (f y) (f d) < η / 2 := hw
      exact hy.trans (half_lt_self hη)
    | old z =>
      change dist (bumpLift (hCH := hCH) f ε s (MillerAttach.old z))
        (bumpLift (hCH := hCH) f ε s (MillerAttach.rem d)) < η
      obtain ⟨hzδ, n, k, ⟨y, hyV, hseq⟩, hzb⟩ := hw
      have hzA : z.val ∈ (ann hCH).annulus (Nat.pair n k) :=
        slotBall_subset_annulus (((half_le_self hs.le).trans hsle).trans (by norm_num)) hzb
      rw [bumpLift_old_of_mem_annulus f ε s hzA, bumpLift_rem]
      have heval : evalDense f n = f y := by simp [evalDense, hseq]
      rw [heval]
      have hrpos : 0 < s * (ann hCH).rad (Nat.pair n k) := mul_pos hs ((ann hCH).rad_pos _)
      have hdiv_lt : 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
          (s * (ann hCH).rad (Nat.pair n k)) < 1 := by
        rw [div_lt_one hrpos]
        have h1 : dist z.val ((ann hCH).center (Nat.pair n k)) <
            (s / 2) * (ann hCH).rad (Nat.pair n k) := Metric.mem_ball.mp hzb
        linarith
      have hbump : max 0 (min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
          (s * (ann hCH).rad (Nat.pair n k)))) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hz_lt_ε : dist z.val (millerOffSeedPoint hCH) < ε :=
        (Metric.mem_ball.mp hzδ).trans_le (min_le_left _ _)
      have hcut_nonneg : 0 ≤ 1 - dist z.val (millerOffSeedPoint hCH) / ε := by
        have h1 : dist z.val (millerOffSeedPoint hCH) / ε ≤ 1 :=
          (div_le_one hε).mpr hz_lt_ε.le
        linarith
      have hcut_eq : max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε) =
          1 - dist z.val (millerOffSeedPoint hCH) / ε := max_eq_right hcut_nonneg
      rw [hbump, mul_one, hcut_eq]
      have hfn_diff : |f y - f d| < η / 2 := by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp hyV)
      have hfn_bound : |f y| ≤ M := by
        have htri : |f y| ≤ |f y - f d| + |f d| := by
          simpa [sub_add_cancel] using abs_add_le (f y - f d) (f d)
        dsimp [M]
        linarith
      have hratio : dist z.val (millerOffSeedPoint hCH) / ε < η / (2 * M) := by
        rw [div_lt_iff₀ hε]
        have h1 : dist z.val (millerOffSeedPoint hCH) < ε * (η / (2 * M)) :=
          (Metric.mem_ball.mp hzδ).trans_le (min_le_right _ _)
        linarith
      have hprod : |f y| * (dist z.val (millerOffSeedPoint hCH) / ε) < η / 2 := by
        calc |f y| * (dist z.val (millerOffSeedPoint hCH) / ε)
            ≤ M * (dist z.val (millerOffSeedPoint hCH) / ε) :=
              mul_le_mul_of_nonneg_right hfn_bound (div_nonneg dist_nonneg hε.le)
          _ < M * (η / (2 * M)) := mul_lt_mul_of_pos_left hratio hMpos
          _ = η / 2 := by field_simp [hMpos.ne']
      rw [Real.dist_eq]
      have heq : f y * (1 - dist z.val (millerOffSeedPoint hCH) / ε) - f d =
          (f y - f d) -
            f y * (dist z.val (millerOffSeedPoint hCH) / ε) := by ring
      rw [heq]
      have htri := abs_sub (f y - f d)
        (f y * (dist z.val (millerOffSeedPoint hCH) / ε))
      rw [abs_mul, abs_of_nonneg (div_nonneg dist_nonneg hε.le)] at htri
      linarith

/-- `MillerAttach hCH D` is functionally Hausdorff whenever `D` is functionally Hausdorff. -/
theorem functionallyHausdorffSpace [FunctionallyHausdorffSpace D] :
    FunctionallyHausdorffSpace (MillerAttach hCH D) := by
  rw [functionallyHausdorffSpace_iff_real]
  intro x y hxy
  cases x with
  | old z₁ =>
    cases y with
    | old z₂ =>
      have hne : z₁.val ≠ z₂.val := fun h ↦ hxy (congrArg MillerAttach.old (Subtype.ext h))
      refine ⟨⟨fun w ↦ dist (proj w) z₁.val, continuous_proj.dist continuous_const⟩, ?_⟩
      change dist z₁.val z₁.val ≠ dist z₂.val z₁.val
      rw [dist_self]
      exact (dist_pos.mpr hne.symm).ne
    | rem d =>
      refine ⟨⟨fun w ↦ dist (proj w) (millerOffSeedPoint hCH),
        continuous_proj.dist continuous_const⟩, ?_⟩
      change dist z₁.val (millerOffSeedPoint hCH) ≠
        dist (millerOffSeedPoint hCH) (millerOffSeedPoint hCH)
      rw [dist_self]
      exact (dist_pos.mpr z₁.property).ne'
  | rem d₁ =>
    cases y with
    | old z₂ =>
      refine ⟨⟨fun w ↦ dist (proj w) (millerOffSeedPoint hCH),
        continuous_proj.dist continuous_const⟩, ?_⟩
      change dist (millerOffSeedPoint hCH) (millerOffSeedPoint hCH) ≠
        dist z₂.val (millerOffSeedPoint hCH)
      rw [dist_self]
      exact (dist_pos.mpr z₂.property).ne
    | rem d₂ =>
      have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg MillerAttach.rem h)
      obtain ⟨f, hfd⟩ := functionallyHausdorffSpace_iff_real.mp ‹_› d₁ d₂ hne
      exact ⟨⟨bumpLift f 1 1, continuous_bumpLift f zero_lt_one zero_lt_one le_rfl⟩, hfd⟩

/-- `MillerAttach hCH D` is completely regular whenever `D` is completely regular. -/
theorem completelyRegularSpace [CompletelyRegularSpace D] :
    CompletelyRegularSpace (MillerAttach hCH D) where
  completely_regular x F hF hxF := by
    have hopen : IsOpen Fᶜ := hF.isOpen_compl
    cases x with
    | old z =>
      have hzF : z ∈ MillerAttach.old ⁻¹' Fᶜ := hxF
      obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (isOpen_iff.mp hopen).1
      have hzO : z.val ∈ O := by
        have : z ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ hzF
        exact this
      obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hOo z.val hzO
      let r : ℝ := min δ (dist z.val (millerOffSeedPoint hCH) / 2)
      have hr : 0 < r := lt_min hδ (half_pos (dist_pos.mpr z.property))
      let g : MillerAttach hCH D → ℝ := fun w ↦ min 1 (dist (proj w) z.val / r)
      have hg_cont : Continuous g :=
        continuous_const.min ((continuous_proj.dist continuous_const).div_const r)
      have hg_I (w : MillerAttach hCH D) : g w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (div_nonneg dist_nonneg hr.le), min_le_left _ _⟩
      refine ⟨fun w ↦ ⟨g w, hg_I w⟩, hg_cont.subtype_mk _, Subtype.ext ?_,
        fun y hyF ↦ Subtype.ext ?_⟩
      · change min 1 (dist z.val z.val / r) = 0
        rw [dist_self, zero_div, min_eq_right zero_le_one]
      · change min 1 (dist (proj y) z.val / r) = 1
        refine min_eq_left ((one_le_div hr).mpr ?_)
        cases y with
        | rem d =>
          change r ≤ dist (millerOffSeedPoint hCH) z.val
          rw [dist_comm]
          exact (min_le_right _ _).trans (half_le_self dist_nonneg)
        | old v =>
          by_contra hlt
          push Not at hlt
          have hvO : v.val ∈ O := hδO (Metric.mem_ball.mpr (hlt.trans_le (min_le_left _ _)))
          have hvFc : MillerAttach.old v ∈ Fᶜ := (Set.ext_iff.mp hOeq v).mp hvO
          exact hvFc hyF
    | rem d =>
      obtain ⟨U, ε, s, hUo, hdU, hε, hs, hsle, hsub⟩ := (isOpen_iff.mp hopen).2 d hxF
      obtain ⟨f₀, hf₀c, hf₀d, hf₀Uc⟩ :=
        CompletelyRegularSpace.completely_regular d Uᶜ hUo.isClosed_compl (not_not.mpr hdU)
      let f : C(D, ℝ) :=
        ⟨fun y ↦ 1 - (f₀ y : ℝ), continuous_const.sub (continuous_subtypeVal.comp hf₀c)⟩
      let h : MillerAttach hCH D → ℝ := fun w ↦ 1 - bumpLift f ε s w
      have hh_cont : Continuous h :=
        continuous_const.sub (continuous_bumpLift f hε hs hsle)
      have hbump_I (w : MillerAttach hCH D) :
          bumpLift (hCH := hCH) f ε s w ∈ Set.Icc (0 : ℝ) 1 := by
        cases w with
        | rem y =>
          change 1 - (f₀ y : ℝ) ∈ Set.Icc (0 : ℝ) 1
          exact ⟨sub_nonneg.mpr (f₀ y).property.2, by linarith [(f₀ y).property.1]⟩
        | old z =>
          by_cases hex : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k)
          · obtain ⟨n, k, hzA⟩ := hex
            rw [bumpLift_old_of_mem_annulus f ε s hzA]
            have hf_I : evalDense f n ∈ Set.Icc (0 : ℝ) 1 := by
              unfold evalDense
              cases hseq : denseSeq D n with
              | none => exact ⟨le_rfl, zero_le_one⟩
              | some y =>
                change 1 - (f₀ y : ℝ) ∈ Set.Icc (0 : ℝ) 1
                exact ⟨sub_nonneg.mpr (f₀ y).property.2, by linarith [(f₀ y).property.1]⟩
            have hb0 : 0 ≤ max 0 (min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
                (s * (ann hCH).rad (Nat.pair n k)))) := le_max_left _ _
            have hb1 : max 0 (min 1 (2 - 2 * dist z.val ((ann hCH).center (Nat.pair n k)) /
                (s * (ann hCH).rad (Nat.pair n k)))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
            have hc0 : 0 ≤ max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε) := le_max_left _ _
            have hc1 : max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε) ≤ 1 :=
              max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := z.val)
                (y := millerOffSeedPoint hCH)) hε.le])
            constructor
            · exact mul_nonneg (mul_nonneg hf_I.1 hb0) hc0
            · calc evalDense f n * _ * _ ≤ 1 * 1 * 1 :=
                    mul_le_mul (mul_le_mul hf_I.2 hb1 hb0 zero_le_one) hc1 hc0 (by norm_num)
                _ = 1 := by norm_num
          · push Not at hex
            rw [bumpLift_old_of_not_annulus f ε s hex]
            exact ⟨le_rfl, zero_le_one⟩
      have hh_I (w : MillerAttach hCH D) : h w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (hbump_I w).2, by linarith [(hbump_I w).1]⟩
      refine ⟨fun w ↦ ⟨h w, hh_I w⟩, hh_cont.subtype_mk _, Subtype.ext ?_,
        fun y hyF ↦ Subtype.ext ?_⟩
      · change 1 - (1 - (f₀ d : ℝ)) = 0
        have : (f₀ d : ℝ) = 0 := congrArg Subtype.val hf₀d
        linarith
      · change 1 - bumpLift f ε s y = 1
        suffices hb0 : bumpLift (hCH := hCH) f ε s y = 0 by linarith
        cases y with
        | rem d' =>
          have hd'U : d' ∉ U := fun hmem ↦
            hsub (show MillerAttach.rem d' ∈ collar U ε s from hmem) hyF
          have h1 : (f₀ d' : ℝ) = 1 := congrArg Subtype.val (hf₀Uc hd'U)
          change 1 - (f₀ d' : ℝ) = 0
          linarith
        | old z =>
          by_cases hball : z.val ∈ Metric.ball (millerOffSeedPoint hCH) ε
          · by_cases hslot : ∃ n k : ℕ, z.val ∈ slotBall hCH n k s
            · obtain ⟨n, k, hzb⟩ := hslot
              have hzA : z.val ∈ (ann hCH).annulus (Nat.pair n k) :=
                slotBall_subset_annulus (hsle.trans (by norm_num)) hzb
              rw [bumpLift_old_of_mem_annulus f ε s hzA]
              have hf0 : evalDense f n = 0 := by
                unfold evalDense
                cases hseq : denseSeq D n with
                | none => rfl
                | some y =>
                  have hyU : y ∉ U := fun hy ↦
                    hsub (show MillerAttach.old z ∈ collar U ε s from
                      ⟨hball, n, k, ⟨y, hy, hseq⟩, hzb⟩) hyF
                  have h1 : (f₀ y : ℝ) = 1 := congrArg Subtype.val (hf₀Uc hyU)
                  change 1 - (f₀ y : ℝ) = 0
                  linarith
              rw [hf0, zero_mul, zero_mul]
            · push Not at hslot
              exact bumpLift_old_eq_zero_of_not_slotBall f ε s hs hslot
          · by_cases hex : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k)
            · obtain ⟨n, k, hzA⟩ := hex
              rw [bumpLift_old_of_mem_annulus f ε s hzA]
              have hge : ε ≤ dist z.val (millerOffSeedPoint hCH) := not_lt.mp hball
              have hdiv : 1 ≤ dist z.val (millerOffSeedPoint hCH) / ε := (one_le_div hε).mpr hge
              have hcut0 : max 0 (1 - dist z.val (millerOffSeedPoint hCH) / ε) = 0 :=
                max_eq_left (by linarith)
              rw [hcut0, mul_zero]
            · push Not at hex
              exact bumpLift_old_of_not_annulus f ε s hex

/-! ### Shared separation step for `NormalSpace` and `CompletelyNormalSpace` -/

/-- Given separated sets `A, B` in `MillerAttach hCH D` whose traces on `D` have disjoint open
neighbourhoods `U₀, V₀` in `D`, there is an open `W ⊇ A ∩ range rem` with
`Disjoint (closure W) B`. -/
private theorem exists_open_cover_rem_disjoint_closure {A B : Set (MillerAttach hCH D)}
    (hAB : Disjoint A (closure B))
    {U₀ V₀ : Set D} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : MillerAttach.rem ⁻¹' A ⊆ U₀) (hBV₀ : MillerAttach.rem ⁻¹' B ⊆ V₀) :
    ∃ W : Set (MillerAttach hCH D), IsOpen W ∧ A ∩ range MillerAttach.rem ⊆ W ∧
      Disjoint (closure W) B := by
  have hclU₀ : Disjoint (closure U₀) V₀ := hUV₀.closure_left hV₀
  have hex : ∀ d ∈ MillerAttach.rem ⁻¹' A,
      ∃ (V : Set D) (ε s : ℝ), IsOpen V ∧ d ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧ 0 < s ∧ s ≤ 1 ∧
        Disjoint (collar (hCH := hCH) V ε s) (closure B) := by
    intro d hdA
    have hdnot : MillerAttach.rem d ∈ (closure B)ᶜ := disjoint_left.mp hAB hdA
    obtain ⟨V, ε, s, hVo, hdV, hε, hs, hsle, hsub⟩ :=
      (isOpen_iff.mp isClosed_closure.isOpen_compl).2 d hdnot
    refine ⟨V ∩ U₀, ε, s, hVo.inter hU₀, ⟨hdV, hAU₀ hdA⟩, inter_subset_right, hε, hs, hsle, ?_⟩
    exact disjoint_compl_left.mono_left
      ((collar_mono inter_subset_left le_rfl le_rfl).trans hsub)
  choose V ε s hVo hdV hVU₀ hε hs hsle hdisj using hex
  let W : Set (MillerAttach hCH D) :=
    ⋃ (d : D) (hd : d ∈ MillerAttach.rem ⁻¹' A),
      collar (hCH := hCH) (V d hd) (ε d hd / 2) (s d hd / 2)
  have hWo : IsOpen W := isOpen_iUnion fun d ↦ isOpen_iUnion fun hd ↦
    isOpen_collar (hVo d hd) (half_pos (hε d hd)) (half_pos (hs d hd))
      ((half_le_self (hs d hd).le).trans (hsle d hd))
  have hAW : A ∩ range MillerAttach.rem ⊆ W := by
    rintro _ ⟨hwA, d, rfl⟩
    exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hwA, hdV d hwA⟩⟩
  refine ⟨W, hWo, hAW, disjoint_left.mpr fun w hwcl hwB ↦ ?_⟩
  cases w with
  | rem y =>
    obtain ⟨x, hxV₀, hxW⟩ := mem_closure_iff.mp hwcl (collar (hCH := hCH) V₀ 1 1)
      (isOpen_collar hV₀ zero_lt_one zero_lt_one le_rfl) (hBV₀ hwB)
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hxW
    cases x with
    | rem y' => exact disjoint_left.mp hUV₀ (hVU₀ d hd hxd) hxV₀
    | old z =>
      obtain ⟨-, n₁, k₁, ⟨y₁, hy₁, hs₁⟩, hzb₁⟩ := hxV₀
      obtain ⟨-, n₂, k₂, ⟨y₂, hy₂, hs₂⟩, hzb₂⟩ := hxd
      obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair
        (slotBall_subset_annulus (by norm_num) hzb₁)
        (slotBall_subset_annulus
          (((half_le_self (hs d hd).le).trans (hsle d hd)).trans (by norm_num)) hzb₂)
      have h12 : y₁ = y₂ := Option.some.inj (hs₁.symm.trans hs₂)
      exact disjoint_left.mp hUV₀ (hVU₀ d hd (h12 ▸ hy₂)) hy₁
  | old z =>
    by_cases hexA : ∃ n k : ℕ, z.val ∈ (ann hCH).annulus (Nat.pair n k)
    · obtain ⟨n, k, hzA⟩ := hexA
      have hfar : ∃ ρ > 0, ∀ d (hd : d ∈ MillerAttach.rem ⁻¹' A),
          ∀ v : Punctured hCH,
            MillerAttach.old v ∈ collar (hCH := hCH) (V d hd) (ε d hd / 2) (s d hd / 2) →
            v.val ∈ (ann hCH).annulus (Nat.pair n k) →
            ρ ≤ dist z.val v.val := by
        by_cases hcenter : z.val = (ann hCH).center (Nat.pair n k)
        · refine ⟨1, zero_lt_one, fun d hd v hvC hvA ↦ ?_⟩
          exfalso
          obtain ⟨hvB, n', k', hn'V, hvb⟩ := hvC
          obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair hvA
            (slotBall_subset_annulus
              (((half_le_self (hs d hd).le).trans (hsle d hd)).trans (by norm_num)) hvb)
          have hzB : z.val ∈ Metric.ball (millerOffSeedPoint hCH) (ε d hd) :=
            (ann hCH).annulus_subset_ball_of_inter_half ⟨v.val, hvA, hvB⟩ hzA
          have hzb : z.val ∈ slotBall hCH n k (s d hd) := by
            rw [hcenter]
            exact Metric.mem_ball_self (mul_pos (hs d hd) ((ann hCH).rad_pos _))
          exact disjoint_left.mp (hdisj d hd)
            (show MillerAttach.old z ∈ collar (V d hd) (ε d hd) (s d hd) from
              ⟨hzB, n, k, hn'V, hzb⟩) (subset_closure hwB)
        · let ρ : ℝ := dist z.val ((ann hCH).center (Nat.pair n k)) / 2
          have hρ : 0 < ρ := half_pos (dist_pos.mpr hcenter)
          refine ⟨ρ, hρ, fun d hd v hvC hvA ↦ ?_⟩
          obtain ⟨hvB, n', k', hn'V, hvb⟩ := hvC
          obtain ⟨rfl, rfl⟩ := eq_of_mem_annulus_pair hvA
            (slotBall_subset_annulus
              (((half_le_self (hs d hd).le).trans (hsle d hd)).trans (by norm_num)) hvb)
          have hzB : z.val ∈ Metric.ball (millerOffSeedPoint hCH) (ε d hd) :=
            (ann hCH).annulus_subset_ball_of_inter_half ⟨v.val, hvA, hvB⟩ hzA
          have hnot_in : z.val ∉ slotBall hCH n k (s d hd) := fun hzb ↦
            disjoint_left.mp (hdisj d hd)
              (show MillerAttach.old z ∈ collar (V d hd) (ε d hd) (s d hd) from
                ⟨hzB, n, k, hn'V, hzb⟩) (subset_closure hwB)
          have hge : s d hd * (ann hCH).rad (Nat.pair n k) ≤
              dist z.val ((ann hCH).center (Nat.pair n k)) := not_lt.mp hnot_in
          have hvlt : dist v.val ((ann hCH).center (Nat.pair n k)) <
              (s d hd / 2) * (ann hCH).rad (Nat.pair n k) := Metric.mem_ball.mp hvb
          have htri := dist_triangle z.val v.val ((ann hCH).center (Nat.pair n k))
          dsimp [ρ]
          linarith
      obtain ⟨ρ, hρ, hρfar⟩ := hfar
      let G : Set (MillerAttach hCH D) :=
        MillerAttach.old ''
          (Subtype.val ⁻¹' ((ann hCH).annulus (Nat.pair n k) ∩ Metric.ball z.val ρ))
      have hGo : IsOpen G := isOpenEmbedding_old.isOpenMap _
        ((((ann hCH).isOpen_annulus _).inter Metric.isOpen_ball).preimage continuous_subtypeVal)
      obtain ⟨w, ⟨v, ⟨hvA, hvρ⟩, rfl⟩, hvW⟩ :=
        mem_closure_iff.mp hwcl G hGo ⟨z, ⟨hzA, Metric.mem_ball_self hρ⟩, rfl⟩
      obtain ⟨d, hd, hvd⟩ := mem_iUnion₂.mp hvW
      have h1 := hρfar d hd v hvd hvA
      have h2 : dist z.val v.val < ρ := by simpa [dist_comm] using Metric.mem_ball.mp hvρ
      linarith
    · push Not at hexA
      obtain ⟨δ, hδ, N, hN⟩ := (ann hCH).eventually_disjoint_annulus z.property
      let F : Set MillerBiconnectedSet :=
        ⋃ m ∈ Finset.range N, Metric.closedBall ((ann hCH).center m) ((ann hCH).rad m)
      have hFcl : IsClosed F :=
        (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
      have hzF : z.val ∉ F := by
        intro hmem
        obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp hmem
        have hA : z.val ∈ (ann hCH).annulus m :=
          (ann hCH).closedBall_two_rad_subset_annulus m
            (Metric.closedBall_subset_closedBall (by linarith [(ann hCH).rad_pos m]) hm)
        exact hexA (Nat.unpair m).1 (Nat.unpair m).2 (by simpa [Nat.pair_unpair] using hA)
      let G : Set (MillerAttach hCH D) :=
        MillerAttach.old '' (Subtype.val ⁻¹' (Metric.ball z.val δ \ F))
      have hGo : IsOpen G := isOpenEmbedding_old.isOpenMap _
        ((Metric.isOpen_ball.sdiff hFcl).preimage continuous_subtypeVal)
      obtain ⟨w, ⟨v, ⟨hvδ, hvF⟩, rfl⟩, hvW⟩ :=
        mem_closure_iff.mp hwcl G hGo ⟨z, ⟨Metric.mem_ball_self hδ, hzF⟩, rfl⟩
      obtain ⟨d, hd, -, n, k, -, hvb⟩ := mem_iUnion₂.mp hvW
      have hvb1 : v.val ∈ Metric.closedBall ((ann hCH).center (Nat.pair n k))
          ((ann hCH).rad (Nat.pair n k)) := by
        have h1 : v.val ∈ Metric.ball ((ann hCH).center (Nat.pair n k))
            (1 * (ann hCH).rad (Nat.pair n k)) :=
          Metric.ball_subset_ball
            (mul_le_mul_of_nonneg_right ((half_le_self (hs d hd).le).trans (hsle d hd))
              ((ann hCH).rad_pos _).le) hvb
        rw [one_mul] at h1
        exact Metric.ball_subset_closedBall h1
      by_cases hlt : Nat.pair n k < N
      · exact hvF (mem_iUnion₂.mpr ⟨Nat.pair n k, Finset.mem_range.mpr hlt, hvb1⟩)
      · exact disjoint_left.mp (hN (Nat.pair n k) (Nat.le_of_not_lt hlt)) hvδ
          ((ann hCH).closedBall_two_rad_subset_annulus _
            (Metric.closedBall_subset_closedBall (by linarith [(ann hCH).rad_pos (Nat.pair n k)])
              hvb1))

/-- Standard countable interleaving separating `A` and `B` from countable open covers whose
closures miss the opposite set. -/
private theorem exists_disjoint_open_of_countable_covers {X : Type*} [TopologicalSpace X]
    {A B : Set X} {U V : ℕ → Set X}
    (hUo : ∀ n, IsOpen (U n)) (hVo : ∀ n, IsOpen (V n))
    (hAU : A ⊆ ⋃ n, U n) (hBV : B ⊆ ⋃ n, V n)
    (hUB : ∀ n, Disjoint (closure (U n)) B) (hVA : ∀ n, Disjoint (closure (V n)) A) :
    ∃ G H : Set X, IsOpen G ∧ IsOpen H ∧ A ⊆ G ∧ B ⊆ H ∧ Disjoint G H := by
  let G : Set X := ⋃ n : ℕ, U n \ ⋃ k ≤ n, closure (V k)
  let H : Set X := ⋃ n : ℕ, V n \ ⋃ k ≤ n, closure (U k)
  have hGo : IsOpen G := isOpen_iUnion fun n ↦
    (hUo n).sdiff (isClosed_biUnion_finset (s := Finset.range (n + 1))
      (f := fun k ↦ closure (V k)) (fun _ _ ↦ isClosed_closure) |> fun hc ↦ by
        convert hc using 1
        ext x; simp)
  have hHo : IsOpen H := isOpen_iUnion fun n ↦
    (hVo n).sdiff (isClosed_biUnion_finset (s := Finset.range (n + 1))
      (f := fun k ↦ closure (U k)) (fun _ _ ↦ isClosed_closure) |> fun hc ↦ by
        convert hc using 1
        ext x; simp)
  refine ⟨G, H, hGo, hHo, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, han⟩ := mem_iUnion.mp (hAU ha)
    refine mem_iUnion.mpr ⟨n, han, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hcl
    exact disjoint_left.mp (hVA k) hcl ha
  · intro b hb
    obtain ⟨n, hbn⟩ := mem_iUnion.mp (hBV hb)
    refine mem_iUnion.mpr ⟨n, hbn, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hcl
    exact disjoint_left.mp (hUB k) hcl hb
  · refine disjoint_left.mpr fun x hxG hxH ↦ ?_
    obtain ⟨n, hxn, hxnotV⟩ := mem_iUnion.mp hxG
    obtain ⟨m, hxm, hxnotU⟩ := mem_iUnion.mp hxH
    rcases le_total m n with hmn | hnm
    · exact hxnotV (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, subset_closure hxm⟩⟩)
    · exact hxnotU (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnm, subset_closure hxn⟩⟩)

/-- Countable open cover of `A ∩ range old` with closures missing `B`, whenever
`Disjoint A (closure B)`. -/
private theorem exists_countable_cover_old_disjoint_closure {A B : Set (MillerAttach hCH D)}
    (hAB : Disjoint A (closure B)) :
    ∃ U : ℕ → Set (MillerAttach hCH D), (∀ n, IsOpen (U n)) ∧
      A ∩ range MillerAttach.old ⊆ ⋃ n, U n ∧ ∀ n, Disjoint (closure (U n)) B := by
  classical
  have hpt : ∀ z ∈ MillerAttach.old ⁻¹' A,
      ∃ r > 0, r < dist z.val (millerOffSeedPoint hCH) / 3 ∧
        Disjoint (closure (MillerAttach.old '' (Subtype.val ⁻¹' Metric.ball z.val r) :
          Set (MillerAttach hCH D))) B := by
    intro z hzA
    have hznot : MillerAttach.old z ∈ (closure B)ᶜ := disjoint_left.mp hAB hzA
    obtain ⟨O, hOo, hOeq⟩ :=
      isOpen_induced_iff.mp (isOpen_iff (hCH := hCH) (D := D) |>.mp isClosed_closure.isOpen_compl).1
    have hzO : z.val ∈ O := by
      have : z ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ hznot
      exact this
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hOo z.val hzO
    let r : ℝ := min (δ / 2) (dist z.val (millerOffSeedPoint hCH) / 4)
    have hr : 0 < r := lt_min (half_pos hδ) (by positivity [dist_pos.mpr z.property])
    have hrlt : r < dist z.val (millerOffSeedPoint hCH) / 3 := by
      have h1 : r ≤ dist z.val (millerOffSeedPoint hCH) / 4 := min_le_right _ _
      linarith [dist_pos.mpr z.property]
    refine ⟨r, hr, hrlt, disjoint_left.mpr fun w hwcl hwB ↦ ?_⟩
    cases w with
    | rem d =>
      obtain ⟨v, hvC, ⟨u, huB, rfl⟩⟩ :=
        mem_closure_iff.mp hwcl (collar (hCH := hCH) Set.univ r 1)
          (isOpen_collar isOpen_univ hr zero_lt_one le_rfl) trivial
      have htri := dist_triangle z.val u.val (millerOffSeedPoint hCH)
      have h1 : dist z.val u.val < r := by
        have hu : dist u.val z.val < r := Metric.mem_ball.mp huB
        rwa [dist_comm] at hu
      have h2 : dist u.val (millerOffSeedPoint hCH) < r := Metric.mem_ball.mp hvC.1
      linarith
    | old v =>
      have hvle : dist v.val z.val ≤ r := by
        by_contra hgt
        push Not at hgt
        let G : Set (Punctured hCH) :=
          Subtype.val ⁻¹' {u : MillerBiconnectedSet | r < dist u z.val}
        have hGo : IsOpen G :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).preimage
            continuous_subtypeVal
        obtain ⟨w', ⟨u, huG, rfl⟩, ⟨u', hu'B, hu'eq⟩⟩ :=
          mem_closure_iff.mp hwcl (MillerAttach.old '' G)
            (isOpenEmbedding_old.isOpenMap _ hGo) ⟨v, hgt, rfl⟩
        cases hu'eq
        exact not_lt_of_gt huG (Metric.mem_ball.mp hu'B)
      have hvO : v.val ∈ O :=
        hδO (Metric.mem_ball.mpr (hvle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))))
      have hvnot : MillerAttach.old v ∈ (closure B)ᶜ := (Set.ext_iff.mp hOeq v).mp hvO
      exact hvnot (subset_closure hwB)
  let _ : SecondCountableTopology (Punctured hCH) := inferInstance
  let ℬ : Set (Set (Punctured hCH)) :=
    {V | IsOpen V ∧ Disjoint (closure (MillerAttach.old '' V : Set (MillerAttach hCH D))) B}
  have hcov : MillerAttach.old ⁻¹' A ⊆ ⋃₀ ℬ := by
    intro z hzA
    obtain ⟨r, hr, -, hdis⟩ := hpt z hzA
    exact ⟨Subtype.val ⁻¹' Metric.ball z.val r,
      ⟨Metric.isOpen_ball.preimage continuous_subtypeVal, hdis⟩, Metric.mem_ball_self hr⟩
  obtain ⟨𝒞, h𝒞cnt, h𝒞sub, h𝒞eq⟩ :=
    TopologicalSpace.isOpen_sUnion_countable ℬ (fun _ h ↦ h.1)
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞ne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, ?_, fun _ ↦ by simp⟩
    rintro _ ⟨hwA, z, rfl⟩
    have hz : z ∈ ⋃₀ ℬ := hcov hwA
    rw [← h𝒞eq, sUnion_empty] at hz
    exact hz.elim
  · obtain ⟨f, hf⟩ := h𝒞cnt.exists_eq_range h𝒞ne
    refine ⟨fun n ↦ MillerAttach.old '' f n,
      fun n ↦ isOpenEmbedding_old.isOpenMap _ (h𝒞sub (hf ▸ mem_range_self n)).1, ?_,
      fun n ↦ (h𝒞sub (hf ▸ mem_range_self n)).2⟩
    rintro _ ⟨hwA, z, rfl⟩
    have hz : z ∈ ⋃₀ 𝒞 := h𝒞eq ▸ hcov hwA
    rw [hf] at hz
    obtain ⟨_, ⟨n, rfl⟩, hzf⟩ := mem_sUnion.mp hz
    exact mem_iUnion.mpr ⟨n, z, hzf, rfl⟩

/-- Combined separation lemma yielding both `NormalSpace` and `CompletelyNormalSpace`. -/
private theorem exists_disjoint_open_of_separated_and_rem_sep {A B : Set (MillerAttach hCH D)}
    (hAB : Disjoint A (closure B)) (hBA : Disjoint (closure A) B)
    {U₀ V₀ : Set D} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : MillerAttach.rem ⁻¹' A ⊆ U₀) (hBV₀ : MillerAttach.rem ⁻¹' B ⊆ V₀) :
    ∃ G H : Set (MillerAttach hCH D), IsOpen G ∧ IsOpen H ∧ A ⊆ G ∧ B ⊆ H ∧ Disjoint G H := by
  obtain ⟨W_A, hW_Ao, hAW, hW_AB⟩ :=
    exists_open_cover_rem_disjoint_closure hAB hU₀ hV₀ hUV₀ hAU₀ hBV₀
  obtain ⟨W_B, hW_Bo, hBW, hW_BA⟩ :=
    exists_open_cover_rem_disjoint_closure hBA.symm hV₀ hU₀ hUV₀.symm hBV₀ hAU₀
  obtain ⟨U, hUo, hAU, hUB⟩ := exists_countable_cover_old_disjoint_closure hAB
  obtain ⟨V, hVo, hBV, hVA⟩ := exists_countable_cover_old_disjoint_closure hBA.symm
  let U' : ℕ → Set (MillerAttach hCH D) := fun n ↦ match n with | 0 => W_A | k + 1 => U k
  let V' : ℕ → Set (MillerAttach hCH D) := fun n ↦ match n with | 0 => W_B | k + 1 => V k
  refine exists_disjoint_open_of_countable_covers (U := U') (V := V')
    (fun n ↦ by cases n with | zero => exact hW_Ao | succ k => exact hUo k)
    (fun n ↦ by cases n with | zero => exact hW_Bo | succ k => exact hVo k) ?_ ?_
    (fun n ↦ by cases n with | zero => exact hW_AB | succ k => exact hUB k)
    (fun n ↦ by cases n with | zero => exact hW_BA | succ k => exact hVA k)
  · intro a ha
    cases a with
    | rem d => exact mem_iUnion.mpr ⟨0, hAW ⟨ha, d, rfl⟩⟩
    | old z =>
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hAU ⟨ha, z, rfl⟩)
      exact mem_iUnion.mpr ⟨k + 1, hk⟩
  · intro b hb
    cases b with
    | rem d => exact mem_iUnion.mpr ⟨0, hBW ⟨hb, d, rfl⟩⟩
    | old z =>
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hBV ⟨hb, z, rfl⟩)
      exact mem_iUnion.mpr ⟨k + 1, hk⟩

/-- `MillerAttach hCH D` is normal whenever `D` is normal. -/
theorem normalSpace [NormalSpace D] : NormalSpace (MillerAttach hCH D) where
  normal A B hA hB hAB := by
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      normal_separation (hA.preimage continuous_rem) (hB.preimage continuous_rem)
        (hAB.preimage MillerAttach.rem)
    exact exists_disjoint_open_of_separated_and_rem_sep
      (by rwa [hB.closure_eq]) (by rwa [hA.closure_eq]) hU₀ hV₀ hUV₀ hAU₀ hBV₀

/-- `MillerAttach hCH D` is completely normal whenever `D` is completely normal. -/
theorem completelyNormalSpace [CompletelyNormalSpace D] :
    CompletelyNormalSpace (MillerAttach hCH D) where
  completely_normal A B hAB hBA := by
    have h1 : Disjoint (closure (MillerAttach.rem ⁻¹' A)) (MillerAttach.rem ⁻¹' B) :=
      (hAB.preimage MillerAttach.rem).mono_left (continuous_rem.closure_preimage_subset A)
    have h2 : Disjoint (MillerAttach.rem ⁻¹' A) (closure (MillerAttach.rem ⁻¹' B)) :=
      (hBA.preimage MillerAttach.rem).mono_right (continuous_rem.closure_preimage_subset B)
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      separatedNhds_iff_disjoint.mpr (completely_normal h1 h2)
    exact separatedNhds_iff_disjoint.mp
      (exists_disjoint_open_of_separated_and_rem_sep hBA hAB hU₀ hV₀ hUV₀ hAU₀ hBV₀)

/-- `MillerAttach hCH D` is perfectly normal whenever `D` is countable and regular. -/
theorem perfectlyNormalSpace_of_countable [Countable D] [RegularSpace D] :
    PerfectlyNormalSpace (MillerAttach hCH D) := by
  classical
  let _ : RegularSpace (MillerAttach hCH D) := regularSpace
  let _ : NormalSpace D := by
    have _ : LindelofSpace D := inferInstance
    infer_instance
  let _ : NormalSpace (MillerAttach hCH D) := normalSpace
  refine ⟨fun F hF ↦ ?_⟩
  have hopen : IsOpen Fᶜ := hF.isOpen_compl
  obtain ⟨U, hUo, hFU, hUF⟩ :=
    exists_countable_cover_old_disjoint_closure (hCH := hCH) (D := D) (A := Fᶜ) (B := F)
      (by rw [hF.closure_eq]; exact disjoint_compl_left)
  have hpt_rem : ∀ d ∈ MillerAttach.rem ⁻¹' Fᶜ,
      ∃ C : Set (MillerAttach hCH D), IsClosed C ∧ MillerAttach.rem d ∈ C ∧ C ⊆ Fᶜ := by
    intro d hd
    obtain ⟨C, hCnhds, hCcl, hCF⟩ := exists_mem_nhds_isClosed_subset (hopen.mem_nhds hd)
    exact ⟨C, hCcl, mem_of_mem_nhds hCnhds, hCF⟩
  choose C hCcl hdC hCF using hpt_rem
  have hG1 : IsGδ (⋂ n : ℕ, (closure (U n))ᶜ) :=
    IsGδ.iInter_of_isOpen fun _ ↦ isClosed_closure.isOpen_compl
  have hG2 : IsGδ (⋂ d ∈ MillerAttach.rem ⁻¹' Fᶜ,
      if hd : d ∈ MillerAttach.rem ⁻¹' Fᶜ then (C d hd)ᶜ else Set.univ) :=
    IsGδ.biInter_of_isOpen (Set.to_countable _) fun d hd ↦ by
      rw [dite_eq_left hd]
      exact (hCcl d hd).isOpen_compl
  have heq : F = (⋂ n : ℕ, (closure (U n))ᶜ) ∩
      (⋂ d ∈ MillerAttach.rem ⁻¹' Fᶜ,
        if hd : d ∈ MillerAttach.rem ⁻¹' Fᶜ then (C d hd)ᶜ else Set.univ) := by
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · intro hwF
      refine ⟨fun n hcl ↦ disjoint_left.mp (hUF n) hcl hwF, fun d hd ↦ ?_⟩
      rw [dite_eq_left hd]
      exact fun hwC ↦ hCF d hd hwC hwF
    · rintro ⟨h1, h2⟩
      by_contra hwFc
      cases w with
      | old z =>
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hFU ⟨hwFc, z, rfl⟩)
        exact h1 n (subset_closure hn)
      | rem d =>
        have hrem : d ∈ MillerAttach.rem ⁻¹' Fᶜ := hwFc
        have h2d := h2 d hrem
        rw [dite_eq_left hrem] at h2d
        exact h2d (hdC d hrem)
  rw [heq]
  exact hG1.inter hG2

/-! ### Countable metacompactness -/

/-- `MillerAttach hCH D` is countably metacompact whenever `D` is countably metacompact. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace D] :
    CountablyMetacompactSpace (MillerAttach hCH D) := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exfalso
    have h := hU ▸ mem_univ
      (MillerAttach.old ⟨(ann hCH).center 0, (ann hCH).center_ne_base 0⟩ : MillerAttach hCH D)
    simp at h
  obtain ⟨u, hu⟩ := hUc.exists_eq_range hUne
  have hu_mem (n : ℕ) : u n ∈ U := hu ▸ mem_range_self n
  have hu_open (n : ℕ) : IsOpen (u n) := hUo _ (hu_mem n)
  -- Step 1: Refine the countable open cover `{rem ⁻¹' u n}` on `D`.
  obtain ⟨W, hWo, hWcov, hWfin, hWref⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement
      ((fun s ↦ MillerAttach.rem ⁻¹' s) '' U) (hUc.image _)
      (by rintro _ ⟨s, hs, rfl⟩; exact (hUo s hs).preimage continuous_rem)
      (eq_univ_of_forall fun d ↦ by
        obtain ⟨s, hs, hd⟩ := mem_sUnion.mp (hU ▸ mem_univ (MillerAttach.rem d))
        exact mem_sUnion.mpr ⟨MillerAttach.rem ⁻¹' s, mem_image_of_mem _ hs, hd⟩)
  -- Assign each `w ∈ W` to an index `idx w : ℕ` with `w ⊆ rem ⁻¹' (u (idx w))`.
  have hidx : ∀ w : W, ∃ n : ℕ, (w : Set D) ⊆ MillerAttach.rem ⁻¹' u n := by
    intro w
    obtain ⟨_, ⟨s, hs, rfl⟩, hws⟩ := hWref w w.property
    rw [hu] at hs
    obtain ⟨n, rfl⟩ := hs
    exact ⟨n, hws⟩
  choose idx hidx_sub using hidx
  -- Group by index `n : ℕ` into `G n ⊆ rem ⁻¹' u n`.
  let G (n : ℕ) : Set D := ⋃ (w : W) (_ : idx w = n), (w : Set D)
  have hGo (n : ℕ) : IsOpen (G n) := isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ hWo w w.property
  have hGsub (n : ℕ) : G n ⊆ MillerAttach.rem ⁻¹' u n :=
    iUnion₂_subset fun w hw ↦ hw ▸ hidx_sub w
  have hGfin (d : D) : {n : ℕ | d ∈ G n}.Finite := by
    have hsub : {n : ℕ | d ∈ G n} ⊆ idx '' {w : W | d ∈ (w : Set D)} := by
      intro n hn
      obtain ⟨w, rfl, hdw⟩ := mem_iUnion₂.mp hn
      exact ⟨w, hdw, rfl⟩
    exact ((hWfin d).image idx).subset hsub
  -- Lift each `G n` to an open set `L n ⊆ u n` with radius `1 / (n + 1)`.
  let L (n : ℕ) : Set (MillerAttach hCH D) :=
    u n ∩ collar (hCH := hCH) (G n) (1 / ((n : ℝ) + 1)) 1
  have hLo (n : ℕ) : IsOpen (L n) :=
    (hu_open n).inter (isOpen_collar (hGo n) (by positivity) zero_lt_one le_rfl)
  -- Step 2: Refine the countable open cover on the open metrizable subspace `Punctured hCH`.
  obtain ⟨V, hVo, hVcov, hVfin, hVref⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement
      ((fun s ↦ MillerAttach.old ⁻¹' s) '' U) (hUc.image _)
      (by rintro _ ⟨s, hs, rfl⟩; exact (hUo s hs).preimage continuous_old)
      (eq_univ_of_forall fun z ↦ by
        obtain ⟨s, hs, hz⟩ := mem_sUnion.mp (hU ▸ mem_univ (MillerAttach.old z))
        exact mem_sUnion.mpr ⟨MillerAttach.old ⁻¹' s, mem_image_of_mem _ hs, hz⟩)
  let ℱ : Set (Set (MillerAttach hCH D)) :=
    range L ∪ (fun v ↦ MillerAttach.old '' v) '' V
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · rintro s (⟨n, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact hLo n
    · exact isOpenEmbedding_old.isOpenMap v (hVo v hv)
  · apply eq_univ_of_forall
    intro x
    cases x with
    | rem d =>
      obtain ⟨w, hwW, hdw⟩ := mem_sUnion.mp (hWcov ▸ mem_univ d)
      let n := idx ⟨w, hwW⟩
      have hdG : d ∈ G n := mem_iUnion₂.mpr ⟨⟨w, hwW⟩, rfl, hdw⟩
      exact mem_sUnion.mpr ⟨L n, Or.inl (mem_range_self n), hGsub n hdG, hdG⟩
    | old z =>
      obtain ⟨v, hvV, hzv⟩ := mem_sUnion.mp (hVcov ▸ mem_univ z)
      exact mem_sUnion.mpr ⟨MillerAttach.old '' v, Or.inr ⟨v, hvV, rfl⟩, ⟨z, hzv, rfl⟩⟩
  · intro x
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    cases x with
    | rem d =>
      have hsub : Subtype.val '' {s : ℱ | MillerAttach.rem d ∈ (s : Set (MillerAttach hCH D))} ⊆
          L '' {n : ℕ | d ∈ G n} := by
        rintro _ ⟨⟨s, hsF⟩, hds, rfl⟩
        rcases hsF with ⟨n, rfl⟩ | ⟨v, _, rfl⟩
        · exact ⟨n, hds.2, rfl⟩
        · obtain ⟨z, _, hz⟩ := hds
          cases hz
      exact ((hGfin d).image L).subset hsub
    | old z =>
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.mpr z.property)
      have hsub : Subtype.val '' {s : ℱ | MillerAttach.old z ∈ (s : Set (MillerAttach hCH D))} ⊆
          (L '' (Finset.range N : Set ℕ)) ∪
            (fun v : V ↦ MillerAttach.old '' (v : Set (Punctured hCH))) ''
              {v : V | z ∈ (v : Set (Punctured hCH))} := by
        rintro _ ⟨⟨s, hsF⟩, hzs, rfl⟩
        rcases hsF with ⟨n, rfl⟩ | ⟨v, hvV, rfl⟩
        · left
          refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
          by_contra hge
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hge
            linarith
          have hlt : dist z.val (millerOffSeedPoint hCH) < 1 / ((n : ℝ) + 1) :=
            Metric.mem_ball.mp hzs.2.1
          linarith
        · right
          obtain ⟨z', hz'v, hz'eq⟩ := hzs
          cases hz'eq
          exact ⟨⟨v, hvV⟩, hz'v, rfl⟩
      exact (((Finset.finite_toSet _).image L).union ((hVfin z).image _)).subset hsub
  · rintro s (⟨n, rfl⟩ | ⟨v, hvV, rfl⟩)
    · exact ⟨u n, hu_mem n, inter_subset_left⟩
    · obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hvu⟩ := hVref v hvV
      exact ⟨u₀, hu₀, image_subset_iff.mpr hvu⟩

/-! ### Reflection of negative properties from `D` via the closed embedding `rem` -/

theorem not_t25Space (h : ¬T25Space D) : ¬T25Space (MillerAttach hCH D) := fun _ ↦
  h ⟨fun x y hxy ↦
    (tendsto_lift'_closure_nhds continuous_rem x).disjoint
      (disjoint_lift'_closure_nhds.mpr fun heq ↦ hxy (isClosedEmbedding_rem.injective heq))
      (tendsto_lift'_closure_nhds continuous_rem y)⟩

theorem not_functionallyHausdorffSpace (h : ¬FunctionallyHausdorffSpace D) :
    ¬FunctionallyHausdorffSpace (MillerAttach hCH D) := fun _ ↦
  h (FunctionallyHausdorffSpace.of_injective_continuous isClosedEmbedding_rem.injective
    continuous_rem)

theorem not_regularSpace (h : ¬RegularSpace D) : ¬RegularSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.isInducing.regularSpace

theorem not_completelyRegularSpace (h : ¬CompletelyRegularSpace D) :
    ¬CompletelyRegularSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.isInducing.completelyRegularSpace

theorem not_normalSpace (h : ¬NormalSpace D) : ¬NormalSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.normalSpace

theorem not_completelyNormalSpace (h : ¬CompletelyNormalSpace D) :
    ¬CompletelyNormalSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.isInducing.completelyNormalSpace

theorem not_perfectlyNormalSpace (h : ¬PerfectlyNormalSpace D) :
    ¬PerfectlyNormalSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.isInducing.perfectlyNormalSpace

theorem not_metrizableSpace_of_not_firstCountable (h : ¬FirstCountableTopology D) :
    ¬MetrizableSpace (MillerAttach hCH D) := fun _ ↦
  h isClosedEmbedding_rem.isInducing.firstCountableTopology

end TopologyDef

end MillerAttach

/-! ### Concrete staged spaces: Rows 1, 3, 4, 8, and 9 (all under CH) -/

/-- Row 1 (`PerfectlyNormal ∧ ¬Metrizable ∧ CM` under CH): Miller attachment of Arens–Fort. -/
abbrev MillerArensFort (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH ArensFort

namespace MillerArensFort

theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerArensFort hCH) :=
  inferInstance

theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerArensFort hCH) :=
  MillerAttach.nontrivial

theorem t2Space (hCH : continuum.{0} = aleph 1) : T2Space (MillerArensFort hCH) :=
  MillerAttach.t2Space

theorem perfectlyNormalSpace (hCH : continuum.{0} = aleph 1) :
    PerfectlyNormalSpace (MillerArensFort hCH) :=
  MillerAttach.perfectlyNormalSpace_of_countable

theorem not_metrizableSpace (hCH : continuum.{0} = aleph 1) :
    ¬MetrizableSpace (MillerArensFort hCH) :=
  MillerAttach.not_metrizableSpace_of_not_firstCountable ArensFort.not_firstCountableTopology

theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (MillerArensFort hCH) := by
  let _ : ScatteredSpace ArensFort := ArensFort.scatteredSpace
  let _ : TotallyDisconnectedSpace ArensFort := inferInstance
  exact MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerArensFort hCH) :=
  MillerAttach.not_hasDispersionPoint

theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerArensFort hCH) := by
  let _ : CountablyMetacompactSpace ArensFort := countablyMetacompactSpace_of_countable_t1
  exact MillerAttach.countablyMetacompactSpace

end MillerArensFort

/-- Row 3 (`Normal ∧ ¬CompletelyNormal ∧ CM` under CH): Miller attachment of the countable power
of the Franklin–Rajagopalan space. -/
abbrev MillerFranklinPower (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH (ℕ → FranklinRajagopalan)

namespace MillerFranklinPower

theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerFranklinPower hCH) :=
  inferInstance

theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerFranklinPower hCH) :=
  MillerAttach.nontrivial

theorem t2Space (hCH : continuum.{0} = aleph 1) : T2Space (MillerFranklinPower hCH) :=
  MillerAttach.t2Space

theorem normalSpace (hCH : continuum.{0} = aleph 1) : NormalSpace (MillerFranklinPower hCH) := by
  let _ : NormalSpace (ℕ → FranklinRajagopalan) := FranklinRajagopalanPower.instNormalSpace
  exact MillerAttach.normalSpace

theorem not_completelyNormalSpace (hCH : continuum.{0} = aleph 1) :
    ¬CompletelyNormalSpace (MillerFranklinPower hCH) :=
  MillerAttach.not_completelyNormalSpace FranklinRajagopalanPower.not_completelyNormalSpace

theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (MillerFranklinPower hCH) :=
  MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerFranklinPower hCH) :=
  MillerAttach.not_hasDispersionPoint

theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerFranklinPower hCH) :=
  MillerAttach.countablyMetacompactSpace

end MillerFranklinPower

/-- Row 4 (`CompletelyRegular ∧ ¬Normal ∧ CM` under CH): Miller attachment of the MAD Ψ-space. -/
abbrev MillerMADPsi (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH MADPsiSpace

namespace MillerMADPsi

theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerMADPsi hCH) :=
  inferInstance

theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerMADPsi hCH) :=
  MillerAttach.nontrivial

theorem t2Space (hCH : continuum.{0} = aleph 1) : T2Space (MillerMADPsi hCH) :=
  MillerAttach.t2Space

theorem completelyRegularSpace (hCH : continuum.{0} = aleph 1) :
    CompletelyRegularSpace (MillerMADPsi hCH) :=
  MillerAttach.completelyRegularSpace

theorem not_normalSpace (hCH : continuum.{0} = aleph 1) : ¬NormalSpace (MillerMADPsi hCH) :=
  MillerAttach.not_normalSpace MADPsiSpace.not_normalSpace

theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) : BiconnectedSpace (MillerMADPsi hCH) :=
  MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerMADPsi hCH) :=
  MillerAttach.not_hasDispersionPoint

theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerMADPsi hCH) :=
  MillerAttach.countablyMetacompactSpace

end MillerMADPsi

/-- Row 8 (`Urysohn ∧ ¬FH ∧ ¬SC ∧ CM` under CH): Miller attachment of Scott's modified Arens
square. -/
abbrev MillerScottArens (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH ScottArensSquare

namespace MillerScottArens

theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerScottArens hCH) :=
  inferInstance

theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerScottArens hCH) :=
  MillerAttach.nontrivial

theorem t25Space (hCH : continuum.{0} = aleph 1) : T25Space (MillerScottArens hCH) :=
  MillerAttach.t25Space

theorem not_functionallyHausdorffSpace (hCH : continuum.{0} = aleph 1) :
    ¬FunctionallyHausdorffSpace (MillerScottArens hCH) :=
  MillerAttach.not_functionallyHausdorffSpace ScottArensSquare.not_functionallyHausdorffSpace

theorem not_regularSpace (hCH : continuum.{0} = aleph 1) : ¬RegularSpace (MillerScottArens hCH) :=
  fun _ ↦ by
    let _ : RegularSpace ScottArensSquare :=
      MillerAttach.isClosedEmbedding_rem (hCH := hCH) (D := ScottArensSquare)
        |>.isInducing.regularSpace
    let _ : NormalSpace ScottArensSquare := inferInstance
    let _ : CompletelyRegularSpace ScottArensSquare := inferInstance
    exact ScottArensSquare.not_functionallyHausdorffSpace inferInstance

theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (MillerScottArens hCH) :=
  MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerScottArens hCH) :=
  MillerAttach.not_hasDispersionPoint

theorem not_stronglyConnectedSpace (hCH : continuum.{0} = aleph 1) :
    ¬StronglyConnectedSpace (MillerScottArens hCH) :=
  MillerAttach.not_stronglyConnectedSpace

theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerScottArens hCH) :=
  let _ : CountablyMetacompactSpace ScottArensSquare := countablyMetacompactSpace_of_countable_t1
  MillerAttach.countablyMetacompactSpace

end MillerScottArens

/-- Row 9 (`T₂ ∧ ¬Urysohn ∧ ¬SC ∧ CM` under CH): Miller attachment of the Arens square. -/
abbrev MillerArensSquare (hCH : continuum.{0} = aleph 1) : Type :=
  MillerAttach hCH ArensSquare

namespace MillerArensSquare

theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (MillerArensSquare hCH) :=
  inferInstance

theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (MillerArensSquare hCH) :=
  MillerAttach.nontrivial

theorem t2Space (hCH : continuum.{0} = aleph 1) : T2Space (MillerArensSquare hCH) :=
  MillerAttach.t2Space

theorem not_t25Space (hCH : continuum.{0} = aleph 1) : ¬T25Space (MillerArensSquare hCH) :=
  MillerAttach.not_t25Space ArensSquare.not_t25Space

theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (MillerArensSquare hCH) :=
  MillerAttach.biconnectedSpace

theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (MillerArensSquare hCH) :=
  MillerAttach.not_hasDispersionPoint

theorem not_stronglyConnectedSpace (hCH : continuum.{0} = aleph 1) :
    ¬StronglyConnectedSpace (MillerArensSquare hCH) :=
  MillerAttach.not_stronglyConnectedSpace

theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (MillerArensSquare hCH) :=
  let _ : CountablyMetacompactSpace ArensSquare := countablyMetacompactSpace_of_countable_t1
  MillerAttach.countablyMetacompactSpace

end MillerArensSquare

end TopologyByExample.S2MillerRefinements

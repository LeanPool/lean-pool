/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Perfect
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Theorems.CardinalityBounds
public import LeanPool.TopologyByExample.Theorems.GreedyAverage
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Duncan's space and its properties

Consolidated module combining the following components:
- `DuncanSpace`: Duncan's space of integer sequences with asymptotic density
- `DuncanFiniteChanges`: Finite changes to sequences with asymptotic density
- `DuncanInsertions`: Inserting finite dense blocks into Duncan sequences
- `DuncanSourceMetric`: Identification with Duncan's source metric
- `DuncanCategory`: Duncan's space is meagre
- `DuncanClopen`: Clopen sets of Duncan's space
- `DuncanSparse`: Sparse points of Duncan's space
- `DuncanProperties`: Properties of Duncan's space

This file was written by Claude (Anthropic's AI model), Codex (OpenAI's AI model),
and Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Duncan's space of integer sequences with asymptotic density -/

noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample

/-- The number of values of a sequence below a given natural number. -/
def sequenceCountBelow (x : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun k ↦ k ∈ range x).card

/-- Duncan's space, realized as the graph of asymptotic density over strictly
increasing sequences of positive integers, with the induced product topology. -/
abbrev DuncanSpace := ↥({p : (ℕ → ℕ) × ℝ | StrictMono p.1 ∧ (∀ i, 0 < p.1 i) ∧
  Tendsto (fun n : ℕ ↦ (sequenceCountBelow p.1 n : ℝ) / n) atTop (𝓝 p.2)})

namespace DuncanSpace

example : SecondCountableTopology DuncanSpace := inferInstance

example : MetrizableSpace DuncanSpace := inferInstance

/-- Forgetting the density coordinate is continuous. -/
theorem continuous_sequence : Continuous (fun x : DuncanSpace ↦ x.val.1) :=
  continuous_fst.comp continuous_subtype_val

/-- Asymptotic density is continuous on Duncan's space. -/
theorem continuous_density : Continuous (fun x : DuncanSpace ↦ x.val.2) :=
  continuous_snd.comp continuous_subtype_val

/-- A sequence determines its density, so forgetting that coordinate is injective. -/
theorem sequence_injective : Function.Injective (fun x : DuncanSpace ↦ x.val.1) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext h
  exact tendsto_nhds_unique x.property.2.2 (by simpa only [h] using y.property.2.2)

/-- Duncan's space is totally separated, since its sequence coordinates separate points. -/
instance : TotallySeparatedSpace DuncanSpace := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated
    (show x.val.1 ≠ y.val.1 from fun h ↦ hxy (sequence_injective h))
  exact ⟨(fun z : DuncanSpace ↦ z.val.1) ⁻¹' U, hU.preimage continuous_sequence, hx, hy⟩

/-- The first n positive integers are precisely the values below n+1. -/
theorem countBelow_successor (n : ℕ) : sequenceCountBelow (fun i ↦ i + 1) (n + 1) = n := by
  classical
  have heq : (Finset.range (n + 1)).filter (fun k ↦ k ∈ range (fun i : ℕ ↦ i + 1)) =
      (Finset.range (n + 1)).erase 0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨by omega, hk⟩
    · rintro ⟨hk, hkn⟩
      exact ⟨hkn, k - 1, by omega⟩
  unfold sequenceCountBelow
  rw [heq]
  simp

/-- The sequence of all positive integers has density one. -/
theorem density_successor :
    Tendsto (fun n : ℕ ↦ (sequenceCountBelow (fun i ↦ i + 1) n : ℝ) / n) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [countBelow_successor, Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_div_add_atTop (1 : ℝ))

/-- The sequence of all positive integers is a point of Duncan's space. -/
def positiveIntegers : DuncanSpace :=
  ⟨(fun i ↦ i + 1, 1), fun _ _ h ↦ by dsimp; omega, fun _ ↦ by dsimp; omega, density_successor⟩

instance : Nonempty DuncanSpace := ⟨positiveIntegers⟩

end DuncanSpace
end TopologyByExample
end

/-! ## Finite changes to sequences with asymptotic density -/

noncomputable section
open Set Filter Topology
namespace TopologyByExample.DuncanSpace

/-- The number of elements of a set of natural numbers below `n`. -/
def setCountBelow (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun k ↦ k ∈ A).card

/-- Counting the values of a sequence is counting the elements of its range. -/
theorem sequenceCountBelow_eq_setCountBelow (x : ℕ → ℕ) (n : ℕ) :
    sequenceCountBelow x n = setCountBelow (range x) n :=
  rfl

/-- Changing membership only below `M` changes each count by at most `M`. -/
theorem setCountBelow_le_add_of_agree_above {A B : Set ℕ} (M : ℕ)
    (h : ∀ k, M ≤ k → (k ∈ A ↔ k ∈ B)) (n : ℕ) :
    setCountBelow A n ≤ setCountBelow B n + M := by
  classical
  have hs : (Finset.range n).filter (fun k ↦ k ∈ A) ⊆
      (Finset.range n).filter (fun k ↦ k ∈ B) ∪ Finset.range M := by
    intro k hk
    obtain ⟨hkn, hkA⟩ := Finset.mem_filter.mp hk
    by_cases hMk : M ≤ k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkn, (h k hMk).mp hkA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge hMk))
  have hc := Finset.card_union_le ((Finset.range n).filter (fun k ↦ k ∈ B)) (Finset.range M)
  exact (Finset.card_le_card hs).trans (by simpa [setCountBelow] using hc)

/-- A set of natural numbers has asymptotic density `δ` when the proportion of its elements below
`n` tends to `δ`. -/
def HasDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (setCountBelow A n : ℝ) / n) atTop (𝓝 δ)

/-- A change of membership below some bound preserves asymptotic density. -/
theorem HasDensity.of_agree_above {A B : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) (M : ℕ)
    (h : ∀ k, M ≤ k → (k ∈ A ↔ k ∈ B)) : HasDensity B δ := by
  apply Tendsto.congr_dist hA
  have hbound (n : ℕ) : |(setCountBelow A n : ℝ) - setCountBelow B n| ≤ M := by
    have h1 : (setCountBelow A n : ℝ) ≤ setCountBelow B n + M := by
      exact_mod_cast setCountBelow_le_add_of_agree_above M h n
    have h2 : (setCountBelow B n : ℝ) ≤ setCountBelow A n + M := by
      exact_mod_cast setCountBelow_le_add_of_agree_above M (fun k hk ↦ (h k hk).symm) n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg n)

/-- Altering membership only below M changes each counting function by at most M. -/
theorem countBelow_le_add_of_agree_above (x y : ℕ → ℕ) (M : ℕ)
    (h : ∀ k, M ≤ k → (k ∈ range x ↔ k ∈ range y)) (n : ℕ) :
    sequenceCountBelow x n ≤ sequenceCountBelow y n + M :=
  setCountBelow_le_add_of_agree_above M h n

/-- A finite change to the range of an integer sequence preserves asymptotic density. -/
theorem density_of_agree_above (x y : ℕ → ℕ) (M : ℕ)
    (h : ∀ k, M ≤ k → (k ∈ range x ↔ k ∈ range y)) (δ : ℝ)
    (hx : Tendsto (fun n : ℕ ↦ (sequenceCountBelow x n : ℝ) / n) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ ↦ (sequenceCountBelow y n : ℝ) / n) atTop (𝓝 δ) :=
  HasDensity.of_agree_above hx M h

/-- Delete the Nth term of an increasing sequence. -/
def skipTerm (x : ℕ → ℕ) (N i : ℕ) : ℕ := x (if i < N then i else i + 1)

/-- Deleting a term preserves strict increase. -/
theorem strictMono_skipTerm {x : ℕ → ℕ} (hx : StrictMono x) (N : ℕ) :
    StrictMono (skipTerm x N) := by
  intro i j hij
  apply hx
  split_ifs <;> omega

/-- Deleting a term removes exactly that value from the range. -/
theorem range_skipTerm {x : ℕ → ℕ} (hx : StrictMono x) (N : ℕ) :
    range (skipTerm x N) = range x \ {x N} := by
  ext k
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    change x (if i < N then i else i + 1) ≠ x N
    intro he
    have hi := hx.injective he
    split_ifs at hi <;> omega
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have hin : i ≠ N := fun h ↦ hi (by simp [h])
    by_cases h : i < N
    · exact ⟨i, by simp [skipTerm, h]⟩
    · refine ⟨i - 1, ?_⟩
      have h' : ¬i - 1 < N := by omega
      simp only [skipTerm, ite_eq_right h']
      congr 1
      omega

/-- Deleting one term gives another point with the same density. -/
def deleteTerm (x : DuncanSpace) (N : ℕ) : DuncanSpace := by
  refine ⟨(skipTerm x.val.1 N, x.val.2), strictMono_skipTerm x.property.1 N,
    fun i ↦ x.property.2.1 _, ?_⟩
  apply density_of_agree_above x.val.1 (skipTerm x.val.1 N) (x.val.1 N + 1)
    (δ := x.val.2) ?_ x.property.2.2
  intro k hk
  rw [range_skipTerm x.property.1]
  simp only [Set.mem_sdiff, mem_singleton_iff]
  have hne : k ≠ x.val.1 N := by omega
  simp [hne]

/-- Deleting a term changes the point. -/
theorem deleteTerm_ne (x : DuncanSpace) (N : ℕ) : deleteTerm x N ≠ x := by
  intro h
  have he := congrArg (fun z : DuncanSpace ↦ z.val.1 N) h
  have hx := x.property.1 (Nat.lt_succ_self N)
  simp [deleteTerm, skipTerm] at he
  exact hx.ne he.symm

/-- Moving the deleted term to infinity converges to the original point. -/
theorem tendsto_deleteTerm (x : DuncanSpace) : Tendsto (deleteTerm x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    simp [skipTerm, hN]
  · exact tendsto_const_nhds

/-- Duncan's space has no isolated points. -/
instance : PerfectSpace DuncanSpace := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro x
  have h : Tendsto (deleteTerm x) atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_deleteTerm x,
      Eventually.of_forall fun N ↦ deleteTerm_ne x N⟩
  exact h.neBot

/-- Delete a finite block of K terms beginning at N. -/
def skipBlock (x : ℕ → ℕ) (N K i : ℕ) : ℕ := x (if i < N then i else i + K)

/-- Finite block deletion preserves strict increase. -/
theorem strictMono_skipBlock {x : ℕ → ℕ} (hx : StrictMono x) (N K : ℕ) :
    StrictMono (skipBlock x N K) := by
  intro i j hij
  apply hx
  split_ifs <;> omega

/-- Finite block deletion preserves every sufficiently large value. -/
theorem range_skipBlock_agree_above {x : ℕ → ℕ} (hx : StrictMono x) (N K k : ℕ)
    (hk : x (N + K) ≤ k) : k ∈ range x ↔ k ∈ range (skipBlock x N K) := by
  constructor
  · rintro ⟨i, rfl⟩
    have hi : N + K ≤ i := hx.le_iff_le.mp hk
    refine ⟨i - K, ?_⟩
    have hni : ¬i - K < N := by omega
    simp only [skipBlock, ite_eq_right hni]
    congr 1
    omega
  · rintro ⟨i, rfl⟩
    exact mem_range_self _

/-- A point obtained by deleting a finite block, retaining the same density. -/
def deleteBlock (x : DuncanSpace) (N K : ℕ) : DuncanSpace := by
  refine ⟨(skipBlock x.val.1 N K, x.val.2), strictMono_skipBlock x.property.1 N K,
    fun i ↦ x.property.2.1 _, ?_⟩
  exact density_of_agree_above _ _ (x.val.1 (N + K))
    (range_skipBlock_agree_above x.property.1 N K) _ x.property.2.2

/-- Blocks deleted farther and farther out converge back, regardless of their lengths. -/
theorem tendsto_deleteBlock (x : DuncanSpace) (K : ℕ → ℕ) :
    Tendsto (fun N ↦ deleteBlock x N (K N)) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    simp [skipBlock, hN]
  · exact tendsto_const_nhds

/-- No compact subset of Duncan's space is a neighborhood of any point. -/
theorem not_mem_nhds_of_isCompact {C : Set DuncanSpace} (hC : IsCompact C) (x : DuncanSpace) :
    C ∉ 𝓝 x := by
  classical
  have hb (n : ℕ) : ∃ b : ℕ, ∀ z ∈ C, z.val.1 n ≤ b := by
    obtain ⟨b, hb⟩ :=
      (hC.image ((continuous_apply n).comp continuous_sequence)).finite_of_discrete.bddAbove
    exact ⟨b, fun z hz ↦ hb (mem_image_of_mem _ hz)⟩
  choose b hb using hb
  have hout (n : ℕ) : deleteBlock x n (b n + 1) ∉ C := by
    intro hn
    have hle := hb n _ hn
    change x.val.1 (if n < n then n else n + (b n + 1)) ≤ b n at hle
    simp only [lt_self_iff_false, ite_false] at hle
    have hlarge := x.property.1.id_le (n + (b n + 1))
    dsimp at hlarge
    omega
  intro hx
  have hmem : ∀ᶠ n in atTop, deleteBlock x n (b n + 1) ∈ C :=
    (tendsto_deleteBlock x (fun n ↦ b n + 1)) hx
  obtain ⟨n, hn⟩ := hmem.exists
  exact hout n hn

/-- Duncan's space is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace DuncanSpace := by
  intro h
  let := h
  obtain ⟨C, hC, hx⟩ := exists_compact_mem_nhds positiveIntegers
  exact not_mem_nhds_of_isCompact hC positiveIntegers hx

end TopologyByExample.DuncanSpace
end

/-! ## Inserting finite dense blocks into Duncan sequences -/

noncomputable section
open Set Filter Topology
namespace TopologyByExample.DuncanSpace

/-- Keep a prefix, insert K consecutive integers, then resume a sufficiently late tail. -/
def insertBlockSeq (x : ℕ → ℕ) (N K i : ℕ) : ℕ :=
  if i < N then x i
  else if i < N + K then x N + (i - N) + 1
  else x (i - (N + K) + (x N + K + 1))

/-- The block insertion sequence remains strictly increasing. -/
theorem strictMono_insertBlockSeq {x : ℕ → ℕ} (hx : StrictMono x) (N K : ℕ) :
    StrictMono (insertBlockSeq x N K) := by
  apply strictMono_nat_of_lt_succ
  intro i
  dsimp [insertBlockSeq]
  split_ifs with hi hj hik hjk
  · exact hx (Nat.lt_succ_self i)
  · have hle := hx.monotone (show i ≤ N by omega)
    omega
  · apply hx
    have hbase := hx.id_le N
    dsimp at hbase
    omega
  · omega
  · omega
  · have hlarge := hx.id_le ((i + 1) - (N + K) + (x N + K + 1))
    dsimp at hlarge
    omega
  · omega
  · omega
  · apply hx
    omega

/-- Inserting a finite block preserves all sufficiently large values. -/
theorem range_insertBlockSeq_agree_above {x : ℕ → ℕ} (hx : StrictMono x) (N K k : ℕ)
    (hk : x (x N + K + 1) ≤ k) : k ∈ range x ↔ k ∈ range (insertBlockSeq x N K) := by
  constructor
  · rintro ⟨i, rfl⟩
    have hi := hx.le_iff_le.mp hk
    refine ⟨N + K + (i - (x N + K + 1)), ?_⟩
    simp only [insertBlockSeq]
    split_ifs <;> try omega
    congr 1
    omega
  · rintro ⟨i, rfl⟩
    dsimp [insertBlockSeq] at hk ⊢
    split_ifs at hk ⊢ with hi hik
    · exact mem_range_self _
    · have hlarge := hx.id_le (x N + K + 1)
      dsimp at hlarge
      omega
    · exact mem_range_self _

/-- Finite insertion as a point of Duncan's space with unchanged density. -/
def insertBlock (x : DuncanSpace) (N K : ℕ) : DuncanSpace := by
  refine ⟨(insertBlockSeq x.val.1 N K, x.val.2), strictMono_insertBlockSeq x.property.1 N K,
    ?_, ?_⟩
  · intro i
    dsimp [insertBlockSeq]
    split_ifs
    · exact x.property.2.1 _
    · omega
    · exact x.property.2.1 _
  · exact density_of_agree_above _ _ (x.val.1 (x.val.1 N + K + 1))
      (range_insertBlockSeq_agree_above x.property.1 N K) _ x.property.2.2

/-- Insertions beginning farther out converge back, whatever the block lengths. -/
theorem tendsto_insertBlock (x : DuncanSpace) (K : ℕ → ℕ) :
    Tendsto (fun N ↦ insertBlock x N (K N)) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    simp [insertBlockSeq, hN]
  · exact tendsto_const_nhds

end TopologyByExample.DuncanSpace
end

/-! ## Identification with Duncan's source metric -/

noncomputable section
open Set Filter Topology
namespace TopologyByExample.DuncanSpace

/-- Reciprocal first-difference distance, with the first coordinate indexed by zero. -/
def prefixDistance (x y : ℕ → ℕ) : ℝ := by
  classical
  exact if x = y then 0 else 1 / ((PiNat.firstDiff x y : ℝ) + 1)

/-- The reciprocal prefix distance is nonnegative. -/
theorem prefixDistance_nonneg (x y : ℕ → ℕ) : 0 ≤ prefixDistance x y := by
  classical
  unfold prefixDistance
  split_ifs <;> positivity

/-- Agreement on a prefix bounds the reciprocal first-difference distance. -/
theorem prefixDistance_le_of_agree {x y : ℕ → ℕ} (N : ℕ)
    (h : ∀ i < N, y i = x i) : prefixDistance x y ≤ 1 / ((N : ℝ) + 1) := by
  classical
  unfold prefixDistance
  split_ifs with he
  · positivity
  · have hN : N ≤ PiNat.firstDiff x y := by
      by_contra hN
      exact PiNat.apply_firstDiff_ne he (h _ (lt_of_not_ge hN)).symm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)

/-- A sufficiently small prefix distance forces agreement on a given prefix. -/
theorem agree_of_prefixDistance_lt {x y : ℕ → ℕ} (N : ℕ)
    (h : prefixDistance x y < 1 / ((N : ℝ) + 1)) : ∀ i < N, y i = x i := by
  classical
  by_cases he : x = y
  · subst y
    simp
  · have hN : N ≤ PiNat.firstDiff x y := by
      by_contra hN
      have hle : PiNat.firstDiff x y ≤ N := le_of_lt (lt_of_not_ge hN)
      have hr : 1 / ((N : ℝ) + 1) ≤ 1 / ((PiNat.firstDiff x y : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      simp only [prefixDistance, ite_eq_right he] at h
      exact (not_lt_of_ge hr) h
    exact fun i hi ↦ (PiNat.apply_eq_of_lt_firstDiff (hi.trans_le hN)).symm

/-- The distance appearing in the source definition of Duncan's space. -/
def sourceDistance (x y : DuncanSpace) : ℝ :=
  prefixDistance x.val.1 y.val.1 + |y.val.2 - x.val.2|

/-- Prefix agreement and density control form graph neighborhoods. -/
theorem prefix_density_mem_nhds (x : DuncanSpace) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {y : DuncanSpace | (∀ i < N, y.val.1 i = x.val.1 i) ∧ |y.val.2 - x.val.2| < ε} ∈ 𝓝 x := by
  have h1 := ((PiNat.isOpen_cylinder (fun _ ↦ ℕ) x.val.1 N).preimage
    continuous_sequence).mem_nhds (PiNat.self_mem_cylinder _ _)
  have h2 : (fun y : DuncanSpace ↦ y.val.2) ⁻¹' Metric.ball x.val.2 ε ∈ 𝓝 x :=
    continuous_density.continuousAt (Metric.ball_mem_nhds x.val.2 hε)
  exact inter_mem h1 (by simpa only [Metric.mem_ball, Real.dist_eq] using h2)

/-- Every graph neighborhood contains a prefix-and-density neighborhood. -/
theorem exists_prefix_density_subset {x : DuncanSpace} {U : Set DuncanSpace} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, ∃ ε > 0, ∀ y : DuncanSpace,
      (∀ i < N, y.val.1 i = x.val.1 i) → |y.val.2 - x.val.2| < ε → y ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ x U).mp hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨C, ⟨z, N, rfl⟩, hx, hCA⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).mem_nhds_iff.mp hA
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨N, ε, hε, fun y hy hδ ↦ hVU (hAB ⟨hCA ?_, hεB ?_⟩)⟩
  · exact fun i hi ↦ (hy i hi).trans (hx i hi)
  · simpa only [Metric.mem_ball, Real.dist_eq] using hδ

/-- The source distance balls generate exactly the graph topology used here. -/
theorem nhds_hasBasis_sourceDistance (x : DuncanSpace) :
    (𝓝 x).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {y | sourceDistance x y < ε}) := by
  constructor
  intro U
  constructor
  · intro hU
    obtain ⟨N, ε, hε, hsub⟩ := exists_prefix_density_subset hU
    refine ⟨min (1 / ((N : ℝ) + 1)) ε, lt_min (by positivity) hε, ?_⟩
    intro y hy
    have hp := prefixDistance_nonneg x.val.1 y.val.1
    have ha := abs_nonneg (y.val.2 - x.val.2)
    dsimp [sourceDistance] at hy
    apply hsub y
    · apply agree_of_prefixDistance_lt N
      exact (lt_of_le_of_lt (le_add_of_nonneg_right ha) hy).trans_le (min_le_left _ _)
    · exact (lt_of_le_of_lt (le_add_of_nonneg_left hp) hy).trans_le (min_le_right _ _)
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    apply mem_of_superset (prefix_density_mem_nhds x N (half_pos hε))
    rintro y ⟨hy, hδ⟩
    apply hsub
    dsimp [sourceDistance]
    have hp := prefixDistance_le_of_agree N hy
    linarith

end TopologyByExample.DuncanSpace
end

/-! ## Duncan's space is meagre -/

noncomputable section
open Set Filter Topology
namespace TopologyByExample.DuncanSpace

/-- Agreement of initial coordinates gives agreement of finite counting functions. -/
theorem countBelow_eq_of_agree (x y : DuncanSpace) (n : ℕ)
    (h : ∀ i < n, y.val.1 i = x.val.1 i) :
    sequenceCountBelow x.val.1 n = sequenceCountBelow y.val.1 n := by
  classical
  unfold sequenceCountBelow
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, mem_range]
  constructor
  · rintro ⟨hk, i, hi⟩
    have hix := x.property.1.id_le i
    dsimp at hix
    have hin : i < n := by omega
    exact ⟨hk, i, (h i hin).trans hi⟩
  · rintro ⟨hk, i, hi⟩
    have hiy := y.property.1.id_le i
    dsimp at hiy
    have hin : i < n := by omega
    exact ⟨hk, i, (h i hin).symm.trans hi⟩

/-- Each finite counting function is continuous. -/
theorem continuous_countBelow (n : ℕ) :
    Continuous (fun x : DuncanSpace ↦ sequenceCountBelow x.val.1 n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [prefix_density_mem_nhds x n (by norm_num : (0 : ℝ) < 1)] with y hy
  exact countBelow_eq_of_agree x y n hy.1

/-- Counting below the nth term of a strictly increasing sequence gives n. -/
theorem countBelow_at_term (x : ℕ → ℕ) (hx : StrictMono x) (n : ℕ) :
    sequenceCountBelow x (x n) = n := by
  classical
  have heq : (Finset.range (x n)).filter (fun k ↦ k ∈ range x) = (Finset.range n).image x := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, hx.lt_iff_lt.mp hk, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hx hi, i, rfl⟩
  unfold sequenceCountBelow
  rw [heq, Finset.card_image_of_injective _ hx.injective, Finset.card_range]

/-- The inserted consecutive block contributes K values below its upper endpoint. -/
theorem countBelow_insertBlock_lower (x : DuncanSpace) (N K : ℕ) :
    K ≤ sequenceCountBelow (insertBlock x N K).val.1 (x.val.1 N + K + 1) := by
  classical
  let f : ℕ → ℕ := fun i ↦ x.val.1 N + i + 1
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hs : (Finset.range K).image f ⊆
      (Finset.range (x.val.1 N + K + 1)).filter
        (fun k ↦ k ∈ range (insertBlock x N K).val.1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), ?_⟩
    refine ⟨N + i, ?_⟩
    change insertBlockSeq x.val.1 N K (N + i) = f i
    simp only [insertBlockSeq, f]
    split_ifs <;> omega
  have hc := Finset.card_le_card hs
  simpa only [Finset.card_image_of_injective _ hf, Finset.card_range, sequenceCountBelow] using hc

/-- Uniform eventual accuracy of the density ratios. -/
def densityBound (N : ℕ) : Set DuncanSpace :=
  {x | ∀ n, N ≤ n → |(sequenceCountBelow x.val.1 n : ℝ) / n - x.val.2| ≤ 1 / 4}

/-- Each uniform accuracy set is closed. -/
theorem isClosed_densityBound (N : ℕ) : IsClosed (densityBound N) := by
  simp only [densityBound, ofPred_forall]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro _
  apply isClosed_le _ continuous_const
  apply Continuous.abs
  apply Continuous.sub _ continuous_density
  exact ((continuous_of_discreteTopology : Continuous (fun k : ℕ ↦ (k : ℝ))).comp
    (continuous_countBelow n)).div_const _

/-- Every density-convergent sequence eventually satisfies the accuracy bound. -/
theorem iUnion_densityBound : ⋃ N, densityBound N = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp x.property.2.2 (1 / 4) (by norm_num)
  refine mem_iUnion.mpr ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.dist_eq] using (hN n hn).le

/-- A sufficiently long deleted block violates a fixed accuracy bound at positive density. -/
theorem deleteBlock_not_mem_densityBound (x : DuncanSpace) (hδ : (1 : ℝ) / 2 < x.val.2)
    (M N : ℕ) : deleteBlock x N (4 * N + M + 1) ∉ densityBound M := by
  let K := 4 * N + M + 1
  let m := x.val.1 (N + K)
  have hm0 := x.property.1.id_le (N + K)
  change N + K ≤ m at hm0
  have hm : M ≤ m := by dsimp [K] at hm0; omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [K] at hm0; omega)
  have hfour : (4 : ℝ) * N < m := by
    exact_mod_cast (show 4 * N < m by dsimp [K] at hm0; omega)
  have hratio : (N : ℝ) / m < 1 / 4 := (div_lt_iff₀ hmpos).mpr (by linarith)
  have hc : sequenceCountBelow (deleteBlock x N K).val.1 m = N := by
    simpa only [deleteBlock, m, skipBlock, lt_self_iff_false, ite_false] using
      countBelow_at_term (skipBlock x.val.1 N K) (strictMono_skipBlock x.property.1 N K) N
  intro h
  have hh := h m hm
  change |(sequenceCountBelow (deleteBlock x N K).val.1 m : ℝ) / m - x.val.2| ≤ 1 / 4 at hh
  rw [hc] at hh
  have hlow := (abs_le.mp hh).1
  linarith

/-- A sufficiently long inserted dense block violates a fixed accuracy bound at low density. -/
theorem insertBlock_not_mem_densityBound (x : DuncanSpace) (hδ : x.val.2 ≤ (1 : ℝ) / 2)
    (M N : ℕ) : insertBlock x N (4 * (x.val.1 N + M + 1)) ∉ densityBound M := by
  let K := 4 * (x.val.1 N + M + 1)
  let m := x.val.1 N + K + 1
  have hm : M ≤ m := by dsimp [m, K]; omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hfour : (3 : ℝ) * m < 4 * K := by
    exact_mod_cast (show 3 * m < 4 * K by dsimp [m, K]; omega)
  have hc0 := countBelow_insertBlock_lower x N K
  have hc : (K : ℝ) ≤ sequenceCountBelow (insertBlock x N K).val.1 m := by exact_mod_cast hc0
  have hratio : (3 : ℝ) / 4 < (sequenceCountBelow (insertBlock x N K).val.1 m : ℝ) / m := by
    apply (lt_div_iff₀ hmpos).mpr
    linarith
  intro h
  have hh := h m hm
  change |(sequenceCountBelow (insertBlock x N K).val.1 m : ℝ) / m - x.val.2| ≤ 1 / 4 at hh
  have hupp := (abs_le.mp hh).2
  linarith

/-- Every uniform accuracy set has empty interior. -/
theorem interior_densityBound (M : ℕ) : interior (densityBound M) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hmem : densityBound M ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  by_cases hδ : (1 : ℝ) / 2 < x.val.2
  · have he : ∀ᶠ N in atTop, deleteBlock x N (4 * N + M + 1) ∈ densityBound M :=
      (tendsto_deleteBlock x (fun N ↦ 4 * N + M + 1)) hmem
    obtain ⟨N, hN⟩ := he.exists
    exact deleteBlock_not_mem_densityBound x hδ M N hN
  · have he : ∀ᶠ N in atTop, insertBlock x N (4 * (x.val.1 N + M + 1)) ∈ densityBound M :=
      (tendsto_insertBlock x (fun N ↦ 4 * (x.val.1 N + M + 1))) hmem
    obtain ⟨N, hN⟩ := he.exists
    exact insertBlock_not_mem_densityBound x (le_of_not_gt hδ) M N hN

/-- Duncan's space is of first category in itself. -/
theorem isMeagre_univ : IsMeagre (univ : Set DuncanSpace) := by
  rw [← iUnion_densityBound]
  apply isMeagre_iUnion
  intro M
  apply IsNowhereDense.isMeagre
  exact (isClosed_densityBound M).isNowhereDense_iff.mpr (interior_densityBound M)

end TopologyByExample.DuncanSpace
end

/-! ## Clopen sets of Duncan's space -/

noncomputable section
open Set Filter Topology
namespace TopologyByExample.DuncanSpace

/-! ### Counting the elements of a set -/

/-- Counting below `n + 1` adds one for a member `n`. -/
theorem setCountBelow_succ_of_mem {A : Set ℕ} {n : ℕ} (h : n ∈ A) :
    setCountBelow A (n + 1) = setCountBelow A n + 1 := by
  classical
  simp only [setCountBelow, Finset.range_add_one, Finset.filter_insert, h, ite_true]
  exact Finset.card_insert_of_notMem (by simp)

/-- Counting below `n + 1` adds nothing for a nonmember `n`. -/
theorem setCountBelow_succ_of_notMem {A : Set ℕ} {n : ℕ} (h : n ∉ A) :
    setCountBelow A (n + 1) = setCountBelow A n := by
  classical
  simp only [setCountBelow, Finset.range_add_one, Finset.filter_insert, h, ite_false]

/-- At most `n` numbers lie below `n`. -/
theorem setCountBelow_le (A : Set ℕ) (n : ℕ) : setCountBelow A n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- Counting below `n` sees only membership below `n`. -/
theorem setCountBelow_congr {A B : Set ℕ} {n : ℕ} (h : ∀ k < n, k ∈ A ↔ k ∈ B) :
    setCountBelow A n = setCountBelow B n := by
  classical
  unfold setCountBelow
  congr 1
  exact Finset.filter_congr fun k hk ↦ h k (Finset.mem_range.mp hk)

/-! ### Asymptotic density of a set -/

/-- A set with positive asymptotic density is infinite. -/
theorem HasDensity.infinite {A : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) (hδ : 0 < δ) :
    A.Infinite := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  have hcount (n : ℕ) : setCountBelow A n ≤ b + 1 := by
    classical
    unfold setCountBelow
    refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_range (b + 1)).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb (Finset.mem_filter.mp hk).2))
  have hle : δ ≤ 0 :=
    le_of_tendsto_of_tendsto' hA (tendsto_const_div_atTop_nhds_zero_nat ((b + 1 : ℕ) : ℝ))
      fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast hcount n) (Nat.cast_nonneg n)
  exact hle.not_gt hδ

/-- Asymptotic density is nonnegative. -/
theorem HasDensity.nonneg {A : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) : 0 ≤ δ :=
  ge_of_tendsto' hA fun _ ↦ by positivity

/-- Asymptotic density is at most one. -/
theorem HasDensity.le_one {A : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) : δ ≤ 1 :=
  le_of_tendsto' hA fun n ↦
    div_le_one_of_le₀ (by exact_mod_cast setCountBelow_le A n) (Nat.cast_nonneg n)

/-- The jump points of `k ↦ ⌊r * k⌋₊`, the `k` with `⌊r * k⌋₊ < ⌊r * (k + 1)⌋₊`. -/
def floorJumpSet (r : ℝ) : Set ℕ := {k | ⌊r * k⌋₊ < ⌊r * (k + 1)⌋₊}

/-- For `0 ≤ r ≤ 1`, the jump points of `k ↦ ⌊r * k⌋₊` below `n` number `⌊r * n⌋₊`. -/
theorem setCountBelow_floorJumpSet {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    setCountBelow (floorJumpSet r) n = ⌊r * n⌋₊ := by
  induction n with
  | zero => simp [setCountBelow]
  | succ n ih =>
    have hn0 : (0 : ℝ) ≤ r * n := by positivity
    have hmono : ⌊r * n⌋₊ ≤ ⌊r * (n + 1)⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hup : ⌊r * (n + 1)⌋₊ ≤ ⌊r * n⌋₊ + 1 := by
      rw [← Nat.floor_add_one hn0]
      exact Nat.floor_le_floor (by nlinarith)
    push_cast
    by_cases hn : n ∈ floorJumpSet r
    · rw [setCountBelow_succ_of_mem hn, ih]
      have : ⌊r * n⌋₊ < ⌊r * (n + 1)⌋₊ := hn
      omega
    · rw [setCountBelow_succ_of_notMem hn, ih]
      have : ¬⌊r * n⌋₊ < ⌊r * (n + 1)⌋₊ := hn
      omega

/-- For `0 ≤ r ≤ 1`, the jump points of `k ↦ ⌊r * k⌋₊` have asymptotic density `r`. -/
theorem hasDensity_floorJumpSet {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDensity (floorJumpSet r) r := by
  unfold HasDensity
  simp_rw [setCountBelow_floorJumpSet hr0 hr1]
  exact (tendsto_nat_floor_mul_div_atTop hr0).comp tendsto_natCast_atTop_atTop

/-! ### Points described by their sets of values -/

/-- The range of a point of Duncan's space has the point's density. -/
theorem hasDensity_range (x : DuncanSpace) : HasDensity (range x.val.1) x.val.2 :=
  x.property.2.2

/-- The density of a point of Duncan's space lies between zero and one. -/
theorem density_mem_Icc (x : DuncanSpace) : x.val.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨(hasDensity_range x).nonneg, (hasDensity_range x).le_one⟩

/-- No point of Duncan's space takes the value zero. -/
theorem zero_notMem_range (x : DuncanSpace) : 0 ∉ range x.val.1 := by
  rintro ⟨i, hi⟩
  exact (x.property.2.1 i).ne' hi

/-- An infinite set is the range of its enumeration. -/
private theorem range_nth_mem {A : Set ℕ} (hA : A.Infinite) :
    range (Nat.nth fun k ↦ k ∈ A) = A :=
  (Nat.range_nth_of_infinite (p := fun k ↦ k ∈ A) hA).trans Set.ofPred_mem_eq

/-- The point of Duncan's space enumerating an infinite set of positive integers with
asymptotic density `δ`. -/
def ofSet (A : Set ℕ) (h0 : 0 ∉ A) (hA : A.Infinite) (δ : ℝ) (hδ : HasDensity A δ) :
    DuncanSpace :=
  ⟨(Nat.nth fun k ↦ k ∈ A, δ), Nat.nth_strictMono (p := fun k ↦ k ∈ A) hA,
    fun i ↦ Nat.pos_of_ne_zero fun h ↦
      h0 (h ▸ Nat.nth_mem_of_infinite (p := fun k ↦ k ∈ A) hA i), by
      change HasDensity (range (Nat.nth fun k ↦ k ∈ A)) δ
      rwa [range_nth_mem hA]⟩

/-- The point enumerating `A` has range `A`. -/
theorem range_ofSet {A : Set ℕ} {h0 : 0 ∉ A} {hA : A.Infinite} {δ : ℝ} {hδ : HasDensity A δ} :
    range (ofSet A h0 hA δ hδ).val.1 = A :=
  range_nth_mem hA

/-- The point enumerating `A` has density `δ`. -/
theorem density_ofSet {A : Set ℕ} {h0 : 0 ∉ A} {hA : A.Infinite} {δ : ℝ} {hδ : HasDensity A δ} :
    (ofSet A h0 hA δ hδ).val.2 = δ :=
  rfl

/-- Two strictly increasing sequences whose ranges agree up to `x N` agree up to index `N`. -/
theorem eq_of_agree_range {x y : ℕ → ℕ} (hx : StrictMono x) (hy : StrictMono y) {N : ℕ}
    (h : ∀ k ≤ x N, k ∈ range y ↔ k ∈ range x) {i : ℕ} (hi : i ≤ N) : y i = x i := by
  have hle : x i ≤ x N := hx.monotone hi
  obtain ⟨j, hj⟩ := (h _ hle).mpr (mem_range_self i)
  have hcount : sequenceCountBelow y (x i) = sequenceCountBelow x (x i) :=
    setCountBelow_congr fun k hk ↦ h k (by omega)
  rw [countBelow_at_term x hx i, ← hj, countBelow_at_term y hy j] at hcount
  subst hcount
  exact hj

/-- Every neighbourhood of `x` contains every point whose range agrees with that of `x` below
some `M` and whose density is close to that of `x`. -/
theorem exists_agree_range_subset {x : DuncanSpace} {U : Set DuncanSpace} (hU : U ∈ 𝓝 x) :
    ∃ M : ℕ, ∃ ε > 0, ∀ y : DuncanSpace,
      (∀ k < M, k ∈ range y.val.1 ↔ k ∈ range x.val.1) → |y.val.2 - x.val.2| < ε → y ∈ U := by
  obtain ⟨N, ε, hε, hsub⟩ := exists_prefix_density_subset hU
  refine ⟨x.val.1 N + 1, ε, hε, fun y hy hδ ↦ hsub y (fun i hi ↦ ?_) hδ⟩
  exact eq_of_agree_range x.property.1 y.property.1 (fun k hk ↦ hy k (Nat.lt_succ_of_le hk)) hi.le

/-- A sequence of points `y n` whose `n`th term has range agreeing with that of `x` below `n`,
and whose densities converge to that of `x`, converges to `x`. -/
theorem tendsto_of_agree_range {y : ℕ → DuncanSpace} {x : DuncanSpace}
    (h : ∀ n, ∀ k < n, k ∈ range (y n).val.1 ↔ k ∈ range x.val.1)
    (hδ : Tendsto (fun n ↦ (y n).val.2) atTop (𝓝 x.val.2)) : Tendsto y atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds _ hδ
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (x.val.1 i)] with n hn
  exact (eq_of_agree_range x.property.1 (y n).property.1 (N := i)
    (fun k hk ↦ h n k (by omega)) le_rfl).symm

/-- The set agreeing with `A` below `n` and with `B` from `n` on. -/
private def splice (A B : Set ℕ) (n : ℕ) : Set ℕ := {k | k < n ∧ k ∈ A ∨ n ≤ k ∧ k ∈ B}

/-- Below `n`, a splice agrees with its first set. -/
private theorem mem_splice_of_lt {A B : Set ℕ} {n k : ℕ} (hk : k < n) :
    k ∈ splice A B n ↔ k ∈ A := by
  simp only [splice, mem_ofPred_eq, hk, true_and, not_le.mpr hk, false_and, or_false]

/-- From `n` on, a splice agrees with its second set. -/
private theorem mem_splice_of_le {A B : Set ℕ} {n k : ℕ} (hk : n ≤ k) :
    k ∈ splice A B n ↔ k ∈ B := by
  simp only [splice, mem_ofPred_eq, hk, true_and, not_lt.mpr hk, false_and, false_or]

/-- Every finite pattern of membership below `n > 0` not containing `0` is the initial pattern
of a point of Duncan's space of any prescribed density in `(0, 1]`. -/
theorem exists_agree_density (A : Set ℕ) (h0 : 0 ∉ A) (n : ℕ) (hn : 0 < n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ y : DuncanSpace, (∀ k < n, k ∈ range y.val.1 ↔ k ∈ A) ∧ y.val.2 = r := by
  have hS : HasDensity (splice A (floorJumpSet r) n) r :=
    (hasDensity_floorJumpSet hr0.le hr1).of_agree_above n fun k hk ↦ (mem_splice_of_le hk).symm
  have h0S : 0 ∉ splice A (floorJumpSet r) n := fun h ↦ h0 ((mem_splice_of_lt hn).mp h)
  refine ⟨ofSet _ h0S (hS.infinite hr0) r hS, fun k hk ↦ ?_, rfl⟩
  rw [range_ofSet]
  exact mem_splice_of_lt hk

/-! ### The greedy construction -/

/-- The points of `C` whose ranges agree with `F` below `n`. -/
private def extensions (C : Set DuncanSpace) (F : Set ℕ) (n : ℕ) : Set DuncanSpace :=
  {y | y ∈ C ∧ ∀ k < n, k ∈ range y.val.1 ↔ k ∈ F}

/-- Extensions depend only on the pattern below `n`. -/
private theorem extensions_congr {C : Set DuncanSpace} {F G : Set ℕ} {n : ℕ}
    (h : ∀ k < n, k ∈ F ↔ k ∈ G) : extensions C F n = extensions C G n := by
  ext y
  simp only [extensions, mem_ofPred_eq]
  exact and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ iff_congr Iff.rfl (h k hk)

/-- Agreeing on a longer initial segment is more restrictive. -/
private theorem extensions_anti {C : Set DuncanSpace} {F : Set ℕ} {m n : ℕ} (hmn : m ≤ n) :
    extensions C F n ⊆ extensions C F m :=
  fun _ hy ↦ ⟨hy.1, fun k hk ↦ hy.2 k (hk.trans_le hmn)⟩

/-- The supremum of the densities of the points of `C` agreeing with `F` below `n` (meaningful
when there is such a point). -/
private def supDensity (C : Set DuncanSpace) (F : Set ℕ) (n : ℕ) : ℝ :=
  sSup ((fun y : DuncanSpace ↦ y.val.2) '' extensions C F n)

/-- The densities of extensions are bounded above by one. -/
private theorem bddAbove_density (C : Set DuncanSpace) (F : Set ℕ) (n : ℕ) :
    BddAbove ((fun y : DuncanSpace ↦ y.val.2) '' extensions C F n) :=
  ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (density_mem_Icc y).2⟩

/-- The density of an extension is at most the supremum. -/
private theorem le_supDensity {C : Set DuncanSpace} {F : Set ℕ} {n : ℕ} {y : DuncanSpace}
    (hy : y ∈ extensions C F n) : y.val.2 ≤ supDensity C F n :=
  le_csSup (bddAbove_density C F n) ⟨y, hy, rfl⟩

/-- When there are extensions, the supremum of their densities is at most one. -/
private theorem supDensity_le_one {C : Set DuncanSpace} {F : Set ℕ} {n : ℕ}
    (hne : (extensions C F n).Nonempty) : supDensity C F n ≤ 1 :=
  csSup_le (hne.image _) (by rintro _ ⟨y, -, rfl⟩; exact (density_mem_Icc y).2)

/-- When there are always extensions, the supremum of their densities decreases. -/
private theorem supDensity_anti {C : Set DuncanSpace} {F : Set ℕ}
    (hne : ∀ n, (extensions C F n).Nonempty) : Antitone (supDensity C F) :=
  fun m n hmn ↦ csSup_le_csSup (bddAbove_density C F m) ((hne n).image _)
    (image_mono (extensions_anti hmn))

/-- The greedy rule deciding whether to take `n`, given the set `F` of numbers taken below `n`:
below `M`, copy `P`; from `M` on, take `n` when the number of elements of `F` below `n` is at
most `n` times the supremum of the densities of the points of `C` agreeing with `F` below
`n`. -/
private def GreedyRule (C : Set DuncanSpace) (P : Set ℕ) (M : ℕ) (F : Set ℕ) (n : ℕ) : Prop :=
  n < M ∧ n ∈ P ∨ M ≤ n ∧ (setCountBelow F n : ℝ) ≤ supDensity C F n * n

/-- The greedy rule at `n` depends only on the pattern below `n`. -/
private theorem greedyRule_congr {C : Set DuncanSpace} {P : Set ℕ} {M : ℕ} {F G : Set ℕ}
    {n : ℕ} (h : ∀ k < n, k ∈ F ↔ k ∈ G) : GreedyRule C P M F n ↔ GreedyRule C P M G n := by
  simp only [GreedyRule, supDensity, setCountBelow_congr h, extensions_congr h]

/-- The numbers below `n` taken by the greedy rule. -/
private def greedyWord (C : Set DuncanSpace) (P : Set ℕ) (M : ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => {k | k ∈ greedyWord C P M n ∨ k = n ∧ GreedyRule C P M (greedyWord C P M n) n}

/-- The set of numbers taken by the greedy rule. -/
private def greedySet (C : Set DuncanSpace) (P : Set ℕ) (M : ℕ) : Set ℕ :=
  {k | k ∈ greedyWord C P M (k + 1)}

/-- The greedy word of length `n` lies below `n`. -/
private theorem lt_of_mem_greedyWord {C : Set DuncanSpace} {P : Set ℕ} {M : ℕ} {n k : ℕ}
    (hk : k ∈ greedyWord C P M n) : k < n := by
  induction n with
  | zero => exact absurd hk (notMem_empty k)
  | succ n ih =>
    rcases hk with hk | ⟨rfl, -⟩
    · exact (ih hk).trans (Nat.lt_succ_self n)
    · exact Nat.lt_succ_self k

/-- The greedy word of length `n` is the greedy set below `n`. -/
private theorem mem_greedyWord_iff {C : Set DuncanSpace} {P : Set ℕ} {M : ℕ} {n k : ℕ}
    (hk : k < n) : k ∈ greedyWord C P M n ↔ k ∈ greedySet C P M := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · change k ∈ greedyWord C P M n ∨ k = n ∧ _ ↔ _
      rw [← ih hkn]
      exact or_iff_left fun h ↦ hkn.ne h.1
    · rfl

/-- The greedy set takes `n` exactly when the greedy rule says so. -/
private theorem mem_greedySet_iff {C : Set DuncanSpace} {P : Set ℕ} {M : ℕ} (n : ℕ) :
    n ∈ greedySet C P M ↔ GreedyRule C P M (greedySet C P M) n := by
  change n ∈ greedyWord C P M n ∨ n = n ∧ GreedyRule C P M (greedyWord C P M n) n ↔ _
  rw [greedyRule_congr fun k hk ↦ mem_greedyWord_iff hk]
  simp only [true_and, or_iff_right fun h ↦ (lt_of_mem_greedyWord h).false]

/-- Below `M` the greedy set copies `P`. -/
private theorem mem_greedySet_of_lt {C : Set DuncanSpace} {P : Set ℕ} {M k : ℕ} (hk : k < M) :
    k ∈ greedySet C P M ↔ k ∈ P := by
  rw [mem_greedySet_iff, GreedyRule]
  simp only [hk, true_and, not_le.mpr hk, false_and, or_false]

/-- From `M` on, the count of the greedy set grows by one exactly when the proportion of the
greedy set below `n` is at most its target. -/
private theorem setCountBelow_greedySet_succ {C : Set DuncanSpace} {P : Set ℕ} {M n : ℕ}
    (hn : M ≤ n) :
    (setCountBelow (greedySet C P M) (n + 1) : ℝ) =
      if (setCountBelow (greedySet C P M) n : ℝ) ≤ supDensity C (greedySet C P M) n * n then
        (setCountBelow (greedySet C P M) n : ℝ) + 1
      else (setCountBelow (greedySet C P M) n : ℝ) := by
  have hmem : n ∈ greedySet C P M ↔
      (setCountBelow (greedySet C P M) n : ℝ) ≤ supDensity C (greedySet C P M) n * n := by
    rw [mem_greedySet_iff, GreedyRule]
    simp only [not_lt.mpr hn, false_and, hn, true_and, false_or]
  by_cases h : (setCountBelow (greedySet C P M) n : ℝ) ≤ supDensity C (greedySet C P M) n * n
  · rw [setCountBelow_succ_of_mem (hmem.mpr h), Nat.cast_succ, ite_eq_left h]
  · rw [setCountBelow_succ_of_notMem (mt hmem.mp h), ite_eq_right h]

/-- Near a point `x` of an open set `U` there is a density `r ∈ (0, 1]`, larger than that of `x`
when that is less than one, such that every pattern agreeing with `x` below some `M > 0`
extends below every `n` to a point of `U` of density `r`. -/
private theorem exists_extension_of_mem_nhds {x : DuncanSpace} {U : Set DuncanSpace}
    (hU : U ∈ 𝓝 x) :
    ∃ M : ℕ, 0 < M ∧ ∃ r : ℝ, r ∈ Ioc (0 : ℝ) 1 ∧ (x.val.2 < 1 → x.val.2 < r) ∧
      ∀ G : Set ℕ, 0 ∉ G → (∀ k < M, k ∈ G ↔ k ∈ range x.val.1) → ∀ n : ℕ,
        ∃ y ∈ extensions U G n, y.val.2 = r := by
  obtain ⟨M₀, ε, hε, hM₀⟩ := exists_agree_range_subset hU
  have hδ := density_mem_Icc x
  set r := min (x.val.2 + ε / 2) 1
  have hr0 : 0 < r := lt_min (by linarith [hδ.1]) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  refine ⟨M₀ + 1, M₀.succ_pos, r, ⟨hr0, hr1⟩, fun hx1 ↦ lt_min (by linarith) hx1,
    fun G hG0 hGx n ↦ ?_⟩
  obtain ⟨y, hy, hyr⟩ := exists_agree_density G hG0 (max n (M₀ + 1)) (by omega) hr0 hr1
  refine ⟨y, ⟨hM₀ y (fun k hk ↦ (hy k (by omega)).trans (hGx k (by omega))) ?_,
    fun k hk ↦ hy k (by omega)⟩, hyr⟩
  rw [hyr, abs_lt]
  constructor
  · linarith [le_min (show x.val.2 ≤ x.val.2 + ε / 2 by linarith) hδ.2]
  · linarith [min_le_left (x.val.2 + ε / 2) 1]

/-- If a closed set `C` has extensions of `G` below every `n`, and the suprema of their densities
converge to the density `t` of `G`, then the point enumerating `G` lies in `C`. -/
private theorem ofSet_mem_of_isClosed {C : Set DuncanSpace} (hC : IsClosed C) {G : Set ℕ}
    {h0 : 0 ∉ G} {hG : G.Infinite} {t : ℝ} {hGt : HasDensity G t}
    (hne : ∀ n, (extensions C G n).Nonempty) (hst : Tendsto (supDensity C G) atTop (𝓝 t)) :
    ofSet G h0 hG t hGt ∈ C := by
  have hB (n : ℕ) : ∃ y ∈ extensions C G n, supDensity C G n - 1 / ((n : ℝ) + 1) < y.val.2 := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ((hne n).image _)
      (show supDensity C G n - 1 / ((n : ℝ) + 1) < supDensity C G n by linarith)
    exact ⟨y, hy, hlt⟩
  choose B hB using hB
  have hlow : Tendsto (fun n : ℕ ↦ supDensity C G n - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [sub_zero] using hst.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hBδ : Tendsto (fun n ↦ (B n).val.2) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hst (fun n ↦ (hB n).2.le)
      fun n ↦ le_supDensity (hB n).1
  refine hC.mem_of_tendsto (tendsto_of_agree_range (fun n k hk ↦ ?_) hBδ)
    (Eventually.of_forall fun n ↦ (hB n).1.1)
  rw [range_ofSet]
  exact (hB n).1.2 k hk

/-! ### Clopen sets -/

/-- **Clopen sets of Duncan's space.** Every nonempty clopen subset of Duncan's space contains a
point of density one. -/
theorem exists_density_eq_one_of_isClopen {C : Set DuncanSpace} (hC : IsClopen C)
    (hne : C.Nonempty) : ∃ x ∈ C, x.val.2 = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hM, α, ⟨hα0, -⟩, -, hext⟩ := exists_extension_of_mem_nhds (hC.isOpen.mem_nhds hx₀)
  -- The greedy set, copying `x₀` below `M`.
  set G := greedySet C (range x₀.val.1) M
  have hG0 : 0 ∉ G := fun h ↦ zero_notMem_range x₀ ((mem_greedySet_of_lt hM).mp h)
  have hextG := hext G hG0 fun k hk ↦ mem_greedySet_of_lt hk
  have hne (n : ℕ) : (extensions C G n).Nonempty :=
    let ⟨y, hy, _⟩ := hextG n; ⟨y, hy⟩
  -- The targets decrease to `t ≥ α > 0`, and the greedy set has density `t`.
  set s := supDensity C G
  have hαs (n : ℕ) : α ≤ s n :=
    let ⟨_, hy, hyα⟩ := hextG n; hyα ▸ le_supDensity hy
  have hsbdd : BddBelow (range s) := ⟨α, by rintro _ ⟨n, rfl⟩; exact hαs n⟩
  set t := ⨅ n, s n
  have hst : Tendsto s atTop (𝓝 t) := tendsto_atTop_ciInf (supDensity_anti hne) hsbdd
  have ht0 : 0 < t := hα0.trans_le (le_ciInf hαs)
  have ht1 : t ≤ 1 := (ciInf_le hsbdd 0).trans (supDensity_le_one (hne 0))
  have hG : HasDensity G t :=
    GreedyAverage.tendsto_div hst ht0.le ht1 fun _ hn ↦ setCountBelow_greedySet_succ hn
  -- The point enumerating `G` lies in `C`, since `C` is closed.
  set p := ofSet G hG0 (hG.infinite ht0) t hG
  have hpC : p ∈ C := ofSet_mem_of_isClosed hC.isClosed hne hst
  -- Its density `t` is one, since `C` is open: otherwise every target would be at least some
  -- `r > t`.
  refine ⟨p, hpC, ?_⟩
  by_contra hp1
  obtain ⟨_, -, r, -, htr, hextp⟩ := exists_extension_of_mem_nhds (hC.isOpen.mem_nhds hpC)
  have hrt : r ≤ t := le_ciInf fun n ↦ by
    obtain ⟨_, hy, hyr⟩ := hextp G hG0 (fun k _ ↦ by rw [range_ofSet]) n
    exact hyr ▸ le_supDensity hy
  exact (htr (lt_of_le_of_ne ht1 hp1)).not_ge hrt

end TopologyByExample.DuncanSpace
end

/-! ## Sparse points of Duncan's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.DuncanSpace

/-- Quadratic growth bounds the counting function by the square root. -/
theorem countBelow_le_sqrt (x : ℕ → ℕ) (hx : ∀ i, (i + 1) ^ 2 ≤ x i) (n : ℕ) :
    sequenceCountBelow x n ≤ Nat.sqrt n := by
  classical
  have hs : (Finset.range n).filter (fun k ↦ k ∈ range x) ⊆
      (Finset.range (Nat.sqrt n)).image x := by
    intro k hk
    obtain ⟨hkn, i, rfl⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    have hi : i + 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr ((hx i).trans (by
      exact Nat.le_of_lt (Finset.mem_range.mp hkn)))
    omega
  exact (Finset.card_le_card hs).trans ((Finset.card_image_le).trans (by simp))

/-- A sequence growing at least quadratically has asymptotic density zero. -/
theorem density_zero_of_quadratic (x : ℕ → ℕ) (hx : ∀ i, (i + 1) ^ 2 ≤ x i) :
    Tendsto (fun n : ℕ ↦ (sequenceCountBelow x n : ℝ) / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlim
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hc0 : (sequenceCountBelow x n : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    exact_mod_cast countBelow_le_sqrt x hx n
  have hc := hc0.trans hsq
  calc
    (sequenceCountBelow x n : ℝ) / n ≤ Real.sqrt (n : ℝ) / n :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
    _ = _ := Real.sqrt_div_self

/-- An increasing sparse sequence above any prescribed coordinate bounds. -/
def sparseAbove (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (b 0 + 1)
  | n + 1 => max (sparseAbove b n + 1) (max ((n + 2) ^ 2) (b (n + 1) + 1))

/-- The sparse diagonal sequence is strictly increasing. -/
theorem strictMono_sparseAbove (b : ℕ → ℕ) : StrictMono (sparseAbove b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

/-- The sparse diagonal sequence grows quadratically. -/
theorem quadratic_sparseAbove (b : ℕ → ℕ) (n : ℕ) : (n + 1) ^ 2 ≤ sparseAbove b n := by
  cases n with
  | zero => simp [sparseAbove]
  | succ n => exact (le_max_left _ _).trans (le_max_right _ _)

/-- The sparse diagonal sequence exceeds each prescribed bound. -/
theorem bound_sparseAbove (b : ℕ → ℕ) (n : ℕ) : b n < sparseAbove b n := by
  cases n with
  | zero => exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  | succ n =>
    exact (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))

/-- A point of density zero exceeding arbitrary coordinate bounds. -/
def sparsePoint (b : ℕ → ℕ) : DuncanSpace :=
  ⟨(sparseAbove b, 0), strictMono_sparseAbove b, fun n ↦ by
    have h := quadratic_sparseAbove b n
    dsimp
    exact (pow_pos (by omega : 0 < n + 1) 2).trans_le h,
    density_zero_of_quadratic _ (quadratic_sparseAbove b)⟩

/-- Duncan's space is not sigma compact. -/
theorem not_sigmaCompactSpace : ¬SigmaCompactSpace DuncanSpace := by
  classical
  intro h
  let := h
  have hb (n : ℕ) : ∃ b : ℕ, ∀ z ∈ compactCovering DuncanSpace n, z.val.1 n ≤ b := by
    obtain ⟨b, hb⟩ := ((isCompact_compactCovering DuncanSpace n).image
      ((continuous_apply n).comp continuous_sequence)).finite_of_discrete.bddAbove
    exact ⟨b, fun z hz ↦ hb (mem_image_of_mem _ hz)⟩
  choose b hb using hb
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (sparsePoint b)
  have hle := hb n _ hn
  exact (not_lt_of_ge hle) (bound_sparseAbove b n)

/-- A binary sequence coded by small changes to a quadratic sequence. -/
def binaryCode (b : ℕ → Bool) (n : ℕ) : ℕ := (n + 1) ^ 2 + (b n).toNat

/-- Binary coding gives a strictly increasing sequence. -/
theorem strictMono_binaryCode (b : ℕ → Bool) : StrictMono (binaryCode b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  dsimp [binaryCode]
  cases b n <;> cases b (n + 1) <;>
    simp only [Bool.toNat_false, Bool.toNat_true, pow_two, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul] <;> omega

/-- The binary code has density zero and determines a point of Duncan's space. -/
def binaryPoint (b : ℕ → Bool) : DuncanSpace :=
  ⟨(binaryCode b, 0), strictMono_binaryCode b, fun n ↦ by
    dsimp [binaryCode]
    have hp : 0 < (n + 1) ^ 2 := pow_pos (by omega) _
    omega, density_zero_of_quadratic _ (fun _ ↦ Nat.le_add_right _ _)⟩

/-- Different binary sequences give different points. -/
theorem binaryPoint_injective : Function.Injective binaryPoint := by
  intro b c h
  funext n
  have he := congrArg (fun z : DuncanSpace ↦ z.val.1 n) h
  change (n + 1) ^ 2 + (b n).toNat = (n + 1) ^ 2 + (c n).toNat at he
  cases hbn : b n <;> cases hcn : c n <;> simp_all

/-- Duncan's space has cardinality continuum. -/
theorem cardinalityContinuum : CardinalityContinuum DuncanSpace := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  have h := Cardinal.mk_le_of_injective binaryPoint_injective
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_ofNat, Cardinal.two_power_aleph0] at h
  exact h

end TopologyByExample.DuncanSpace
end

/-! ## Properties of Duncan's space -/

noncomputable section
open Topology
namespace TopologyByExample.DuncanSpace

instance : Nontrivial DuncanSpace := binaryPoint_injective.nontrivial

/-- Duncan's space has no isolated point. -/
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint DuncanSpace := by
  intro h
  exact hasIsolatedPoint_iff_not_perfectSpace.mp h inferInstance

/-- Duncan's space is not of second category. -/
theorem not_not_isMeagre_univ : ¬¬IsMeagre (Set.univ : Set DuncanSpace) :=
  not_not.mpr isMeagre_univ

/-- Duncan's space is not zero-dimensional: every clopen set containing a point of density zero
contains a point of density one, so no clopen neighbourhood of that point is contained in the
open set of points of density below one. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace DuncanSpace := by
  intro h
  have hU : {y : DuncanSpace | y.val.2 < 1} ∈ 𝓝 (binaryPoint fun _ ↦ false) :=
    (isOpen_lt continuous_density continuous_const).mem_nhds (zero_lt_one' ℝ)
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp h).mem_nhds_iff.mp hU
  obtain ⟨y, hyV, hy⟩ := exists_density_eq_one_of_isClopen hV ⟨_, hxV⟩
  exact (hVU hyV).ne hy

end TopologyByExample.DuncanSpace
end

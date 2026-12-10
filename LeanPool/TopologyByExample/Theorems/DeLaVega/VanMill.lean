/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DeLaVega.Traces
public import LeanPool.TopologyByExample.Theorems.Sapirovskii.PiCharacterTightness

/-!
# From density at most `𝔠` to cardinality at most `𝔠` in homogeneous compacta

Let `X` be a homogeneous compact Hausdorff space of countable tightness with a dense subset `D` of
at most `𝔠` points. Then `|X| ≤ 𝔠`. This is van Mill's counting argument (the inequality
`|X| ≤ w(X)^{πχ(X)}` for homogeneous compacta), in the form used by Arhangel'skii, van Mill and
Ridderbos, with closed `G_δ` sets as the invariant family.

## Proof

There are at most `𝔠` closed `G_δ` sets (`mk_closedGδ_le`). By Šapirovskii's theorem each point
`m` has a countable local `π`-base, and shrinking its members gives a sequence of nonempty closed
`G_δ` sets such that every neighbourhood of `m` contains one of them. For a countable set `M` these
sequences combine into one sequence `φ` of closed `G_δ` sets with the same property at every point
of `closure M`. In a Hausdorff space the map
`x ↦ {A ⊆ ℕ | x ∈ closure (⋃_{n ∈ A} φ n)}` is then injective on `closure M`. Moving `x` to a fixed
point `x₀` by a homeomorphism `h` turns this set into the one computed at `x₀` for the sequence
`h⁻¹ ∘ φ`, again of closed `G_δ` sets. So `|closure M| ≤ 𝔠 ^ ℵ₀ = 𝔠`, and `X` is the union of the
closures of the at most `𝔠` countable subsets of `D`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

variable {X : Type} [TopologicalSpace X]

/-- The closed `G_δ` subsets of `X`. -/
abbrev ClosedGδ (X : Type) [TopologicalSpace X] : Type := {H : Set X // IsClosed H ∧ IsGδ H}

/-- The set of `A ⊆ ℕ` such that `x` lies in the closure of `⋃_{n ∈ A} ψ n`. -/
def code (x : X) (ψ : ℕ → ClosedGδ X) : Set (Set ℕ) :=
  {A | x ∈ closure (⋃ n ∈ A, (ψ n).val)}

/-- A sequence `φ` of nonempty sets such that every open neighbourhood of `x` contains some `φ n`
is recorded injectively by `code`, in a Hausdorff space. -/
theorem eq_of_code_eq [T2Space X] {φ : ℕ → ClosedGδ X} (hne : ∀ n, (φ n).val.Nonempty) {x y : X}
    (hx : ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, (φ n).val ⊆ U) (h : code x φ = code y φ) :
    x = y := by
  by_contra hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  let A : Set ℕ := {n | (φ n).val ⊆ U}
  have hxA : A ∈ code x φ := by
    rw [code, mem_ofPred_eq, mem_closure_iff]
    intro W hW hxW
    obtain ⟨n, hn⟩ := hx (W ∩ U) (hW.inter hU) ⟨hxW, hxU⟩
    obtain ⟨z, hz⟩ := hne n
    exact ⟨z, (hn hz).1, mem_iUnion₂.2 ⟨n, hn.trans inter_subset_right, hz⟩⟩
  rw [h] at hxA
  have hsub : (⋃ n ∈ A, (φ n).val) ⊆ Vᶜ := iUnion₂_subset fun n hn ↦
    hn.trans (subset_compl_iff_disjoint_right.2 hUV)
  exact closure_minimal hsub hV.isClosed_compl hxA hyV

/-- The image of a closed `G_δ` set under the inverse of a homeomorphism. -/
def pullback (h : X ≃ₜ X) (H : ClosedGδ X) : ClosedGδ X :=
  ⟨h ⁻¹' H.val, H.property.1.preimage h.continuous, H.property.2.preimage h.continuous⟩

/-- Homogeneity moves codes to a fixed base point. -/
theorem code_eq_code_pullback (h : X ≃ₜ X) (x₀ : X) (ψ : ℕ → ClosedGδ X) :
    code (h x₀) ψ = code x₀ (pullback h ∘ ψ) := by
  ext A
  simp only [code, mem_ofPred_eq, comp_apply, pullback]
  rw [← preimage_iUnion₂, ← h.preimage_closure, mem_preimage]

variable [CompactSpace X] [T2Space X] [CountablyTightSpace X]

/-- Every point has a sequence of nonempty closed `G_δ` sets such that every open neighbourhood
of the point contains one of them (Šapirovskii). -/
theorem exists_closedGδ_piNet (x : X) :
    ∃ ν : ℕ → ClosedGδ X, (∀ n, (ν n).val.Nonempty) ∧
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, (ν n).val ⊆ U := by
  obtain ⟨𝒱, h𝒱, hc⟩ := Sapirovskii.exists_countable_isLocalPiBase_of_countablyTightSpace x
  have hne : 𝒱.Nonempty := by
    obtain ⟨V, hV, -⟩ := h𝒱.2 univ isOpen_univ (mem_univ x)
    exact ⟨V, hV⟩
  obtain ⟨v, rfl⟩ := hc.exists_eq_range hne
  have hZ : ∀ n, ∃ Z : ClosedGδ X, Z.val.Nonempty ∧ Z.val ⊆ v n := by
    intro n
    obtain ⟨hvo, z, hz⟩ := h𝒱.1 (v n) ⟨n, rfl⟩
    obtain ⟨Z, hZc, hZg, hzZ, hZd⟩ :=
      exists_isClosed_isGδ_mem_disjoint hvo.isClosed_compl (notMem_compl_iff.2 hz)
    exact ⟨⟨Z, hZc, hZg⟩, ⟨z, hzZ⟩, subset_compl_iff_disjoint_right.2 hZd |>.trans
      (compl_compl (v n)).subset⟩
  choose ν hνne hνv using hZ
  refine ⟨ν, hνne, fun U hU hxU ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h𝒱.2 U hU hxU
  exact ⟨n, (hνv n).trans hn⟩

/-- **Closures of countable sets are small.** In a homogeneous compact Hausdorff space of
countable tightness with at most `𝔠` closed `G_δ` sets, the closure of a countable set has at most
`𝔠` points. -/
theorem mk_closure_le (hX : IsHomogeneousSpace X) (hB : #(ClosedGδ X) ≤ 𝔠) {M : Set X}
    (hM : M.Countable) : #(closure M) ≤ 𝔠 := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · simp
  obtain ⟨s, rfl⟩ := hM.exists_eq_range hMne
  choose ν hνne hνU using exists_closedGδ_piNet (X := X)
  let φ : ℕ → ClosedGδ X := fun n ↦ ν (s (Nat.unpair n).1) (Nat.unpair n).2
  have hφne : ∀ n, (φ n).val.Nonempty := fun n ↦ hνne _ _
  have hφU : ∀ x ∈ closure (range s), ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, (φ n).val ⊆ U := by
    intro x hx U hU hxU
    obtain ⟨_, hyU, i, rfl⟩ := mem_closure_iff.1 hx U hU hxU
    obtain ⟨k, hk⟩ := hνU (s i) U hU hyU
    exact ⟨Nat.pair i k, by simpa [φ, Nat.unpair_pair] using hk⟩
  obtain ⟨x₀⟩ : Nonempty X := ⟨s 0⟩
  have hmem : ∀ x : closure (range s), code x.val φ ∈ range fun ψ : ℕ → ClosedGδ X ↦ code x₀ ψ := by
    intro x
    obtain ⟨h, hh⟩ := hX x₀ x.val
    exact ⟨pullback h ∘ φ, by simp only; rw [← code_eq_code_pullback, hh]⟩
  let g : closure (range s) → range fun ψ : ℕ → ClosedGδ X ↦ code x₀ ψ :=
    fun x ↦ ⟨code x.val φ, hmem x⟩
  have hg : Injective g := by
    intro x y hxy
    exact Subtype.ext (eq_of_code_eq hφne (hφU x.val x.property) (congrArg Subtype.val hxy))
  exact (mk_le_of_injective hg).trans (mk_range_le.trans (mk_nat_arrow_le_continuum hB))

/-- **Van Mill's counting argument.** A homogeneous compact Hausdorff space of countable tightness
with a dense subset of at most `𝔠` points has at most `𝔠` points. -/
theorem mk_le_continuum_of_dense (hX : IsHomogeneousSpace X) {D : Set X} (hD : #D ≤ 𝔠)
    (hdense : Dense D) : #X ≤ 𝔠 := by
  have hB := mk_closedGδ_le hD hdense
  have hcov : (univ : Set X) ⊆ ⋃ C : {C : Set X // C ⊆ D ∧ C.Countable}, closure C.val := by
    intro x _
    obtain ⟨C, hCD, hCc, hxC⟩ := CountablyTightSpace.out D x (hdense x)
    exact mem_iUnion.2 ⟨⟨C, hCD, hCc⟩, hxC⟩
  rw [← mk_univ]
  refine (mk_le_mk_of_subset hcov).trans ?_
  refine (TbeOp0521.mk_iUnion_le_of_le _ fun C ↦ mk_closure_le hX hB C.property.2).trans ?_
  exact (mul_le_mul' (mk_countable_subsets_le hD) le_rfl).trans_eq continuum_mul_self

end TopologyByExample.OpenProblems.Solutions.TbeOp0080

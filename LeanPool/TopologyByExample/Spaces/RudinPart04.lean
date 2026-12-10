/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Theorems.CompleteArcSpace
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace
import LeanPool.TopologyByExample.Theorems.DenseSubspaces
import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact

/-!
# Rudin's Dowker and related spaces (part 4)

Consolidated module combining the following components:
- `RudinNonHereditaryNormal`: Rudin's space is not hereditarily normal
- `RudinStatements`: Reader-facing statements for Rudin's space
- `RudinArcSpace`: The complete arc space over Rudin's Dowker space
- `RudinBernsteinSpace`: The complete Bernstein space over Rudin's Dowker space
- `RudinRealcompactProfile`: Additional properties of Rudin's realcompactification
- `RudinRealcompactLindelof`: An uncountable open partition of Rudin's realcompactification
- `RudinRealcompactStatements`: Exact statements for Rudin's realcompactification

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Rudin's space is not hereditarily normal -/

noncomputable section
open Set Filter Topology TopologicalSpace Order
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The two-coordinate strip with the top endpoint omitted in the first coordinate. -/
def plankSet : Set Space := {x | ordinal (x.coord 1) < Ordinal.omega 2 ∧
  ordinal (x.coord 2) ≤ Ordinal.omega 2 ∧
  ∀ n, n ≠ 1 → n ≠ 2 → x.coord n = constantOmegaOne.coord n}

/-- The cofinality-filtered ordinal strip with its subspace topology. -/
abbrev Plank : Type := plankSet

/-- A two-coordinate point lies in the strip when its first coordinate is below `ω₂`. -/
theorem pairPoint_mem_plank {a b : Ordinal.{0}} (ha : a < Ordinal.omega 2)
    (hb : b ≤ Ordinal.omega 2) (hca : ℵ₀ < a.cof) (hcb : ℵ₀ < b.cof) :
    pairPoint a b ha.le hb hca hcb ∈ plankSet := by
  refine ⟨?_, ?_, fun _ hn1 hn2 ↦ pairPoint_coord_of_ne _ _ _ _ _ _ hn1 hn2⟩
  · simpa only [ordinal_pairPoint_one] using ha
  · simpa only [ordinal_pairPoint_two] using hb

/-- Diagonal points indexed by ordinals of cofinality `ω₁`. -/
def plankDiagonal (a : cofinalityOne) : Plank :=
  ⟨pairPoint a.val.toOrd a.val.toOrd a.val.toOrd.property.le a.val.toOrd.property.le
    (a.property ▸ Cardinal.aleph0_lt_aleph_one) (a.property ▸ Cardinal.aleph0_lt_aleph_one),
    pairPoint_mem_plank a.val.toOrd.property _ _ _⟩

/-- Self-bounded boxes also form neighbourhoods in the strip. -/
theorem exists_box_plank {x : Plank} {U : Set Plank} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ lower : Ambient, x.val ∈ box lower x.val.coord ∧
      ∀ y : Plank, y.val ∈ box lower x.val.coord → y ∈ U := by
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have hxV : x.val ∈ V := by rw [← hVU] at hxU; exact hxU
  obtain ⟨lower, hx, hsub⟩ := exists_box_self_subset hV hxV
  refine ⟨lower, hx, fun y hy ↦ ?_⟩
  rw [← hVU]
  exact hsub hy

/-- The strip's diagonal is closed. -/
theorem isClosed_plank_diagonal :
    IsClosed {x : Plank | ordinal (x.val.coord 1) = ordinal (x.val.coord 2)} := by
  have hc : IsClosed {x : Space | ordinal (x.coord 1) = ordinal (x.coord 2)} := by
    have he : {x : Space | ordinal (x.coord 1) = ordinal (x.coord 2)} =
        ({x : Space | ordinal (x.coord 1) < ordinal (x.coord 2)} ∪
          {x : Space | ordinal (x.coord 2) < ordinal (x.coord 1)})ᶜ := by
      ext x
      change ordinal (x.coord 1) = ordinal (x.coord 2) ↔
        ¬(ordinal (x.coord 1) < ordinal (x.coord 2) ∨
          ordinal (x.coord 2) < ordinal (x.coord 1))
      simp only [not_or, not_lt]
      exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
    rw [he]
    exact ((isOpen_ordinal_lt 1 2).union (isOpen_ordinal_lt 2 1)).isClosed_compl
  exact hc.preimage continuous_subtype_val

/-- The strip's top edge is closed. -/
theorem isClosed_plank_edge :
    IsClosed {x : Plank | ordinal (x.val.coord 2) = Ordinal.omega 2} := by
  let c : Coordinate 2 := coordinate 2 (Ordinal.omega 2) (Ordinal.omega.monotone le_self_add)
  have he : {x : Space | ordinal (x.coord 2) = Ordinal.omega 2} = {x | x.coord 2 = c} := by
    ext x
    change ordinal (x.coord 2) = Ordinal.omega 2 ↔ x.coord 2 = c
    rw [← show ordinal c = Ordinal.omega 2 from ordinal_coordinate _ _ _]
    exact ordinal_injective.eq_iff
  exact (he ▸ isClosed_coordinate_eq 2 c).preimage continuous_subtype_val

/-- The two closed subsets of the strip cannot be separated. -/
theorem not_normalSpace_plank : ¬NormalSpace Plank := by
  classical
  intro hnormal
  let := hnormal
  let D : Set Plank := {x | ordinal (x.val.coord 1) = ordinal (x.val.coord 2)}
  let E : Set Plank := {x | ordinal (x.val.coord 2) = Ordinal.omega 2}
  have hDE : Disjoint D E := by
    rw [disjoint_left]
    intro x hxD hxE
    exact x.property.1.ne (hxD.trans hxE)
  obtain ⟨U, V, hU, hV, hDU, hEV, hUV⟩ :=
    normal_separation isClosed_plank_diagonal isClosed_plank_edge hDE
  have hdiag (a : cofinalityOne) : plankDiagonal a ∈ U := hDU (by
    change ordinal ((plankDiagonal a).val.coord 1) = ordinal ((plankDiagonal a).val.coord 2)
    simp only [plankDiagonal, ordinal_pairPoint_one, ordinal_pairPoint_two])
  choose lower hbox hsub using fun a : cofinalityOne ↦ exists_box_plank hU (hdiag a)
  have hl (a : cofinalityOne) : max (ordinal (lower a 1)) (ordinal (lower a 2)) < a.val.toOrd := by
    apply max_lt
    · simpa only [plankDiagonal, ordinal_pairPoint_one] using ordinal_lt_ordinal.2 ((hbox a 1).1)
    · simpa only [plankDiagonal, ordinal_pairPoint_two] using ordinal_lt_ordinal.2 ((hbox a 2).1)
  let bound (a : cofinalityOne) : Index 1 := Ordinal.ToType.mk
    ⟨max (ordinal (lower a 1)) (ordinal (lower a 2)), (hl a).trans a.val.toOrd.property⟩
  have hbound (a : cofinalityOne) : bound a < a.val := by
    have h : (⟨max (ordinal (lower a 1)) (ordinal (lower a 2)),
        (hl a).trans a.val.toOrd.property⟩ :
        Iio (Ordinal.omega ((↑(1 : ℕ) : Ordinal.{0}) + 1))) < a.val.toOrd := hl a
    have he : Ordinal.ToType.mk a.val.toOrd = a.val :=
      Ordinal.ToType.mk.apply_symm_apply a.val
    have h' := Ordinal.ToType.mk.strictMono h
    rw [he] at h'
    exact h'
  let f : Index 1 → Index 1 := fun a ↦ if ha : a ∈ cofinalityOne then bound ⟨a, ha⟩ else a
  have hf : ∀ a ∈ cofinalityOne, f a < a := by
    intro a ha
    simpa only [f, dite_eq_left ha] using hbound ⟨a, ha⟩
  have hcof : Order.cof (Index 1) ≠ ℵ₀ := by
    rw [cof_index]
    exact (Cardinal.aleph0_lt_aleph.2 (by norm_num)).ne'
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton hcof isStationary_cofinalityOne hf
  obtain ⟨b, hab, hb, hbc⟩ := exists_cofinality_one_below_omegaTwo a.toOrd.property
  have hcb : ℵ₀ < b.cof := hbc ▸ Cardinal.aleph0_lt_aleph_one
  let edge : Plank := ⟨pairPoint b (Ordinal.omega 2) hb.le le_rfl hcb
    uncountable_cofinality_omegaTwo, pairPoint_mem_plank hb _ _ _⟩
  have hedge : edge ∈ V := hEV (by
    change ordinal (edge.val.coord 2) = Ordinal.omega 2
    dsimp only [edge]
    exact ordinal_pairPoint_two _ _ _ _ _ _)
  obtain ⟨edgeLower, hebox, hesub⟩ := exists_box_plank hV hedge
  have hel : ordinal (edgeLower 2) < Ordinal.omega 2 := by
    simpa only [edge, ordinal_pairPoint_two] using ordinal_lt_ordinal.2 ((hebox 2).1)
  let c : Index 1 := Ordinal.ToType.mk ⟨max b (ordinal (edgeLower 2)) + 1,
    (Cardinal.isSuccLimit_omega 2).add_one_lt (max_lt hb hel)⟩
  obtain ⟨d, hd, hcd⟩ := ha.isCofinal c
  have hd1 : d ∈ cofinalityOne := hd.1
  have hfd : f d = a := hd.2
  have hba : bound ⟨d, hd1⟩ = a := by simpa only [f, dite_eq_left hd1] using hfd
  have hlmax : max (ordinal (lower ⟨d, hd1⟩ 1)) (ordinal (lower ⟨d, hd1⟩ 2)) = a.toOrd := by
    have h := congrArg (fun z : Index 1 ↦ z.toOrd.val) hba
    simpa only [bound, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using h
  have hcdo : max b (ordinal (edgeLower 2)) + 1 ≤ d.toOrd := by
    have h : (c.toOrd : Ordinal.{0}) ≤ d.toOrd := Ordinal.ToType.mk.symm.monotone hcd
    have he : (c.toOrd : Ordinal.{0}) = max b (ordinal (edgeLower 2)) + 1 := by
      simp only [c, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    rw [he] at h
    exact h
  have hbd : b < d.toOrd := (le_max_left _ _).trans_lt ((lt_add_one _).trans_le hcdo)
  have hled : ordinal (edgeLower 2) < d.toOrd :=
    (le_max_right _ _).trans_lt ((lt_add_one _).trans_le hcdo)
  have hdc : ℵ₀ < (d.toOrd : Ordinal.{0}).cof := hd1 ▸ Cardinal.aleph0_lt_aleph_one
  let y : Plank := ⟨pairPoint b d.toOrd hb.le d.toOrd.property.le hcb hdc,
    pairPoint_mem_plank hb _ _ _⟩
  have hyU : y ∈ U := by
    apply hsub ⟨d, hd1⟩ y
    change pairPoint b d.toOrd hb.le d.toOrd.property.le hcb hdc ∈
      box (lower ⟨d, hd1⟩) (plankDiagonal ⟨d, hd1⟩).val.coord
    refine pairPoint_mem_box (hbox ⟨d, hd1⟩) (plankDiagonal ⟨d, hd1⟩).property.2.2
      b d.toOrd hb.le d.toOrd.property.le hcb hdc ?_ ?_ ?_ ?_
    · exact ((le_max_left _ _).trans_eq hlmax).trans_lt hab
    · simpa only [plankDiagonal, ordinal_pairPoint_one] using hbd.le
    · exact (((le_max_right _ _).trans_eq hlmax).trans_lt hab).trans hbd
    · simp only [plankDiagonal, ordinal_pairPoint_two, le_refl]
  have hyV : y ∈ V := by
    apply hesub y
    change pairPoint b d.toOrd hb.le d.toOrd.property.le hcb hdc ∈ box edgeLower edge.val.coord
    refine pairPoint_mem_box hebox edge.property.2.2
      b d.toOrd hb.le d.toOrd.property.le hcb hdc ?_ ?_ ?_ ?_
    · simpa only [edge, ordinal_pairPoint_one] using ordinal_lt_ordinal.2 ((hebox 1).1)
    · simp only [edge, ordinal_pairPoint_one, le_refl]
    · exact hled
    · simpa only [edge, ordinal_pairPoint_two] using d.toOrd.property.le
  exact disjoint_left.1 hUV hyU hyV

/-- Rudin's space is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace Space := by
  intro h
  let := h
  exact not_normalSpace_plank inferInstance

end TopologyByExample.RudinDowker
end

/-! ## Reader-facing statements for Rudin's space -/

section
open Set

namespace TopologyByExample.RudinDowker

/-- The closed tails decrease to the empty set, but every sequence of open
neighbourhoods of them has a common point. -/
theorem closed_tail_obstruction :
    (∀ n, IsClosed (closedTail n)) ∧ Antitone closedTail ∧ (⋂ n, closedTail n) = ∅ ∧
      ∀ U : ℕ → Set Space, (∀ n, IsOpen (U n)) → (∀ n, closedTail n ⊆ U n) →
        (⋂ n, U n).Nonempty :=
  ⟨isClosed_closedTail, closedTail_antitone, iInter_closedTail, iInter_open_closedTail_nonempty⟩

end TopologyByExample.RudinDowker
end

/-! ## The complete arc space over Rudin's Dowker space -/

noncomputable section
namespace TopologyByExample

/-- The complete arc space over Rudin's Dowker space. -/
abbrev RudinArcSpace : Type := CompleteArcSpace RudinDowker.Space

namespace RudinArcSpace

/-- `RudinArcSpace` is nonempty. -/
theorem nonempty : Nonempty RudinArcSpace := inferInstance

/-- `RudinArcSpace` is nontrivial. -/
theorem nontrivial : Nontrivial RudinArcSpace := inferInstance

/-- `RudinArcSpace` is Hausdorff. -/
theorem t2Space : T2Space RudinArcSpace := inferInstance

/-- `RudinArcSpace` is normal. -/
theorem normalSpace : NormalSpace RudinArcSpace := inferInstance

/-- `RudinArcSpace` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace RudinArcSpace :=
  CompleteArcSpace.not_completelyNormalSpace_of_not RudinDowker.not_completelyNormalSpace

/-- `RudinArcSpace` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RudinArcSpace := by
  refine CompleteArcSpace.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  let := h
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

/-- `RudinArcSpace` is connected. -/
theorem connectedSpace : ConnectedSpace RudinArcSpace := inferInstance

/-- `RudinArcSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace RudinArcSpace := inferInstance

/-- `RudinArcSpace` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace RudinArcSpace := inferInstance

/-- `RudinArcSpace` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace RudinArcSpace := inferInstance

/-- `RudinArcSpace` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace RudinArcSpace := inferInstance

end RudinArcSpace

end TopologyByExample
end

/-! ## The complete Bernstein space over Rudin's Dowker space -/

noncomputable section
namespace TopologyByExample

/-- The complete Bernstein space over Rudin's Dowker space. -/
abbrev RudinBernsteinSpace : Type := CompleteBernsteinSpace RudinDowker.Space

namespace RudinBernsteinSpace

/-- `RudinBernsteinSpace` is nonempty. -/
theorem nonempty : Nonempty RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is nontrivial. -/
theorem nontrivial : Nontrivial RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is Hausdorff. -/
theorem t2Space : T2Space RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is normal. -/
theorem normalSpace : NormalSpace RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace RudinBernsteinSpace :=
  CompleteBernsteinSpace.not_completelyNormalSpace_of_not RudinDowker.not_completelyNormalSpace

/-- `RudinBernsteinSpace` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace RudinBernsteinSpace := by
  refine CompleteBernsteinSpace.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  let := h
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

/-- `RudinBernsteinSpace` is connected. -/
theorem connectedSpace : ConnectedSpace RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace RudinBernsteinSpace := inferInstance

/-- `RudinBernsteinSpace` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace RudinBernsteinSpace :=
  inferInstance

/-- `RudinBernsteinSpace` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace RudinBernsteinSpace :=
  CompleteBernsteinSpace.not_stronglyConnectedSpace

/-- `RudinBernsteinSpace` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace RudinBernsteinSpace :=
  CompleteBernsteinSpace.not_biconnectedSpace

end RudinBernsteinSpace

end TopologyByExample
end

/-! ## Additional properties of Rudin's realcompactification -/

noncomputable section
open Set Topology
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- Every coordinate has ordinal value at least `ω₁`. -/
theorem omegaOne_le_ordinal (x : Space) (n : ℕ) : ω₁ ≤ ordinal (x.coord n) := by
  simpa only [Cardinal.ord_aleph] using
    (Cardinal.ord_le.2 (Cardinal.aleph_one_le_iff.2
      ((x.cofinalities n).trans_le (Ordinal.cof_le_card _))))

/-- The least point of the original space remains isolated in the realcompactification. -/
theorem isOpen_singleton_constantOmegaOne :
    IsOpen ({inclusion constantOmegaOne} : Set Space) := by
  have he : box zero constantOmegaOne.coord = {inclusion constantOmegaOne} := by
    apply Subset.antisymm
    · intro x hx
      apply mem_singleton_iff.2
      apply Space.ext
      funext n
      apply ordinal_injective
      apply le_antisymm
      · exact ordinal_le_ordinal.2 ((hx n).2)
      · simpa only [inclusion, constantOmegaOne, ordinal_coordinate] using omegaOne_le_ordinal x n
    · exact singleton_subset_iff.2 (mem_box_zero_self (inclusion constantOmegaOne))
  exact he ▸ isOpen_box zero constantOmegaOne.coord

instance : HasIsolatedPoint Space :=
  ⟨⟨inclusion constantOmegaOne, isOpen_singleton_constantOmegaOne⟩⟩

instance : Infinite Space := Infinite.of_injective inclusion inclusion_injective

instance : Nontrivial Space := inferInstance

/-- The realcompactification is not scattered, since the original space is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace Space := by
  intro h
  let := h
  exact RudinDowker.not_scatteredSpace
    (ScatteredSpace.of_injective inclusion_injective isEmbedding_inclusion.continuous)

/-- The realcompactification is not hereditarily normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace Space := by
  intro h
  let := h
  exact RudinDowker.not_completelyNormalSpace isEmbedding_inclusion.isInducing.completelyNormalSpace

/-- The realcompactification fails the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  fun h ↦ RudinDowker.not_countableChainCondition
    (ccc_of_isDenseInducing isDenseEmbedding_inclusion.isDenseInducing h)

/-- The realcompactification is not extremally disconnected. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected Space := by
  intro h
  let := h
  exact RudinDowker.not_extremallyDisconnected
    (extremallyDisconnected_of_isDenseInducing isDenseEmbedding_inclusion.isDenseInducing)

end TopologyByExample.RudinRealcompactification
end

/-! ## An uncountable open partition of Rudin's realcompactification -/

noncomputable section
open Set Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- The two zeroth-coordinate choices used in the binary encoding. -/
def binaryInput (b : Bool) : Coordinate 0 := if b then constantOmegaOne.coord 0 else zero 0

/-- Encode every binary sequence with all coordinate cofinalities equal to `ℵ₁`. -/
def binaryPoint (s : ℕ → Bool) : Space where
  coord
    | 0 => constantOmegaOne.coord 0
    | n + 1 => coordinate (n + 1) (inflate (ordinal (binaryInput (s n))))
        (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          (inflate_lt_next (Nat.zero_le n) (binaryInput (s n))).le)
  cofinalities := by
    intro n
    cases n with
    | zero => exact RudinDowker.uncountable_cofinality constantOmegaOne 0
    | succ n => simpa only [ordinal_coordinate, cof_inflate] using Cardinal.aleph0_lt_aleph_one

/-- Read the coordinates above the least allowed value. -/
def binaryPattern (x : Space) (n : ℕ) : Bool :=
  decide (constantOmegaOne.coord (n + 1) < x.coord (n + 1))

/-- The binary encoding realises its prescribed pattern. -/
theorem binaryPattern_binaryPoint (s : ℕ → Bool) : binaryPattern (binaryPoint s) = s := by
  funext n
  simp only [binaryPattern, binaryPoint, ← ordinal_lt_ordinal, ordinal_coordinate,
    constantOmegaOne]
  cases hs : s n with
  | false => simp [binaryInput, zero, ordinal_coordinate, inflate]
  | true =>
    have h : ω₁ < inflate ω₁ := by
      simpa only [inflate, zero_add, mul_one] using inflate_strictMono (Ordinal.omega_pos 1)
    simp only [binaryInput, ↓reduceIte, constantOmegaOne,
      ordinal_coordinate, h, decide_true]

/-- Every binary sequence occurs as a coordinate-cut pattern. -/
theorem binaryPattern_surjective : Function.Surjective binaryPattern :=
  fun s ↦ ⟨binaryPoint s, binaryPattern_binaryPoint s⟩

/-- Every fibre of the pattern map is open. -/
theorem isOpen_binaryPattern_fiber (s : ℕ → Bool) : IsOpen (binaryPattern ⁻¹' {s}) := by
  have he : binaryPattern ⁻¹' {s} = ⋂ n,
      if s n then {x : Space | x.coord (n + 1) ≤ constantOmegaOne.coord (n + 1)}ᶜ
      else {x : Space | x.coord (n + 1) ≤ constantOmegaOne.coord (n + 1)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, binaryPattern]
    apply forall_congr'
    intro n
    cases s n <;> simp
  rw [he]
  apply PSpace.isOpen_iInter
  intro n
  split_ifs
  · exact (isClopen_coordinate_le (n + 1) (constantOmegaOne.coord (n + 1))).compl.isOpen
  · exact (isClopen_coordinate_le (n + 1) (constantOmegaOne.coord (n + 1))).isOpen

/-- Rudin's realcompactification is not Lindelöf. -/
theorem not_lindelofSpace : ¬LindelofSpace Space := by
  intro h
  let := h
  let : TopologicalSpace (ℕ → Bool) := ⊥
  let : DiscreteTopology (ℕ → Bool) := ⟨rfl⟩
  have hc : Continuous binaryPattern :=
    (IsLocallyConstant.iff_isOpen_fiber.2 isOpen_binaryPattern_fiber).continuous
  let : LindelofSpace (ℕ → Bool) :=
    LindelofSpace.of_continuous_surjective hc binaryPattern_surjective
  have he : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.two_power_aleph0]
  have : Countable (ℕ → Bool) := countable_of_Lindelof_of_discrete
  have hcount := Cardinal.mk_le_aleph0 (α := ℕ → Bool)
  rw [he] at hcount
  exact Cardinal.aleph0_lt_continuum.not_ge hcount

end TopologyByExample.RudinRealcompactification
end

/-! ## Exact statements for Rudin's realcompactification -/

noncomputable section
namespace TopologyByExample.RudinRealcompactification

/-- Every original real-valued continuous function extends uniquely. -/
theorem exists_unique_real_extension (f : C(RudinDowker.Space, ℝ)) :
    ∃! g : C(Space, ℝ), ∀ x, g (inclusion x) = f x :=
  ⟨realExtension f, realExtension_inclusion f, fun g hg ↦ real_extension_unique f g hg⟩

/-- The actual Hewitt identification preserves every original point. -/
theorem hewitt_identification :
    ∃ e : Space ≃ₜ HewittRealcompactification RudinDowker.Space,
      ∀ x, e (inclusion x) = HewittRealcompactification.unit x :=
  ⟨hewittHomeomorph, hewittHomeomorph_inclusion⟩

end TopologyByExample.RudinRealcompactification
end

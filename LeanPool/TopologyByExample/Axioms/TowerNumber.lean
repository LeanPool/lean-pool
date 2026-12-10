/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import LeanPool.TopologyByExample.Theorems.Towers

/-!
# The tower number `𝔱`

The *tower number* `𝔱` is the least length of a tower (see `TopologyByExample.IsTower`): the
least ordinal indexing a strictly almost decreasing family of infinite subsets of `ℕ` with no
infinite pseudo-intersection. We define the ordinal `towerLength` as this least ordinal and the
cardinal `towerNumber` as its cardinality, and show that `towerNumber.ord = towerLength`, so either
can be used.

The axiom `𝔱 = ℵ₁` is stated as `TopologyByExample.towerNumber = Cardinal.aleph 1`. It follows
from the continuum hypothesis, and is independent of ZFC.

## Main definitions

* `TopologyByExample.towerLength`: the least ordinal that indexes a tower.
* `TopologyByExample.towerNumber`: its cardinality, the tower number `𝔱` (notation `𝔱`, scoped in
  `TopologyByExample`).
* `TopologyByExample.tower`: a fixed tower indexed by `towerLength.ToType`.

## Main statements

* `TopologyByExample.isLeast_towerNumber`: `𝔱` is the least cardinality of a tower indexed by a
  well order.
* `TopologyByExample.ord_towerNumber`: `𝔱.ord = towerLength`.
* `TopologyByExample.aleph_one_le_towerNumber`: `ℵ₁ ≤ 𝔱`.
* `TopologyByExample.towerNumber_le_continuum`: `𝔱 ≤ 𝔠`.
* `TopologyByExample.isRegular_towerNumber`: `𝔱` is regular.
* `TopologyByExample.towerNumber_eq_aleph_one_of_continuum_eq`: the continuum hypothesis implies
  `𝔱 = ℵ₁`.
* `TopologyByExample.towerNumber_eq_aleph_one_iff_forall_countable_Iio`: `𝔱 = ℵ₁` if and only if
  every proper initial segment of `towerLength.ToType` is countable.

## References

* E. K. van Douwen, *The integers and topology*, in *Handbook of Set-Theoretic Topology*
  (K. Kunen, J. E. Vaughan, eds.), North-Holland, 1984, sections 3 and 5.

## Tags

tower number, tower, pseudo-intersection, cardinal characteristic of the continuum

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Cardinal Ordinal Order

namespace TopologyByExample

/-- The least ordinal that indexes a tower. Its cardinality is the tower number
`TopologyByExample.towerNumber`, and it equals `towerNumber.ord` (`ord_towerNumber`). -/
noncomputable def towerLength : Ordinal.{0} :=
  sInf {o : Ordinal.{0} | ∃ T : o.ToType → Set ℕ, IsTower T}

/-- The *tower number* `𝔱`: the least length of a tower, as a cardinal. -/
noncomputable def towerNumber : Cardinal.{0} :=
  towerLength.card

@[inherit_doc] scoped notation "𝔱" => towerNumber

/-- Some tower has length `towerLength`. -/
theorem exists_isTower_towerLength : ∃ T : towerLength.ToType → Set ℕ, IsTower T := by
  have hne : {o : Ordinal.{0} | ∃ T : o.ToType → Set ℕ, IsTower T}.Nonempty := by
    obtain ⟨o, h⟩ := exists_isTower_toType
    exact ⟨o, by simpa using h⟩
  have : towerLength ∈ {o : Ordinal.{0} | ∃ T : o.ToType → Set ℕ, IsTower T} := csInf_mem hne
  simpa using this

/-- A fixed tower of length `towerLength`, i.e. of the least length `𝔱`. -/
noncomputable def tower : towerLength.ToType → Set ℕ :=
  exists_isTower_towerLength.choose

/-- `tower` is a tower. -/
theorem isTower_tower : IsTower tower :=
  exists_isTower_towerLength.choose_spec

/-- The well-ordered type `(typeLT ι).ToType` is order isomorphic to `ι`. -/
noncomputable def _root_.Ordinal.toTypeTypeLTOrderIso (ι : Type*) [LinearOrder ι]
    [WellFoundedLT ι] : (typeLT ι).ToType ≃o ι :=
  .ofRelIsoLT (type_eq.1 (type_toType (typeLT ι))).some

/-- Every tower indexed by a well order has length at least `towerLength`. -/
theorem towerLength_le_type {ι : Type} [LinearOrder ι] [WellFoundedLT ι] {T : ι → Set ℕ}
    (hT : IsTower T) : towerLength ≤ typeLT ι := by
  refine csInf_le' ?_
  simpa using ⟨_, hT.comp_orderIso (toTypeTypeLTOrderIso ι)⟩

/-- Every tower indexed by a well order has at least `𝔱` members. -/
theorem towerNumber_le_mk {ι : Type} [LinearOrder ι] [WellFoundedLT ι] {T : ι → Set ℕ}
    (hT : IsTower T) : 𝔱 ≤ #ι := by
  simpa [towerNumber] using card_le_card (towerLength_le_type hT)

/-- `𝔱` is the least cardinality of a tower indexed by a well order. -/
theorem isLeast_towerNumber : IsLeast {κ | ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
    (T : ι → Set ℕ), IsTower T ∧ #ι = κ} 𝔱 := by
  refine ⟨?_, fun κ hκ ↦ ?_⟩
  · rw [mem_ofPred_eq]
    exact ⟨towerLength.ToType, inferInstance, inferInstance, tower, isTower_tower, mk_toType _⟩
  · rw [mem_ofPred_eq] at hκ
    obtain ⟨ι, _, _, T, hT, rfl⟩ := hκ
    exact towerNumber_le_mk hT

/-- The least length of a tower is a regular ordinal: it equals the initial ordinal of its
cofinality. A cofinal subfamily of a tower is a tower, and a well order has a cofinal subset of
order type its cofinality. -/
theorem ord_cof_towerLength : towerLength.cof.ord = towerLength := by
  refine (ord_cof_le _).antisymm ?_
  obtain ⟨s, hs, hst⟩ := exists_ord_cof_eq towerLength.ToType
  rw [cof_toType] at hst
  rw [← hst]
  exact towerLength_le_type (isTower_tower.comp_subtype hs)

/-- `𝔱` is the cofinality of `towerLength`. -/
theorem towerNumber_eq_cof : 𝔱 = towerLength.cof := by
  rw [towerNumber, ← ord_cof_towerLength, card_ord, ord_cof_towerLength]

/-- `towerLength` is the initial ordinal of `𝔱`. -/
@[simp]
theorem ord_towerNumber : Cardinal.ord 𝔱 = towerLength := by
  rw [towerNumber_eq_cof, ord_cof_towerLength]

/-- The index type `towerLength.ToType` has cardinality `𝔱`. -/
theorem mk_toType_towerLength : #towerLength.ToType = 𝔱 :=
  mk_toType _

/-- **`ℵ₁ ≤ 𝔱`**: towers are uncountable, by the diagonal lemma. -/
theorem aleph_one_le_towerNumber : ℵ₁ ≤ 𝔱 := by
  have := isTower_tower.uncountable
  rw [← aleph0_lt_mk_iff, mk_toType_towerLength] at this
  rw [← succ_aleph0]
  exact succ_le_of_lt this

/-- `𝔱` is uncountable. -/
theorem aleph0_lt_towerNumber : ℵ₀ < 𝔱 :=
  aleph0_lt_aleph_one.trans_le aleph_one_le_towerNumber

/-- `ω₁ ≤ towerLength`. -/
theorem omega_one_le_towerLength : ω₁ ≤ towerLength := by
  rw [← ord_towerNumber, ← ord_aleph]
  exact ord_le_ord.2 aleph_one_le_towerNumber

/-- **`𝔱 ≤ 𝔠`**: the members of a tower are distinct subsets of `ℕ`. -/
theorem towerNumber_le_continuum : 𝔱 ≤ 𝔠 := by
  rw [← mk_toType_towerLength]
  exact isTower_tower.mk_le_continuum

/-- **`𝔱` is regular.** -/
theorem isRegular_towerNumber : Cardinal.IsRegular 𝔱 where
  aleph0_le := aleph0_lt_towerNumber.le
  le_cof_ord := by rw [ord_towerNumber, ← towerNumber_eq_cof]

/-- **CH implies `𝔱 = ℵ₁`.** -/
theorem towerNumber_eq_aleph_one_of_continuum_eq (h : Cardinal.continuum.{0} = ℵ₁) : 𝔱 = ℵ₁ :=
  (towerNumber_le_continuum.trans h.le).antisymm aleph_one_le_towerNumber

/-- `𝔱 = ℵ₁` in its ordinal form. -/
theorem towerNumber_eq_aleph_one_iff_towerLength_eq : 𝔱 = ℵ₁ ↔ towerLength = ω₁ := by
  rw [← ord_towerNumber, ← ord_aleph, ord_inj]

/-! ### The index type `towerLength.ToType` -/

/-- A tower of length `𝔱` has no last index. -/
instance : NoMaxOrder towerLength.ToType :=
  isTower_tower.noMaxOrder

/-- A tower of length `𝔱` has uncountably many indices. -/
instance : Uncountable towerLength.ToType :=
  isTower_tower.uncountable

/-- In a tower of length `𝔱`, every countable set of indices is strictly bounded above. -/
theorem exists_forall_lt_of_countable_towerLength {s : Set towerLength.ToType}
    (hs : s.Countable) : ∃ i, ∀ j ∈ s, j < i :=
  isTower_tower.exists_forall_lt_of_countable hs

/-- The ordinal `< towerLength` that an index `i : towerLength.ToType` represents. -/
noncomputable def towerOrd (i : towerLength.ToType) : Ordinal.{0} :=
  (ToType.mk.symm i : Ordinal.{0})

/-- `towerOrd i` is an ordinal below `towerLength`. -/
theorem towerOrd_lt_towerLength (i : towerLength.ToType) : towerOrd i < towerLength :=
  (ToType.mk.symm i).property

/-- `towerOrd` inverts `Ordinal.ToType.mk`. -/
@[simp]
theorem towerOrd_mk (o : Iio towerLength) : towerOrd (ToType.mk o) = o := by
  simp [towerOrd]

/-- `towerOrd` is strictly monotone. -/
theorem towerOrd_strictMono : StrictMono towerOrd := fun _ _ h ↦ ToType.mk.symm.strictMono h

/-- `towerOrd` reflects and preserves `<`. -/
@[simp]
theorem towerOrd_lt_towerOrd {i j : towerLength.ToType} : towerOrd i < towerOrd j ↔ i < j :=
  towerOrd_strictMono.lt_iff_lt

/-- `towerOrd` reflects and preserves `≤`. -/
@[simp]
theorem towerOrd_le_towerOrd {i j : towerLength.ToType} : towerOrd i ≤ towerOrd j ↔ i ≤ j :=
  towerOrd_strictMono.le_iff_le

/-- `towerOrd` is injective. -/
theorem towerOrd_injective : Function.Injective towerOrd :=
  towerOrd_strictMono.injective

/-- If `𝔱 = ℵ₁`, every proper initial segment of `towerLength.ToType` is countable. -/
theorem countable_Iio_of_towerNumber_eq (h : 𝔱 = ℵ₁) (i : towerLength.ToType) :
    (Iio i).Countable := by
  have hi : towerOrd i < ω₁ :=
    (towerNumber_eq_aleph_one_iff_towerLength_eq.1 h) ▸ towerOrd_lt_towerLength i
  exact ((countable_Iio_of_lt_omega_one hi).preimage towerOrd_injective).mono
    fun j hj ↦ towerOrd_lt_towerOrd.2 hj

/-- If `𝔱 ≠ ℵ₁`, the index `ω₁` occurs in `towerLength.ToType`, and its initial segment is
uncountable. -/
theorem exists_not_countable_Iio_of_towerNumber_ne (h : 𝔱 ≠ ℵ₁) :
    ∃ i : towerLength.ToType, towerOrd i = ω₁ ∧ ¬(Iio i).Countable := by
  have hlt : ω₁ < towerLength := omega_one_le_towerLength.lt_of_ne fun h' ↦
    h (towerNumber_eq_aleph_one_iff_towerLength_eq.2 h'.symm)
  refine ⟨ToType.mk ⟨ω₁, hlt⟩, by simp, fun hc ↦ ?_⟩
  refine (not_le.2 aleph0_lt_aleph_one.{1}) ?_
  have hsub : Iio (ω₁ : Ordinal.{0}) ⊆ towerOrd '' Iio (ToType.mk ⟨ω₁, hlt⟩) := by
    intro b hb
    refine ⟨ToType.mk ⟨b, (mem_Iio.1 hb).trans hlt⟩, ?_, by simp⟩
    exact ToType.mk.strictMono (show (⟨b, _⟩ : Iio towerLength) < ⟨ω₁, hlt⟩ from hb)
  have := le_aleph0_iff_set_countable.2 ((hc.image towerOrd).mono hsub)
  simp [card_omega] at this

/-- **`𝔱 = ℵ₁` if and only if every proper initial segment of the index set of a tower of length
`𝔱` is countable.** -/
theorem towerNumber_eq_aleph_one_iff_forall_countable_Iio :
    𝔱 = ℵ₁ ↔ ∀ i : towerLength.ToType, (Iio i).Countable := by
  refine ⟨countable_Iio_of_towerNumber_eq, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨i, -, hi⟩ := exists_not_countable_Iio_of_towerNumber_ne hne
  exact hi (h i)

end TopologyByExample

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOne
public import LeanPool.TopologyByExample.Theorems.CountableOrdinalSpaces
public import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.Katetov
import LeanPool.TopologyByExample.Theorems.PlankNotNormal

/-!
# The Tychonoff plank

The Tychonoff plank is the product `[0, ω₁] × [0, ω]` of two compact ordinal spaces. We take the
first factor to be the one-point compactification `OnePoint OmegaOne` of the countable ordinals,
and the second to be the ordinal space `Set.Iio (ω + 1)` of ordinals `< ω + 1`, with the order
topology. So the plank is `OnePoint OmegaOne × Set.Iio (ω + 1)`, and its *corner* is the point
`(∞, ω)`.

The plank is compact and Hausdorff, hence normal. Its complement of the corner, the *deleted
plank*, is not normal: the right edge `{∞} × [0, ω)` and the top edge `ω₁ × {ω}` are disjoint
closed sets in it, and an open set around the right edge contains, in each row `n`, all points
beyond some countable ordinal `b n`; above every `b n` sits a countable ordinal `a`, and the points
`(a, n)` of that open set converge to the point `(a, ω)` of the top edge. Since the deleted plank
is an open subspace of the plank, the plank is not completely normal.

Internally the argument is carried out with the second factor taken to be the one-point
compactification `OnePoint ℕ` of the discrete space `ℕ` (the countable Fort space), which is
homeomorphic to `Set.Iio (ω + 1)` by `natHomeomorphIio`, and the results are transported along
that homeomorphism.

## Main statements

* `TopologyByExample.TychonoffPlank.not_normalSpace_deleted`: the deleted plank is not normal.
* `TopologyByExample.TychonoffPlank.isOpen_deleted_and_not_normalSpace`: it is an open subspace
  of the plank that is not normal.
* `TopologyByExample.TychonoffPlank.not_completelyNormalSpace`: the plank is not completely
  normal.
* `TopologyByExample.TychonoffPlank.exists_homeomorph_ordinal`: the plank is homeomorphic to the
  product of the ordinal spaces `Set.Iic ω₁` and `Set.Iio (ω + 1)`, with their order topologies.

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, Examples 86 and 87.
* R. Engelking, *General Topology*, Problem 3.12.20(a) (where the deleted plank is called the
  Tychonoff plank).

## Tags

Tychonoff plank, deleted Tychonoff plank, completely normal, normal, first uncountable ordinal

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology OnePoint
open scoped Ordinal

namespace TopologyByExample

namespace TychonoffPlank

/-- Every neighbourhood of the point `ω₁` (that is, `∞`) in `[0, ω₁]` contains every countable
ordinal above some countable ordinal `b`. -/
theorem exists_forall_lt_mem_of_mem_nhds_infty {N : Set (OnePoint OmegaOne)} (hN : N ∈ 𝓝 ∞) :
    ∃ b : OmegaOne, ∀ j : OmegaOne, b < j → (j : OnePoint OmegaOne) ∈ N := by
  set e := onePointHomeomorphWithTop OmegaOne
  have he : e.symm ⊤ = ∞ := e.symm_apply_eq.2 (onePointHomeomorphWithTop_infty).symm
  have hN' : e.symm ⁻¹' N ∈ 𝓝 (⊤ : WithTop OmegaOne) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (he ▸ hN)
  obtain ⟨b, hb⟩ := exists_forall_lt_coe_mem_of_mem_nhds_top hN'
  refine ⟨b, fun j hj ↦ ?_⟩
  have hj' : e.symm (j : WithTop OmegaOne) = j :=
    e.symm_apply_eq.2 (onePointHomeomorphWithTop_coe j).symm
  simpa [hj'] using hb j hj

/-- The natural numbers converge to the point at infinity in `[0, ω] = OnePoint ℕ`. -/
theorem tendsto_coe_nat_infty : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) :=
  FortSpaces.tendsto_infty_of_injective OnePoint.coe_injective

/-- The deleted Tychonoff plank, modelled with second factor `OnePoint ℕ`, is not normal. In the
plank minus its corner `(∞, ∞)`, the right edge `{∞} × ℕ` and the top edge `ω₁ × {∞}` are disjoint
closed sets that cannot be separated by disjoint open sets. -/
theorem not_normalSpace_deleted_onePoint :
    ¬NormalSpace ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) := by
  intro _
  set D : Set (OnePoint OmegaOne × OnePoint ℕ) := {(∞, ∞)}ᶜ
  let f (n : ℕ) : OnePoint OmegaOne → D := fun x ↦ ⟨(x, n), by simp [D]⟩
  let g (a : OmegaOne) : OnePoint ℕ → D := fun k ↦ ⟨(a, k), by simp [D]⟩
  have hf (n : ℕ) : Continuous (f n) := (continuous_id.prodMk continuous_const).subtype_mk _
  have hg (a : OmegaOne) : Continuous (g a) :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  have hA : IsClosed {d : D | d.val.1 = ∞} :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hB : IsClosed {d : D | d.val.2 = ∞} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hAB : Disjoint {d : D | d.val.1 = ∞} {d : D | d.val.2 = ∞} :=
    disjoint_left.2 fun d h₁ h₂ ↦ d.property (Prod.ext h₁ h₂)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
  have hUn (n : ℕ) : f n ⁻¹' U ∈ 𝓝 ∞ := (hU.preimage (hf n)).mem_nhds (hAU rfl)
  choose b hb using fun n ↦ exists_forall_lt_mem_of_mem_nhds_infty (hUn n)
  obtain ⟨a, -, ha⟩ := OmegaOne.exists_gt_and_forall_gt ⊥ b
  have hVa : g a ⁻¹' V ∈ 𝓝 ∞ := (hV.preimage (hg a)).mem_nhds (hBV rfl)
  obtain ⟨n, hn⟩ := (tendsto_coe_nat_infty.eventually hVa).exists
  exact disjoint_left.1 hUV (hb n a (ha n)) hn

/-- The homeomorphism from `[0, ω] = OnePoint ℕ` to the ordinals `< ω + 1`. -/
noncomputable def natHomeomorphIio : OnePoint ℕ ≃ₜ Set.Iio (ω + 1 : Ordinal.{0}) :=
  (onePointHomeomorphWithTop ℕ).trans FortSpaces.withTopNatOrderIsoIio.toHomeomorph

/-- `natHomeomorphIio` fixes every natural number. -/
theorem natHomeomorphIio_coe (n : ℕ) : (natHomeomorphIio n : Ordinal.{0}) = n := by
  simp only [natHomeomorphIio, Homeomorph.trans_apply, onePointHomeomorphWithTop_coe,
    OrderIso.coe_toHomeomorph, FortSpaces.withTopNatOrderIsoIio,
    StrictMono.coe_orderIsoOfSurjective]
  rfl

/-- `natHomeomorphIio` sends the point at infinity to `ω`. -/
theorem natHomeomorphIio_infty : (natHomeomorphIio ∞ : Ordinal.{0}) = ω := by
  simp only [natHomeomorphIio, Homeomorph.trans_apply, onePointHomeomorphWithTop_infty,
    OrderIso.coe_toHomeomorph, FortSpaces.withTopNatOrderIsoIio,
    StrictMono.coe_orderIsoOfSurjective]
  rfl

/-- The Tychonoff plank modelled with second factor `OnePoint ℕ` is not completely normal: its
subspace the deleted plank is not normal. -/
theorem not_completelyNormalSpace_onePoint :
    ¬CompletelyNormalSpace (OnePoint OmegaOne × OnePoint ℕ) :=
  fun _ ↦
    have : CompletelyNormalSpace ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) :=
      Topology.IsInducing.subtypeVal.completelyNormalSpace
    not_normalSpace_deleted_onePoint inferInstance

/-- The Tychonoff plank modelled with second factor `OnePoint ℕ` is not completely normal, by
Katětov's theorem: `[0, ω₁]` is not perfectly normal and `ω + 1` has a nontrivial convergent
sequence. -/
theorem not_completelyNormalSpace_onePoint' :
    ¬CompletelyNormalSpace (OnePoint OmegaOne × OnePoint ℕ) :=
  not_completelyNormalSpace_prod
    (fun _ ↦ OmegaOne.not_perfectlyNormalSpace perfectlyNormalSpace_of_onePoint)
    tendsto_coe_nat_infty fun n ↦ coe_ne_infty n

/-- The homeomorphism from the plank modelled with second factor `OnePoint ℕ` to the plank
`OnePoint OmegaOne × Set.Iio (ω + 1)`. -/
noncomputable def onePointHomeomorph :
    OnePoint OmegaOne × OnePoint ℕ ≃ₜ OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}) :=
  (Homeomorph.refl _).prodCongr natHomeomorphIio

/-- `onePointHomeomorph` sends the corner `(∞, ∞)` to the corner `(∞, ω)`. -/
theorem onePointHomeomorph_corner :
    onePointHomeomorph (∞, ∞) = (∞, ⟨ω, OrdinalSpace.omega0_lt_omega0_add_one⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact natHomeomorphIio_infty

/-- **The deleted Tychonoff plank is not normal.** In the plank minus its corner `(∞, ω)`, the
right edge `{∞} × [0, ω)` and the top edge `ω₁ × {ω}` are disjoint closed sets that cannot be
separated by disjoint open sets. -/
theorem not_normalSpace_deleted :
    ¬NormalSpace ({(∞, ⟨ω, OrdinalSpace.omega0_lt_omega0_add_one⟩)}ᶜ :
      Set (OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}))) := fun _ ↦ by
  let e := onePointHomeomorph.subtype
    (p := fun x ↦ x ∈ ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)))
    (q := fun y ↦ y ∈ ({(∞, ⟨ω, OrdinalSpace.omega0_lt_omega0_add_one⟩)}ᶜ :
      Set (OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}))))
    fun x ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, ← onePointHomeomorph_corner,
        onePointHomeomorph.injective.eq_iff]
  exact not_normalSpace_deleted_onePoint e.symm.normalSpace

/-- **A compact Hausdorff space with an open subspace that is not normal.** The deleted Tychonoff
plank is open in the plank (the complement of a point of a T₁ space) and is not normal. -/
theorem isOpen_deleted_and_not_normalSpace :
    IsOpen ({(∞, ⟨ω, OrdinalSpace.omega0_lt_omega0_add_one⟩)}ᶜ :
        Set (OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}))) ∧
      ¬NormalSpace ({(∞, ⟨ω, OrdinalSpace.omega0_lt_omega0_add_one⟩)}ᶜ :
        Set (OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}))) :=
  ⟨isClosed_singleton.isOpen_compl, not_normalSpace_deleted⟩

/-- **The Tychonoff plank is not completely normal**: its subspace the deleted plank is not
normal. -/
theorem not_completelyNormalSpace :
    ¬CompletelyNormalSpace (OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0})) := fun _ ↦
  not_completelyNormalSpace_onePoint onePointHomeomorph.isInducing.completelyNormalSpace

/-- **The plank is the product of the ordinal spaces `ω₁ + 1` and `ω + 1`.** The Tychonoff plank
is homeomorphic to the product of the set of ordinals `≤ ω₁` and the set of ordinals `< ω + 1`,
each with its order topology, by the map that fixes every countable ordinal in the first
coordinate, sends the point at infinity of the first factor to `ω₁`, and is the identity on the
second coordinate. -/
theorem exists_homeomorph_ordinal :
    ∃ e : OnePoint OmegaOne × Set.Iio (ω + 1 : Ordinal.{0}) ≃ₜ
        Set.Iic (ω₁ : Ordinal.{0}) × Set.Iio (ω + 1 : Ordinal.{0}),
      (∀ (x : OmegaOne) (k : Set.Iio (ω + 1 : Ordinal.{0})),
        ((e (x, k)).1 : Ordinal.{0}) = OmegaOne.toOrd x) ∧
      (∀ k : Set.Iio (ω + 1 : Ordinal.{0}), ((e (∞, k)).1 : Ordinal.{0}) = ω₁) ∧
      (∀ (x : OnePoint OmegaOne) (k : Set.Iio (ω + 1 : Ordinal.{0})), (e (x, k)).2 = k) := by
  obtain ⟨e₁, h₁, h₁'⟩ := OmegaOnePlusOne.exists_homeomorph_Iic
  exact ⟨e₁.prodCongr (Homeomorph.refl _), fun x _ ↦ h₁ x, fun _ ↦ h₁', fun _ _ ↦ rfl⟩

end TychonoffPlank

end TopologyByExample

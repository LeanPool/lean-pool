/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.HalfOpenInterval
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.UnitInterval
public import LeanPool.TopologyByExample.Theorems.CountableOrdinalSpaces
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore

/-!
# Seed Polish space evaluations for the Polish spaces study

This file establishes the new Polish-study properties for our initial seed library of Polish
spaces:

* `Empty` (`empty-space`) and `Unit` (`one-point-space`).
* `Bool` (`finite-discrete`) and `ℕ` (`discrete-naturals`).
* `Set.Iio (ω + 1)` (`countable-successor-ordinal`).
* `ℕ → Bool` (`cantor-set`) and `ℕ → ℕ` (`baire-space`).
* `unitInterval` (`unit-interval`), `Set.Ico (0 : ℝ) 1` (`half-open-interval`), and `ℝ`
  (`real-line`), including covering dimension `≤ 1` for `[0, 1]` and `[0, 1)`.
* `Circle` (`circle`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval

namespace TopologyByExample.PolishSpaces

/-! ### Empty space (`Empty`) -/

/-- `Empty` is not contractible. -/
theorem empty_not_contractible : ¬ContractibleSpace Empty := fun _ ↦
  (nonempty_of_contractible (X := Empty)).elim isEmptyElim

/-- `Empty` does not have the fixed-point property. -/
theorem empty_not_fixedPointProperty : ¬FixedPointProperty Empty := fun _ ↦
  (nonempty_of_fixedPointProperty (X := Empty)).elim isEmptyElim

/-- `Empty` does not admit a topological group structure. -/
theorem empty_not_admitsTopologicalGroupStructure : ¬AdmitsTopologicalGroupStructure Empty :=
  fun _ ↦ (admitsTopologicalGroupStructure_nonempty (X := Empty)).elim isEmptyElim

/-! ### One-point space (`Unit`) -/

/-- `Unit` is contractible. -/
theorem unit_contractible : ContractibleSpace Unit := inferInstance

/-- `Unit` is not nowhere locally compact. -/
theorem unit_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace Unit := by
  have _ : HasIsolatedPoint Unit := ⟨(), isOpen_discrete _⟩
  exact hasIsolatedPoint_not_nowhereLocallyCompact

/-! ### Discrete spaces (`Bool` and `ℕ`) -/

/-- Every discrete space is countable dense homogeneous (its only dense subset is `univ`). -/
theorem countableDenseHomogeneous_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : CountableDenseHomogeneousSpace X := by
  refine ⟨fun D₁ D₂ _ hD₁ _ hD₂ ↦ ⟨Homeomorph.refl X, ?_⟩⟩
  have h1 : D₁ = univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨y, hy1, hy2⟩ := hD₁.inter_open_nonempty {x} (isOpen_discrete _) (singleton_nonempty x)
    exact (mem_singleton_iff.1 hy1) ▸ hy2
  have h2 : D₂ = univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨y, hy1, hy2⟩ := hD₂.inter_open_nonempty {x} (isOpen_discrete _) (singleton_nonempty x)
    exact (mem_singleton_iff.1 hy1) ▸ hy2
  simp [h1, h2]

/-- `Bool` admits a topological group structure (via `xor`). -/
theorem bool_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure Bool := by
  let g : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      one_mul := fun a ↦ by cases a <;> rfl
      mul_one := fun a ↦ by cases a <;> rfl
      inv_mul_cancel := fun a ↦ by cases a <;> rfl }
  refine ⟨g, { continuous_mul := continuous_of_discreteTopology
               continuous_inv := continuous_of_discreteTopology }⟩

/-- `Bool` embeds into `ℝ`. -/
theorem bool_embeddableInRealLine : EmbeddableInRealLine Bool := by
  classical
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨f, Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) ?_⟩
  · ext U
    rw [isOpen_induced_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ isOpen_discrete U⟩
    refine ⟨(if false ∈ U then Ioo (-1 / 2 : ℝ) (1 / 2) else ∅) ∪
        (if true ∈ U then Ioo (1 / 2 : ℝ) (3 / 2) else ∅), ?_, ?_⟩
    · have h1 : IsOpen (if false ∈ U then Ioo (-1 / 2 : ℝ) (1 / 2) else ∅) := by
        by_cases h : false ∈ U <;> simp [h, isOpen_Ioo]
      have h2 : IsOpen (if true ∈ U then Ioo (1 / 2 : ℝ) (3 / 2) else ∅) := by
        by_cases h : true ∈ U <;> simp [h, isOpen_Ioo]
      exact h1.union h2
    · ext b
      cases b <;> by_cases hf : false ∈ U <;> by_cases ht : true ∈ U <;>
        simp [f, hf, ht] <;> norm_num
  · intro a b hab
    cases a <;> cases b <;> simp [f] at hab ⊢

/-- Any additive topological group admits a multiplicative topological group structure. -/
theorem admitsTopologicalGroupStructure_of_addGroup {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] : AdmitsTopologicalGroupStructure X := by
  let g : Group X :=
    { mul := (· + ·)
      one := 0
      inv := Neg.neg
      div := fun a b ↦ a + (-b)
      npow := fun n a ↦ n • a
      zpow := fun n a ↦ n • a
      mul_assoc := add_assoc
      one_mul := zero_add
      mul_one := add_zero
      inv_mul_cancel := neg_add_cancel
      div_eq_mul_inv := fun _ _ ↦ rfl
      npow_zero := fun a ↦ zero_nsmul a
      npow_succ := fun n a ↦ succ_nsmul a n
      zpow_zero' := fun a ↦ zero_zsmul a
      zpow_succ' := fun n a ↦ by
        change ((n : ℤ) + 1) • a = (n : ℤ) • a + a
        rw [add_zsmul, one_zsmul]
      zpow_neg' := fun n a ↦ by
        change (Int.negSucc n) • a = -(((n : ℤ) + 1) • a)
        rw [negSucc_zsmul, ← Nat.cast_succ, natCast_zsmul] }
  exact ⟨g, { continuous_mul := continuous_add, continuous_inv := continuous_neg }⟩

/-- `ℕ` admits a topological group structure (via `ℕ ≃ ℤ`). -/
theorem nat_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure ℕ := by
  let e : ℤ ≃ₜ ℕ :=
    { toEquiv := Equiv.intEquivNat
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hZ : AdmitsTopologicalGroupStructure ℤ := admitsTopologicalGroupStructure_of_addGroup
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).1 hZ

/-- `ℕ` embeds into `ℝ`. -/
theorem nat_embeddableInRealLine : EmbeddableInRealLine ℕ := by
  refine ⟨((↑) : ℕ → ℝ), Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) Nat.cast_injective⟩
  ext U
  rw [isOpen_induced_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ isOpen_discrete U⟩
  refine ⟨⋃ n ∈ U, Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
    isOpen_biUnion fun _ _ ↦ isOpen_Ioo, ?_⟩
  ext k
  simp only [mem_preimage, mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨n, hnU, h1, h2⟩
    have hkn : k = n := by
      have hlt1 : (n : ℤ) - 1 < (k : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) - 1 < (k : ℝ))
      have hlt2 : (k : ℤ) < (n : ℤ) + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ) + 1)
      omega
    rwa [hkn]
  · intro hkU
    exact ⟨k, hkU, by linarith, by linarith⟩

/-! ### Countable successor ordinal (`ω + 1`) -/

/-- The countable successor ordinal `ω + 1` embeds into `ℝ`. -/
theorem countableSuccessorOrdinal_embeddableInRealLine :
    EmbeddableInRealLine (Set.Iio ((Ordinal.omega0 + 1 : Ordinal.{0}))) := by
  let X := Set.Iio ((Ordinal.omega0 + 1 : Ordinal.{0}))
  let f : X → ℝ := fun x ↦
    if h : x.val < Ordinal.omega0 then
      1 - 1 / ((Ordinal.lt_omega0.1 h).choose + 1 : ℝ)
    else 1
  have hval_lt : ∀ (x : X) (hx : x.val < Ordinal.omega0),
      x.val = ((Ordinal.lt_omega0.1 hx).choose : Ordinal.{0}) :=
    fun x hx ↦ (Ordinal.lt_omega0.1 hx).choose_spec
  have hval_eq : ∀ (x : X), ¬x.val < Ordinal.omega0 → x.val = Ordinal.omega0 := fun x hx ↦ by
    have hlt : x.val < Order.succ Ordinal.omega0 := by
      rw [Order.succ_eq_add_one]
      exact x.property
    exact le_antisymm (Order.lt_succ_iff.1 hlt) (not_lt.1 hx)
  have hf_inj : Injective f := by
    intro x y hxy
    by_cases hx : x.val < Ordinal.omega0 <;> by_cases hy : y.val < Ordinal.omega0
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have hpos1 : (0 : ℝ) < ((Ordinal.lt_omega0.1 hx).choose + 1 : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((Ordinal.lt_omega0.1 hy).choose + 1 : ℝ) := by positivity
      have h1 : 1 / ((Ordinal.lt_omega0.1 hx).choose + 1 : ℝ) =
          1 / ((Ordinal.lt_omega0.1 hy).choose + 1 : ℝ) := by linarith
      have heq : ((Ordinal.lt_omega0.1 hx).choose + 1 : ℝ) =
          ((Ordinal.lt_omega0.1 hy).choose + 1 : ℝ) := inv_injective (by simpa [one_div] using h1)
      have hnat : (Ordinal.lt_omega0.1 hx).choose = (Ordinal.lt_omega0.1 hy).choose := by
        exact_mod_cast (by linarith : ((Ordinal.lt_omega0.1 hx).choose : ℝ) =
          ((Ordinal.lt_omega0.1 hy).choose : ℝ))
      exact Subtype.ext ((hval_lt x hx).trans (by rw [hnat]; exact (hval_lt y hy).symm))
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have hpos : (0 : ℝ) < 1 / ((Ordinal.lt_omega0.1 hx).choose + 1 : ℝ) := by positivity
      linarith
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have hpos : (0 : ℝ) < 1 / ((Ordinal.lt_omega0.1 hy).choose + 1 : ℝ) := by positivity
      linarith
    · exact Subtype.ext ((hval_eq x hx).trans (hval_eq y hy).symm)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.val < Ordinal.omega0
    · let n := (Ordinal.lt_omega0.1 hx).choose
      have hxn : x.val = (n : Ordinal.{0}) := hval_lt x hx
      have hopen_x : IsOpen ({x} : Set X) := by
        rcases n with _ | k
        · have h1lt : (1 : Ordinal.{0}) < Ordinal.omega0 + 1 := by
            have h1 : ((1 : ℕ) : Ordinal.{0}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 1
            rw [Nat.cast_one] at h1
            exact h1.trans (lt_add_of_pos_right _ zero_lt_one)
          have heq : ({x} : Set X) = Iio (⟨1, h1lt⟩ : X) := by
            ext y
            simp only [mem_singleton_iff, mem_Iio, Subtype.ext_iff, hxn, Nat.cast_zero]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · change y.val < 1
              rw [h]
              exact zero_lt_one
            · have hlt : y.val < Order.succ (0 : Ordinal.{0}) := by
                rw [Order.succ_eq_add_one, zero_add]
                exact h
              exact le_antisymm (Order.lt_succ_iff.1 hlt) (bot_le)
          rw [heq]
          exact isOpen_Iio
        · have hklt : (k : Ordinal.{0}) < Ordinal.omega0 + 1 :=
            (Ordinal.natCast_lt_omega0 k).trans (lt_add_of_pos_right _ zero_lt_one)
          have hk2lt : ((k + 2 : ℕ) : Ordinal.{0}) < Ordinal.omega0 + 1 :=
            (Ordinal.natCast_lt_omega0 (k + 2)).trans (lt_add_of_pos_right _ zero_lt_one)
          have heq : ({x} : Set X) = Ioo ⟨(k : Ordinal.{0}), hklt⟩
              ⟨((k + 2 : ℕ) : Ordinal.{0}), hk2lt⟩ := by
            ext y
            simp only [mem_singleton_iff, mem_Ioo, Subtype.ext_iff, hxn]
            constructor
            · intro hy
              change (k : Ordinal.{0}) < y.val ∧ y.val < ((k + 2 : ℕ) : Ordinal.{0})
              rw [hy]
              exact ⟨by exact_mod_cast Nat.lt_succ_self k,
                by exact_mod_cast Nat.lt_succ_self (k + 1)⟩
            · rintro ⟨h1, h2⟩
              change (k : Ordinal.{0}) < y.val at h1
              change y.val < ((k + 2 : ℕ) : Ordinal.{0}) at h2
              have hyω : y.val < Ordinal.omega0 := h2.trans (Ordinal.natCast_lt_omega0 (k + 2))
              obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hyω
              rw [hm] at h1 h2 ⊢
              have hm1 : k < m := by exact_mod_cast h1
              have hm2 : m < k + 2 := by exact_mod_cast h2
              have hmeq : m = k + 1 := by omega
              rw [hmeq]
          rw [heq]
          exact isOpen_Ioo
      rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure (x := x)).1 hopen_x]
      exact tendsto_pure_nhds f x
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hNlt : (N : Ordinal.{0}) < Ordinal.omega0 + 1 :=
        (Ordinal.natCast_lt_omega0 N).trans (lt_add_of_pos_right _ zero_lt_one)
      have hmem : Ioi (⟨(N : Ordinal.{0}), hNlt⟩ : X) ∈ 𝓝 x :=
        isOpen_Ioi.mem_nhds (by
          change (N : Ordinal.{0}) < x.val
          rw [hval_eq x hx]
          exact Ordinal.natCast_lt_omega0 N)
      filter_upwards [hmem] with y hy
      simp only [f, hx, ↓reduceDIte]
      by_cases hyω : y.val < Ordinal.omega0
      · simp only [hyω, ↓reduceDIte, Real.dist_eq]
        have hN_lt_m : N < (Ordinal.lt_omega0.1 hyω).choose := by
          have : (N : Ordinal.{0}) < ((Ordinal.lt_omega0.1 hyω).choose : Ordinal.{0}) := by
            rw [← hval_lt y hyω]
            exact hy
          exact_mod_cast this
        have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hle : (N : ℝ) + 1 ≤ ((Ordinal.lt_omega0.1 hyω).choose : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hN_lt_m.le
        have hdiv : 1 / (((Ordinal.lt_omega0.1 hyω).choose : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos1 hle
        have hpos2 : (0 : ℝ) < 1 / (((Ordinal.lt_omega0.1 hyω).choose : ℝ) + 1) := by positivity
        rw [show 1 - 1 / (((Ordinal.lt_omega0.1 hyω).choose : ℝ) + 1) - 1 =
            -(1 / (((Ordinal.lt_omega0.1 hyω).choose : ℝ) + 1)) by ring, abs_neg,
            abs_of_pos hpos2]
        exact hdiv.trans_lt hN
      · simp [hyω, hε]
  have _ : CompactSpace X :=
    OrdinalSpace.compactSpace (α := Ordinal.omega0 + 1) (by
      rw [← Order.succ_eq_add_one]
      exact Order.not_isSuccLimit_succ _)
  exact ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩

/-! ### Cantor set (`ℕ → Bool`) and Baire space (`ℕ → ℕ`) -/

/-- The Cantor set `ℕ → Bool` admits a topological group structure (pointwise `xor`). -/
theorem cantorSet_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure (ℕ → Bool) := by
  let gBool : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      one_mul := fun a ↦ by cases a <;> rfl
      mul_one := fun a ↦ by cases a <;> rfl
      inv_mul_cancel := fun a ↦ by cases a <;> rfl }
  have _ : IsTopologicalGroup Bool :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact ⟨inferInstance, inferInstance⟩

/-- The Cantor set `ℕ → Bool` embeds into `ℝ`. -/
theorem cantorSet_embeddableInRealLine : EmbeddableInRealLine (ℕ → Bool) := by
  obtain ⟨e⟩ := CantorSet.nonempty_homeomorph_cantorSet
  exact ⟨Subtype.val ∘ e, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding⟩

/-- The Baire space `ℕ → ℕ` admits a topological group structure (via `ℤ → ℤ`). -/
theorem baireSpace_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure (ℕ → ℕ) := by
  obtain ⟨e⟩ := BaireSpace.nonempty_homeomorph_int_pi_int
  have hpi : AdmitsTopologicalGroupStructure (ℤ → ℤ) := admitsTopologicalGroupStructure_of_addGroup
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).1 hpi

/-! ### Unit interval (`unitInterval`), half-open interval (`Ico 0 1`), and real line (`ℝ`) -/

/-- The unit interval is contractible. -/
theorem unitInterval_contractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The unit interval has the fixed-point property. -/
theorem unitInterval_fixedPointProperty : FixedPointProperty I :=
  ⟨fun _ hf ↦ UnitInterval.exists_isFixedPt hf⟩

/-- The unit interval embeds into `ℝ`. -/
theorem unitInterval_embeddableInRealLine : EmbeddableInRealLine I :=
  ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩

/-- The unit interval is not punctiform. -/
theorem unitInterval_not_punctiform : ¬PunctiformSpace I := fun ⟨h⟩ ↦ by
  have hsub := h univ isCompact_univ isPreconnected_univ
  exact zero_ne_one (hsub trivial trivial)

/-- Every autohomeomorphism of `[0, 1]` maps the endpoints `{0, 1}` into `{0, 1}` (since deleting
an interior point disconnects `[0, 1]`, while deleting an endpoint leaves a connected space). -/
theorem unitInterval_homeomorph_maps_zero (h : I ≃ₜ I) : h 0 = 0 ∨ h 0 = 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h0, h1⟩ := hnot
  have hpos : (0 : ℝ) < (h 0 : ℝ) :=
    lt_of_le_of_ne (h 0).property.1 (fun heq ↦ h0 (Subtype.ext heq.symm))
  have hlt1 : (h 0 : ℝ) < 1 :=
    lt_of_le_of_ne (h 0).property.2 (fun heq ↦ h1 (Subtype.ext heq))
  have hconn0 : IsPreconnected ({(0 : I)}ᶜ : Set I) := by
    have heq : ({(0 : I)}ᶜ : Set I) = Subtype.val ⁻¹' Ioc (0 : ℝ) 1 := by
      ext x
      simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioc, Subtype.ext_iff]
      change x.val ≠ 0 ↔ 0 < x.val ∧ x.val ≤ 1
      exact ⟨fun hx ↦ ⟨lt_of_le_of_ne x.property.1 (Ne.symm hx), x.property.2⟩,
        fun hx ↦ ne_of_gt hx.1⟩
    rw [heq]
    have himg : (Subtype.val : I → ℝ) '' (Subtype.val ⁻¹' Ioc (0 : ℝ) 1) = Ioc (0 : ℝ) 1 := by
      rw [image_preimage_eq_iff]
      intro t ht
      exact ⟨⟨t, ht.1.le, ht.2⟩, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image (s := Subtype.val ⁻¹' Ioc (0 : ℝ) 1)]
    rw [himg]
    exact isPreconnected_Ioc
  have hconn_img : IsPreconnected ({h 0}ᶜ : Set I) := by
    have himg : h '' ({(0 : I)}ᶜ : Set I) = ({h 0}ᶜ : Set I) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx0, rfl⟩ hy; exact hx0 (h.injective hy)
      · intro hy
        exact ⟨h.symm y, fun hx ↦ hy (by simpa using congrArg h hx), h.apply_symm_apply y⟩
    rw [← himg]
    exact hconn0.image h h.continuous.continuousOn
  let U : Set I := Iio (h 0)
  let V : Set I := Ioi (h 0)
  have hcov : ({h 0}ᶜ : Set I) ⊆ U ∪ V := fun x hx ↦
    lt_or_gt_of_ne (Subtype.coe_ne_coe.2 (show x ≠ h 0 from hx))
  have hUne : (({h 0}ᶜ : Set I) ∩ U).Nonempty := ⟨0, Ne.symm h0, hpos⟩
  have hVne : (({h 0}ᶜ : Set I) ∩ V).Nonempty := ⟨1, Ne.symm h1, hlt1⟩
  obtain ⟨z, _, hzU, hzV⟩ := hconn_img U V isOpen_Iio isOpen_Ioi hcov hUne hVne
  exact lt_asymm hzU hzV

/-- The unit interval is not homogeneous. -/
theorem unitInterval_not_homogeneous : ¬HomogeneousSpace I := fun ⟨h⟩ ↦ by
  let mid : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  obtain ⟨e, he⟩ := h 0 mid
  rcases unitInterval_homeomorph_maps_zero e with h0 | h1
  · have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val (he.symm.trans h0)
    norm_num at this
  · have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val (he.symm.trans h1)
    norm_num at this

/-- The unit interval is not countable dense homogeneous. -/
theorem unitInterval_not_countableDenseHomogeneous : ¬CountableDenseHomogeneousSpace I := by
  intro ⟨hcdh⟩
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  let D₁ : Set I := (Subtype.val ⁻¹' Q) ∩ Ioo (0 : I) 1
  let D₂ : Set I := insert 0 (insert 1 D₁)
  have hD₁c : D₁.Countable := ((countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective).mono
    inter_subset_left
  have hD₂c : D₂.Countable := (hD₁c.insert 1).insert 0
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.1 hUo
    have hxW : (x : ℝ) ∈ W := by
      have : x ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hxU
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (x : ℝ) hxW
    -- Pick a rational in (max 0 (x - ε), min 1 (x + ε))
    let lo : ℝ := max 0 ((x : ℝ) - ε)
    let hi : ℝ := min 1 ((x : ℝ) + ε)
    have hlohi : lo < hi := by
      have hx0 := x.property.1
      have hx1 := x.property.2
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
    have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
    have hq1' : (q : ℝ) < 1 := lt_of_lt_of_le hq2 (min_le_left _ _)
    let y : I := ⟨(q : ℝ), hq0.le, hq1'.le⟩
    refine ⟨y, ?_, ⟨⟨q, rfl⟩, hq0, hq1'⟩⟩
    rw [← hWpre]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (x : ℝ) - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    have h2 : (q : ℝ) < (x : ℝ) + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
    constructor <;> linarith
  have hD₂d : Dense D₂ := hD₁d.mono (subset_insert 1 D₁ |>.trans (subset_insert 0 _))
  obtain ⟨e, he⟩ := hcdh D₂ D₁ hD₂c hD₂d hD₁c hD₁d
  have h0in : e 0 ∈ D₁ := he ▸ ⟨0, mem_insert 0 _, rfl⟩
  rcases unitInterval_homeomorph_maps_zero e with h0 | h1
  · have hlt : (0 : I) < e 0 := h0in.2.1
    rw [h0] at hlt
    exact lt_irrefl (0 : I) hlt
  · have hlt : e 0 < (1 : I) := h0in.2.2
    rw [h1] at hlt
    exact lt_irrefl (1 : I) hlt

/-- Covering dimension of `[0, 1]` is at most `1` (via uniform dyadic / grid shrinking from the
Lebesgue number lemma). -/
theorem unitInterval_dimAtMostOne : DimAtMostOneSpace I := by
  classical
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUo
    (hUcov ▸ Subset.rfl)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 3 by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let step : ℝ := 1 / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ / 3 := hN
  -- Cover [0, 1] by N + 1 overlapping open intervals J_k = (k*step - step/4, (k+1)*step + step/4)
  -- Each J_k has diameter <= 1.5 * step < δ / 2 < δ, so lies inside some U (idx k),
  -- and every x ∈ [0, 1] lies in at most 2 of the J_k's!
  let J : Fin (N + 1) → Set I := fun k ↦
    Subtype.val ⁻¹' Ioo ((k.val : ℝ) * step - step / 4) (((k.val : ℝ) + 1) * step + step / 4)
  have hJo : ∀ k, IsOpen (J k) := fun k ↦ isOpen_Ioo.preimage continuous_subtype_val
  have hJcov : ∀ x : I, ∃ k : Fin (N + 1), x ∈ J k := by
    intro x
    let k0 : ℕ := min N (Nat.floor ((x : ℝ) * ((N : ℝ) + 1)))
    have hk0lt : k0 < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    refine ⟨⟨k0, hk0lt⟩, ?_⟩
    simp only [J, mem_preimage, mem_Ioo]
    have hx0 := x.property.1
    have hx1 := x.property.2
    have hmul : ((N : ℝ) + 1) * step = 1 := mul_one_div_cancel hNpos.ne'
    by_cases hle : Nat.floor ((x : ℝ) * ((N : ℝ) + 1)) ≤ N
    · have hk0eq : k0 = Nat.floor ((x : ℝ) * ((N : ℝ) + 1)) := min_eq_right hle
      have hfl1 : (k0 : ℝ) ≤ (x : ℝ) * ((N : ℝ) + 1) := by
        rw [hk0eq]
        exact Nat.floor_le (by positivity)
      have hfl2 : (x : ℝ) * ((N : ℝ) + 1) < (k0 : ℝ) + 1 := by
        rw [hk0eq]
        exact Nat.lt_floor_add_one _
      have h1 : (k0 : ℝ) * step ≤ (x : ℝ) := by
        calc (k0 : ℝ) * step ≤ ((x : ℝ) * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = (x : ℝ) * (((N : ℝ) + 1) * step) := by ring
          _ = (x : ℝ) := by rw [hmul, mul_one]
      have h2 : (x : ℝ) < ((k0 : ℝ) + 1) * step := by
        calc (x : ℝ) = (x : ℝ) * (((N : ℝ) + 1) * step) := by rw [hmul, mul_one]
          _ = ((x : ℝ) * ((N : ℝ) + 1)) * step := by ring
          _ < ((k0 : ℝ) + 1) * step := mul_lt_mul_of_pos_right hfl2 hstep_pos
      constructor <;> linarith
    · have hgt : N < Nat.floor ((x : ℝ) * ((N : ℝ) + 1)) := not_le.1 hle
      have hk0eq : k0 = N := min_eq_left hgt.le
      have hfl1 : (N : ℝ) ≤ (x : ℝ) * ((N : ℝ) + 1) :=
        le_trans (by exact_mod_cast hgt.le) (Nat.floor_le (by positivity))
      have h1 : (N : ℝ) * step ≤ (x : ℝ) := by
        calc (N : ℝ) * step ≤ ((x : ℝ) * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = (x : ℝ) * (((N : ℝ) + 1) * step) := by ring
          _ = (x : ℝ) := by rw [hmul, mul_one]
      rw [hk0eq]
      constructor
      · linarith
      · linarith [hmul, hx1]
  have hJsub : ∀ k : Fin (N + 1), ∃ i : Fin m, J k ⊆ U i := by
    intro k
    let cℝ : ℝ := min 1 (((k.val : ℝ) + 1 / 2) * step)
    have hc0 : 0 ≤ cℝ := le_min (by norm_num) (by positivity)
    have hc1 : cℝ ≤ 1 := min_le_left _ _
    let c : I := ⟨cℝ, hc0, hc1⟩
    obtain ⟨i, hi⟩ := hLeb c trivial
    refine ⟨i, fun y hy ↦ hi ?_⟩
    rw [Metric.mem_ball]
    change |(y : ℝ) - cℝ| < δ
    have hmul : ((N : ℝ) + 1) * step = 1 := mul_one_div_cancel hNpos.ne'
    have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hc_eq : cℝ = ((k.val : ℝ) + 1 / 2) * step := by
      apply min_eq_right
      calc ((k.val : ℝ) + 1 / 2) * step ≤ ((N : ℝ) + 1) * step :=
            mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le
        _ = 1 := hmul
    rw [hc_eq, abs_lt]
    simp only [J, mem_preimage, mem_Ioo] at hy
    constructor <;> linarith [hy.1, hy.2, hstep_lt]
  choose idx hidx using hJsub
  let V : Fin m → Set I := fun i ↦ ⋃ (k : Fin (N + 1)) (_ : idx k = i), J k
  refine ⟨V, fun i ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hJo k, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨k, rfl, hxk⟩ := mem_iUnion₂.1 hx
    exact hidx k hxk
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hxk⟩ := hJcov x
    exact ⟨idx k, mem_iUnion₂.2 ⟨k, rfl, hxk⟩⟩
  · intro x
    -- Any two k₁, k₂ with x ∈ J k₁ and x ∈ J k₂ satisfy |k₁ - k₂| ≤ 1, so at most 2 indices k!
    have hpair : ∀ k₁ k₂ : Fin (N + 1), x ∈ J k₁ → x ∈ J k₂ → (k₁.val : ℝ) < (k₂.val : ℝ) + 2 := by
      intro k₁ k₂ h1 h2
      simp only [J, mem_preimage, mem_Ioo] at h1 h2
      have hdiff : ((k₁.val : ℝ) - (k₂.val : ℝ) - 3 / 2) * step < 0 := by linarith
      nlinarith
    have hcardJ : {k : Fin (N + 1) | x ∈ J k}.ncard ≤ 2 := by
      by_cases hne : ({k : Fin (N + 1) | x ∈ J k}).Nonempty
      · have hfin : ({k : Fin (N + 1) | x ∈ J k}).Finite := toFinite _
        let S : Finset (Fin (N + 1)) := hfin.toFinset
        have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hne
        let kmin := S.min' hSne
        have hkmin : x ∈ J kmin := hfin.mem_toFinset.1 (S.min'_mem hSne)
        have hsub : {k : Fin (N + 1) | x ∈ J k} ⊆
            {kmin, ⟨min N (kmin.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩} := by
          intro k hk
          have hge : kmin.val ≤ k.val := S.min'_le k (hfin.mem_toFinset.2 hk)
          have hlt : (k.val : ℝ) < (kmin.val : ℝ) + 2 := hpair k kmin hk hkmin
          have hltN : k.val < kmin.val + 2 := by exact_mod_cast hlt
          have hcases : k.val = kmin.val ∨ k.val = kmin.val + 1 := by omega
          rcases hcases with heq | heq
          · exact Or.inl (Fin.ext heq)
          · refine Or.inr (Fin.ext ?_)
            change k.val = min N (kmin.val + 1)
            have hkN : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
            omega
        exact (ncard_le_ncard hsub (toFinite _)).trans
          ((ncard_insert_le _ _).trans (by simp))
      · rw [not_nonempty_iff_eq_empty.1 hne, ncard_empty]
        exact Nat.zero_le 2
    have hsubV : {i : Fin m | x ∈ V i} ⊆ idx '' {k : Fin (N + 1) | x ∈ J k} := by
      intro i hi
      obtain ⟨k, hki, hxk⟩ := mem_iUnion₂.1 hi
      exact ⟨k, hxk, hki⟩
    exact (ncard_le_ncard hsubV (toFinite _)).trans
      ((ncard_image_le (toFinite _)).trans hcardJ)

/-- The real line is contractible. -/
theorem realLine_contractible : ContractibleSpace ℝ := inferInstance

/-- The real line does not have the fixed-point property (`x ↦ x + 1`). -/
theorem realLine_not_fixedPointProperty : ¬FixedPointProperty ℝ := fun ⟨h⟩ ↦ by
  obtain ⟨x, hx⟩ := h (fun x ↦ x + 1) (continuous_id.add continuous_const)
  linarith

/-- The real line admits a topological group structure (additive group `(ℝ, +)`). -/
theorem realLine_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure ℝ :=
  admitsTopologicalGroupStructure_of_addGroup

/-- The real line embeds into `ℝ`. -/
theorem realLine_embeddableInRealLine : EmbeddableInRealLine ℝ :=
  ⟨id, Topology.IsEmbedding.id⟩

/-- The real line is not punctiform. -/
theorem realLine_not_punctiform : ¬PunctiformSpace ℝ := fun ⟨h⟩ ↦ by
  have hsub := h (Icc 0 1) isCompact_Icc isPreconnected_Icc
  have h01 : (0 : ℝ) = 1 := hsub (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  norm_num at h01

/-- The real line is not nowhere locally compact. -/
theorem realLine_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace ℝ := fun _ ↦
  (locallyCompact_nowhereLocallyCompact_isEmpty (X := ℝ)).false 0

/-- The real line is linearly orderable. -/
theorem realLine_linearlyOrderable :
    ∃ o : LinearOrder ℝ, @OrderTopology ℝ _ o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- The real line is countable dense homogeneous (by Cantor's back-and-forth theorem on countable
dense subsets of `ℝ`, extended by Dedekind suprema). -/
theorem realLine_countableDenseHomogeneous : CountableDenseHomogeneousSpace ℝ := by
  classical
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  have hdense_btwn : ∀ {D : Set ℝ}, Dense D →
      ∀ x y : ℝ, x < y → ∃ d : D, x < d.val ∧ d.val < y := by
    intro D hDd x y hxy
    obtain ⟨d, ⟨h1, h2⟩, hdD⟩ :=
      hDd.inter_open_nonempty (Ioo x y) isOpen_Ioo ⟨(x + y) / 2, by linarith, by linarith⟩
    exact ⟨⟨d, hdD⟩, h1, h2⟩
  have _ : Countable D₁ := hD₁c.to_subtype
  have _ : Countable D₂ := hD₂c.to_subtype
  have _ : DenselyOrdered D₁ := ⟨fun a b hab ↦ by
    obtain ⟨d, h1, h2⟩ := hdense_btwn hD₁d a.val b.val hab
    exact ⟨d, h1, h2⟩⟩
  have _ : DenselyOrdered D₂ := ⟨fun a b hab ↦ by
    obtain ⟨d, h1, h2⟩ := hdense_btwn hD₂d a.val b.val hab
    exact ⟨d, h1, h2⟩⟩
  have _ : NoMinOrder D₁ := ⟨fun a ↦ by
    obtain ⟨d, _, h2⟩ := hdense_btwn hD₁d (a.val - 1) a.val (by linarith)
    exact ⟨d, h2⟩⟩
  have _ : NoMinOrder D₂ := ⟨fun a ↦ by
    obtain ⟨d, _, h2⟩ := hdense_btwn hD₂d (a.val - 1) a.val (by linarith)
    exact ⟨d, h2⟩⟩
  have _ : NoMaxOrder D₁ := ⟨fun a ↦ by
    obtain ⟨d, h1, _⟩ := hdense_btwn hD₁d a.val (a.val + 1) (by linarith)
    exact ⟨d, h1⟩⟩
  have _ : NoMaxOrder D₂ := ⟨fun a ↦ by
    obtain ⟨d, h1, _⟩ := hdense_btwn hD₂d a.val (a.val + 1) (by linarith)
    exact ⟨d, h1⟩⟩
  have _ : Nonempty D₁ := by
    obtain ⟨d, _, _⟩ := hdense_btwn hD₁d 0 1 zero_lt_one; exact ⟨d⟩
  have _ : Nonempty D₂ := by
    obtain ⟨d, _, _⟩ := hdense_btwn hD₂d 0 1 zero_lt_one; exact ⟨d⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := D₁) (β := D₂)
  let extFun : (D₁ ≃o D₂) → ℝ → ℝ := fun f x ↦
    sSup ((fun d : D₁ ↦ (f d).val) '' {d : D₁ | d.val < x})
  have hext_ne : ∀ (f : D₁ ≃o D₂) (x : ℝ),
      ((fun d : D₁ ↦ (f d).val) '' {d : D₁ | d.val < x}).Nonempty := fun f x ↦ by
    obtain ⟨d, _, hdx⟩ := hdense_btwn hD₁d (x - 1) x (by linarith)
    exact ⟨(f d).val, d, hdx, rfl⟩
  have hext_bdd : ∀ (f : D₁ ≃o D₂) (x : ℝ),
      BddAbove ((fun d : D₁ ↦ (f d).val) '' {d : D₁ | d.val < x}) := fun f x ↦ by
    obtain ⟨d₀, hxd₀, _⟩ := hdense_btwn hD₁d x (x + 1) (by linarith)
    refine ⟨(f d₀).val, ?_⟩
    rintro _ ⟨d, hdx, rfl⟩
    exact (f.monotone (show d ≤ d₀ from (hdx.trans hxd₀).le))
  have hext_eq : ∀ d : D₁, extFun e d.val = (e d).val := fun d ↦ by
    apply le_antisymm
    · refine csSup_le (hext_ne e d.val) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (e.strictMono (show a < d from ha)).le
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, h1, h2⟩ := hdense_btwn hD₂d (extFun e d.val) (e d).val hlt
      let a : D₁ := e.symm b
      have had : a < d := by
        have : e a < e d := by simpa [a] using h2
        exact e.strictMono.lt_iff_lt.1 this
      have hle : (e a).val ≤ extFun e d.val := le_csSup (hext_bdd e d.val) ⟨a, had, rfl⟩
      have hea : (e a).val = b.val := by simp [a]
      linarith
  have hext_mono : StrictMono (extFun e) := by
    intro x y hxy
    obtain ⟨d₁, hx1, h1y⟩ := hdense_btwn hD₁d x y hxy
    obtain ⟨d₂, h12, h2y⟩ := hdense_btwn hD₁d d₁.val y h1y
    have h1 : extFun e x ≤ (e d₁).val := by
      refine csSup_le (hext_ne e x) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (e.monotone (show a ≤ d₁ from (ha.trans hx1).le))
    have h2 : (e d₂).val ≤ extFun e y := le_csSup (hext_bdd e y) ⟨d₂, h2y, rfl⟩
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (e.strictMono (show d₁ < d₂ from h12)) h2)
  let g : ℝ → ℝ := fun y ↦ sSup ((fun d : D₂ ↦ (e.symm d).val) '' {d : D₂ | d.val < y})
  have hg_ne : ∀ y : ℝ, ((fun d : D₂ ↦ (e.symm d).val) '' {d : D₂ | d.val < y}).Nonempty := by
    intro y
    obtain ⟨d, _, hdy⟩ := hdense_btwn hD₂d (y - 1) y (by linarith)
    exact ⟨(e.symm d).val, d, hdy, rfl⟩
  have hg_bdd : ∀ y : ℝ, BddAbove ((fun d : D₂ ↦ (e.symm d).val) '' {d : D₂ | d.val < y}) := by
    intro y
    obtain ⟨d₀, hyd₀, _⟩ := hdense_btwn hD₂d y (y + 1) (by linarith)
    refine ⟨(e.symm d₀).val, ?_⟩
    rintro _ ⟨d, hdy, rfl⟩
    exact (e.symm.monotone (show d ≤ d₀ from (hdy.trans hyd₀).le))
  have hfg : ∀ x : ℝ, g (extFun e x) = x := fun x ↦ by
    apply le_antisymm
    · refine csSup_le (hg_ne _) ?_
      rintro _ ⟨b, hb, rfl⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨a, hxa, hab⟩ := hdense_btwn hD₁d x (e.symm b).val hlt
      have hea : extFun e x < (e a).val := hext_eq a ▸ hext_mono hxa
      have heab : (e a).val < b.val := by
        have : e a < e (e.symm b) := e.strictMono hab
        simpa using this
      linarith [show b.val < extFun e x from hb]
    · by_contra hlt
      push Not at hlt
      obtain ⟨a, h1, h2⟩ := hdense_btwn hD₁d (g (extFun e x)) x hlt
      have hba : (e a).val < extFun e x := hext_eq a ▸ hext_mono h2
      have hle : (e.symm (e a)).val ≤ g (extFun e x) :=
        le_csSup (hg_bdd (extFun e x)) ⟨e a, hba, rfl⟩
      simp only [OrderIso.symm_apply_apply] at hle
      linarith
  have hgf : ∀ y : ℝ, extFun e (g y) = y := fun y ↦ by
    apply le_antisymm
    · refine csSup_le (hext_ne e _) ?_
      rintro _ ⟨a, ha, rfl⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hyb, hba⟩ := hdense_btwn hD₂d y (e a).val hlt
      have hb_le : (e.symm b).val < a.val := by
        have : e.symm b < e.symm (e a) := e.symm.strictMono hba
        simpa using this
      have hgy : g y ≤ (e.symm b).val := by
        refine csSup_le (hg_ne y) ?_
        rintro _ ⟨c, hcy, rfl⟩
        exact e.symm.monotone (show c ≤ b from (hcy.trans hyb).le)
      linarith [show a.val < g y from ha]
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, h1, h2⟩ := hdense_btwn hD₂d (extFun e (g y)) y hlt
      have hle : (e.symm b).val ≤ g y := le_csSup (hg_bdd y) ⟨b, h2, rfl⟩
      have : b.val ≤ extFun e (g y) := by
        have hm := hext_mono.monotone hle
        rw [hext_eq (e.symm b), OrderIso.apply_symm_apply] at hm
        exact hm
      linarith
  let eℝ : ℝ ≃o ℝ :=
    { toFun := extFun e
      invFun := g
      left_inv := hfg
      right_inv := hgf
      map_rel_iff' := fun {a b} ↦ hext_mono.le_iff_le }
  refine ⟨eℝ.toHomeomorph, ?_⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change extFun e x ∈ D₂
    rw [hext_eq ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
    change extFun e (e.symm ⟨y, hy⟩).val = y
    rw [hext_eq (e.symm ⟨y, hy⟩), OrderIso.apply_symm_apply]

/-! ### Half-open interval (`Set.Ico (0 : ℝ) 1`) -/

/-- The half-open interval `[0, 1)` is linearly orderable. -/
theorem halfOpenInterval_linearlyOrderable :
    ∃ o : LinearOrder (Set.Ico (0 : ℝ) 1), @OrderTopology (Set.Ico (0 : ℝ) 1) _ o.toPreorder :=
  ⟨inferInstance, orderTopology_of_ordConnected⟩

/-- The half-open interval `[0, 1)` embeds into `ℝ`. -/
theorem halfOpenInterval_embeddableInRealLine : EmbeddableInRealLine (Set.Ico (0 : ℝ) 1) :=
  ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩

/-- The half-open interval `[0, 1)` does not have the fixed-point property (`x ↦ (x + 1) / 2`). -/
theorem halfOpenInterval_not_fixedPointProperty : ¬FixedPointProperty (Set.Ico (0 : ℝ) 1) := by
  intro ⟨h⟩
  let f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 := fun x ↦
    ⟨(x.val + 1) / 2, by linarith [x.property.1], by linarith [x.property.2]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _
  obtain ⟨x, hx⟩ := h f hf
  have hval : (x.val + 1) / 2 = x.val := congrArg Subtype.val hx
  linarith [x.property.2]

/-- The half-open interval `[0, 1)` is not homogeneous (`0` is the unique non-cut point). -/
theorem halfOpenInterval_not_homogeneous : ¬HomogeneousSpace (Set.Ico (0 : ℝ) 1) := by
  intro ⟨h⟩
  let zero : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  let half : Set.Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨e, he⟩ := h zero half
  have hconn0 : IsPreconnected ({zero}ᶜ : Set (Set.Ico (0 : ℝ) 1)) := by
    have heq : ({zero}ᶜ : Set (Set.Ico (0 : ℝ) 1)) = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_Ioo, Subtype.ext_iff]
      change x.val ≠ 0 ↔ 0 < x.val ∧ x.val < 1
      exact ⟨fun hx ↦ ⟨lt_of_le_of_ne x.property.1 (Ne.symm hx), x.property.2⟩,
        fun hx ↦ ne_of_gt hx.1⟩
    rw [heq]
    have himg : (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' (Subtype.val ⁻¹' Ioo (0 : ℝ) 1) =
        Ioo (0 : ℝ) 1 := by
      rw [image_preimage_eq_iff]
      intro t ht
      exact ⟨⟨t, ht.1.le, ht.2⟩, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    rw [himg]
    exact isPreconnected_Ioo
  have hconn_half : IsPreconnected ({half}ᶜ : Set (Set.Ico (0 : ℝ) 1)) := by
    have himg : e '' ({zero}ᶜ : Set (Set.Ico (0 : ℝ) 1)) = ({half}ᶜ : Set (Set.Ico (0 : ℝ) 1)) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx0, rfl⟩ hy
        exact hx0 (e.injective (hy.trans he.symm))
      · intro hy
        exact ⟨e.symm y, fun hx ↦ hy (by rw [← he, ← hx, e.apply_symm_apply]), e.apply_symm_apply y⟩
    rw [← himg]
    exact hconn0.image e e.continuous.continuousOn
  let U : Set (Set.Ico (0 : ℝ) 1) := Iio half
  let V : Set (Set.Ico (0 : ℝ) 1) := Ioi half
  have hcov : ({half}ᶜ : Set (Set.Ico (0 : ℝ) 1)) ⊆ U ∪ V := fun x hx ↦
    lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hx)
  have hUne : (({half}ᶜ : Set (Set.Ico (0 : ℝ) 1)) ∩ U).Nonempty :=
    ⟨zero, fun h0 ↦ by have := congrArg Subtype.val h0; norm_num [zero, half] at this,
      by change (0 : ℝ) < 1 / 2; norm_num⟩
  have hVne : (({half}ᶜ : Set (Set.Ico (0 : ℝ) 1)) ∩ V).Nonempty :=
    ⟨⟨3 / 4, by norm_num, by norm_num⟩,
      fun h0 ↦ by have := congrArg Subtype.val h0; norm_num [half] at this,
      by change (1 / 2 : ℝ) < 3 / 4; norm_num⟩
  have _ : OrderTopology (Set.Ico (0 : ℝ) 1) := orderTopology_of_ordConnected
  obtain ⟨z, _, hzU, hzV⟩ := hconn_half U V isOpen_Iio isOpen_Ioi hcov hUne hVne
  exact lt_asymm hzU hzV

/-- The circle admits a topological group structure. -/
theorem circle_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure Circle :=
  ⟨inferInstance, inferInstance⟩

/-- The circle does not embed into `ℝ`. -/
theorem circle_not_embeddableInRealLine : ¬EmbeddableInRealLine Circle := fun ⟨f, hf⟩ ↦
  Circle.not_injective_of_continuous f hf.continuous hf.injective

/-- The circle is not punctiform. -/
theorem circle_not_punctiform : ¬PunctiformSpace Circle := fun ⟨h⟩ ↦ by
  have hsub := h univ isCompact_univ isPreconnected_univ
  have h1m1 : (1 : Circle) = -1 := hsub trivial trivial
  have h1m1C : (1 : ℂ) = -1 := congrArg Subtype.val h1m1
  norm_num at h1m1C

/-- The circle is not nowhere locally compact. -/
theorem circle_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace Circle := fun _ ↦
  (locallyCompact_nowhereLocallyCompact_isEmpty (X := Circle)).false 1

end TopologyByExample.PolishSpaces

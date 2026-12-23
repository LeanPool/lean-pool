/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Energy
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Diffuse
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Representation
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.UnitCutoff
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Data.EReal.Operations

/-!
# The concentrated part of a Riesz measure sits on the poles

For `2 < p < n`, a structural strictly monotone field `b` on an open `Q` and a superharmonic `u`
on `Q` whose Riesz measure splits as `μ = μd + μc`, with `μd` charging no Borel polar subset of
`Q` and `μc` carried by a Borel polar `A ⊆ Q`, the concentrated part does not charge the set where
`u` is finite: `μc {u < +∞} = 0` (`PLaplace.concentrated_measure_finite_value_eq_zero`).

The proof.
1. Compact pieces (`PLaplace.PC2_map_inter_eq_zero`). For a compact `K ⊆ Q` with `u ≤ k` on `K`
   and a Borel polar `A`, `PLaplace.exists_finite_wolffEnergy_restrict_compact` gives
   finite Wolff energy of `σ₀ = (μ.map val).restrict K` at some `ρ > 0`. Put `σ₀` on the bounded
   open ball `D ⊇ K` (`Measure.comap val`, whose extension is `σ₀` again). Extension to the
   Sobolev dual
   (`PLaplace.exists_unique_dual_of_wolffEnergy`) gives a continuous functional `L` on
   `W^{1,p}_0(D)` representing `σ` on smooth tests, hence the smooth-test bound with constant
   `‖L‖₊`. `PLaplace.Capacity.diffuse_of_testBound` then kills the preimage of `K ∩ A`,
   whose image is polar by `PLaplace.Capacity.wholeCap_mono`; so `(μ.map val)(K ∩ A) = 0`.
2. Exhaustion. `↥Q` is σ-compact; with `C_j = val '' compactCovering Q j` the sets
   `K_{j,k} = C_j ∩ u⁻¹(-∞, k]` are compact (lower semicontinuity,
   `LowerSemicontinuousOn.isCompact_inter_preimage_Iic`) and cover `{u < ⊤}` (a value below `⊤`
   is at most a natural number). Hence `μ {u < ⊤, val ∈ A} = 0`.
3. Carrier. `μc ≤ μ` and `μc {val ∉ A} = (μc.map val)(Q \ A) = 0`, so
   `μc {u < ⊤} ≤ μ {u < ⊤, val ∈ A} + μc {val ∉ A} = 0`.
The compact exhaustion in step 2 avoids an inner regularity hypothesis on `μ` or `μc`.
The extension to the Sobolev dual allows any positive energy cutoff `ρ`.
-/

public section

section PC2_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- For a compact `K ⊆ Q` on which the superharmonic `u` is at most a real `k`, and a Borel polar
`A`, the extension of the Riesz measure does not charge `K ∩ A`. -/
theorem PC2_map_inter_eq_zero {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q) (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) (k : ℝ) (hk : ∀ y ∈ K, u y ≤ (k : EReal))
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hApol : IsPolar p A) :
    μ.map Subtype.val (K ∩ A) = 0 := by
  have hp1 : 1 < p := by linarith
  have hn : 0 < n := by
    have h : (0 : ℝ) < n := by linarith
    exact_mod_cast h
  have hlf : IsLocallyFiniteMeasure μ := hμ.2.2.1
  obtain ⟨ρ, hρ, hE⟩ :=
    exists_finite_wolffEnergy_restrict_compact p hp hpn ν Λ hν hΛ Q b hb hm u μ hu hμ K hK hKQ k hk
  -- A bounded open ball around `K`.
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Fin n → ℝ)
  set D : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ with hDdef
  have hKD : K ⊆ (D : Set (Fin n → ℝ)) := hr
  have hDb : Bornology.IsBounded (D : Set (Fin n → ℝ)) := Metric.isBounded_ball
  -- The restricted measure, finite, and its copy on `D`.
  set σ₀ : Measure (Fin n → ℝ) := (μ.map Subtype.val).restrict K with hσ₀
  have hσ₀fin : σ₀ Set.univ < ⊤ := by
    rw [hσ₀, Measure.restrict_apply_univ, Measure.map_apply measurable_subtype_coe hK.measurableSet]
    refine IsCompact.measure_lt_top ?_
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' hK ?_
    rw [Subtype.range_coe]
    exact hKQ
  set σ : Measure D := Measure.comap ((↑) : D → Fin n → ℝ) σ₀ with hσ
  have hmap : σ.map ((↑) : D → Fin n → ℝ) = σ₀ := by
    rw [hσ]
    refine (map_comap_subtype_coe D.isOpen.measurableSet σ₀).trans ?_
    rw [hσ₀, Measure.restrict_restrict D.isOpen.measurableSet, Set.inter_eq_right.2 hKD]
  have hσfin : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    have h := Measure.map_apply (μ := σ) measurable_subtype_coe MeasurableSet.univ
    rw [Set.preimage_univ, hmap] at h
    rw [← h]
    exact hσ₀fin
  -- The dual representative and the test bound.
  have hcarK : σ.map ((↑) : D → Fin n → ℝ) Kᶜ = 0 := by
    rw [hmap, hσ₀, Measure.restrict_apply hK.measurableSet.compl, Set.compl_inter_self,
      measure_empty]
  have hEσ : wolffEnergy p hp1 (σ.map ((↑) : D → Fin n → ℝ)) ρ < ⊤ := by
    rw [hmap]
    exact hE
  obtain ⟨C, -, hdual⟩ := exists_unique_dual_of_wolffEnergy (n := n) p hp1 hpn
  obtain ⟨L, hL, -⟩ := hdual D K hK hKD σ hcarK ρ hρ hEσ
  have hzero := Capacity.diffuse_of_testBound hn hp1 D hDb σ ‖L‖₊
    (fun φ w hφ hφc hφD hw hg => by
      rw [← hL φ w hφ hφc hφD hw hg, coe_nnNorm, ← Real.norm_eq_abs]
      exact @ContinuousLinearMap.le_opNorm ℝ ℝ _ ℝ _ _ _ _ (zeroTraceSubspace D p).normedSpace _
        (RingHom.id ℝ) _ L w)
  -- Apply it to the preimage of `K ∩ A`.
  have hKA : MeasurableSet (K ∩ A) := hK.measurableSet.inter hA
  have hpol : IsPolar p (((↑) : D → Fin n → ℝ) '' (((↑) : D → Fin n → ℝ) ⁻¹' (K ∩ A))) := by
    have hsub : ((↑) : D → Fin n → ℝ) '' (((↑) : D → Fin n → ℝ) ⁻¹' (K ∩ A)) ⊆ A :=
      (Set.image_preimage_subset _ _).trans Set.inter_subset_right
    have hle := Capacity.wholeCap_mono (n := n) hp1 hsub
    unfold IsPolar at hApol ⊢
    rw [hApol] at hle
    exact nonpos_iff_eq_zero.1 hle
  have h0 := hzero _ (measurable_subtype_coe hKA) hpol
  rw [← Measure.map_apply measurable_subtype_coe hKA, hmap, hσ₀, Measure.restrict_apply hKA,
    Set.inter_eq_left.2 Set.inter_subset_left] at h0
  exact h0

end PLaplace

end PC2_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `2 < p < n`, a structural strictly monotone field on the open `Q` and a superharmonic `u`
on `Q` whose Riesz measure splits as `μ = μd + μc`, with `μd` charging no Borel polar subset of
`Q` and `μc` carried by a Borel polar subset of `Q`, the concentrated part does not charge the set
where `u` is finite: `μc {u < +∞} = 0`. -/
theorem concentrated_measure_finite_value_eq_zero {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (u : (Fin n → ℝ) → EReal) (μ μd μc : Measure Q) [IsLocallyFiniteMeasure μd]
    [IsLocallyFiniteMeasure μc] (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ)
    (hs : μ = μd + μc ∧
      (∀ A : Set (Fin n → ℝ), A ⊆ (Q : Set (Fin n → ℝ)) → MeasurableSet A → IsPolar p A →
        μd.map Subtype.val A = 0) ∧
      ∃ A : Set (Fin n → ℝ), A ⊆ (Q : Set (Fin n → ℝ)) ∧ MeasurableSet A ∧ IsPolar p A ∧
        μc.map Subtype.val ((Q : Set (Fin n → ℝ)) \ A) = 0) :
    μc {y : Q | u (y : Fin n → ℝ) < ⊤} = 0 := by
  obtain ⟨hμs, -, A, -, hA, hApol, hcar⟩ := hs
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  -- The carrier hypothesis on `↥Q`.
  have hcar' : μc {y : Q | (y : Fin n → ℝ) ∉ A} = 0 := by
    rw [Measure.map_apply measurable_subtype_coe (Q.isOpen.measurableSet.diff hA)] at hcar
    have hsub : {y : Q | (y : Fin n → ℝ) ∉ A} ⊆
        ((↑) : Q → Fin n → ℝ) ⁻¹' ((Q : Set (Fin n → ℝ)) \ A) := fun y hy => ⟨y.2, hy⟩
    exact measure_mono_null hsub hcar
  -- The poles where `u` is finite carry no `μ`-mass.
  have hpole : μ {y : Q | u (y : Fin n → ℝ) < ⊤ ∧ (y : Fin n → ℝ) ∈ A} = 0 := by
    have hsub : {y : Q | u (y : Fin n → ℝ) < ⊤ ∧ (y : Fin n → ℝ) ∈ A} ⊆
        ⋃ (j : ℕ) (k : ℕ), ((↑) : Q → Fin n → ℝ) ⁻¹'
          ((((↑) : Q → Fin n → ℝ) '' compactCovering Q j ∩ u ⁻¹' Set.Iic ((k : ℝ) : EReal)) ∩
            A) := by
      rintro y ⟨hyt, hyA⟩
      have hy : y ∈ ⋃ j, compactCovering Q j := by
        rw [iUnion_compactCovering]
        exact Set.mem_univ y
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨k, hk⟩ := exists_nat_ge (u (y : Fin n → ℝ)).toReal
      refine Set.mem_iUnion₂.2 ⟨j, k, ⟨⟨⟨y, hj, rfl⟩, ?_⟩, hyA⟩⟩
      exact (EReal.le_coe_toReal hyt.ne).trans (EReal.coe_le_coe_iff.2 hk)
    refine measure_mono_null hsub (measure_iUnion_null fun j => measure_iUnion_null fun k => ?_)
    have hCj : IsCompact (((↑) : Q → Fin n → ℝ) '' compactCovering Q j) :=
      (isCompact_compactCovering Q j).image continuous_subtype_val
    have hCQ : ((↑) : Q → Fin n → ℝ) '' compactCovering Q j ⊆ (Q : Set (Fin n → ℝ)) :=
      Set.image_subset_iff.2 fun z _ => z.2
    have hK := (hu.2.2.2.1.mono hCQ).isCompact_inter_preimage_Iic hCj ((k : ℝ) : EReal)
    have h := PC2_map_inter_eq_zero p hp hpn ν Λ hν hΛ Q b hb hm u μ hu hμ _ hK
      (Set.inter_subset_left.trans hCQ) (k : ℝ) (fun y hy => hy.2) A hA hApol
    rwa [Measure.map_apply measurable_subtype_coe (hK.measurableSet.inter hA)] at h
  -- Split along the carrier.
  have hle : ∀ s : Set Q, μc s ≤ μ s := fun s => by
    rw [hμs, add_apply]
    exact le_add_self
  have hsplit : {y : Q | u (y : Fin n → ℝ) < ⊤} ⊆
      {y : Q | u (y : Fin n → ℝ) < ⊤ ∧ (y : Fin n → ℝ) ∈ A} ∪
        {y : Q | (y : Fin n → ℝ) ∉ A} := fun y hy => by
    by_cases h : (y : Fin n → ℝ) ∈ A
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  refine le_antisymm ?_ bot_le
  calc μc {y : Q | u (y : Fin n → ℝ) < ⊤}
      ≤ μc {y : Q | u (y : Fin n → ℝ) < ⊤ ∧ (y : Fin n → ℝ) ∈ A} +
          μc {y : Q | (y : Fin n → ℝ) ∉ A} := (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ μ {y : Q | u (y : Fin n → ℝ) < ⊤ ∧ (y : Fin n → ℝ) ∈ A} + 0 :=
        add_le_add (hle _) (le_of_eq hcar')
    _ = 0 := by rw [hpole, zero_add]

end PLaplace

end

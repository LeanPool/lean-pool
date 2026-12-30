/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.Slices.Energy
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueEnergyPairing
import LeanPool.SolaUnique.Paper.Intro.Ssol.SmoothTestDensity
import LeanPool.SolaUnique.Paper.Loads.Slices.UnitMass
import LeanPool.SolaUnique.Library.Classical.CoordinateSlice.Tested
import LeanPool.SolaUnique.Library.Classical.DualSeparation.Annihilator
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Norm density of slice measures (`lem:slices#density`)

In each interior coordinate box, use the continuous
`L¹` slices of a Sobolev function to identify its pairing with weighted slice measures.
Vanishing on the dense set of admissible heights forces every interior slice to vanish.
Reflexivity then turns the trivial annihilator into norm density in the energy dual.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper

private abbrev Cross (m : ℕ) := Fin m → ℝ
private abbrev Ambient (m : ℕ) := Fin (m + 1) → ℝ

private noncomputable def join (m : ℕ) : ℝ × Cross m →L[ℝ] Ambient m :=
  (ContinuousLinearMap.fst ℝ ℝ (Cross m)).finCons (ContinuousLinearMap.snd ℝ ℝ (Cross m))

private noncomputable def split (m : ℕ) : Ambient m →L[ℝ] ℝ × Cross m :=
  (ContinuousLinearMap.proj (0 : Fin (m + 1))).prod
    (ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.proj i.succ)

private theorem join_eq {m : ℕ} (z : ℝ × Cross m) : join m z = Fin.cons z.1 z.2 := rfl

private theorem split_eq {m : ℕ} (x : Ambient m) : split m x = (x 0, Fin.tail x) := rfl

private theorem join_split {m : ℕ} (x : Ambient m) : join m (split m x) = x := by
  rw [split_eq, join_eq, Fin.cons_self_tail]

private theorem split_join {m : ℕ} (z : ℝ × Cross m) : split m (join m z) = z := by
  rw [join_eq, split_eq]
  simp

private theorem join_first {m : ℕ} : join m (1, 0) = Pi.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [join_eq]
    simp
  · rw [join_eq]
    simp [Fin.succ_ne_zero]

private theorem split_first {m : ℕ} : split m (Pi.single 0 1) = (1, 0) := by
  rw [← join_first, split_join]

private theorem box_measurePreserving {m : ℕ} (a b : ℝ) (B : Set (Cross m))
    (hB : MeasurableSet B) :
    MeasurePreserving (join m) ((volume.restrict (Ioo a b)).prod (volume.restrict B))
      (volume.restrict (split m ⁻¹' (Ioo a b ×ˢ B))) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have he (z : ℝ × Cross m) : e z = join m z := Fin.insertNth_zero' _ _
  have hvol : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hD : MeasurableSet (split m ⁻¹' (Ioo a b ×ˢ B)) :=
    (measurableSet_Ioo.prod hB).preimage (split m).continuous.measurable
  have h := hvol.restrict_preimage hD
  have hpre : e ⁻¹' (split m ⁻¹' (Ioo a b ×ˢ B)) = Ioo a b ×ˢ B := by
    ext z
    simp only [mem_preimage, he, split_join]
  rw [hpre, ← Measure.prod_restrict] at h
  exact h.congr (join m).continuous.measurable (ae_of_all _ he)

private theorem join_measurableEmbedding (m : ℕ) : MeasurableEmbedding (join m) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have he (z : ℝ × Cross m) : e z = join m z := Fin.insertNth_zero' _ _
  rw [← funext he]
  exact e.measurableEmbedding

private theorem compact_comp_split {m : ℕ} {ψ : ℝ × Cross m → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (ψ ∘ split m) := by
  refine (hψ.image (join m).continuous).of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  exact ⟨split m x, tsupport_comp_subset_preimage ψ (split m).continuous hx, join_split x⟩

private theorem equal_of_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u v : SobolevSpace Ω p}
    (h : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem pairing_apply_smooth {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {Q : Problem} {γ : SignedMeasure ↥(Q.carrier Ω)}
    {L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ} (hL : IsEnergyPairing Q Ω hΩb hΩL p γ L)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Q.IsSmoothTest Ω φ) (w : Q.testSubmodule Ω p)
    (hw : (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    L w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•γ := by
  obtain ⟨v, hv, _, hLv⟩ := hL φ hφ
  have : w = v := Subtype.ext (equal_of_value (hw.trans hv.symm))
  exact this ▸ hLv

private theorem weak_first_on_box {m : ℕ} {Ω : TopologicalSpace.Opens (Ambient m)}
    {p : ℝ} (v : SobolevSpace Ω p)
    (a b : ℝ) (l h : Cross m)
    (hbox : split m ⁻¹' (Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i))) ⊆ Ω)
    (u g : Lp ℝ 1 ((volume.restrict (Ioo a b)).prod
      (volume.restrict (univ.pi fun i => Ioo (l i) (h i)))))
    (hu : u =ᵐ[(volume.restrict (Ioo a b)).prod
      (volume.restrict (univ.pi fun i => Ioo (l i) (h i)))] fun z => v.value (join m z))
    (hg : g =ᵐ[(volume.restrict (Ioo a b)).prod
      (volume.restrict (univ.pi fun i => Ioo (l i) (h i)))]
      fun z => WithLp.ofLp (v.grad (join m z)) (0 : Fin (m + 1))) :
    HasWeakFirstPartialOnBox a b l h u g := by
  let B := univ.pi (fun i => Ioo (l i) (h i))
  have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  let D := split m ⁻¹' (Ioo a b ×ˢ B)
  have hmp := box_measurePreserving a b B hB.measurableSet
  intro ψ hψ hψc hψs
  let θ := ψ ∘ split m
  have hθ : ContDiff ℝ ∞ θ := hψ.comp (split m).contDiff
  have hθD : tsupport θ ⊆ D :=
    (tsupport_comp_subset_preimage ψ (split m).continuous).trans (preimage_mono hψs)
  have hθc : HasCompactSupport θ := compact_comp_split hψc
  have hθ' (x : Ambient m) :
      fderiv ℝ θ x (Pi.single 0 1) = fderiv ℝ ψ (split m x) (1, 0) := by
    rw [fderiv_comp x (hψ.differentiable (by simp) _)
      (split m).differentiableAt, (split m).fderiv, ContinuousLinearMap.comp_apply, split_first]
  let F : Ambient m → ℝ := fun x => v.value x * fderiv ℝ θ x (Pi.single 0 1)
  let G : Ambient m → ℝ := fun x => WithLp.ofLp (v.grad x) 0 * θ x
  have hF (x : Ambient m) (hx : x ∈ (Ω : Set (Ambient m)) \ D) : F x = 0 := by
    change v.value x * fderiv ℝ θ x (Pi.single 0 1) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx.2 (hθD hs)),
      zero_apply, mul_zero]
  have hG (x : Ambient m) (hx : x ∈ (Ω : Set (Ambient m)) \ D) : G x = 0 := by
    change WithLp.ofLp (v.grad x) 0 * θ x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx.2 (hθD hs)), mul_zero]
  have hEq : ∫ x in D, F x = -∫ x in D, G x := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hbox hF,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hbox hG]
    exact (v.property 0 θ hθ hθc (hθD.trans hbox)).2.2
  calc
    _ = ∫ z, F (join m z) ∂((volume.restrict (Ioo a b)).prod (volume.restrict B)) :=
      integral_congr_ae (by filter_upwards [hu] with z hz; rw [hz]; simp [F, hθ', split_join])
    _ = ∫ x in D, F x := hmp.integral_comp (join_measurableEmbedding m) F
    _ = -∫ x in D, G x := hEq
    _ = -∫ z, G (join m z) ∂((volume.restrict (Ioo a b)).prod (volume.restrict B)) :=
      congrArg Neg.neg (hmp.integral_comp (join_measurableEmbedding m) G).symm
    _ = _ := congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [hg] with z hz
      rw [hz]
      simp [G, θ, Function.comp_apply, split_join]))

private theorem tendsto_L1_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} {ν' : Measure X}
    {e : Y → X} (he : MeasurePreserving e ν ν') (hν' : ν' ≤ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {z : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ} (hz : Tendsto z atTop (𝓝 v))
    {w : ℕ → Y → ℝ} (hw : ∀ j, w j =ᵐ[ν] ⇑(z j) ∘ e)
    {u : Lp ℝ 1 ν} (hu : u =ᵐ[ν] ⇑v ∘ e) :
    Tendsto (fun j => eLpNorm (fun x => w j x - u x) 1 ν) atTop (𝓝 0) := by
  let C := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hpow : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    by_cases hp : p = (⊤ : ℝ≥0∞)
    · simp [hp]
    · have hp' : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (show 1 ≤ p from Fact.out)
      simpa using (inv_le_one_of_one_le₀ hp')
  have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ _)
  have hlim := ENNReal.Tendsto.mul_const ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' z v).1 hz) (Or.inr hC)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun j => ?_)
  change eLpNorm (w j - ⇑u) 1 ν ≤ _
  rw [eLpNorm_congr_ae ((hw j).sub hu)]
  change eLpNorm ((⇑(z j) - ⇑v) ∘ e) 1 ν ≤ _
  have hm := (Lp.aestronglyMeasurable (z j)).sub (Lp.aestronglyMeasurable v)
  rw [eLpNorm_comp_measurePreserving (hm.mono_measure hν') he]
  exact (eLpNorm_mono_measure _ hν').trans
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out hm)

private theorem integrate_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ φ : X → ℝ} {C : ℝ} (hψ : Measurable ψ) (hφ : Measurable φ)
    (hi : Integrable ψ μ) (hc : ∀ x, ‖φ x‖ ≤ C) :
    ∫ᵛ x, φ x ∂<•μ.withDensityᵥ ψ = ∫ x, ψ x * φ x ∂μ := by
  let dPos := fun x => ENNReal.ofReal (ψ x)
  let dNeg := fun x => ENNReal.ofReal (-ψ x)
  let μPos := μ.withDensity dPos
  let μNeg := μ.withDensity dNeg
  have : IsFiniteMeasure μPos := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure μNeg := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hPos : Measurable dPos := hψ.ennreal_ofReal
  have hNeg : Measurable dNeg := hψ.neg.ennreal_ofReal
  have iPos : Integrable φ μPos := Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hc)
  have iNeg : Integrable φ μNeg := Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hc)
  have bPos := integrable_withDensity_iff_integrable_smul' hPos
    (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) |>.1 iPos
  have bNeg := integrable_withDensity_iff_integrable_smul' hNeg
    (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) |>.1 iNeg
  have hEq : μ.withDensityᵥ ψ = μPos.toSignedMeasure - μNeg.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi
  rw [hEq, VectorMeasure.integral_sub_vectorMeasure
    (by simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using iPos)
    (by simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using iNeg),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul hPos (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hNeg (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_sub bPos bNeg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [dPos, dNeg, smul_eq_mul]
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  congr 1
  by_cases hx : 0 ≤ ψ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hn := le_of_lt (lt_of_not_ge hx)
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]

private theorem smooth_slice_integral {m : ℕ} (Q : Problem)
    (Ω : TopologicalSpace.Opens (Ambient m))
    (hΩb : Bornology.IsBounded (Ω : Set (Ambient m))) {B : Set (Cross m)}
    (t : ℝ) (hBΩ : ∀ y ∈ B, Fin.cons t y ∈ Ω)
    {ψ φ : Ambient m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set (Ambient m))) (hφ : Continuous φ)
    (hψB : ∀ y ∉ B, ψ (Fin.cons t y) = 0) :
    ∫ᵛ x, φ (x : Ambient m) ∂<•sliceMeasure Q Ω t ψ hψ hψc hψΩ =
      ∫ y in B, ψ (Fin.cons t y) * φ (Fin.cons t y) := by
  let e : Cross m → Ambient m := fun y => Fin.cons t y
  let A := e ⁻¹' (Ω : Set (Ambient m))
  set μ : Measure (Ambient m) := (Measure.hausdorffMeasure ((↑(m + 1) : ℝ) - 1)).restrict
    ((Ω : Set (Ambient m)) ∩ {x | x 0 = t}) with hμ_def
  let ν := μ.comap (Subtype.val : Q.carrier Ω → Ambient m)
  have he : IsClosedEmbedding e := (A20_isometry_cons m t).isClosedEmbedding
  have hC : MeasurableSet (Q.carrier Ω) := by
    cases Q
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hΩC : (Ω : Set (Ambient m)) ⊆ Q.carrier Ω := by
    cases Q
    · exact subset_rfl
    · exact subset_closure
  have hCΩ : Q.carrier Ω ⊆ closure (Ω : Set (Ambient m)) := by
    cases Q
    · exact subset_closure
    · exact subset_rfl
  have hμC : μ.restrict (Q.carrier Ω) = μ := by
    rw [hμ_def, Measure.restrict_restrict hC, inter_eq_right.mpr (inter_subset_left.trans hΩC)]
  have hμ : μ = Measure.map e (volume.restrict A) := by
    have hd : ((↑(m + 1) : ℝ) - 1) = m := by push_cast; ring
    ext E hE
    rw [hμ_def, hd, Measure.restrict_apply hE, ← inter_assoc, A20_hausdorff_inter_hyperplane m t,
      Measure.map_apply he.continuous.measurable hE, Measure.restrict_apply
        (he.continuous.measurable hE), preimage_inter]
  have hψi : Integrable (fun x : Q.carrier Ω => ψ x) ν := by
    let K := e ⁻¹' tsupport ψ
    have hK : IsCompact K := he.isCompact_preimage hψc
    have hi : Integrable (ψ ∘ e) volume := by
      refine (integrableOn_iff_integrable_of_support_subset (s := K) (fun y hy => ?_)).1
        ((hψ.continuous.comp he.continuous).continuousOn.integrableOn_compact hK)
      exact subset_closure hy
    have hψμ : Integrable ψ μ := hμ ▸ he.measurableEmbedding.integrable_map_iff.2 hi.restrict
    exact (integrableOn_iff_comap_subtypeVal hC).1 hψμ.integrableOn
  obtain ⟨C, hbound⟩ := hΩb.isCompact_closure.bddAbove_image hφ.norm.continuousOn
  change (∫ᵛ x : Q.carrier Ω, φ x ∂<•ν.withDensityᵥ (fun x : Q.carrier Ω => ψ x)) = _
  rw [integrate_weight (ψ := fun x : Q.carrier Ω => ψ x) (φ := fun x : Q.carrier Ω => φ x)
        (hψ.continuous.measurable.comp measurable_subtypeVal)
        (hφ.measurable.comp measurable_subtypeVal) hψi
        (C := C) (fun x => hbound (mem_image_of_mem _ (hCΩ x.property))),
    show ν = μ.comap Subtype.val from rfl, integral_subtype_comap hC (fun x => ψ x * φ x), hμC, hμ,
    he.measurableEmbedding.integral_map]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (Ω.isOpen.measurableSet.preimage he.continuous.measurable)
    (show B ⊆ A from hBΩ) (fun y hy => by simp [e, hψB y hy.2])

private theorem smooth_test_sequence {n : ℕ} (Q : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (v : Q.testSubmodule Ω p) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → Q.testSubmodule Ω p),
      (∀ j, Q.IsSmoothTest Ω (φ j) ∧
        (z j : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j ∧
        (fun x => WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
      Tendsto z atTop (𝓝 v) := by
  have hd := ssol.smooth_test_density Ω hΩb hΩc hΩL p hp hpn
  cases Q
  · exact hd.1 v
  · exact hd.2 v

private theorem tested_pairing_limit {m : ℕ} (Q : Problem)
    (Ω : TopologicalSpace.Opens (Ambient m))
    (hΩb : Bornology.IsBounded (Ω : Set (Ambient m)))
    (hΩc : IsConnected (Ω : Set (Ambient m))) (hΩL : IsLipschitzDomain (Ω : Set (Ambient m)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (m + 1 : ℕ))
    (v : Q.testSubmodule Ω p) (a b : ℝ) (hab : a < b) (l h : Cross m) (hlh : ∀ i, l i < h i)
    (hbox : split m ⁻¹' (Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i))) ⊆ Ω) :
    let B := univ.pi (fun i => Ioo (l i) (h i))
    let νB : Measure (Cross m) := volume.restrict B
    ∃ U : C(Icc a b, Lp ℝ 1 νB),
      (∀ᵐ r ∂volume.restrict (Ioo a b),
        ⇑(U (projIcc a b hab.le r)) =ᵐ[νB]
          fun y => (v : SobolevSpace Ω p).value (Fin.cons r y)) ∧
      ∀ (t : Ioo a b) (ψ : ℝ × Cross m → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
        (hψs : tsupport ψ ⊆ Ioo a b ×ˢ B),
        let θ := ψ ∘ split m
        let γ := sliceMeasure Q Ω t θ (hψ.comp (split m).contDiff) (compact_comp_split hψc)
          ((tsupport_comp_subset_preimage ψ (split m).continuous).trans
            ((preimage_mono hψs).trans hbox))
        ∀ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing Q Ω hΩb hΩL p γ L →
          L v = ∫ y, ψ (t.val, y) * U ⟨t.val, Ioo_subset_Icc_self t.property⟩ y ∂νB := by
  let B := univ.pi (fun i => Ioo (l i) (h i))
  have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  let νB : Measure (Cross m) := volume.restrict B
  let ν := (volume.restrict (Ioo a b)).prod νB
  let μ : Measure (Ambient m) := volume.restrict (Ω : Set (Ambient m))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let D := split m ⁻¹' (Ioo a b ×ˢ B)
  have he : MeasurePreserving (join m) ν (volume.restrict D) :=
    box_measurePreserving a b B hB.measurableSet
  have hDΩ : volume.restrict D ≤ μ := Measure.restrict_mono hbox le_rfl
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩
  let V := (v : SobolevSpace Ω p)
  let π := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))
  let G := fun x => WithLp.ofLp (V.grad x) (0 : Fin (m + 1))
  have hmem {f : Ambient m → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
      MemLp (f ∘ join m) 1 ν :=
    ((hf.mono_exponent (ENNReal.one_le_ofReal.2 Fact.out)).mono_measure
        hDΩ).comp_measurePreserving he
  have hG : MemLp G (ENNReal.ofReal p) μ := π.comp_memLp' (Lp.memLp V.grad)
  let u := (hmem (Lp.memLp V.value)).toLp _
  let g := (hmem hG).toLp _
  have hu : u =ᵐ[ν] ⇑V.value ∘ join m := MemLp.coeFn_toLp _
  have hg : g =ᵐ[ν] G ∘ join m := MemLp.coeFn_toLp _
  have hd := weak_first_on_box V a b l h hbox u g hu hg
  obtain ⟨U, hU, _, _, _, _⟩ := exists_unique_continuous_slice a b hab l h hlh u g hd
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hU, Measure.ae_ae_eq_curry_of_prod hu] with r hr1 hr2
    exact hr1.trans hr2
  obtain ⟨φ, z, hφ, hz⟩ := smooth_test_sequence Q Ω hΩb hΩc hΩL p hp hpn v
  have hφs (j : ℕ) : ContDiff ℝ ∞ (φ j) := by
    have hh := (hφ j).1
    cases Q
    · exact hh.1
    · exact hh
  let w : ℕ → ℝ × Cross m → ℝ := fun j => φ j ∘ join m
  have hw (j : ℕ) : ContDiff ℝ 1 (w j) :=
    ((hφs j).comp (join m).contDiff).of_le (by simp)
  have hz' : Tendsto (fun j => (z j : SobolevSpace Ω p)) atTop (𝓝 V) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hz
  have hzv := (continuous_sobolev_value.continuousAt.tendsto.comp hz')
  have hzG := ((π.compLpL (p := ENNReal.ofReal p) (μ := μ)).continuous.continuousAt.tendsto.comp
    (continuous_sobolev_grad.continuousAt.tendsto.comp hz'))
  have huv := tendsto_L1_comp he hDΩ hzv
    (fun j => he.quasiMeasurePreserving.ae_eq_comp ((hφ j).2.1.filter_mono (ae_mono hDΩ)).symm) hu
  have hg' : g =ᵐ[ν] ⇑(π.compLp V.grad) ∘ join m :=
    hg.trans (he.quasiMeasurePreserving.ae_eq_comp
      ((π.coeFn_compLp' V.grad).filter_mono (ae_mono hDΩ)).symm)
  have hderiv (j : ℕ) (x : ℝ × Cross m) :
      fderiv ℝ (w j) x (1, 0) = fderiv ℝ (φ j) (join m x) (Pi.single 0 1) := by
    rw [fderiv_comp x ((hφs j).differentiable (by simp) _)
      (join m).differentiableAt, (join m).fderiv, ContinuousLinearMap.comp_apply, join_first]
  have hgv := tendsto_L1_comp he hDΩ hzG (w := fun j x => fderiv ℝ (w j) x (1, 0))
    (fun j => by
      have hEq : (fun x => fderiv ℝ (φ j) x (Pi.single 0 1)) =ᵐ[μ]
          ⇑(π.compLp (z j : SobolevSpace Ω p).grad) := by
        filter_upwards [(hφ j).2.2, π.coeFn_compLp' (z j : SobolevSpace Ω p).grad]
          with x hx hx'
        exact (congrFun hx 0).symm.trans hx'.symm
      filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (hEq.filter_mono (ae_mono hDΩ))] with
          x hx
      exact (hderiv j x).trans hx) hg'
  intro t ψ hψ hψc hψs θ γ L hL
  have hlim := tendsto_smooth_tested_slices a b hab l h hlh u g hd U hU ψ hψ hψc hψs w
    hw huv hgv ⟨t.val, Ioo_subset_Icc_self t.property⟩
  have hEq (j : ℕ) : L (z j) = ∫ y, ψ (t.val, y) * w j (t.val, y) ∂νB := by
    rw [pairing_apply_smooth hL (hφ j).1 _ (hφ j).2.1]
    have ht (y : Cross m) : split m (Fin.cons t.val y) = (t.val, y) :=
      (congrArg (split m) (join_eq (t.val, y)).symm).trans (split_join _)
    have hBΩ (y : Cross m) (hy : y ∈ B) : Fin.cons t.val y ∈ Ω :=
      hbox (by
        change split m (Fin.cons t.val y) ∈ Ioo a b ×ˢ B
        rw [ht]
        exact ⟨t.property, hy⟩)
    have hψB (y : Cross m) (hy : y ∉ B) : θ (Fin.cons t.val y) = 0 := by
      change ψ (split m (Fin.cons t.val y)) = 0
      rw [ht]
      exact image_eq_zero_of_notMem_tsupport (fun hs => hy (hψs hs).2)
    rw [show γ = sliceMeasure Q Ω t.val θ (hψ.comp (split m).contDiff) (compact_comp_split hψc)
      ((tsupport_comp_subset_preimage ψ (split m).continuous).trans
        ((preimage_mono hψs).trans hbox)) from rfl,
      smooth_slice_integral Q Ω hΩb t.val hBΩ _ _ _ (hφs j).continuous hψB]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [θ, w, Function.comp_apply, ht, join_eq])
  exact tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hz)
    (hlim.congr fun j => (hEq j).symm)

private theorem slice_vanishes_of_tests {m : ℕ} (a b : ℝ) (l h : Cross m)
    (t : Ioo a b)
    (f : Lp ℝ 1 (volume.restrict (univ.pi fun i => Ioo (l i) (h i))))
    (hzero : ∀ ψ : ℝ × Cross m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i)) →
      ∫ y in univ.pi (fun i => Ioo (l i) (h i)), ψ (t.val, y) * f y = 0) : f = 0 := by
  let B := univ.pi (fun i => Ioo (l i) (h i))
  have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo t.val t.property
  let η : ContDiffBump t.val := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hη : η t.val = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
  have hηs : tsupport η ⊆ Ioo a b := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [η]; linarith)).trans hball
  have hint : IntegrableOn (⇑f) B volume := L1.integrable_coeFn f
  have hz := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrableOn
    (fun ζ hζ hζc hζs => by
      let ψ : ℝ × Cross m → ℝ := fun z => η z.1 * ζ z.2
      have hψs : tsupport ψ ⊆ tsupport η ×ˢ tsupport ζ := by
        refine closure_minimal (fun z hz => ⟨?_, ?_⟩)
          ((isClosed_tsupport _).prod (isClosed_tsupport _))
        · exact subset_closure (fun he => hz (by simp [ψ, he]))
        · exact subset_closure (fun he => hz (by simp [ψ, he]))
      have he := hzero ψ ((η.contDiff.comp contDiff_fst).mul (hζ.comp contDiff_snd))
        ((η.hasCompactSupport.prod hζc).of_isClosed_subset (isClosed_tsupport ψ) hψs)
        (hψs.trans (prod_mono hηs hζs))
      have he' : ∫ y in B, ζ y • f y = 0 := by
        simpa only [ψ, hη, one_mul, smul_eq_mul] using he
      rw [← he']
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hζs hs)), zero_smul])).symm)
  have hz' : ⇑f =ᵐ[volume.restrict B] (0 : Cross m → ℝ) :=
    (ae_restrict_iff' hB.measurableSet).2 hz
  exact Lp.ext (hz'.trans (Lp.coeFn_zero _ _ _).symm)

private theorem vanishes_on_box {m : ℕ} (Q : Problem)
    (Ω : TopologicalSpace.Opens (Ambient m))
    (hΩb : Bornology.IsBounded (Ω : Set (Ambient m)))
    (hΩc : IsConnected (Ω : Set (Ambient m))) (hΩL : IsLipschitzDomain (Ω : Set (Ambient m)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (m + 1 : ℕ))
    (T : Set ℝ) (hTd : Dense T) (v : Q.testSubmodule Ω p)
    (hv : ∀ t ∈ T, ∀ ψ : Ambient m → ℝ, ∀ (hψ : ContDiff ℝ ∞ ψ)
      (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ (Ω : Set (Ambient m))),
      ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Q Ω hΩb hΩL p (sliceMeasure Q Ω t ψ hψ hψc hψΩ) L ∧ L v = 0)
    (a b : ℝ) (hab : a < b) (l h : Cross m) (hlh : ∀ i, l i < h i)
    (hbox : split m ⁻¹' (Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i))) ⊆ Ω) :
    let B := univ.pi (fun i => Ioo (l i) (h i))
    (∃ U : C(Icc a b, Lp ℝ 1 (volume.restrict B)),
      (∀ᵐ r ∂volume.restrict (Ioo a b),
        ⇑(U (projIcc a b hab.le r)) =ᵐ[volume.restrict B]
          fun y => (v : SobolevSpace Ω p).value (Fin.cons r y)) ∧
      ∀ t : Ioo a b, U ⟨t.val, Ioo_subset_Icc_self t.property⟩ = 0) ∧
    ((v : SobolevSpace Ω p).value =ᵐ[volume.restrict (split m ⁻¹' (Ioo a b ×ˢ B))] 0) := by
  let B := univ.pi (fun i => Ioo (l i) (h i))
  have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  obtain ⟨U, hU, hPair⟩ := tested_pairing_limit Q Ω hΩb hΩc hΩL p hp hpn v a b hab l h hlh hbox
  have hzero (t : Ioo a b) (ht : t.val ∈ T) : U ⟨t.val, Ioo_subset_Icc_self t.property⟩ = 0 := by
    refine slice_vanishes_of_tests a b l h t _ (fun ψ hψ hψc hψs => ?_)
    obtain ⟨L, hL, hLv⟩ := hv t.val ht (ψ ∘ split m) (hψ.comp (split m).contDiff)
      (compact_comp_split hψc)
      ((tsupport_comp_subset_preimage ψ (split m).continuous).trans
        ((preimage_mono hψs).trans hbox))
    exact (hPair t ψ hψ hψc hψs L hL).symm.trans hLv
  have hAll (t : Ioo a b) : U ⟨t.val, Ioo_subset_Icc_self t.property⟩ = 0 := by
    by_contra ht
    let W := {s : Icc a b | U s ≠ 0}
    have hW : IsOpen W := isOpen_ne_fun U.continuous continuous_const
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
    have htO : t.val ∈ O := by
      have hm : (⟨t.val, Ioo_subset_Icc_self t.property⟩ : Icc a b) ∈ W := ht
      rwa [← hOW] at hm
    obtain ⟨s, hsT, hsO, hsI⟩ := hTd.exists_mem_open (hO.inter isOpen_Ioo)
      ⟨t.val, htO, t.property⟩
    have hn : (⟨s, Ioo_subset_Icc_self hsI⟩ : Icc a b) ∈ W := by
      rw [← hOW]
      exact hsO
    exact hn (hzero ⟨s, hsI⟩ hsT)
  refine ⟨⟨U, hU, hAll⟩, ?_⟩
  have hr : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ᵐ y ∂volume.restrict B,
      (v : SobolevSpace Ω p).value (Fin.cons r y) = 0 := by
    filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with r hr hri
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hri), hAll ⟨r, hri⟩] at hr
    filter_upwards [hr, Lp.coeFn_zero ℝ 1 (volume.restrict B)] with y hy hy0
    exact hy.symm.trans hy0
  have hm := box_measurePreserving a b B hB.measurableSet
  rw [← hm.map_eq]
  refine (join_measurableEmbedding m).ae_map_iff.2
    ((Measure.ae_prod_iff_ae_ae ?_).2 hr)
  exact measurableSet_eq_fun
    ((Lp.stronglyMeasurable (v : SobolevSpace Ω p).value).measurable.comp
      (join m).continuous.measurable) measurable_const

private theorem ae_zero_of_boxes {m : ℕ} (Ω : TopologicalSpace.Opens (Ambient m))
    (v : Ambient m → ℝ)
    (hzero : ∀ a b : ℝ, a < b → ∀ l h : Cross m, (∀ i, l i < h i) →
      let D := split m ⁻¹' (Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i)))
      D ⊆ Ω → v =ᵐ[volume.restrict D] 0) :
    v =ᵐ[volume.restrict (Ω : Set (Ambient m))] 0 := by
  choose r hr hrΩ using fun x : Ω => Metric.isOpen_iff.1 Ω.isOpen x.val x.property
  obtain ⟨J, hJ, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball)
  have hΩ : (Ω : Set (Ambient m)) = ⋃ x ∈ J, Metric.ball x.val (r x) := by
    rw [hcover]
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hrΩ)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  rw [hΩ]
  apply (ae_restrict_biUnion_iff _ hJ _).2
  intro x _
  let a := x.val 0 - r x
  let b := x.val 0 + r x
  let l : Cross m := fun i => x.val i.succ - r x
  let h : Cross m := fun i => x.val i.succ + r x
  have heq : Metric.ball x.val (r x) =
      split m ⁻¹' (Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i))) := by
    ext y
    simp only [Metric.mem_ball, dist_pi_lt_iff (hr x), Real.dist_eq, abs_lt,
      mem_preimage, split_eq, mem_prod, mem_Ioo, mem_univ_pi, a, b, l, h, Fin.tail]
    constructor
    · intro hy
      exact ⟨⟨by linarith [(hy 0).1], by linarith [(hy 0).2]⟩,
        fun i => ⟨by linarith [(hy i.succ).1], by linarith [(hy i.succ).2]⟩⟩
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · exact ⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩
  rw [heq]
  exact hzero a b (by dsimp [a, b]; linarith [hr x]) l h
    (fun i => by dsimp [l, h]; linarith [hr x]) (heq ▸ hrΩ x)

private noncomputable def pairingSubmodule {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {Q : Problem} (S : Submodule ℝ (SignedMeasure ↥(Q.carrier Ω)))
    (hzero : ∃ L, IsEnergyPairing Q Ω hΩb hΩL p 0 L) :
    Submodule ℝ (↥(Q.testSubmodule Ω p) →L[ℝ] ℝ) where
  carrier := {L | ∃ γ ∈ S, IsEnergyPairing Q Ω hΩb hΩL p γ L}
  zero_mem' := by
    obtain ⟨L, hL⟩ := hzero
    refine ⟨0, S.zero_mem, ?_⟩
    intro φ hφ
    obtain ⟨w, hw, hi, _⟩ := hL φ hφ
    exact ⟨w, hw, hi, by simp⟩
  add_mem' := by
    rintro L M ⟨γ, hγ, hL⟩ ⟨δ, hδ, hM⟩
    refine ⟨γ + δ, S.add_mem hγ hδ, ?_⟩
    intro φ hφ
    obtain ⟨w, hw, hiγ, hLw⟩ := hL φ hφ
    obtain ⟨u, hu, hiδ, hMu⟩ := hM φ hφ
    have hu' : u = w := Subtype.ext (equal_of_value (hu.trans hw.symm))
    subst u
    refine ⟨w, hw, hiγ.add_vectorMeasure hiδ, ?_⟩
    rw [add_apply, hLw, hMu, VectorMeasure.integral_add_vectorMeasure hiγ hiδ]
  smul_mem' := by
    rintro c L ⟨γ, hγ, hL⟩
    refine ⟨c • γ, S.smul_mem c hγ, ?_⟩
    intro φ hφ
    obtain ⟨w, hw, hi, hLw⟩ := hL φ hφ
    refine ⟨w, hw, hi.smul_vectorMeasure c, ?_⟩
    rw [smul_apply, hLw, VectorMeasure.integral_smul_vectorMeasure]

private theorem norm_dense_of_annihilator {n : ℕ} (Q : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Submodule ℝ (SignedMeasure ↥(Q.carrier Ω)))
    (hzero : ∃ L, IsEnergyPairing Q Ω hΩb hΩL p 0 L)
    (hann : ∀ v : Q.testSubmodule Ω p,
      (∀ γ ∈ S, ∀ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Q Ω hΩb hΩL p γ L → L v = 0) → v = 0) :
    ∀ (ℒ : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
      ∃ γ ∈ S, ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Q Ω hΩb hΩL p γ L ∧ ‖L - ℒ‖ < ε := by
  have hclosed : IsClosed (Q.testSubmodule Ω p : Set (SobolevSpace Ω p)) := by
    cases Q
    · exact Submodule.isClosed_topologicalClosure _
    · exact isClosed_univ
  have : CompleteSpace ↥(Q.testSubmodule Ω p) := IsClosed.completeSpace_coe
  have hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥(Q.testSubmodule Ω p)) :=
    reflexive_of_isClosed_submodule (reflexive_w1p Ω p hp) _ hclosed
  let D := pairingSubmodule (hΩb := hΩb) (hΩL := hΩL) S hzero
  have hDense : Dense (D : Set (StrongDual ℝ ↥(Q.testSubmodule Ω p))) := by
    refine (@dense_dual_submodule_iff_annihilator ↥(Q.testSubmodule Ω p)
      (Q.testSubmodule Ω p).normedAddCommGroup (Q.testSubmodule Ω p).normedSpace
      hV D).2 ?_
    intro v hv
    exact hann v fun γ hγ L hL => hv ⟨L, γ, hγ, hL⟩
  intro ℒ ε hε
  obtain ⟨L, hLball, hLD⟩ := (Metric.dense_iff.1 hDense) ℒ ε hε
  obtain ⟨γ, hγ, hp'⟩ := hLD
  have hdist : dist L ℒ < ε := hLball
  exact ⟨γ, hγ, L, hp', dist_eq_norm L ℒ ▸ hdist⟩

/-- `lem:slices#density`. An element annihilating the slice span has
vanishing continuous slices on every interior box and is zero. The slice span, acting by its
energy pairings, is norm dense in the Dirichlet and Neumann duals. -/
theorem lem_slices.density {m : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (m + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (m + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (m + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (m + 1 : ℕ))
    (ϑ₀ : Measure ↥(P.carrier Ω)) (T : Set ℝ) (hTd : Dense T)
    (hT : ∀ t ∈ T, ϑ₀ {x | (x : Fin (m + 1) → ℝ) 0 = t} = 0) :
    ∀ Q : Problem,
      let S := Submodule.span ℝ {γ : SignedMeasure ↥(Q.carrier Ω) | ∃ t ∈ T,
        ∃ (φ₀ : (Fin (m + 1) → ℝ) → ℝ) (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
          (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin (m + 1) → ℝ))),
          γ = sliceMeasure Q Ω t φ₀ hφ₀ hφ₀c hφ₀Ω}
      (∀ v : Q.testSubmodule Ω p,
        (∀ γ ∈ S, ∀ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
          IsEnergyPairing Q Ω hΩb hΩL p γ L → L v = 0) →
        (∀ a b : ℝ, ∀ hab : a < b, ∀ l h : Fin m → ℝ, (∀ i, l i < h i) →
          (∀ r ∈ Icc a b, ∀ y : Fin m → ℝ, (∀ i, y i ∈ Icc (l i) (h i)) → Fin.cons r y ∈ Ω) →
          let B := univ.pi (fun i => Ioo (l i) (h i))
          ∃ U : C(Icc a b, Lp ℝ 1 (volume.restrict B)),
            (∀ᵐ r ∂volume.restrict (Ioo a b),
              ⇑(U (projIcc a b hab.le r)) =ᵐ[volume.restrict B]
                fun y => (v : SobolevSpace Ω p).value (Fin.cons r y)) ∧
            ∀ t : Ioo a b, U ⟨t.val, Ioo_subset_Icc_self t.property⟩ = 0) ∧ v = 0) ∧
      ∀ (ℒ : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
        ∃ γ ∈ S, ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
          IsEnergyPairing Q Ω hΩb hΩL p γ L ∧ ‖L - ℒ‖ < ε := by
  intro Q S
  have hE := (lem_slices.energy P Ω hΩb hΩc hΩL p hp hpn ϑ₀ T hTd hT).1 Q
  have hpair (γ : SignedMeasure ↥(Q.carrier Ω)) (hγ : γ ∈ S) :
      ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing Q Ω hΩb hΩL p γ L :=
    (existsUnique_energyPairing Q Ω hΩb hΩc hΩL p hp hpn γ (hE γ hγ)).exists
  have hann :
    ∀ v : Q.testSubmodule Ω p,
      (∀ γ ∈ S, ∀ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Q Ω hΩb hΩL p γ L → L v = 0) →
      (∀ a b : ℝ, ∀ hab : a < b, ∀ l h : Fin m → ℝ, (∀ i, l i < h i) →
        (∀ r ∈ Icc a b, ∀ y : Fin m → ℝ, (∀ i, y i ∈ Icc (l i) (h i)) → Fin.cons r y ∈ Ω) →
        let B := univ.pi (fun i => Ioo (l i) (h i))
        ∃ U : C(Icc a b, Lp ℝ 1 (volume.restrict B)),
          (∀ᵐ r ∂volume.restrict (Ioo a b),
            ⇑(U (projIcc a b hab.le r)) =ᵐ[volume.restrict B]
              fun y => (v : SobolevSpace Ω p).value (Fin.cons r y)) ∧
          ∀ t : Ioo a b, U ⟨t.val, Ioo_subset_Icc_self t.property⟩ = 0) ∧ v = 0 := by
    intro v hv
    have hvGen (t : ℝ) (ht : t ∈ T) (φ : Ambient m → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ (Ω : Set (Ambient m))) :
        ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
          IsEnergyPairing Q Ω hΩb hΩL p (sliceMeasure Q Ω t φ hφ hφc hφΩ) L ∧ L v = 0 := by
      have hγ : sliceMeasure Q Ω t φ hφ hφc hφΩ ∈ S :=
        Submodule.subset_span ⟨t, ht, φ, hφ, hφc, hφΩ, rfl⟩
      obtain ⟨L, hL⟩ := hpair _ hγ
      exact ⟨L, hL, hv _ hγ L hL⟩
    have hbox := vanishes_on_box Q Ω hΩb hΩc hΩL p hp hpn T hTd v hvGen
    refine ⟨?_, ?_⟩
    · intro a b hab l h hlh hc
      refine (hbox a b hab l h hlh (fun x hx => ?_)).1
      have hm : split m x ∈ Ioo a b ×ˢ univ.pi (fun i => Ioo (l i) (h i)) := hx
      rw [← join_split x, join_eq]
      exact hc _ (Ioo_subset_Icc_self hm.1) _ fun i =>
        Ioo_subset_Icc_self (mem_univ_pi.1 hm.2 i)
    · have hzero := ae_zero_of_boxes Ω (v : SobolevSpace Ω p).value
        (fun a b hab l h hlh hD => (hbox a b hab l h hlh hD).2)
      apply Subtype.ext
      exact equal_of_value (hzero.trans (Lp.coeFn_zero _ _ _).symm)
  exact ⟨hann, norm_dense_of_annihilator Q Ω hΩb hΩL p (by linarith) S (hpair 0 S.zero_mem)
    (fun v hv => (hann v hv).2)⟩

end PLaplace.Paper

end

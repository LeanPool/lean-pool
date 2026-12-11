/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FiniteActionProduct
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentGram
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import Mathlib.Analysis.Convex.Measure
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed Cell Gram Grade -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the fixed-cell Gram grade. -/
local instance gramGradeHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The exact closed exterior adding the angular boundary does not change
the restricted Haar measure used by the physical finite Gram matrix. -/
theorem fixedCell_closed_exterior_restrict_eq {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hc : IsCompact H) (hcv : Convex ℝ H)
    (inside : H ⊆ centralSpatialCell hh) :
    let U := fixedCellAngularWindow hh H
    (volume : Measure (UnitAddTorus (Fin d))).restrict (interior U)ᶜ = volume.restrict Uᶜ := by
  classical
  dsimp only
  let U := fixedCellAngularWindow hh H
  let Q := quotientAtPhysical (d := d) hh
  let μ : Measure (UnitAddTorus (Fin d)) := volume
  have qmap : IsOpenQuotientMap (@unitQuotient d) := by
    change IsOpenQuotientMap (Pi.map (fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)))
    exact IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  have oQ : IsOpenMap Q := by
    change IsOpenMap (unitQuotient ∘ (fun x : PhysicalSpace d => (h • x).ofLp))
    exact qmap.isOpenMap.comp ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenMap.comp
      (isOpenMap_smul₀ hh.ne'))
  have Uimg : U = Q '' H := fixedCellAngularWindow_eq_image hh H inside
  have nullImg : μ (Q '' frontier H) = 0 := by
    have fInside : frontier H ⊆ centralSpatialCell hh :=
      frontier_subset_closure.trans (by rwa [hc.isClosed.closure_eq])
    rw [← show fixedCellAngularWindow hh (frontier H) = Q '' frontier H from
      fixedCellAngularWindow_eq_image hh (frontier H) fInside]
    change μ (centralRepresentative hh ⁻¹' frontier H) = 0
    rw [(centralRepresentative_preserves (d := d) hh).measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet]
    rw [smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet,
      measure_mono_null Set.inter_subset_left (hcv.addHaar_frontier volume)]
    simp
  have sub : U \ interior U ⊆ Q '' frontier H := by
    rintro z ⟨hz, hn⟩
    rw [Uimg] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, ⟨subset_closure hx, ?_⟩, rfl⟩
    intro xi
    exact hn (by rw [Uimg]; exact oQ.image_interior_subset H ⟨x, xi, rfl⟩)
  have aeOut : (interior U)ᶜ =ᵐ[μ] Uᶜ := by
    apply Filter.eventuallyEqSet_iff'.2
    have ev : (U \ interior U)ᶜ ∈ ae μ := compl_mem_ae_iff.mpr (measure_mono_null sub nullImg)
    filter_upwards [ev] with z hz
    apply propext
    exact ⟨fun hi hu => hz ⟨hu, hi⟩, fun hu hi => hu (interior_subset hi)⟩
  exact Measure.restrict_congr_set aeOut

private theorem fixedCell_exact_grade_enumeration {d n : ℕ} (F : Set (Fin d → ℝ))
    (hF : IsCompact F) :
    ∃ (K : Finset (LaurentModes d)) (e : Fin K.card ≃ K),
      (∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) ∧
      (∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j) := by
  classical
  obtain ⟨M, hM⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  have coord (x : Fin d → ℝ) (hx : x ∈ F) (i : Fin d) : |x i| ≤ M := by
    have h : ‖x‖ ≤ M := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hM hx
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans h
  let N := ⌈(n : ℝ) * M⌉₊
  let D : Finset (LaurentModes d) := Fintype.piFinset (fun _ => Finset.Icc (- (N : ℤ)) (N : ℤ))
  let K := D.filter (fun k => k ∈ fixedCellLaurentGrade F n)
  let LK := K.map toLex.toEmbedding
  let u : K ≃ LK := Finset.equivMap toLex.toEmbedding K
  let f := Fintype.orderIsoFinOfCardEq LK (by rw [Fintype.card_coe]; simp [LK] :
    Fintype.card LK = K.card)
  let e := f.toEquiv.trans u.symm
  refine ⟨K, e, ?_, ?_⟩
  · intro k
    change k ∈ D.filter _ ↔ _
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hk => ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hk⟩⟩
    have hs := fixedCell_monic_support_radius coord hk i
    have ha : |k i| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hs
    exact Finset.mem_Icc.mpr (abs_le.mp ha)
  · intro i j
    have hk (l : Fin K.card) : toLex (e l).val = (f l).val := by
      change (u (e l)).val = (f l).val
      exact congrArg Subtype.val (u.apply_symm_apply (f l))
    rw [hk, hk]
    exact f.le_iff_le

private def fixedCellGramSynthesis {d : ℕ} (U : Set (UnitAddTorus (Fin d))) :
    (LaurentModes d →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ) :=
  Finsupp.linearCombination ℂ (fixedCellExteriorMode U)

private theorem fixedCellGramSynthesis_energy {d : ℕ}
    (U : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) :
    ‖fixedCellGramSynthesis U p.coeff‖ ^ 2 = fixedCellExteriorEnergy Uᶜ p := by
  apply C182TriadOp.normSq_of_rep
  rw [fixedCellGramSynthesis]
  refine (Lp.coeFn_linearCombination p.coeff (fixedCellExteriorMode U)).trans ?_
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hd (k : LaurentModes d) :
      (p.coeff k • ⇑(fixedCellExteriorMode U k)) =ᵐ[volume.restrict Uᶜ]
        (fun z => p.coeff k * UnitAddTorus.mFourier k z) := by
    filter_upwards [fixedCellExteriorMode_ae U k] with z hz
    change p.coeff k * fixedCellExteriorMode U k z = _
    rw [hz]
  refine (eventuallyEq_sum fun k (_ : k ∈ p.coeff.support) => hd k).trans ?_
  apply Eventually.of_forall
  intro z
  rw [Finset.sum_apply]
  change (∑ k ∈ p.coeff.support, p.coeff k * UnitAddTorus.mFourier k z) = fixedCellLaurentAt z p
  rw [fixedCellLaurentAt_readback, Finsupp.sum]

-- Use the ordinary default heartbeat budget.
private theorem fixedCellGramSynthesis_monic_iff {d n : ℕ} (F : Set (Fin d → ℝ))
    (U : Set (UnitAddTorus (Fin d))) {K : Finset (LaurentModes d)} (e : Fin K.card ≃ K)
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    (he : ∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j)
    (j : Fin K.card)
    (v : Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict Uᶜ)) :
    (∃ p, fixedCellMonic F n (e j).val p ∧ fixedCellGramSynthesis U p.coeff = v) ↔
      ∃ w ∈ Submodule.span ℂ ((fun i => fixedCellExteriorMode U (e i).val) '' Iio j),
        v = fixedCellExteriorMode U (e j).val + w := by
  classical
  let k := (e j).val
  let T := fixedCellGramSynthesis U
  let V := fun i => fixedCellExteriorMode U (e i).val
  let W := Submodule.span ℂ (V '' Iio j)
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hk : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by simp [k, hp.1])
    let w := ∑ r ∈ p.coeff.support.erase k, p.coeff r • fixedCellExteriorMode U r
    have hw : w ∈ W := by
      refine Submodule.sum_mem _ (fun r hr => ?_)
      obtain ⟨hne, hr'⟩ := Finset.mem_erase.mp hr
      obtain ⟨grade, le⟩ := hp.2 r hr'
      let i := e.symm ⟨r, (hK r).2 grade⟩
      have ei : (e i).val = r := congrArg Subtype.val (e.apply_symm_apply ⟨r, (hK r).2 grade⟩)
      have ij : i ≤ j := (he i j).mp (by simpa only [ei, k] using le)
      have il : i < j := lt_of_le_of_ne ij (fun h => hne (by simpa only [h, k] using ei.symm))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, il, by simp only [V, ei]⟩)
    refine ⟨w, hw, ?_⟩
    change T p.coeff = fixedCellExteriorMode U k + w
    rw [add_comm]
    simpa only
      [T, fixedCellGramSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, w, k, hp.1,
        one_smul]
      using
      (p.coeff.support.sum_erase_add (fun r => p.coeff r • fixedCellExteriorMode U r) hk).symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, hae⟩ := (Finsupp.mem_span_image_iff_linearCombination (R := ℂ)).mp hw
    let f : Fin K.card ↪ LaurentModes d := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let q := a.embDomain f
    let c := Finsupp.single k (1 : ℂ) + q
    let p : LaurentCoeffs d := AddMonoidAlgebra.ofCoeff c
    have sup : (↑a.support : Set (Fin K.card)) ⊆ Iio j := (Finsupp.mem_supported ℂ a).mp ha
    have az : a j = 0 := (Finsupp.support_subset_iff.mp sup) j (lt_irrefl j)
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · change c k = 1
      simp only [c, Finsupp.add_apply, Finsupp.single_eq_same, q, show k = f j from rfl,
        Finsupp.embDomain_apply_self, az, add_zero]
    · intro r hr
      change r ∈ c.support at hr
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with hS|hQ
      · rw [Finsupp.support_single k one_ne_zero, Finset.mem_singleton] at hS
        subst r
        exact ⟨(hK k).1 (e j).property, le_rfl⟩
      · change r ∈ (a.embDomain f).support at hQ
        rw [Finsupp.support_embDomain, Finset.mem_map] at hQ
        obtain ⟨i, hi, rfl⟩ := hQ
        exact ⟨(hK _).1 (e i).property, (he i j).2 (le_of_lt (sup hi))⟩
    · change T (Finsupp.single k 1 + a.embDomain f) = fixedCellExteriorMode U k + w
      rw [map_add]
      change Finsupp.linearCombination ℂ (fixedCellExteriorMode U) (Finsupp.single k 1) +
        Finsupp.linearCombination ℂ (fixedCellExteriorMode U) (a.embDomain f) = _
      rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_embDomain]
      exact congrArg (fixedCellExteriorMode U k + ·) hae

-- Use the ordinary default heartbeat budget.
/-- The hard spatial action of the actual finite aperture map, using exactly
nF in additive lex order, equals the sum of the actual closed-E Haar
monic minima. Each stated minimum is attained on those same competitors. -/
theorem fixedCell_closed_exterior_gram_action {d n : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F)
    {L : ℝ} (hL : 0 < L) (H : Set (PhysicalSpace d)) (hH : IsCompact H) (hcv : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    let hh := inv_pos.mpr hL
    let U := fixedCellAngularWindow hh H
    let E := (interior U)ᶜ
    ∃ (K : Finset (LaurentModes d)) (e : Fin K.card ≃ K),
      (∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) ∧
      (∀ i j, toLex (e i).val ≤ toLex (e j).val ↔ i ≤ j) ∧
      (∀ j, ∃ p, fixedCellMonic F n (e j).val p ∧
        fixedCellExteriorEnergy E p = fixedCellL2OptimalSq F E n (e j).val) ∧
      IsEq10SpatialAction (eq10TorusInside hh K H inside) 0
        (-∑ j, Real.log (fixedCellL2OptimalSq F E n (e j).val)) := by
  classical
  dsimp only
  let hh := inv_pos.mpr hL
  let U := fixedCellAngularWindow hh H
  let E := (interior U)ᶜ
  obtain ⟨K, e, hK, he⟩ := fixedCell_exact_grade_enumeration (n := n) F hF
  obtain ⟨q, hq, hmin, _, hact, _⟩ := eq10_fixed_cell_hard_action_monic_product hd hL K e H
    hH.isClosed.measurableSet hSmall inside
  have rE : (volume : Measure (UnitAddTorus (Fin d))).restrict E = volume.restrict Uᶜ :=
    fixedCell_closed_exterior_restrict_eq hh H hH hcv inside
  have ident (p : LaurentCoeffs d) : fixedCellExteriorEnergy E p = ‖fixedCellGramSynthesis U
    p.coeff‖^2 := by
    change (∫ x, ‖fixedCellLaurentAt x p‖ ^ 2 ∂volume.restrict E) = _
    rw [rE]
    exact (fixedCellGramSynthesis_energy U p).symm
  have opt (j : Fin K.card) : ∃ p, fixedCellMonic F n (e j).val p ∧
      fixedCellExteriorEnergy E p = ‖q j‖^2 ∧
      fixedCellL2OptimalSq F E n (e j).val = ‖q j‖^2 := by
    obtain ⟨p, mp, rep⟩ := (fixedCellGramSynthesis_monic_iff F U e hK he j (q j)).2 (hq j)
    have val : fixedCellExteriorEnergy E p = ‖q j‖^2 := by rw [ident, rep]
    let S := fixedCellMonicEnergyValues F E n (e j).val
    have mem : ‖q j‖^2 ∈ S := ⟨p, mp, val⟩
    have low : ∀ x ∈ S, ‖q j‖^2 ≤ x := by
      rintro _ ⟨p', mp', rfl⟩
      obtain ⟨w, hw, rw'⟩ := (fixedCellGramSynthesis_monic_iff F U e hK he j _).1 ⟨p', mp', rfl⟩
      rw [ident, rw']
      exact hmin j w hw
    refine ⟨p, mp, val, ?_⟩
    exact le_antisymm (csInf_le ⟨_, low⟩ mem) (le_csInf ⟨_, mem⟩ low)
  choose p mp vpos veq using opt
  refine ⟨K, e, hK, he, fun j => ⟨p j, mp j, (vpos j).trans (veq j).symm⟩, ?_⟩
  change IsEq10SpatialAction (eq10TorusInside hh K H inside) 0
    (-∑ j, Real.log (fixedCellL2OptimalSq F E n (e j).val))
  rw [show (∑ j, Real.log (fixedCellL2OptimalSq F E n (e j).val)) = (∑ j, Real.log (‖q j‖^2))
    from Finset.sum_congr rfl (fun j _ => congrArg Real.log (veq j))]
  exact hact


/-- The finite, volume-times-grade normalized determinant-action error
when replacing the exact Haar minima by the printed monic sup logarithms.
The per-grade estimate is exactly the two final clauses of
`fixedCell_printed_t_norm_summary`. No lattice limit is asserted. -/
theorem fixedCell_finite_hard_average_error {d n : ℕ} (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    {K : Finset (LaurentModes d)} (e : Fin K.card ≃ K)
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    {a B : ℝ} (ha : a = -∑ j, Real.log (fixedCellL2OptimalSq F E n (e j).val))
    (hNorm : ∀ k ∈ fixedCellLaurentGrade F n,
      let err := fixedCellPrintedT F E n k - Real.log (fixedCellL2OptimalSq F E n k) / 2
      0 ≤ err ∧ err ≤ Real.log B / 2) :
    let sumSup := ∑ j, fixedCellPrintedT F E n (e j).val
    let divBy := (n : ℝ)^(d + 1)
    0 ≤ (a - (-2 * sumSup)) / divBy ∧
      (a - (-2 * sumSup)) / divBy ≤ (K.card : ℝ) * Real.log B / divBy := by
  dsimp only
  let D (j : Fin K.card) := 2 * (fixedCellPrintedT F E n (e j).val -
    Real.log (fixedCellL2OptimalSq F E n (e j).val) / 2)
  have hD : ∀ j, 0 ≤ D j ∧ D j ≤ Real.log B := by
    intro j
    obtain ⟨lo, hi⟩ := hNorm (e j).val ((hK _).1 (e j).property)
    exact ⟨by dsimp [D]; linarith only [lo], by dsimp [D]; linarith only [hi]⟩
  have sum_id : a - (-2 * (∑ j, fixedCellPrintedT F E n (e j).val)) = ∑ j, D j := by
    have idj (j : Fin K.card) : D j = 2 * fixedCellPrintedT F E n (e j).val -
        Real.log (fixedCellL2OptimalSq F E n (e j).val) := by dsimp [D]; ring
    simp_rw [idj]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
    ring
  have dp : 0 < (n : ℝ)^(d + 1) := pow_pos (Nat.cast_pos.mpr hn) _
  rw [sum_id]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hD j).1) dp.le, ?_⟩
  apply div_le_div_of_nonneg_right _ dp.le
  calc
    _ ≤ ∑ _j : Fin K.card, Real.log B := Finset.sum_le_sum fun j _ => (hD j).2
    _ = (K.card : ℝ) * Real.log B := by simp [nsmul_eq_mul]

end C181Broader

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Probability
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The weighted contact integral, using the uniform contact and localized erasure estimates
(corridors.tex, lines 524–528 and 558–570). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private def corChargeEdges (k N : ℤ) (p : Vertex 1) : Set (Edge 1) :=
  corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)

private theorem corChargeEdges_finite (k N : ℤ) (p : Vertex 1) :
    (corChargeEdges k N p).Finite :=
  (corInternalEdges_finite (corBox_finite k p 10)).subset inter_subset_right

private theorem corChargeEdges_ncard (k N : ℤ) (p : Vertex 1) :
    (corChargeEdges k N p).ncard ≤ 21 ^ 4 := by
  let B := corBox k p 10
  let g (z : Vertex 1 × Vertex 1) : Sym2 (Vertex 1) := s(z.1, z.2)
  have hB : B.Finite := corBox_finite k p 10
  have hmem (e : Edge 1) (he : e ∈ corChargeEdges k N p) :
      (e : Sym2 (Vertex 1)) ∈ g '' (B ×ˢ B) := by
    have hh : ∀ x ∈ (e : Sym2 (Vertex 1)), x ∈ B := he.2
    revert hh
    induction (e : Sym2 (Vertex 1)) using Sym2.inductionOn with
    | _ u v =>
      intro h
      exact ⟨(u, v), ⟨h u (Sym2.mem_mk_left _ _), h v (Sym2.mem_mk_right _ _)⟩, rfl⟩
  have hcard : B.ncard ≤ 21 ^ 2 := corBox_ncard_le k p 10
  calc
    _ ≤ (g '' (B ×ˢ B)).ncard :=
      Set.ncard_le_ncard_of_injOn Subtype.val hmem Subtype.val_injective.injOn
        ((hB.prod hB).image g)
    _ ≤ (B ×ˢ B).ncard := Set.ncard_image_le (hB.prod hB)
    _ = B.ncard * B.ncard := Set.ncard_prod
    _ ≤ _ := Nat.mul_le_mul hcard hcard

private theorem corCharge_localWeight_eq (k N : ℤ) (ω : Config 1) (p : Vertex 1) :
    (corLocalWeight k N ω p : ℝ) =
      1 + ∑ e ∈ (corChargeEdges_finite k N p).toFinset, (ω e : ℝ) := by
  classical
  let : Fintype {e // e ∈ corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)} :=
    (corChargeEdges_finite k N p).fintype
  unfold corLocalWeight
  rw [tsum_fintype, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sum]
  congr 1
  apply Finset.sum_bij (fun e _ => e.val)
  · intro e _
    exact (Set.Finite.mem_toFinset _).mpr e.property
  · intro a _ b _ hab
    exact Subtype.val_injective hab
  · intro e he
    exact ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

private theorem corCharge_measurable_localWeight (k N : ℤ) (p : Vertex 1) :
    Measurable (fun ω : Config 1 => (corLocalWeight k N ω p : ℝ)) := by
  simp_rw [corCharge_localWeight_eq]
  exact measurable_const.add (Finset.measurable_sum _ fun e _ =>
    measurable_coe_nnreal_real.comp (measurable_pi_apply e))

private theorem corCharge_localWeight_congr {k N : ℤ} {p : Vertex 1} {ω ω' : Config 1}
    (h : ∀ e ∈ corInternalEdges (corBox k p 10), ω e = ω' e) :
    (corLocalWeight k N ω p : ℝ) = corLocalWeight k N ω' p := by
  rw [corCharge_localWeight_eq, corCharge_localWeight_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have he' : e ∈ corChargeEdges k N p := (Set.Finite.mem_toFinset _).mp he
  rw [h e he'.2]

private theorem corCharge_measure_localWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ (D d R : ℝ), 0 < D ∧ 0 < d ∧
      ∀ (k N : ℤ) (p : Vertex 1) (r : ℝ), R ≤ r →
        P {ω | r / 2 < (corLocalWeight k N ω p : ℝ)} ≤
          ENNReal.ofReal (D * Real.exp (-(d * r))) := by
  obtain ⟨D, d, hD, hd, htail⟩ := measure_sum_weight_gt_le F hexp
  refine ⟨D, d / 4, 4 * (1 + D * 21 ^ 4), hD, by positivity, ?_⟩
  intro k N p r hr
  let S := (corChargeEdges_finite k N p).toFinset
  have hcard : (S.card : ℝ) ≤ 21 ^ 4 := by
    exact_mod_cast ((Set.ncard_eq_toFinset_card _ (corChargeEdges_finite k N p)).symm.trans_le
      (corChargeEdges_ncard k N p))
  have hs : 0 ≤ r / 4 := by linarith only [hr, show 0 ≤ D * 21 ^ 4 by positivity]
  refine (measure_mono (t := {ω | D * S.card + r / 4 < ∑ e ∈ S, (ω e : ℝ)}) ?_).trans
    ((htail P hP S (r / 4) hs).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    change r / 2 < (corLocalWeight k N ω p : ℝ) at hω
    rw [corCharge_localWeight_eq] at hω
    change D * S.card + r / 4 < ∑ e ∈ S, (ω e : ℝ)
    linarith only [hr, hω, mul_le_mul_of_nonneg_left hcard hD.le]
  · apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg hd.le (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]

private theorem corCharge_contact_mono {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ}
    {h h' c : ℝ} {ω : Config 1} {p : Vertex 1} (hle : h ≤ h')
    (hh : corContact k N S T G H f h c ω p) : corContact k N S T G H f h' c ω p := by
  obtain ⟨hp, hcost, x, y, hx, hy, hxD, hyD, hxA, hyA⟩ := hh
  have he := EReal.coe_le_coe_iff.mpr hle
  exact ⟨hp, hcost.trans (add_le_add_right he _), x, y, hx, hy,
    hxD.trans he, hyD.trans he, hxA, hyA⟩

/-- Either a high local weight or a failed certificate makes the radius eligible for erasure. -/
private def corChargeEvent (μ : PtNorm 1) (k N : ℤ) (ε C₀ : ℝ) (K₀ r : ℕ)
    (p : Vertex 1) : Set (Config 1) :=
  {ω | corInStrip k 0 N p ∧
    ((r : ℝ) / 2 < (corLocalWeight k N ω p : ℝ) ∨ ¬corCoarse μ k N ε C₀ K₀ ω p r)}

private theorem corChargeEvent_measurable (μ : PtNorm 1) (k N : ℤ) (ε C₀ : ℝ)
    (K₀ r : ℕ) (p : Vertex 1) : MeasurableSet (corChargeEvent μ k N ε C₀ K₀ r p) :=
  measurable_const.setOf.inter
    ((measurableSet_lt measurable_const (corCharge_measurable_localWeight k N p)).union
      (measurableSet_corCoarse μ k N ε C₀ K₀ p r).compl)

private theorem corChargeEvent_congr (μ : PtNorm 1) (k N : ℤ) (ε C₀ : ℝ) (K₀ K r : ℕ)
    (hK : K₀ ≤ K) (hr : 10 ≤ K * r) (p : Vertex 1) (ω ω' : Config 1)
    (h : ∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) :
    ω ∈ corChargeEvent μ k N ε C₀ K₀ r p ↔ ω' ∈ corChargeEvent μ k N ε C₀ K₀ r p := by
  have restrict {s : ℕ} (hs : s ≤ K * r) (e : Edge 1)
      (he : e ∈ corInternalEdges (corBox k p s)) : ω e = ω' e :=
    h e fun x hx => corCoarse_box_mono hs (he x hx)
  simp only [corChargeEvent, mem_ofPred_eq, corCharge_localWeight_congr (restrict hr),
    corCoarse_congr (restrict (Nat.mul_le_mul_right r hK))]

private theorem corChargeEvent_measure_le {P : Measure (Config 1)}
    {μ : PtNorm 1} {k N : ℤ} {ε C₀ : ℝ} {K₀ r : ℕ} {p : Vertex 1} {a b : ℝ≥0∞}
    (hlocal : P {ω | (r : ℝ) / 2 < (corLocalWeight k N ω p : ℝ)} ≤ a)
    (hcoarse : corInStrip k 0 N p → P {ω | ¬corCoarse μ k N ε C₀ K₀ ω p r} ≤ b) :
    P (corChargeEvent μ k N ε C₀ K₀ r p) ≤ a + b := by
  by_cases hp : corInStrip k 0 N p
  · exact (measure_mono (s := corChargeEvent μ k N ε C₀ K₀ r p) (fun _ hw => hw.2)).trans
      ((measure_union_le _ _).trans (add_le_add hlocal (hcoarse hp)))
  · simp [corChargeEvent, hp]

private noncomputable def corChargeCount (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h : ℝ) (B : Vertex 1 → Set (Config 1)) (z : ℝ × Config 1) : ℝ≥0∞ :=
  ∑' p : Vertex 1, ({z : ℝ × Config 1 |
    corContact k N S T G H f h z.1 z.2 p ∧ z.2 ∈ B p}).indicator (fun _ => 1) z

private theorem corCharge_measurableSet_count (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h : ℝ) (B : Vertex 1 → Set (Config 1)) (hB : ∀ p, MeasurableSet (B p)) (p : Vertex 1) :
    MeasurableSet {z : ℝ × Config 1 |
      corContact k N S T G H f h z.1 z.2 p ∧ z.2 ∈ B p} :=
  (measurable_prodMk_left (measurableSet_corContact k N S T G H f p)).inter
    (measurable_snd (hB p))

private theorem corCharge_measurable_count (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h : ℝ) (B : Vertex 1 → Set (Config 1)) (hB : ∀ p, MeasurableSet (B p)) :
    Measurable (corChargeCount k N S T G H f h B) :=
  Measurable.tsum fun p => measurable_const.indicator
    (corCharge_measurableSet_count k N S T G H f h B hB p)

private theorem corCharge_lintegral_count (P : Measure (Config 1)) (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (h : ℝ) (B : Vertex 1 → Set (Config 1)) (hB : ∀ p, MeasurableSet (B p)) :
    (∫⁻ c : ℝ, ∫⁻ ω, corChargeCount k N S T G H f h B (c, ω) ∂P) =
      ∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | corContact k N S T G H f h c ω p ∧ ω ∈ B p} := by
  apply lintegral_congr
  intro c
  have hm (p : Vertex 1) :
      MeasurableSet {ω | corContact k N S T G H f h c ω p ∧ ω ∈ B p} :=
    measurable_prodMk_left (corCharge_measurableSet_count k N S T G H f h B hB p)
  change (∫⁻ ω, ∑' p : Vertex 1, ({ω | corContact k N S T G H f h c ω p ∧ ω ∈ B p} :
    Set (Config 1)).indicator (fun _ => 1) ω ∂P) = _
  rw [lintegral_tsum (fun p => (measurable_const.indicator (hm p)).aemeasurable)]
  exact tsum_congr fun p => (lintegral_indicator_const (hm p) 1).trans (one_mul _)

private theorem corCharge_exists_scale {μ : PtNorm 1} {k N : ℤ} {ε C₀ : ℝ} {K₀ J : ℕ}
    {ω : Config 1} {p : Vertex 1} (hp : corInStrip k 0 N p)
    (hfinite : {i : ℕ | ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ i)}.Finite)
    (hlarge : ((2 ^ J : ℕ) : ℝ) < corLocalWeight k N ω p) :
    ∃ n : ℕ, let r : ℕ := 2 ^ (J + n)
      (corLocalWeight k N ω p : ℝ) ≤ r ∧ corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧
        ω ∈ corChargeEvent μ k N ε C₀ K₀ r p := by
  classical
  have hex : ∃ j : ℕ, (corLocalWeight k N ω p : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := exists_nat_ge (corLocalWeight k N ω p : ℝ)
    exact ⟨j, hj.trans (by exact_mod_cast j.lt_two_pow_self.le)⟩
  let j := Nat.find hex
  have hj : (corLocalWeight k N ω p : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.find_spec hex
  have hpow {i i' : ℕ} (h : i ≤ i') : (2 : ℕ) ^ i ≤ 2 ^ i' :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr h
  have hjJ : J < j := by
    by_contra! h
    exact (not_le_of_gt hlarge) (hj.trans (by exact_mod_cast hpow h))
  have hhalf : ((2 ^ j : ℕ) : ℝ) / 2 < corLocalWeight k N ω p := by
    have hj' : j - 1 + 1 = j := by omega
    have heq : ((2 ^ j : ℕ) : ℝ) / 2 = ((2 ^ (j - 1) : ℕ) : ℝ) := by
      conv_lhs => rw [← hj', pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [heq]
    exact lt_of_not_ge (Nat.find_min hex (by omega))
  -- Use the first radius covering the weight if every larger test passes.
  by_cases hreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 * 2 ^ j)
  · refine ⟨j - J, ?_⟩
    have hindex : J + (j - J) = j := by omega
    simpa only [hindex] using
      (show (corLocalWeight k N ω p : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ∧
        corRegularAbove μ k N ε C₀ K₀ ω p (2 * 2 ^ j) ∧
        ω ∈ corChargeEvent μ k N ε C₀ K₀ (2 ^ j) p from ⟨hj, hreg, hp, Or.inl hhalf⟩)
  · -- Move to the last failed test. Its radius still covers the weight.
    simp only [corRegularAbove, not_forall] at hreg
    obtain ⟨i, hi, hibad⟩ := hreg
    let B := hfinite.toFinset
    have hiB : i ∈ B := (Set.Finite.mem_toFinset hfinite).mpr hibad
    obtain ⟨m, hm, hmax⟩ := B.exists_max_image id ⟨i, hiB⟩
    have him : i ≤ m := hmax i hiB
    have hjm : j ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      (calc
        2 ^ j ≤ 2 * 2 ^ j := by omega
        _ ≤ 2 ^ i := hi
        _ ≤ 2 ^ m := hpow him)
    have hmreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 * 2 ^ m) := by
      intro i' hi'
      by_contra hbad
      have hi'B : i' ∈ B := (Set.Finite.mem_toFinset hfinite).mpr hbad
      have hm' : i' ≤ m := hmax i' hi'B
      have h := hpow hm'
      have hpos : 0 < (2 : ℕ) ^ m := by positivity
      omega
    have hmBad := (Set.Finite.mem_toFinset hfinite).mp hm
    have hindex : J + (m - J) = m := by omega
    refine ⟨m - J, ?_⟩
    simpa only [hindex] using
      (show (corLocalWeight k N ω p : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) ∧
        corRegularAbove μ k N ε C₀ K₀ ω p (2 * 2 ^ m) ∧
        ω ∈ corChargeEvent μ k N ε C₀ K₀ (2 ^ m) p from
        ⟨hj.trans (by exact_mod_cast hpow hjm), hmreg, hp, Or.inr hmBad⟩)

private def corChargeRestrictedEvent (μ : PtNorm 1) (k N : ℤ) (ε C₀ : ℝ) (K₀ r : ℕ)
    (p : Vertex 1) : Set (Config 1) :=
  {ω | corRegularAbove μ k N ε C₀ K₀ ω p (2 * r)} ∩ corChargeEvent μ k N ε C₀ K₀ r p

private theorem corCharge_lintegral_le_series (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ) (μ : PtNorm 1) (ε C₀ : ℝ)
    (K₀ J : ℕ)
    (hfinite : ∀ᵐ ω ∂P, ∀ p : Vertex 1, corInStrip k 0 N p →
      {i : ℕ | ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ i)}.Finite) :
    let r (n : ℕ) : ℕ := 2 ^ (J + n)
    (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤
      (r 0 : ℝ≥0∞) * corContactMass P k N S T G H f (r 0) +
        ∑' n : ℕ, (r n : ℝ≥0∞) * ∫⁻ c : ℝ, ∑' p : Vertex 1,
          P {ω | corContact k N S T G H f (r n) c ω p ∧
            corRegularAbove μ k N ε C₀ K₀ ω p (2 * r n) ∧
            ω ∈ corChargeEvent μ k N ε C₀ K₀ (r n) p} := by
  classical
  let r (n : ℕ) : ℕ := 2 ^ (J + n)
  change _ ≤ (r 0 : ℝ≥0∞) * _ + ∑' n : ℕ, (r n : ℝ≥0∞) * _
  let B (n : ℕ) := corChargeRestrictedEvent μ k N ε C₀ K₀ (r n)
  let base := corChargeCount k N S T G H f (r 0) (fun _ => Set.univ)
  let tail (n : ℕ) := corChargeCount k N S T G H f (r n) (B n)
  have hB (n : ℕ) (p : Vertex 1) : MeasurableSet (B n p) :=
    (measurableSet_corRegularAbove ..).inter (corChargeEvent_measurable ..)
  have hbase : Measurable base := corCharge_measurable_count k N S T G H f (r 0) (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ)
  have htail (n : ℕ) : Measurable (tail n) := corCharge_measurable_count k N S T G H f (r n) (B n)
    (hB n)
  have hpoint (c : ℝ) : ∀ᵐ ω ∂P, corShiftCharge k N S T G H f c ω ≤
      (r 0 : ℝ≥0∞) * base (c, ω) + ∑' n, (r n : ℝ≥0∞) * tail n (c, ω) := by
    filter_upwards [hfinite] with ω hω
    let I (h : ℝ) (A : Vertex 1 → Set (Config 1)) (p : Vertex 1) : ℝ≥0∞ :=
      ({z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧ z.2 ∈ A p}).indicator
        (fun _ => 1) (c, ω)
    change (∑' p : Vertex 1, if corContact k N S T G H f ↑(corLocalWeight k N ω p) c ω p
      then (corLocalWeight k N ω p : ℝ≥0∞) else 0) ≤
      (r 0 : ℝ≥0∞) * (∑' p, I (r 0) (fun _ => Set.univ) p) +
        ∑' n, (r n : ℝ≥0∞) * (∑' p, I (r n) (B n) p)
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm (f := fun n p => (r n : ℝ≥0∞) * I (r n) (B n) p),
      ← tsum_add]
    apply tsum_le_tsum
    intro p
    dsimp only
    split_ifs with hc
    · have hcast (n : ℕ) (h : (corLocalWeight k N ω p : ℝ) ≤ r n) :
          (corLocalWeight k N ω p : ℝ≥0∞) ≤ (r n : ℝ≥0∞) := by
        exact_mod_cast h
      by_cases hw : (corLocalWeight k N ω p : ℝ) ≤ r 0
      · have hb : I (r 0) (fun _ => Set.univ) p = 1 :=
          by
            apply Set.indicator_of_mem
            exact ⟨corCharge_contact_mono hw hc, Set.mem_univ _⟩
        exact (hcast 0 hw).trans (by rw [hb, mul_one]; exact le_self_add)
      · obtain ⟨n, hn, hreg, hev⟩ := corCharge_exists_scale hc.1 (hω p hc.1)
          (J := J) (by simpa only [r, Nat.add_zero] using lt_of_not_ge hw)
        have ht : I (r n) (B n) p = 1 :=
          by
            apply Set.indicator_of_mem
            exact ⟨corCharge_contact_mono hn hc, hreg, hev⟩
        calc
          _ ≤ (r n : ℝ≥0∞) * I (r n) (B n) p := by rw [ht, mul_one]; exact hcast n hn
          _ ≤ ∑' i, (r i : ℝ≥0∞) * I (r i) (B i) p :=
            le_tsum (f := fun i => (r i : ℝ≥0∞) * I (r i) (B i) p) n
          _ ≤ _ := le_add_self
    · exact zero_le
  have hb : Measurable (fun z => (r 0 : ℝ≥0∞) * base z) := measurable_const.mul hbase
  have ht (n : ℕ) : Measurable (fun z => (r n : ℝ≥0∞) * tail n z) :=
    measurable_const.mul (htail n)
  -- Pass to the product integral for the measurable majorant before exchanging sums.
  refine (lintegral_mono fun c => lintegral_mono_ae (hpoint c)).trans ?_
  rw [← lintegral_prod (fun z : ℝ × Config 1 =>
    (r 0 : ℝ≥0∞) * base z + ∑' n, (r n : ℝ≥0∞) * tail n z)
      (hb.add (Measurable.tsum ht)).aemeasurable, lintegral_add_left hb,
    lintegral_tsum (fun n => (ht n).aemeasurable), lintegral_const_mul _ hbase,
    lintegral_prod _ hbase.aemeasurable,
    corCharge_lintegral_count P k N S T G H f _ _ (fun _ => MeasurableSet.univ)]
  simp only [Set.mem_univ, and_true]
  apply add_le_add_right
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_const_mul _ (htail n), lintegral_prod _ (htail n).aemeasurable,
    corCharge_lintegral_count P k N S T G H f _ _ (hB n)]
  exact le_rfl

private theorem corCharge_tsum_exp (D d : ℝ) (hD : 0 ≤ D) (hd : 0 < d) :
    (∑' n : ℕ, ENNReal.ofReal (D * Real.exp (-(d * (n : ℝ))))) =
      ENNReal.ofReal (∑' n : ℕ, D * Real.exp (-(d * (n : ℝ)))) := by
  refine (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hD (Real.exp_nonneg _)) ?_).symm
  have he := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)).mul_left D
  simpa only [mul_comm _ (-d), neg_mul] using he

private theorem corCharge_ae_finite_failures (P : Measure (Config 1)) (μ : PtNorm 1)
    (k N : ℤ) (ε C₀ : ℝ) (K₀ J : ℕ) {D d : ℝ} (hD : 0 ≤ D) (hd : 0 < d)
    (htail : ∀ (n : ℕ) (p : Vertex 1), P (corChargeEvent μ k N ε C₀ K₀ (2 ^ (J + n)) p) ≤
      ENNReal.ofReal (D * Real.exp (-(d * ((2 ^ (J + n) : ℕ) : ℝ))))) :
    ∀ᵐ ω ∂P, ∀ p : Vertex 1, corInStrip k 0 N p →
      {i : ℕ | ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ i)}.Finite := by
  refine ae_all_iff.mpr fun p => ?_
  let E (n : ℕ) := corChargeEvent μ k N ε C₀ K₀ (2 ^ (J + n)) p
  have hsum : (∑' n, P (E n)) ≤ ENNReal.ofReal (∑' n : ℕ, D * Real.exp (-(d * (n : ℝ)))) := by
    rw [← corCharge_tsum_exp D d hD hd]
    apply tsum_le_tsum
    intro n
    have hn : n ≤ (2 : ℕ) ^ (J + n) :=
      (Nat.le_add_left n J).trans (J + n).lt_two_pow_self.le
    exact (htail n p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hd.le)))
        hD))
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)] with ω hω
    hp
  obtain ⟨m, hm⟩ := eventually_atTop.mp hω
  refine (Finset.range (J + m)).finite_toSet.subset ?_
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! h
  have heq : J + (i - J) = i := by omega
  apply hm (i - J) (by omega)
  change ω ∈ corChargeEvent μ k N ε C₀ K₀ (2 ^ (J + (i - J))) p
  rw [heq]
  exact ⟨hp, Or.inr hi⟩

private theorem corCharge_scale_bound {C D d M r n : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hd : 0 < d) (hM : 0 ≤ M) (hr : 1 ≤ r)
    (hn : n ≤ r) (habsorb : r ^ 4 * Real.exp (-(d / 4 * r)) ≤ 1) :
    r * (C * (D * Real.exp (-(d * r)))) *
        (r ^ 3 + M * Real.exp ((d / (2 * C)) * (C * r))) ≤
      C * D * (1 + M) * Real.exp (-(d / 4 * n)) := by
  have heq : (d / (2 * C)) * (C * r) = d / 2 * r := by
    have hC0 : C ≠ 0 := by linarith
    field_simp
  have hExp : 1 ≤ Real.exp (d / 2 * r) := Real.one_le_exp (by positivity)
  have hpow : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have hpoly : r ^ 3 + M * Real.exp (d / 2 * r) ≤
      (1 + M) * r ^ 3 * Real.exp (d / 2 * r) := by
    calc
      _ ≤ r ^ 3 * Real.exp (d / 2 * r) + (M * r ^ 3) * Real.exp (d / 2 * r) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) hExp
        · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hpow) (Real.exp_nonneg _)
      _ = _ := by ring
  rw [heq]
  calc
    _ ≤ r * (C * (D * Real.exp (-(d * r)))) * ((1 + M) * r ^ 3 * Real.exp (d / 2 * r)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (C * D * (1 + M)) * (r ^ 4 * Real.exp (-(d / 4 * r))) * Real.exp (-(d / 4 * r)) := by
      rw [show -(d * r) = -(d / 4 * r) + -(d / 4 * r) + -(d / 2 * r) by ring,
        Real.exp_add, Real.exp_add]
      have h := Real.exp_add (-(d / 2 * r)) (d / 2 * r)
      rw [neg_add_cancel, Real.exp_zero] at h
      linear_combination
        -(C * D * (1 + M) * r ^ 4 * Real.exp (-(d / 4 * r)) ^ 2) * h
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left habsorb (by positivity : 0 ≤ C * D * (1 + M))
      rw [mul_one] at h
      exact mul_le_mul h (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hn (by positivity)))) (Real.exp_nonneg _) (by positivity)

/-- The weighted charge bound conditional on the published contact and erasure estimates. -/
theorem corShiftCharge_lintegral_le_of_inputs
    (h_cor_lintegral_erase_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ : ℝ) (_hκ : 0 < κ),
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
        ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
        ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
          ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
          ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
            corOrderedOffers S T G H (corVertical μ k - κ) →
            (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
            ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
            r₀ ≤ r → 1 ≤ h → h ≤ r →
            ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
              (∀ p, MeasurableSet (A p)) →
              (∀ p, ∀ ω ω' : Config 1,
                (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
                (ω ∈ A p ↔ ω' ∈ A p)) →
              (∀ p, P (A p) ≤ δ) →
              (∫⁻ c : ℝ, ∑' p : Vertex 1,
                P {ω | corContact k N S T G H f h c ω p ∧
                  corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
                ENNReal.ofReal C * δ *
                  ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h_corContactMass_le_exp : ∀ (κ ε : ℝ) (_hκ : 0 < κ) (_hε : 0 < ε),
      ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ h : ℝ, 1 ≤ h →
            corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)))
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨ε₀, hε₀, herase⟩ := h_cor_lintegral_erase_le F hexp hzero P hP μ hμ κ hκ
  obtain ⟨D₁, d₁, C₀, K₀, r₁, hD₁, hd₁, hC₀, hK₀, _, hcoarse⟩ :=
    corCoarse_measure_compl_le F hexp hzero P hP μ hμ ε₀ hε₀
  obtain ⟨D₂, d₂, R₂, hD₂, hd₂, hlocal⟩ := corCharge_measure_localWeight F hexp P hP
  let K := max 10 K₀
  obtain ⟨C, r₀, hC, _, herase⟩ := herase ε₀ C₀ hε₀ le_rfl hC₀ K₀ K hK₀
    ((by decide : 1 ≤ 10).trans (le_max_left _ _))
  let D := D₁ + D₂
  let d := min d₁ d₂
  have hD : 0 < D := add_pos hD₁ hD₂
  have hd : 0 < d := lt_min hd₁ hd₂
  -- The erasure radius multiplier is fixed before choosing the mass exponent.
  let η := d / (2 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M, hM, hmass⟩ := h_corContactMass_le_exp κ η hκ hη
  obtain ⟨R, hR⟩ := eventually_atTop.mp (locTest_eventually_power_mul_exp_le
    (q := 1) zero_lt_one (show 0 < d / 4 by positivity) 4)
  let J := max (max r₀ r₁) ⌈max R R₂⌉₊
  let r (n : ℕ) : ℕ := 2 ^ (J + n)
  have hrJ (n : ℕ) : J ≤ r n :=
    (Nat.le_add_right J n).trans (J + n).lt_two_pow_self.le
  have hr (n : ℕ) : 1 ≤ r n := by
    have hp : 0 < r n := by dsimp [r]; positivity
    exact hp
  have hrreal (n : ℕ) : (1 : ℝ) ≤ r n := by exact_mod_cast hr n
  have hcut (n : ℕ) : max R R₂ ≤ (r n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right (max r₀ r₁) ⌈max R R₂⌉₊).trans (hrJ n)))
  have hb (n : ℕ) : r₀ ≤ r n :=
    ((le_max_left r₀ r₁).trans (le_max_left _ _)).trans (hrJ n)
  have hc (n : ℕ) : r₁ ≤ r n :=
    ((le_max_right r₀ r₁).trans (le_max_left _ _)).trans (hrJ n)
  let baseBound : ℝ := (r 0 : ℝ) * (M * Real.exp (η * (r 0 : ℝ)))
  let tailBound : ℝ := ∑' n : ℕ, (C * D * (1 + M)) * Real.exp (-(d / 4 * (n : ℝ)))
  have hbPos : 0 < baseBound := by dsimp [baseBound]; positivity
  have htNonneg : 0 ≤ tailBound := tsum_nonneg fun _ => by positivity
  refine ⟨baseBound + tailBound, add_pos_of_pos_of_nonneg hbPos htNonneg, ?_⟩
  intro k N hk hN S T G H f ho hf
  have hmass := hmass k N hk hN S T G H f ho hf
  have hprob (n : ℕ) (p : Vertex 1) :
      P (corChargeEvent μ k N ε₀ C₀ K₀ (r n) p) ≤
        ENNReal.ofReal (D * Real.exp (-(d * (r n : ℝ)))) := by
    have hdecay {a : ℝ} (ha : d ≤ a) :
        Real.exp (-(a * (r n : ℝ))) ≤ Real.exp (-(d * (r n : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))
    refine (corChargeEvent_measure_le (hlocal k N p (r n) ((le_max_right _ _).trans (hcut n)))
      (fun hp => (hcoarse k N hk hN p hp (r n) (hc n)).2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hdecay (min_le_right _ _)) hD₂.le)
      (mul_le_mul_of_nonneg_left (hdecay (min_le_left _ _)) hD₁.le) |>.trans_eq (add_comm _ _)
  have hfinite := corCharge_ae_finite_failures P μ k N ε₀ C₀ K₀ J hD.le hd hprob
  refine (corCharge_lintegral_le_series P k N S T G H f μ ε₀ C₀ K₀ J hfinite).trans ?_
  change (r 0 : ℝ≥0∞) * _ + (∑' n : ℕ, (r n : ℝ≥0∞) * _) ≤ _
  rw [ENNReal.ofReal_add hbPos.le htNonneg]
  apply add_le_add
  · have hm := hmass (r 0) (hrreal 0)
    refine (mul_le_mul_right hm _).trans ?_
    change _ ≤ ENNReal.ofReal ((r 0 : ℝ) * (M * Real.exp (η * (r 0 : ℝ))))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · change _ ≤ ENNReal.ofReal (∑' n : ℕ, (C * D * (1 + M)) * Real.exp (-(d / 4 * (n : ℝ))))
    rw [← corCharge_tsum_exp _ _ (by positivity) (by positivity)]
    apply tsum_le_tsum
    intro n
    have hsupport : 10 ≤ K * r n := (le_max_left 10 K₀).trans
      (Nat.le_mul_of_pos_right _ (hr n))
    have he := herase k N hk hN S T G H f ho hf (J + n) (r n) (hb n) (hrreal n) le_rfl
      (corChargeEvent μ k N ε₀ C₀ K₀ (r n)) _ (fun p => corChargeEvent_measurable μ k N ε₀ C₀ K₀ (r
        n) p)
      (corChargeEvent_congr μ k N ε₀ C₀ K₀ K (r n) (le_max_right _ _) hsupport) (hprob n)
    refine (mul_le_mul_right he _).trans ?_
    have hCr : (1 : ℝ) ≤ C * r n :=
      one_le_mul_of_one_le_of_one_le hC (hrreal n)
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add_right (hmass _ hCr) _) _) _).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn : n ≤ r n := (Nat.le_add_left n J).trans (J + n).lt_two_pow_self.le
    have hnreal : (n : ℝ) ≤ r n := by exact_mod_cast hn
    have hpoly : (r n : ℝ) ^ 4 * Real.exp (-(d / 4 * (r n : ℝ))) ≤ 1 := by
      simpa only [Real.rpow_one] using hR (r n) ((le_max_left _ _).trans (hcut n))
    simpa only [η, mul_assoc] using
      corCharge_scale_bound hC hD.le hd hM.le (hrreal n) hnreal hpoly

end FPPLattice

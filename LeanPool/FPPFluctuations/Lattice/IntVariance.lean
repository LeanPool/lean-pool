/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
public import LeanPool.FPPFluctuations.Lattice.IntMoments
import LeanPool.FPPFluctuations.Lattice.IntCondition.Covariance
import LeanPool.FPPFluctuations.Lattice.IntVariance.Coupling
import LeanPool.FPPFluctuations.Lattice.IntVariance.Cuts
import LeanPool.FPPFluctuations.Lattice.IntVariance.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The finite-window covariance test of intrinsic.tex, lines 602–615. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem intVariance_indep_of_strips (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w M R : ℝ) (hw : 0 < w) (N k : ℕ)
    (a c : Fin k × ℤ) (hac : a.1 ≠ c.1) :
    IndepSet
      (intLocalTest μ t b q w M R hw ((a.1.val : ℤ) * N) ((a.1.val : ℤ) * N + N) a.2)
      (intLocalTest μ t b q w M R hw ((c.1.val : ℤ) * N) ((c.1.val : ℤ) * N + N) c.2) P := by
  let i (j : Fin k) := if j = a.1 then a.2 else c.2
  let l (j : Fin k) : ℤ := (j.val : ℤ) * N
  let r (j : Fin k) := l j + N
  have hd : Pairwise fun j j' : Fin k => r j ≤ l j' ∨ r j' ≤ l j := by
    intro j j' hne
    have hh {u v : Fin k} (h : u < v) : r u ≤ l v := by
      have huv : (u.val : ℤ) + 1 ≤ (v.val : ℤ) := by exact_mod_cast h
      simpa only [l, r, add_mul, one_mul] using
        (mul_le_mul_of_nonneg_right huv (Int.natCast_nonneg N))
    exact (lt_or_gt_of_ne hne).imp hh hh
  have hind := iIndepSet_intLocalTest F P hP μ l r i (fun _ => t) (fun _ => b) (fun _ => q)
    (fun _ => w) (fun _ => M) (fun _ => R) (fun _ => hw) hd
  have hm (j : Fin k) : MeasurableSet (intLocalTest μ t b q w M R hw (l j) (r j) (i j)) :=
    (int_measurableSet_localTest μ t b q w M R hw (l j) (r j) (i j)).1
  have hh := ((iIndepSet_iff_iIndepSets_singleton hm).mp hind).indepSets hac
  have hi := (indepSet_iff_indepSets_singleton (hm a.1) (hm c.1) P).mpr hh
  simpa only [l, r, i, ite_eq_left rfl, ite_eq_right hac.symm] using hi

private theorem intVariance_cut_covariance (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w M R : ℝ) (hw : 0 < w) (hq : 0 < q)
    (N k : ℕ) (j : Fin k) (i : ℤ) :
    let T := fun ω : Config 1 => (passageTime ω 0
      (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) : ℝ)
    let G := intLocalTest μ t b q w M R hw ((j.val : ℤ) * N) ((j.val : ℤ) * N + N) i
    MemLp T 2 P → 0 < P G →
    (2 * q) * (P (intVarianceCutEvent μ t b q w M hw N k j i)).toReal ≤
      -covariance T (intVarianceScore P G) P := by
  intro T G hT hp
  let a : ℤ := (j.val : ℤ) * N
  let c : ℤ := a + N
  let S := intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw
  have hm := int_measurableSet_localTest μ t b q w M R hw a c i
  obtain ⟨E, hE, hGE⟩ :=
    intLocalTest_eq_preimage μ t b q w M R hw a c i (S := S) Subset.rfl
  obtain ⟨J, hfst, hsnd, hord⟩ := int_ordered_conditioning_of_cylinder
    F P hP hm.2 S (intWindowEdgeSet_finite a c t w R _ hw) E hE hGE hp
  have hG : MeasurableSet G := hm.1
  have hsupport : ∀ᵐ z ∂J, z.2 ∈ G := by
    apply ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable
    change ∀ᵐ ω ∂J.map Prod.snd, ω ∈ G
    rw [hsnd]
    exact Measure.ae_smul_measure (ae_restrict_mem hG) _
  exact int_covariance_bound_of_conditioning_coupling P T hT hG
    (intVarianceCutEvent_measurable μ t b q w M hw N k j i) hp (by positivity) J hfst hsnd
    (hord.mono fun _ hz => NNReal.coe_le_coe.mpr (intVariance_passageTime_mono hz _))
    (by
      filter_upwards [hord, hsupport] with z hz hzg
      exact fun he => intVariance_cut_drop μ t b q w M R hw N k j i hz he hzg)

theorem int_variance_lower_of_window_tests
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A R p : ℝ) (hA : 0 < A) (hR : 0 < R) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : PtNorm 1) (t b q w M : ℝ)
      (_hq : 0 < q) (hw : 0 < w) (N k : ℕ), 1 ≤ N → 1 ≤ k →
      let T := fun ω : Config 1 => (passageTime ω 0
        (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) : ℝ)
      MemLp T 2 P →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ P (intGoodCuts μ t b q w M A hw N k) →
      (∀ j : Fin k, ∀ i : ℤ, |(i : ℝ)| ≤ A * (k : ℝ) ^ (1 / 5 : ℝ) + 1 →
        ENNReal.ofReal p ≤ P (intLocalTest μ t b q w M R hw ((j.val : ℤ) * N)
          ((j.val : ℤ) * N + N) i)) →
      (k : ℝ) * q ≤ C * (k : ℝ) ^ (3 / 5 : ℝ) * Real.sqrt ((evariance T P).toReal) := by
  classical
  let d : ℤ := ⌊2 * R⌋
  let D : ℕ := (2 * d + 1).toNat
  have hd : 0 ≤ d := Int.floor_nonneg.mpr (by positivity)
  have hD : 0 < D := by dsimp [D]; omega
  let K : ℝ := (2 * A + 3) * D * p⁻¹
  have hK : 0 < K := by positivity
  refine ⟨2 * Real.sqrt K, by positivity, ?_⟩
  intro μ t b q w M hq hw N k hN hk T hT hgood hlocal
  let r := (k : ℝ) ^ (1 / 5 : ℝ)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ r := Real.one_le_rpow hkr (by norm_num)
  let m : ℤ := ⌊A * r + 1⌋
  let I := Finset.Icc (-m) m
  let s := (Finset.univ : Finset (Fin k)) ×ˢ I
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hI (i : ℤ) : i ∈ I ↔ |(i : ℝ)| ≤ A * r + 1 := by
    rw [abs_le]
    constructor
    · intro hi
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
      have hl' : -(m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hl
      have hh' : (i : ℝ) ≤ m := by exact_mod_cast hh
      exact ⟨(neg_le_neg (Int.floor_le (A * r + 1))).trans hl',
        hh'.trans (Int.floor_le (A * r + 1))⟩
    · rintro ⟨hl, hh⟩
      have hu : i ≤ m := Int.le_floor.mpr hh
      have hl' : -i ≤ m := Int.le_floor.mpr (by push_cast; linarith only [hl])
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  have hcardI : (I.card : ℝ) ≤ (2 * A + 3) * r := by
    change ((Finset.Icc (-m) m).card : ℝ) ≤ _
    have hc : ((m + 1 - -m).toNat : ℝ) = ((m + 1 - -m : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m + 1 - -m by omega)
    rw [Int.card_Icc, hc, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg]
    have hfloor : (m : ℝ) ≤ A * r + 1 := Int.floor_le _
    linarith only [hfloor, hr]
  have hcard : (s.card : ℝ) ≤ (2 * A + 3) * ((k : ℝ) * r) := by
    change (((Finset.univ : Finset (Fin k)) ×ˢ I).card : ℝ) ≤ _
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      ← mul_left_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left hcardI (Nat.cast_nonneg _)
  let G (a : Fin k × ℤ) := intLocalTest μ t b q w M R hw ((a.1.val : ℤ) * N)
    ((a.1.val : ℤ) * N + N) a.2
  let H (a : Fin k × ℤ) := intVarianceCutEvent μ t b q w M hw N k a.1 a.2
  let B (a : Fin k × ℤ) := ({a.1} : Finset (Fin k)) ×ˢ Finset.Icc (a.2 - d) (a.2 + d)
  let X (ω : Config 1) := ∑ a ∈ s, intVarianceScore P (G a) ω
  have hG (a : Fin k × ℤ) : MeasurableSet (G a) :=
    (int_measurableSet_localTest μ t b q w M R hw _ _ _).1
  have hH (a : Fin k × ℤ) : MeasurableSet (H a) :=
    intVarianceCutEvent_measurable μ t b q w M hw N k a.1 a.2
  have hprob (a : Fin k × ℤ) (ha : a ∈ s) : p ≤ (P (G a)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (G a))).mp
      (hlocal a.1 a.2 ((hI _).mp (Finset.mem_product.mp ha).2))
  have hind (a c : Fin k × ℤ) (hc : c ∉ B a) : IndepSet (G a) (G c) P := by
    by_cases hac : a.1 = c.1
    · have hfar : 2 * R < |(c.2 : ℝ) - a.2| := by
        by_contra! hnear
        obtain ⟨hl, hu⟩ := abs_le.mp hnear
        have h₁ : c.2 - a.2 ≤ d := Int.le_floor.mpr (by exact_mod_cast hu)
        have h₂ : a.2 - c.2 ≤ d := Int.le_floor.mpr (by push_cast; linarith only [hl])
        exact hc (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hac.symm,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      simpa only [G, hac] using indepSet_intLocalTest_of_separated F P hP μ t b q w M R hw
        ((a.1.val : ℤ) * N) ((a.1.val : ℤ) * N + N) a.2 c.2 hfar
    · exact intVariance_indep_of_strips F P hP μ t b q w M R hw N k a c hac
  have hB (a : Fin k × ℤ) : (B a).card ≤ D := by
    simp only [B, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc, D]
    rw [show a.2 + d + 1 - (a.2 - d) = 2 * d + 1 by omega]
  have hv := intVariance_score_sum_le P s G B hG hp hprob
    (fun a _ c _ hc => hind a c hc) D (fun a _ => hB a)
  have hvar : variance X P ≤ K * (k : ℝ) ^ (6 / 5 : ℝ) := by
    have hkp : (k : ℝ) * r = (k : ℝ) ^ (6 / 5 : ℝ) := by
      rw [← Real.rpow_one (k : ℝ), ← Real.rpow_add (by positivity : 0 < (k : ℝ))]
      · congr 1 <;> norm_num
    calc
      _ ≤ _ := hv
      _ ≤ ((2 * A + 3) * ((k : ℝ) * r)) * (D : ℝ) * p⁻¹ := by gcongr
      _ = _ := by rw [hkp]; dsimp only [K]; ring
  let J : Set (Config 1) :=
    {ω | (k : ℝ) / 2 ≤ ∑ a ∈ s, (H a).indicator (fun _ => (1 : ℝ)) ω}
  have hJ : MeasurableSet J :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun a _ => measurable_const.indicator (hH a))
  have hsub : intGoodCuts μ t b q w M A hw N k ⊆ J := by
    intro ω hω
    exact intVariance_cut_indicator_count μ t b q w M A hw N k I
      (fun i hi => (hI i).mpr hi) hω
  have hsum : (k : ℝ) / 4 ≤ ∑ a ∈ s, (P (H a)).toReal :=
    intVariance_quarter_le_sum P s H hH hJ (hgood.trans (measure_mono hsub)) (fun _ h => h)
      (Nat.cast_nonneg _)
  have hcov : (k : ℝ) * q / 2 ≤ -covariance T X P := by
    have hloc := Finset.sum_le_sum (s := s) (fun a ha =>
      intVariance_cut_covariance F P hP μ t b q w M R hw hq N k a.1 a.2 hT
        (ENNReal.toReal_pos_iff.mp (hp.trans_le (hprob a ha))).1)
    change (∑ a ∈ s, (2 * q) * (P (H a)).toReal) ≤
      ∑ a ∈ s, -covariance T (intVarianceScore P (G a)) P at hloc
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← covariance_fun_sum_right'
      (fun a _ => intVariance_score_memLp P (hG a)) hT] at hloc
    calc
      (k : ℝ) * q / 2 = (2 * q) * ((k : ℝ) / 4) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hloc
  have hX : MemLp X 2 P := by
    convert memLp_finsetSum' s (fun a _ => intVariance_score_memLp P (hG a)) using 1
    funext ω
    exact (Finset.sum_apply _ _ _).symm
  have hsqrt : Real.sqrt (variance X P) ≤ Real.sqrt K * (k : ℝ) ^ (3 / 5 : ℝ) := by
    refine (Real.sqrt_le_sqrt hvar).trans_eq ?_
    rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow ((k : ℝ) ^ _),
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    congr 2
    norm_num
  have hfinal : (k : ℝ) * q / 2 ≤
      Real.sqrt (variance T P) * (Real.sqrt K * (k : ℝ) ^ (3 / 5 : ℝ)) :=
    hcov.trans ((neg_le_abs _).trans ((intVariance_abs_covariance_le P hT hX).trans
      (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))))
  calc
    (k : ℝ) * q = 2 * ((k : ℝ) * q / 2) := by ring
    _ ≤ 2 * (Real.sqrt (variance T P) * (Real.sqrt K * (k : ℝ) ^ (3 / 5 : ℝ))) := by gcongr
    _ = _ := by change _ = _ * _ * Real.sqrt (variance T P); ring

end FPPLattice

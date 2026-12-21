/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.DiscreteHeat
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.OneSidedKernel
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.GramDomains
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.TagDomains
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.ProductMass
import Mathlib.MeasureTheory.Function.L2Space

/-! The two heat factors reproduce the transfer in reflected label order. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

theorem packedLimit_discreteHeat_eval {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ) (i j : Fin m) (u v : Fin m × ℝ) :
    Integrable (fun z =>
      (discreteHeatFactors h ε r ξ b i j z).1 u * (discreteHeatFactors h ε r ξ b i j z).2 v) := by
  by_cases ho : ξ i < ξ j ∧ u.1 = i ∧ v.1 = j
  · obtain ⟨hij, hu, hv⟩ := ho
    obtain ⟨s, x⟩ := u
    obtain ⟨t, y⟩ := v
    dsimp only at hu hv
    subst s
    subst t
    exact (heatTail_discrete_convolution h ε r ξ b hij x y).1
  · have hz (z : ℝ) :
        (discreteHeatFactors h ε r ξ b i j z).1 u *
          (discreteHeatFactors h ε r ξ b i j z).2 v = 0 := by
      by_cases hl : ξ i < ξ j ∧ u.1 = i
      · have hr : ¬ (ξ i < ξ j ∧ v.1 = j) := fun hh => ho ⟨hl.1, hl.2, hh.2⟩
        simp only [discreteHeatFactors, hr, ite_false, mul_zero]
      · simp only [discreteHeatFactors, hl, ite_false, zero_mul]
    simp_rw [hz]
    exact integrable_zero _ _ _

private theorem packedLimit_continuumHeat_matched {m : ℕ}
    (ξ : Fin m → ℝ) {i j : Fin m} (hij : ξ i < ξ j) (x y : ℝ) :
    let f := fun z =>
      (continuumHeatFactors ξ i j z).1 (i, x) * (continuumHeatFactors ξ i j z).2 (j, y)
    Integrable f ∧ (∫ z, f z) =
      heatKernel ⟨ξ j - ξ i, sub_pos.mpr hij⟩ x y *
        (packedConjugatingWeight ξ (i, x) / packedConjugatingWeight ξ (j, y)) := by
  dsimp only
  let t : Positive := ⟨(ξ j - ξ i) / 2, div_pos (sub_pos.mpr hij) two_pos⟩
  let W := packedConjugatingWeight ξ (i, x) / packedConjugatingWeight ξ (j, y)
  have he (z : ℝ) :
      (continuumHeatFactors ξ i j z).1 (i, x) * (continuumHeatFactors ξ i j z).2 (j, y) =
        W * (heatKernel t x z * heatKernel t z y) := by
    simp only [continuumHeatFactors, hij, dite_true, ite_true]
    have hm : 0 < Real.sqrt (packedConjugatingWeight ξ (i, z) *
        packedConjugatingWeight ξ (j, z)) :=
      Real.sqrt_pos_of_pos (mul_pos (packedConjugatingWeight_pos ξ _) (packedConjugatingWeight_pos ξ
        _))
    dsimp only [W, t]
    field_simp [hm.ne']
  simp_rw [he]
  obtain ⟨hi, hv⟩ := heatTail_continuum_convolution t x y
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv, mul_comm W]
  congr 2
  exact Subtype.ext (by dsimp [t]; ring)

theorem packedLimit_continuumHeat_eval {m : ℕ} (ξ : Fin m → ℝ)
    (i j : Fin m) (u v : Fin m × ℝ) :
    Integrable (fun z =>
      (continuumHeatFactors ξ i j z).1 u * (continuumHeatFactors ξ i j z).2 v) := by
  by_cases hij : ξ i < ξ j
  · by_cases hu : u.1 = i
    · by_cases hv : v.1 = j
      · obtain ⟨s, x⟩ := u
        obtain ⟨t, y⟩ := v
        dsimp only at hu hv
        subst s
        subst t
        exact (packedLimit_continuumHeat_matched ξ hij x y).1
      · simp only [continuumHeatFactors, hij, dite_true, hv, ite_false, mul_zero];
        exact integrable_zero _ _ _
    · simp only [continuumHeatFactors, hij, dite_true, hu, ite_false, zero_mul];
      exact integrable_zero _ _ _
  · simp only [continuumHeatFactors, hij, dite_false, Pi.zero_apply, zero_mul];
    exact integrable_zero _ _ _

theorem packedLimit_discreteHeat_sum {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (packedSites h ε).card)
    (hl : ∀ i, ((labels i).val : ℤ) + 1 = observationLabel h ε r (ξ i) (b i))
    (ho : ∀ i j, labels j < labels i ↔ ξ i < ξ j) (u v : Fin m × ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∫ z,
      (discreteHeatFactors h ε r ξ b i j z).1 u * (discreteHeatFactors h ε r ξ b i j z).2 v) =
      (Real.sqrt ε.val)⁻¹ *
        (if labels v.1 < labels u.1 then qPower ((labels u.1).val - (labels v.1).val)
          (packedCell h ε (ξ v.1) (b v.1) v.2) (packedCell h ε (ξ u.1) (b u.1) u.2)
        else 0) * (packedConjugatingWeight ξ u / packedConjugatingWeight ξ v) := by
  classical
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1]
  · by_cases huv : ξ u.1 < ξ v.1
    · rw [ite_eq_left ((ho _ _).mpr huv)]
      obtain ⟨i, x⟩ := u
      obtain ⟨j, y⟩ := v
      simpa only [packedLabel_eq_succ_of_observationLabel h ε r _ _ _ (hl i),
        packedLabel_eq_succ_of_observationLabel h ε r _ _ _ (hl j), Nat.add_sub_add_right] using
        (heatTail_discrete_convolution h ε r ξ b huv x y).2
    · rw [ite_eq_right (fun hs => huv ((ho _ _).mp hs))]
      simp only [discreteHeatFactors, huv, false_and, ite_false, zero_mul, integral_zero, mul_zero]
  · intro j _ hj
    simp only [discreteHeatFactors, Ne.symm hj, and_false, ite_false, mul_zero, integral_zero]
  · simp
  · intro i _ hi
    simp only [discreteHeatFactors, Ne.symm hi, and_false, ite_false, zero_mul, integral_zero,
      Finset.sum_const_zero]
  · simp

theorem packedLimit_continuumHeat_sum {m : ℕ} (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∫ z,
      (continuumHeatFactors ξ i j z).1 u * (continuumHeatFactors ξ i j z).2 v) =
      (if huv : ξ u.1 < ξ v.1 then heatKernel ⟨ξ v.1 - ξ u.1, sub_pos.mpr huv⟩ u.2 v.2
        else 0) * (packedConjugatingWeight ξ u / packedConjugatingWeight ξ v) := by
  classical
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1]
  · by_cases huv : ξ u.1 < ξ v.1
    · rw [dite_eq_left huv]
      obtain ⟨i, x⟩ := u
      obtain ⟨j, y⟩ := v
      exact (packedLimit_continuumHeat_matched ξ huv x y).2
    · simp only [continuumHeatFactors, huv, dite_false, Pi.zero_apply, zero_mul, integral_zero]
  · intro j _ hj
    by_cases hij : ξ u.1 < ξ j
    · simp only [continuumHeatFactors, hij, dite_true, Ne.symm hj, ite_false, mul_zero,
      integral_zero]
    · simp only [continuumHeatFactors, hij, dite_false, Pi.zero_apply, zero_mul, integral_zero]
  · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : ξ i < ξ j
    · simp only [continuumHeatFactors, hij, dite_true, Ne.symm hi, ite_false, zero_mul,
      integral_zero]
    · simp only [continuumHeatFactors, hij, dite_false, Pi.zero_apply, zero_mul, integral_zero]
  · simp

theorem packedLimitRep_sum {m : ℕ} {ι : Type*} (b : Fin m → ℝ)
    (s : Finset ι) (K : ι → PackedLimitSite m → PackedLimitSite m → ℝ) (M : ι → ℝ)
    (h : ∀ i ∈ s, PackedLimitRep b (K i) (M i)) :
    PackedLimitRep b (∑ i ∈ s, K i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using packedLimitRep_zero b
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact packedLimitRep_add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem packedLimitRep_telescope {m : ℕ} (b : Fin m → ℝ)
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SigmaFinite ν]
    (A B a c : Θ → PackedLimitSite m → ℝ) (s : ℝ) (hs : s ^ 2 = 1)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (ha : Measurable (Function.uncurry a)) (hc : Measurable (Function.uncurry c))
    (hSq : ∀ᵐ p ∂ν, Integrable (fun u => A p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => B p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => a p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => c p u ^ 2) (fredholmMeasure b))
    (hEval : ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
      Integrable (fun p => A p u * B p v) ν ∧ Integrable (fun p => a p u * B p v) ν ∧
        Integrable (fun p => a p u * c p v) ν)
    (hMass : Integrable (fun p =>
      factorL2 (fredholmMeasure b) (A p - a p) * factorL2 (fredholmMeasure b) (B p) +
      factorL2 (fredholmMeasure b) (a p) * factorL2 (fredholmMeasure b) (B p - c p)) ν) :
    PackedLimitRep b (fun u v =>
      s * ((∫ p, A p u * B p v ∂ν) - ∫ p, a p u * c p v ∂ν))
      (∫ p, factorL2 (fredholmMeasure b) (A p - a p) * factorL2 (fredholmMeasure b) (B p) +
        factorL2 (fredholmMeasure b) (a p) * factorL2 (fredholmMeasure b) (B p - c p) ∂ν) := by
  let μ := fredholmMeasure b
  let : SigmaFinite μ := Fredholm.sigmaFinite_fredholmMeasure b
  let L := fun p => factorL2 μ (A p - a p) * factorL2 μ (B p)
  let R := fun p => factorL2 μ (a p) * factorL2 μ (B p - c p)
  have hn (f : PackedLimitSite m → ℝ) : 0 ≤ factorL2 μ f := Real.sqrt_nonneg _
  have hL : Integrable L ν :=
    hMass.mono' ((packedHitTail_factorL2_measurable μ (hA.sub ha)).mul
      (packedHitTail_factorL2_measurable μ hB)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        change ‖L p‖ ≤ L p + R p
        rw [Real.norm_of_nonneg (mul_nonneg (hn _) (hn _))]
        exact le_add_of_nonneg_right (mul_nonneg (hn _) (hn _)))
  have hR : Integrable R ν :=
    hMass.mono' ((packedHitTail_factorL2_measurable μ ha).mul
      (packedHitTail_factorL2_measurable μ (hB.sub hc))).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        change ‖R p‖ ≤ L p + R p
        rw [Real.norm_of_nonneg (mul_nonneg (hn _) (hn _))]
        exact le_add_of_nonneg_left (mul_nonneg (hn _) (hn _)))
  have hsub {F G : Θ → PackedLimitSite m → ℝ}
      (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) (p : Θ)
      (hf : Integrable (fun u => F p u ^ 2) μ) (hg : Integrable (fun u => G p u ^ 2) μ) :
      Integrable (fun u => (F p u - G p u) ^ 2) μ := by
    have hf' : AEStronglyMeasurable (F p) μ :=
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hg' : AEStronglyMeasurable (G p) μ :=
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq (hf'.sub hg')).mp
      (((memLp_two_iff_integrable_sq hf').mpr hf).sub ((memLp_two_iff_integrable_sq hg').mpr hg))
  have hsquare (x : ℝ) : (s * x) ^ 2 = x ^ 2 := by rw [mul_pow, hs, one_mul]
  have hnorm (f : PackedLimitSite m → ℝ) : factorL2 μ (fun x => s * f x) = factorL2 μ f := by
    simp only [factorL2, hsquare]
  let E := fun p u => s * ((A p - a p) u)
  let D := fun p => B p - c p
  let F := fun p u => s * a p u
  have h₁ (u) (hu : u ∈ Fredholm.thresholdSet b) (v) (hv : v ∈ Fredholm.thresholdSet b) :
      Integrable (fun p => E p u * B p v) ν := by
    obtain ⟨hAB, haB, _⟩ := hEval u hu v hv
    simpa only [E, mul_assoc, sub_mul, Pi.sub_apply] using (hAB.sub haB).const_mul s
  have h₂ (u) (hu : u ∈ Fredholm.thresholdSet b) (v) (hv : v ∈ Fredholm.thresholdSet b) :
      Integrable (fun p => F p u * D p v) ν := by
    obtain ⟨_, haB, hac⟩ := hEval u hu v hv
    simpa only [F, D, mul_assoc, mul_sub, Pi.sub_apply] using (haB.sub hac).const_mul s
  have hmE (p : Θ) : factorL2 (fredholmMeasure b) (E p) = factorL2 μ (A p - a p) :=
    hnorm (A p - a p)
  have hmF (p : Θ) : factorL2 (fredholmMeasure b) (F p) = factorL2 μ (a p) :=
    hnorm (a p)
  have hD (p : Θ) : D p = B p - c p := rfl
  have he : PackedLimitRep b (fun u v => ∫ p, E p u * B p v ∂ν) (∫ p, L p ∂ν) := by
    have h := packedLimitRep_factors b ν E B ((hA.sub ha).const_mul s) hB
      (hSq.mono fun p hp => by
        simpa only [E, hsquare, Pi.sub_apply] using hsub hA ha p hp.1 hp.2.2.1)
      (hSq.mono fun _ hp => hp.2.1) h₁
    simp_rw [hmE] at h
    exact h hL
  have hd : PackedLimitRep b (fun u v => ∫ p, F p u * D p v ∂ν) (∫ p, R p ∂ν) := by
    have h := packedLimitRep_factors b ν F D (ha.const_mul s) (hB.sub hc)
      (hSq.mono fun _ hp => by simpa only [F, hsquare] using hp.2.2.1)
      (hSq.mono fun p hp => by
        simpa only [hD, Pi.sub_apply] using hsub hB hc p hp.2.1 hp.2.2.2) h₂
    simp_rw [hmF, hD] at h
    exact h hR
  change PackedLimitRep b _ (∫ p, L p + R p ∂ν)
  rw [integral_add hL hR]
  refine packedLimitRep_congr (packedLimitRep_add he hd) fun u hu v hv => ?_
  obtain ⟨hAB, haB, hac⟩ := hEval u hu v hv
  simp only [Pi.add_apply, E, F, D, Pi.sub_apply, mul_assoc]
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub ((hAB.const_mul s)) (haB.const_mul s),
    integral_sub (haB.const_mul s) (hac.const_mul s)]
  simp only [integral_const_mul]
  ring

/-- The integrated product of the two heat factor norms. -/
noncomputable def packedLimitHeatMass {m : ℕ} (b : Fin m → ℝ)
    (F : ℝ → (PackedLimitSite m → ℝ) × (PackedLimitSite m → ℝ)) : ℝ :=
  ∫ z, factorL2 (fredholmMeasure b) (F z).1 * factorL2 (fredholmMeasure b) (F z).2

/-- An integrated factor-norm bound on the discrepancy between two heat representations. -/
noncomputable def packedLimitHeatError {m : ℕ} (b : Fin m → ℝ)
    (F G : ℝ → (PackedLimitSite m → ℝ) × (PackedLimitSite m → ℝ)) : ℝ :=
  ∫ z, factorL2 (fredholmMeasure b) ((F z).1 - (G z).1) * factorL2 (fredholmMeasure b) (F z).2 +
    factorL2 (fredholmMeasure b) (G z).1 * factorL2 (fredholmMeasure b) ((F z).2 - (G z).2)

private theorem packedLimit_heat_square {m : ℕ} (b : Fin m → ℝ)
    {f : PackedLimitSite m → ℝ} (hf : Measurable f) {C z : ℝ}
    (hh : ∀ u, f u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2)) :
    Integrable (fun u => f u ^ 2) (fredholmMeasure b) := by
  have h := (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable
    integrable_inv_one_add_sq
  have hi : Integrable (fun x : ℝ => (1 + (x - z) ^ 2)⁻¹) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using h
  have hc : Integrable (fun _ : Fin m => C / (1 + z ^ 2)) Measure.count := integrable_const _
  refine ((hc.mul_prod hi).mono_measure Measure.restrict_le_self).mono'
    (hf.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [div_eq_mul_inv] using hh u

private theorem packedLimit_heat_mixed {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {C : ℝ}
    (hfs : ∀ z, f z ^ 2 ≤ C / (1 + z ^ 2)) (hgs : ∀ z, g z ^ 2 ≤ C / (1 + z ^ 2)) :
    Integrable (fun z => f z * g z) := by
  refine (integrable_inv_one_add_sq.const_mul C).mono' (hf.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← div_eq_mul_inv]
  nlinarith only [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z), hfs z, hgs z]

private theorem packedLimit_heat_squares {m : ℕ} (b : Fin m → ℝ)
    (G : ℝ → (PackedLimitSite m → ℝ) × (PackedLimitSite m → ℝ)) {C : ℝ}
    (hG : Measurable (fun p : ℝ × PackedLimitSite m => (G p.1).1 p.2) ∧
      Measurable (fun p : ℝ × PackedLimitSite m => (G p.1).2 p.2))
    (hb : ∀ z (u : PackedLimitSite m),
      (G z).1 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) ∧
      (G z).2 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2)) (z : ℝ) :
    Integrable (fun u => (G z).1 u ^ 2) (fredholmMeasure b) ∧
    Integrable (fun u => (G z).2 u ^ 2) (fredholmMeasure b) := by
  let f : PackedLimitSite m → ℝ × PackedLimitSite m := fun u => (z, u)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact ⟨packedLimit_heat_square b (hG.1.comp hf) (fun u => (hb z u).1),
    packedLimit_heat_square b (hG.2.comp hf) (fun u => (hb z u).2)⟩

private theorem packedLimit_heat_comparison {m : ℕ} (b : Fin m → ℝ)
    (F G : ℝ → (PackedLimitSite m → ℝ) × (PackedLimitSite m → ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hfm : Measurable (fun p : ℝ × PackedLimitSite m => (F p.1).1 p.2) ∧
      Measurable (fun p : ℝ × PackedLimitSite m => (F p.1).2 p.2))
    (hgm : Measurable (fun p : ℝ × PackedLimitSite m => (G p.1).1 p.2) ∧
      Measurable (fun p : ℝ × PackedLimitSite m => (G p.1).2 p.2))
    (hb : ∀ z (u : PackedLimitSite m),
      (F z).1 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) ∧
      (F z).2 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2))
    (hgb : ∀ z (u : PackedLimitSite m),
      (G z).1 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) ∧
      (G z).2 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2))
    (hfe : ∀ u v, Integrable (fun z => (F z).1 u * (F z).2 v))
    (hge : ∀ u v, Integrable (fun z => (G z).1 u * (G z).2 v))
    (he : Integrable (fun z =>
      factorL2 (fredholmMeasure b) ((F z).1 - (G z).1) * factorL2 (fredholmMeasure b) (F z).2 +
      factorL2 (fredholmMeasure b) (G z).1 * factorL2 (fredholmMeasure b) ((F z).2 - (G z).2))) :
    PackedLimitRep b (fun u v =>
      (∫ z, (G z).1 u * (G z).2 v) - ∫ z, (F z).1 u * (F z).2 v) (packedLimitHeatError b F G) := by
  have hsq := packedLimit_heat_squares b F hfm hb
  have hgs := packedLimit_heat_squares b G hgm hgb
  have hb' (z u : ℝ) : C / (1 + z ^ 2) / (1 + (u - z) ^ 2) ≤ C / (1 + z ^ 2) :=
    div_le_self (by positivity) (by nlinarith [sq_nonneg (u - z)])
  have hev (u v : PackedLimitSite m) :
      Integrable (fun z => (F z).1 u * (F z).2 v) ∧
        Integrable (fun z => (G z).1 u * (F z).2 v) ∧
        Integrable (fun z => (G z).1 u * (G z).2 v) := by
    refine ⟨hfe u v, ?_,
      hge u v⟩
    exact packedLimit_heat_mixed (f := fun z => (G z).1 u) (g := fun z => (F z).2 v)
      (C := C) (hgm.1.comp (measurable_id.prodMk (measurable_const (a := u))))
      (hfm.2.comp (measurable_id.prodMk (measurable_const (a := v))))
      (fun z => (hgb z u).1.trans (hb' z u.2)) (fun z => (hb z v).2.trans (hb' z v.2))
  have hrep := packedLimitRep_telescope b volume
    (fun z => (F z).1) (fun z => (F z).2) (fun z => (G z).1) (fun z => (G z).2)
    (-1) (by norm_num) hfm.1 hfm.2 hgm.1 hgm.2
    (Eventually.of_forall fun z => ⟨(hsq z).1, (hsq z).2, (hgs z).1, (hgs z).2⟩)
    (fun u _ v _ => hev u v) he
  exact packedLimitRep_congr hrep (fun u _ v _ => by ring)

theorem packedLimit_heat_reps {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    let F := fun ε => discreteHeatFactors h ε r ξ b i j
    let G := continuumHeatFactors ξ i j
    let K := fun (H : ℝ → (PackedLimitSite m → ℝ) × (PackedLimitSite m → ℝ)) u v =>
      ∫ z, (H z).1 u * (H z).2 v
    PackedLimitRep b (fun u v => -K G u v) (packedLimitHeatMass b G) ∧
    (∀ᶠ ε in positiveAtZero, PackedLimitRep b (fun u v => K G u v - K (F ε) u v)
      (packedLimitHeatError b (F ε) G)) ∧
    Tendsto (fun ε => packedLimitHeatError b (F ε) G) positiveAtZero (𝓝 0) := by
  intro F G K
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  obtain ⟨C, hC, hbound⟩ := heatTail_discrete_sq_bound h r ξ b i j
  obtain ⟨hMass, hErr, hl⟩ := tendsto_heatFactors_differenceMass h r ξ b i j
  have hgm := heatTail_continuum_measurable ξ i j
  have hgb (z : ℝ) (u : PackedLimitSite m) :
      (G z).1 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) ∧
      (G z).2 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) := by
    obtain ⟨h₁, h₂⟩ := heatTail_discrete_tendsto h r ξ b i j z u
    exact ⟨le_of_tendsto (h₁.pow 2) (hbound.mono fun ε he => (he z u).1),
      le_of_tendsto (h₂.pow 2) (hbound.mono fun ε he => (he z u).2)⟩
  have hgs := packedLimit_heat_squares b G hgm hgb
  refine ⟨packedLimitRep_signed b volume (fun z => (G z).1) (fun z => (G z).2) hgm.1 hgm.2
    (Eventually.of_forall fun z => (hgs z).1) (Eventually.of_forall fun z => (hgs z).2)
    (fun u _ v _ => packedLimit_continuumHeat_eval ξ i j u v) hMass, ?_, hl⟩
  filter_upwards [hbound, hErr] with ε hb he
  have hfm := heatTail_discrete_measurable h ε r ξ b i j
  exact packedLimit_heat_comparison b (F ε) G hC.le hfm hgm hb hgb
    (packedLimit_discreteHeat_eval h ε r ξ b i j) (packedLimit_continuumHeat_eval ξ i j) he.2

end KPZDirectedLandscape.TASEP

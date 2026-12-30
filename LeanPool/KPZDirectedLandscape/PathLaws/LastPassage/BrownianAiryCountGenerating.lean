/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmConvergence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryKernelLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSeparation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathFiniteEvaluations
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # Brownian airy count generating -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology Function NNReal ENNReal

namespace PathLaws

open Classical in
/-- Cutting both arguments preserves a Fredholm determinant when the original
kernel already has zero columns outside the cut, as in
`integral_box_fredholm_coefficient`. -/
theorem fredholm_det_cut_of_zero_columns {X : Type*} (S : Set X)
    (K : X → X → ℝ) (hzero : ∀ x y, y ∉ S → K x y = 0)
    (m : ℕ) (z : Fin m → X) :
    (Matrix.of fun i j => if z i ∈ S ∧ z j ∈ S then K (z i) (z j) else 0).det =
      (Matrix.of fun i j => K (z i) (z j)).det := by
  classical
  -- On tuples inside the cut, the two matrices agree entrywise.
  by_cases hz : ∀ i, z i ∈ S
  · congr 1
    ext i j
    simp [hz]
  · -- Otherwise the corresponding column vanishes in both determinants.
    obtain ⟨j, hj⟩ := not_forall.mp hz
    rw [Matrix.det_eq_zero_of_column_eq_zero j, Matrix.det_eq_zero_of_column_eq_zero j]
    · intro i
      exact hzero _ _ hj
    · intro i
      simp [hj]

end PathLaws

namespace PathLaws.DL

open Classical in
/-- The count mask in `brownianChamberEntranceHistoryLaw_edge_fredholm_count`
is one below every threshold. -/
theorem brownian_count_mask_eq_one_below {r : ℕ} (u z : Fin r → ℝ) (a v : ℝ)
    (ha : ∀ j, a ≤ u j) (hv : v < a) :
    (∏ j : Fin r, if u j < v then z j else 1) = 1 := by
  -- Every threshold test fails, including when a threshold equals the cutoff.
  apply Finset.prod_eq_one
  intro j _
  simp [not_lt.mpr (le_trans hv.le (ha j))]

end PathLaws.DL

namespace PathLaws

open Classical in
/-- Column Jacobians and diagonal conjugation in a Fredholm coefficient,
using `Matrix.det_mul_row` and `Matrix.det_mul_column`. -/
theorem fredholm_det_column_conjugation (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (c j : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) :
    (Matrix.of fun i k => (c i)⁻¹ * (c k * j k * A i k)).det =
      (∏ k, j k) * A.det := by
  -- Extract row factors and then column factors from the determinant.
  have hrow := Matrix.det_mul_column (fun i : Fin m => (c i)⁻¹)
    (Matrix.of fun i k => (c k * j k) * A i k)
  have hcol := Matrix.det_mul_row (fun k : Fin m => c k * j k) A
  simp only [Matrix.of_apply] at hrow
  rw [hrow, hcol]
  -- The conjugating factors cancel in the product, including repeated clocks.
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [← mul_assoc, inv_mul_cancel₀ (hc _), one_mul]

end PathLaws

namespace PathLaws

open Classical in
private theorem affine_volume_map (a b : ℝ) (ha : 0 < a) :
    (volume : Measure ℝ).map (fun x => a * x + b) =
      ENNReal.ofReal a⁻¹ • volume := by
  -- Dilate Lebesgue measure and then translate it.
  rw [show (fun x => a * x + b) = (fun x => x + b) ∘ (fun x => a * x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha), Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
open Classical in
/-- The clock-fiber affine Jacobian transports the height coordinates in DOV `T:airy-line`. -/
theorem affine_count_product_integral {I : Type*} [Finite I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (m : ℕ)
    (a b : I → ℝ) (ha : ∀ l, 0 < a l)
    (F G : (Fin m → I × ℝ) → ℝ)
    (hF : Integrable F (Measure.pi fun _ => Measure.count.prod volume))
    (hG : ∀ x, G x = (∏ i, a (x i).1) *
      F (fun i => ((x i).1, a (x i).1 * (x i).2 + b (x i).1))) :
    Integrable G (Measure.pi fun _ => Measure.count.prod volume) ∧
      (∫ x, G x ∂(Measure.pi fun _ => Measure.count.prod volume)) =
        ∫ x, F x ∂(Measure.pi fun _ => Measure.count.prod volume) := by
  classical
  let := Fintype.ofFinite I
  let μ : Measure (I × ℝ) := Measure.count.prod volume
  let ν : Measure (Fin m → I × ℝ) := Measure.pi fun _ => μ
  let S (l : Fin m → I) : Set (Fin m → I × ℝ) :=
    Set.univ.pi fun i => {(l i)} ×ˢ (Set.univ : Set ℝ)
  let T (p : I × ℝ) := (p.1, a p.1 * p.2 + b p.1)
  let U (x : Fin m → I × ℝ) := fun i => T (x i)
  -- Partition the tuple space by its entire vector of clock labels.
  have hS (l : Fin m → I) : MeasurableSet (S l) :=
    MeasurableSet.univ_pi fun _ => (measurableSet_singleton _).prod MeasurableSet.univ
  have hmem (l : Fin m → I) (x : Fin m → I × ℝ) :
      x ∈ S l ↔ (fun i => (x i).1) = l := by
    simp [S, funext_iff]
  have hcover : (⋃ l, S l) = Set.univ := by
    ext x
    simp [hmem]
  have hdis : Pairwise (Disjoint on S) := by
    intro l l' hne
    exact Set.disjoint_left.mpr fun x hx hx' =>
      hne (((hmem l x).mp hx).symm.trans ((hmem l' x).mp hx'))
  have hT : Measurable T := by
    apply measurable_fst.prodMk
    exact (((measurable_of_finite a).comp measurable_fst).mul measurable_snd).add
      ((measurable_of_finite b).comp measurable_fst)
  have hU : Measurable U := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  let R (l : I) := μ.restrict ({l} ×ˢ (Set.univ : Set ℝ))
  have hR (l : I) : R l = (volume : Measure ℝ).map (Prod.mk l) := by
    dsimp [R, μ]
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
      Measure.count_singleton, one_smul, Measure.dirac_prod]
  -- On a single clock fiber the affine map has constant slope.
  have hmap (l : I) : (R l).map T = ENNReal.ofReal (a l)⁻¹ • R l := by
    rw [hR, Measure.map_map hT (by fun_prop)]
    change volume.map (Prod.mk l ∘ (fun x => a l * x + b l)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), affine_volume_map _ _ (ha l),
      Measure.map_smul _ (by fun_prop)]
  have hfin (l : I) : SigmaFinite ((R l).map T) := by
    rw [hmap, show ENNReal.ofReal (a l)⁻¹ = ((Real.toNNReal (a l)⁻¹ : ℝ≥0) : ℝ≥0∞) from rfl]
    change SigmaFinite ((Real.toNNReal (a l)⁻¹) •
      μ.restrict ({l} ×ˢ (Set.univ : Set ℝ)))
    infer_instance
  have hpush (l : Fin m → I) : (ν.restrict (S l)).map U =
      (∏ i, ENNReal.ofReal (a (l i))⁻¹) • ν.restrict (S l) := by
    let (i : Fin m) := hfin (l i)
    dsimp only [ν, S]
    rw [Measure.restrict_pi_pi]
    rw [show (Measure.pi fun i => R (l i)).map U = _ from
      Measure.pi_map_pi (f := fun _ => T) (fun _ => hT.aemeasurable)]
    simp_rw [hmap]
    let (i : Fin m) : SigmaFinite (ENNReal.ofReal (a (l i))⁻¹ • R (l i)) :=
      hmap (l i) ▸ hfin (l i)
    apply Measure.pi_eq
    intro s _
    simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, R]
  -- Multiply by the reciprocal of the pushforward density on each fiber.
  have hfiber (l : Fin m → I) :
      IntegrableOn G (S l) ν ∧ (∫ x in S l, G x ∂ν) = ∫ x in S l, F x ∂ν := by
    let J : ℝ := ∏ i, a (l i)
    have hJ : 0 < J := Finset.prod_pos fun i _ => ha (l i)
    have hd : (∏ i, ENNReal.ofReal (a (l i))⁻¹) = ENNReal.ofReal J⁻¹ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (inv_pos.mpr (ha (l i))).le)]
      simp [J, Finset.prod_inv_distrib]
    have hm : Integrable F ((ν.restrict (S l)).map U) := by
      rw [hpush, hd]
      exact (hF.mono_measure Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top
    have he : (fun x => J * F (U x)) =ᵐ[ν.restrict (S l)] G := by
      filter_upwards [ae_restrict_mem (hS l)] with x hx
      rw [hG x]
      change (∏ i, a (l i)) * F (U x) = (∏ i, a (x i).1) * F (U x)
      congr 1
      exact Finset.prod_congr rfl fun i _ => congrArg a (congrFun ((hmem l x).mp hx) i).symm
    refine ⟨((hm.comp_measurable hU).const_mul J).congr he, ?_⟩
    rw [← integral_congr_ae he, integral_const_mul,
      ← integral_map hU.aemeasurable hm.aestronglyMeasurable,
      hpush, hd, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hJ).le]
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
  -- Sum over all clock vectors, including the unique empty vector at degree zero.
  have hIG : Integrable G ν := by
    rw [← integrableOn_univ, ← hcover, integrableOn_finite_iUnion]
    exact fun l => (hfiber l).1
  refine ⟨hIG, ?_⟩
  change (∫ x, G x ∂ν) = ∫ x, F x ∂ν
  calc
    (∫ x, G x ∂ν) = ∑ l, ∫ x in S l, G x ∂ν := by
      simpa only [hcover, Measure.restrict_univ] using
        integral_iUnion_fintype hS hdis (fun l => (hfiber l).1)
    _ = ∑ l, ∫ x in S l, F x ∂ν :=
      Finset.sum_congr rfl fun l _ => (hfiber l).2
    _ = ∫ x, F x ∂ν := by
      symm
      simpa only [hcover, Measure.restrict_univ] using
        integral_iUnion_fintype hS hdis (fun _ => hF.integrableOn)

end PathLaws

namespace PathLaws.DL

open Classical in
/-- The finite chamber count formula of
`brownianChamberEntranceHistoryLaw_hermite_fredholm_count` in the physical
height coordinate of DOV §2, with the exponential gauge and column Jacobian. -/
theorem brownianChamberEntranceHistoryLaw_edge_fredholm_count (N k r : ℕ)
    (hN : 0 < N) (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun l : Fin (k + 1) => t l)) (y : Fin (k + 1) → ℝ)
    (htime : ∀ l : Fin (k + 1), (t l : ℝ) = 1 + 2 * y l * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ l j, 0 ≤ z l j) (hz₁ : ∀ l j, z l j ≤ 1) :
    let h := (N : ℝ) ^ (-(1 / 3 : ℝ))
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let center (l : Fin (k + 1)) := 2 * Real.sqrt (N : ℝ) + 2 * y l * (N : ℝ) ^ (1 / 6 : ℝ)
    let φ (l : Fin (k + 1)) (v : ℝ) :=
      (center l + Real.sqrt h * v) / Real.sqrt (t l : ℝ)
    let q (l : Fin (k + 1)) (v : ℝ) := ∏ j : Fin r, if u l j < v then z l j else 1
    let H (Y : Fin (k + 1) → BrownianChamber N) :=
      ∏ l : Fin (k + 1), ∏ j : Fin r, (z l j) ^
        (Finset.univ.filter (fun i : Fin N => center l + Real.sqrt h * u l j < (Y l).val i)).card
    let K (x w : X) := Real.exp ((N : ℝ) * (s w.1 - s x.1)) *
      (Real.sqrt h / Real.sqrt (1 + 2 * y w.1 * h)) *
      hermiteExtendedFiniteKernel N (s w.1 - s x.1) (φ x.1 x.2) (φ w.1 w.2) * (1 - q w.1 w.2)
    Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1)) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ) := by
  classical
  intro h X μ s center φ q H K
  -- Normalize the physical thresholds at each positive Brownian observation time.
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have htpos (l : Fin (k + 1)) : 0 < (t l : ℝ) := by
    exact_mod_cast ht.trans_le (hs.monotone (Fin.zero_le l))
  let a (l : Fin (k + 1)) := Real.sqrt h / Real.sqrt (t l : ℝ)
  let b (l : Fin (k + 1)) := center l / Real.sqrt (t l : ℝ)
  have ha (l : Fin (k + 1)) : 0 < a l :=
    div_pos (Real.sqrt_pos.mpr hh) (Real.sqrt_pos.mpr (htpos l))
  have haff (l : Fin (k + 1)) (v : ℝ) : a l * v + b l = φ l v := by
    simp only [a, b, φ, add_div, div_mul_eq_mul_div]
    ring
  have htest (l : Fin (k + 1)) (v w : ℝ) : φ l v < φ l w ↔ v < w := by
    rw [← haff, ← haff, add_lt_add_iff_right, mul_lt_mul_iff_right₀ (ha l)]
  obtain ⟨hHI, hFI, hsum, hEq⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_fredholm_count N k r t ht hs
      (fun l j => φ l (u l j)) z hz₀ hz₁
  let L (x w : X) := hermiteExtendedFiniteKernel N (s w.1 - s x.1) x.2 w.2 *
    (1 - ∏ j : Fin r, if φ w.1 (u w.1 j) < w.2 then z w.1 j else 1)
  have hH (Y : Fin (k + 1) → BrownianChamber N) :
      (∏ l : Fin (k + 1), ∏ j : Fin r, (z l j) ^
        (Finset.univ.filter (fun i : Fin N =>
          φ l (u l j) < (Y l).val i / Real.sqrt (t l : ℝ))).card) = H Y := by
    simp only [H, φ, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (htpos _))]
  -- Match the masks entrywise and cancel the exponential gauge in the determinant.
  have hdet (m : ℕ) (x : Fin m → X) :
      (Matrix.of fun i j => K (x i) (x j)).det = (∏ i, a (x i).1) *
        (Matrix.of fun i j => L ((x i).1, a (x i).1 * (x i).2 + b (x i).1)
          ((x j).1, a (x j).1 * (x j).2 + b (x j).1)).det := by
    let A : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => L ((x i).1, φ (x i).1 (x i).2) ((x j).1, φ (x j).1 (x j).2)
    let c (i : Fin m) := Real.exp ((N : ℝ) * s (x i).1)
    have hentry : (Matrix.of fun i j => K (x i) (x j)) =
        Matrix.of fun i j => (c i)⁻¹ * (c j * a (x j).1 * A i j) := by
      ext i j
      simp only [Matrix.of_apply, K, A, L, q, htest, c, mul_sub, Real.exp_sub, a, htime, h]
      ring
    rw [hentry, fredholm_det_column_conjugation _ _ _ _ (fun _ => Real.exp_ne_zero _)]
    simp only [haff, A]
  -- Transport each coefficient before applying the chamber generating-function identity.
  have hcoef (m : ℕ) := affine_count_product_integral m a b ha
    (fun x : Fin m → X => (Matrix.of fun i j => L (x i) (x j)).det)
    (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det) (hFI m) (hdet m)
  have hcoeff (m : ℕ) :
      (∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)) =
      ∫ x : Fin m → X, (Matrix.of fun i j => L (x i) (x j)).det ∂(Measure.pi fun _ => μ) :=
    (hcoef m).2
  exact ⟨by simpa only [hH] using hHI, fun m => (hcoef m).1,
    by simpa only [hcoeff] using hsum, by simpa only [hH, hcoeff] using hEq⟩

open Classical in
/-- The three exponential factors in `brownian_positive_time_uniform_bound` and
`brownian_nonpos_time_uniform_bound` have a square-integrable positive extension
below the cutoff. -/
theorem cutoff_exponential_weight_square_integrable
    (b c₁ c₂ c₃ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    Integrable (fun u : ℝ =>
      (if b ≤ u then Real.exp (-c₁ * u) + Real.exp (-c₂ * u) + Real.exp (-c₃ * u)
       else Real.exp u) ^ 2) := by
  let f (u : ℝ) := (if b ≤ u then
    Real.exp (-c₁ * u) + Real.exp (-c₂ * u) + Real.exp (-c₃ * u) else Real.exp u) ^ 2
  let g (u : ℝ) := Real.exp (-c₁ * u) + Real.exp (-c₂ * u) + Real.exp (-c₃ * u)
  -- Doubling the decay exponent makes each square integrable above the cutoff.
  have hsq (c : ℝ) (hc : 0 < c) :
      IntegrableOn (fun u : ℝ => Real.exp (-c * u) ^ 2) (Set.Ici b) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    convert exp_neg_integrableOn_Ioi b (b := 2 * c) (by positivity) using 1
    funext u
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  -- Bound the cross terms by the sum of the three squares.
  have hg : IntegrableOn (fun u => g u ^ 2) (Set.Ici b) := by
    have hi := (((hsq c₁ h₁).add (hsq c₂ h₂)).add (hsq c₃ h₃)).const_mul (3 : ℝ)
    apply hi.mono' (show Continuous (fun u => g u ^ 2) by unfold g; fun_prop).aestronglyMeasurable
    filter_upwards with u
    simp only [Real.norm_of_nonneg (sq_nonneg _), g, Pi.add_apply]
    nlinarith only [sq_nonneg (Real.exp (-c₁ * u) - Real.exp (-c₂ * u)),
      sq_nonneg (Real.exp (-c₂ * u) - Real.exp (-c₃ * u)),
      sq_nonneg (Real.exp (-c₁ * u) - Real.exp (-c₃ * u))]
  -- Reflect the negative exponential tail to integrate the extension below b.
  have hleft : IntegrableOn (fun u : ℝ => Real.exp u ^ 2) (Set.Iio b) := by
    have h := ((MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (exp_neg_integrableOn_Ioi (-b) (b := 2) (by norm_num)))
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi (-b) = Set.Iio b := by
      ext u
      change -b < -u ↔ u < b
      constructor <;> intro hu <;> linarith
    rw [hset] at h
    convert h using 1
    funext u
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  -- Combine the two pieces on their complementary half-lines.
  have hr : IntegrableOn f (Set.Ici b) :=
    hg.congr_fun (fun _ hu => by simp [f, g, Set.mem_Ici.mp hu]) measurableSet_Ici
  have hl : IntegrableOn f (Set.Iio b) :=
    hleft.congr_fun (fun _ hu => by simp [f, not_le_of_gt (Set.mem_Iio.mp hu)]) measurableSet_Iio
  have hu := hr.union hl
  rwa [Set.Ici_union_Iio, integrableOn_univ] at hu
open Classical in
/-- The rationalized stationary coordinate of DOV §2, `T:airy-line`. -/
theorem edge_stationary_coordinate (n : ℕ) (hn : 0 < n) (y u : ℝ) :
    let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
    0 < 1 + 2*y*h →
    (2*Real.sqrt n + 2*y*(n : ℝ)^(1/6 : ℝ) + Real.sqrt h*u) /
        Real.sqrt (1 + 2*y*h) =
      2*Real.sqrt n + Real.sqrt h *
        ((u + 2*y^2/(1+y*h+Real.sqrt (1+2*y*h))) / Real.sqrt (1+2*y*h)) := by
  intro h ht
  -- Express the physical height in units of the positive edge scale.
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := Real.rpow_pos_of_pos hn' _
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have he (a : ℝ) : Real.sqrt h * (n : ℝ)^a = (n : ℝ)^(a - 1/6) := by
    dsimp only [h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
    congr 1
    ring
  have hb : Real.sqrt h * Real.sqrt n = (n : ℝ)^(1/3 : ℝ) := by
    rw [Real.sqrt_eq_rpow (n : ℝ), he]
    congr 1
    ring
  have hc : (n : ℝ)^(1/3 : ℝ) * h = 1 := by
    dsimp only [h]
    rw [← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]
  have hd : Real.sqrt h * Real.sqrt n * h = 1 := by rw [hb, hc]
  -- Rationalize the normalized threshold using the accepted coordinate identity.
  rw [brownian_edge_threshold_eq h y u hh.ne' ht]
  have hj : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hcenter : Real.sqrt n * h = (n : ℝ)^(1/6 : ℝ) := by
    dsimp only [h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']
    congr 1
    ring
  have hslope : Real.sqrt h / h^2 = Real.sqrt n := by
    apply (div_eq_iff (pow_ne_zero 2 hh.ne')).mpr
    linear_combination -Real.sqrt h * hd + Real.sqrt n * h * hj
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, hslope, ← hcenter]
  field_simp [(Real.sqrt_pos.mpr ht).ne']
  linear_combination u * (div_eq_iff (pow_ne_zero 2 hh.ne')).mp hslope

open Classical in
/-- The cutoff finite count kernel in the coordinates and scaling of DOV §2,
`T:airy-line`, has a common square-integrable envelope. Lean derives its
threshold-mask cutoff and envelope from the accepted Brownian branch bounds;
the coefficient convergence is supplied by `tendsto_fredholm_expansion`. -/
theorem brownian_edge_count_cutoff_uniform_bound {k r : ℕ}
    (y : Fin (k + 1) → ℝ) (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ l j, 0 ≤ z l j) (hz₁ : ∀ l j, z l j ≤ 1) (b : ℝ) :
    ∃ C c₁ c₂ c₃ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      let w (v : ℝ) := if b ≤ v then
        Real.exp (-c₁*v) + Real.exp (-c₂*v) + Real.exp (-c₃*v) else Real.exp v
      Integrable (fun v => w v ^ 2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x x' : Fin (k + 1) × ℝ,
        let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
        let t (l : Fin (k + 1)) := 1 + 2*y l*h
        let s (l : Fin (k + 1)) := Real.log (t l) / 2
        let φ (l : Fin (k + 1)) (v : ℝ) :=
          (2*Real.sqrt n + 2*y l*(n : ℝ)^(1/6 : ℝ) + Real.sqrt h*v) / Real.sqrt (t l)
        let q (l : Fin (k + 1)) (v : ℝ) := ∏ j : Fin r, if u l j < v then z l j else 1
        0 < t x.1 ∧ 0 < t x'.1 ∧
        |if b ≤ x.2 ∧ b ≤ x'.2 then
          Real.exp ((n : ℝ)*(s x'.1-s x.1)) * (Real.sqrt h / Real.sqrt (t x'.1)) *
            hermiteExtendedFiniteKernel n (s x'.1-s x.1) (φ x.1 x.2) (φ x'.1 x'.2) *
            (1-q x'.1 x'.2) else 0| ≤ C * w x.2 * w x'.2 := by
  classical
  let T := ∑ l, |y l|
  let M := max 0 (-b)
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := le_max_left _ _
  have hy (l : Fin (k + 1)) : |y l| ≤ T :=
    Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ l)
  obtain ⟨δ, hδ, _, hgap, _⟩ := exists_airy_clock_gap y (fun _ : Fin 0 => 0)
  obtain ⟨_, hq₀, hq₁, _⟩ := hermiteMultitimeThresholdMask_facts 0 k r u z hz₀ hz₁
  obtain ⟨Cp, cp, hCp, hcp, _, hp⟩ := brownian_positive_time_uniform_bound T M δ hT hM hδ
  obtain ⟨Cm, cm, hCm, hcm, _, hm⟩ := brownian_nonpos_time_uniform_bound T M hM
  refine ⟨2 * max Cp Cm, cp, δ/16, cm, by positivity, hcp, by positivity, hcm,
    cutoff_exponential_weight_square_integrable b cp (δ/16) cm hcp (by positivity) hcm, ?_⟩
  -- Use the DOV §2 edge clocks and bound the column Jacobian on their common window.
  have hhlim : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hsmall : ∀ᶠ n : ℕ in atTop, 2*T*((n : ℝ)^(-(1 / 3 : ℝ))) ≤ 1/2 := by
    have ht := hhlim.const_mul (2*T)
    rw [mul_zero] at ht
    exact (ht.eventually_lt_const (by norm_num)).mono fun _ hn => hn.le
  filter_upwards [hp, hm, hsmall, eventually_gt_atTop 0] with n hpn hmn hsn hn
  intro x x' h t s φ q
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have ht (l : Fin (k + 1)) : 1/2 ≤ t l ∧ 1/2 ≤ Real.sqrt (t l) :=
    let hb := brownian_edge_threshold_uniform T M h hM hh.le hsn (y l) (-M) (hy l) le_rfl
    ⟨hb.1, hb.2.1⟩
  have htpos (l : Fin (k + 1)) : 0 < t l := lt_of_lt_of_le (by norm_num) (ht l).1
  refine ⟨htpos _, htpos _, ?_⟩
  -- For the coefficient argument, the spatial cutoff makes unsupported entries zero.
  by_cases hb : b ≤ x.2 ∧ b ≤ x'.2
  · rw [ite_eq_left hb, ite_eq_left hb.1, ite_eq_left hb.2]
    have hb₀ : -M ≤ b := neg_le.mp (le_max_right 0 (-b))
    let d := (Real.log (t x'.1) - Real.log (t x.1)) / (2*h)
    have hd : d*h = s x'.1-s x.1 := by dsimp [d, s]; field_simp [hh.ne']
    have hφ (l : Fin (k + 1)) (v : ℝ) := edge_stationary_coordinate n hn (y l) v (htpos l)
    let A := Real.sqrt h * Real.exp ((n : ℝ)*(s x'.1-s x.1)) *
      hermiteExtendedFiniteKernel n (s x'.1-s x.1) (φ x.1 x.2) (φ x'.1 x'.2)
    let E (v : ℝ) := Real.exp (-cp*v) + Real.exp (-(δ/16)*v)
    let F (v : ℝ) := Real.exp (-cm*v)
    let P (p : Fin (k + 1) × ℝ) := 2*Real.sqrt n + Real.sqrt h *
      ((p.2 + 2*y p.1^2/(1+y p.1*h+Real.sqrt (t p.1))) / Real.sqrt (t p.1))
    have hE (v : ℝ) : E v ≤ E v + F v := le_add_of_nonneg_right (Real.exp_nonneg _)
    have hF (v : ℝ) : F v ≤ E v + F v := le_add_of_nonneg_left (by unfold E; positivity)
    have hw (v : ℝ) : 0 ≤ E v + F v := by unfold E F; positivity
    -- Apply the separated-clock bound and the occupied bound to their respective branches.
    have hA : |A| ≤ max Cp Cm * (E x.2 + F x.2) * (E x'.2 + F x'.2) := by
      by_cases hlt : y x.1 < y x'.1
      · have hp' := (hpn (y x.1) (y x'.1) x.2 x'.2 (hy _) (hy _) ((hgap _ _).resolve_left
        (not_le.mpr (sub_pos.mpr hlt)))
          (hb₀.trans hb.1) (hb₀.trans hb.2)).2
        simp only [neg_div] at hp'
        change |Real.sqrt h * Real.exp ((n : ℝ)*(d*h)) *
          hermiteExtendedFiniteKernel n (d*h) (P x) (P x')| ≤ _ at hp'
        rw [hd, ← show φ x.1 x.2 = P x from hφ x.1 x.2,
          ← show φ x'.1 x'.2 = P x' from hφ x'.1 x'.2] at hp'
        exact hp'.trans (mul_le_mul (mul_le_mul (le_max_left Cp Cm) (hE x.2)
          (by positivity) (hCp.le.trans (le_max_left _ _)))
          (hE x'.2) (by positivity) (mul_nonneg (hCp.le.trans (le_max_left _ _)) (hw _)))
      · have hm' := (hmn (y x.1) (y x'.1) x.2 x'.2 (hy _) (hy _) (le_of_not_gt hlt)
          (hb₀.trans hb.1) (hb₀.trans hb.2)).2
        simp only [neg_div] at hm'
        change |Real.sqrt h * Real.exp ((n : ℝ)*(d*h)) *
          hermiteExtendedFiniteKernel n (d*h) (P x) (P x')| ≤ _ at hm'
        rw [hd, ← show φ x.1 x.2 = P x from hφ x.1 x.2,
          ← show φ x'.1 x'.2 = P x' from hφ x'.1 x'.2,
          mul_add, Real.exp_add, ← mul_assoc] at hm'
        exact hm'.trans (mul_le_mul (mul_le_mul (le_max_right Cp Cm) (hF x.2)
          (Real.exp_nonneg _) (hCm.le.trans (le_max_right _ _)))
          (hF x'.2) (Real.exp_nonneg _) (mul_nonneg (hCm.le.trans (le_max_right _ _)) (hw _)))
    -- The count multiplier is in [0,1] and the remaining column factor is at most two.
    have hinv : (Real.sqrt (t x'.1))⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (htpos _))).mpr
      linarith [(ht x'.1).2]
    -- The separable entry bound is the input to Fredholm determinant domination.
    calc
      _ = |A| * (Real.sqrt (t x'.1))⁻¹ * (1-q x'.1 x'.2) := by
        rw [show Real.exp ((n : ℝ)*(s x'.1-s x.1)) * (Real.sqrt h / Real.sqrt (t x'.1)) *
            hermiteExtendedFiniteKernel n (s x'.1-s x.1) (φ x.1 x.2) (φ x'.1 x'.2) *
            (1-q x'.1 x'.2) = A * (Real.sqrt (t x'.1))⁻¹ * (1-q x'.1 x'.2) by
          dsimp [A]; rw [div_eq_mul_inv]; ring, abs_mul (A * _), abs_mul A,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_nonneg (sub_nonneg.mpr (hq₁ _
            _))]
      _ ≤ (max Cp Cm * (E x.2 + F x.2) * (E x'.2 + F x'.2)) * 2 * 1 := by
        gcongr
        · exact sub_nonneg.mpr (hq₁ _ _)
        · exact sub_le_self _ (hq₀ _ _)
      _ = _ := by dsimp [E, F]; ring
  · have hw (v : ℝ) : 0 ≤ (if b ≤ v then
        Real.exp (-cp*v) + Real.exp (-(δ/16)*v) + Real.exp (-cm*v) else Real.exp v) := by
      split_ifs <;> positivity
    simpa only [hb, ↓reduceIte, abs_zero] using
      mul_nonneg (mul_nonneg (show 0 ≤ 2 * max Cp Cm by positivity) (hw x.2)) (hw x'.2)

open Classical in
/-- The actual reversed melon evaluations have the ambient chamber history law,
by DOV SS:brownian and `brownianChamberEntranceContinuousLaw_history`. -/
theorem brownianMelonLaw_reversed_history (N k : ℕ) (t : ℕ → ℝ≥0)
    (ht : ∀ l : Fin (k + 1), 0 < t l)
    (hs : StrictMono (fun l : Fin (k + 1) => t l)) :
    (brownianMelonLaw N : Measure (Fin N → NonnegativePath)).map
      (fun w (l : Fin (k + 1)) i => w (Fin.rev i) (t l)) =
      (brownianChamberEntranceHistoryLaw N t (k + 1)).map
        (fun Y l => (Y l).val) := by
  -- Push the melon onto positive paths, reversing the rows to put them in chamber order.
  let R (w : Fin N → NonnegativePath) :=
    brownianChamberEntrancePositiveRestrict (fun i => w (Fin.rev i))
  have hR : Measurable R := (measurable_brownianChamberEntrancePositiveRestrict N).comp
    (Measurable.of_eval fun i => measurable_pi_apply (Fin.rev i))
  let P := ProbabilityMeasure.map (brownianMelonLaw N) R
  have hP (a q : ℝ≥0) (ha : 0 < a) :
      (P : Measure _).map (brownianChamberEntranceGlobalRestrict a q ha) =
        brownianChamberEntranceWindow N a q := by
    -- Every relative window of this pushforward is the accepted entrance window.
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_brownianChamberEntranceGlobalRestrict a q ha) hR]
    exact brownianMelonLaw_reversed_entranceWindow N a q ha
  -- Evaluate on the strictly increasing positive clocks.
  have he := brownianChamberEntranceContinuousLaw_history P hP t k ht hs
  have hEval : Measurable (fun (X : Fin N → C({t : ℝ≥0 // 0 < t}, ℝ))
      (j : Fin (k + 1)) i => X i ⟨t j, ht j⟩) :=
    Measurable.of_eval fun j => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval (⟨t j, ht j⟩ : {t : ℝ≥0 // 0 < t})).comp (measurable_pi_apply
        i)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hEval hR] at he
  exact he

open Classical in
/-- The actual Brownian melon upper-count PGF in the DOV §2 edge coordinates,
obtained from `brownianChamberEntranceHistoryLaw_edge_fredholm_count`. -/
theorem brownianMelonLaw_edge_fredholm_count (N k r : ℕ)
    (hN : 0 < N) (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun l : Fin (k + 1) => t l)) (y : Fin (k + 1) → ℝ)
    (htime : ∀ l : Fin (k + 1), (t l : ℝ) = 1 + 2 * y l * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (u z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ l j, 0 ≤ z l j) (hz₁ : ∀ l j, z l j ≤ 1) :
    let h := (N : ℝ) ^ (-(1 / 3 : ℝ))
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let center (l : Fin (k + 1)) := 2 * Real.sqrt (N : ℝ) + 2 * y l * (N : ℝ) ^ (1 / 6 : ℝ)
    let φ (l : Fin (k + 1)) (v : ℝ) :=
      (center l + Real.sqrt h * v) / Real.sqrt (t l : ℝ)
    let q (l : Fin (k + 1)) (v : ℝ) := ∏ j : Fin r, if u l j < v then z l j else 1
    let H (w : Fin N → NonnegativePath) :=
      ∏ l : Fin (k + 1), ∏ j : Fin r, (z l j) ^
        (Finset.univ.filter (fun i : Fin N => u l j < (w i (t l) - center l) / Real.sqrt h)).card
    let K (x w : X) := Real.exp ((N : ℝ) * (s w.1 - s x.1)) *
      (Real.sqrt h / Real.sqrt (1 + 2 * y w.1 * h)) *
      hermiteExtendedFiniteKernel N (s w.1 - s x.1) (φ x.1 x.2) (φ w.1 w.2) * (1 - q w.1 w.2)
    Integrable H ((brownianMelonLaw N : Measure (Fin N → NonnegativePath))) ∧
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    (∫ Y, H Y ∂(brownianMelonLaw N : Measure (Fin N → NonnegativePath))) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ) := by
  classical
  intro h X μ s center φ q H K
  -- Transfer the chamber PGF along the literal evaluation law.
  have htpos (l : Fin (k + 1)) : 0 < t l := ht.trans_le (hs.monotone (Fin.zero_le l))
  have hobs := brownianMelonLaw_reversed_history N k t htpos hs
  let a (l : Fin (k + 1)) (j : Fin r) := center l + Real.sqrt h * u l j
  let G (v : Fin (k + 1) → Fin N → ℝ) :=
    ∏ l : Fin (k + 1), ∏ j : Fin r, (z l j) ^
      (Finset.univ.filter (fun i : Fin N => a l j < v l i)).card
  obtain ⟨hq, _, _, hprod⟩ := hermiteMultitimeThresholdMask_facts N k r a z hz₀ hz₁
  have hG : Measurable G := by
    simp only [G, ← hprod]
    exact Finset.measurable_prod _ fun l _ => Finset.measurable_prod _ fun i _ =>
      (hq l).comp ((measurable_pi_apply i).comp (measurable_pi_apply l))
  let E (w : Fin N → NonnegativePath) (l : Fin (k + 1)) (i : Fin N) :=
    w (Fin.rev i) (t l)
  let V (Y : Fin (k + 1) → BrownianChamber N) (l : Fin (k + 1)) := (Y l).val
  change Measure.map E _ = Measure.map V _ at hobs
  have hE : Measurable E := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (Fin.rev i))
  have hV : Measurable V := Measurable.of_eval fun l =>
    measurable_subtypeVal.comp (measurable_pi_apply l)
  -- The positive affine scale preserves strict tests and Fin.revPerm preserves their counts.
  have hh : 0 < Real.sqrt h := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  have htest (l : Fin (k + 1)) (j : Fin r) (v : ℝ) :
      u l j < (v - center l) / Real.sqrt h ↔ a l j < v := by
    rw [lt_div_iff₀ hh]
    dsimp [a]
    rw [lt_sub_iff_add_lt, mul_comm (u l j), add_comm]
  have hH : G ∘ E = H := by
    funext w
    apply Finset.prod_congr rfl
    intro l _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    simp only [htest]
    apply Finset.card_equiv (Fin.revPerm : Fin N ≃ Fin N)
    intro i
    simp [E, Fin.revPerm]
  obtain ⟨hI, hD, hsum, heq⟩ :=
    brownianChamberEntranceHistoryLaw_edge_fredholm_count N k r hN t ht hs y htime u z hz₀ hz₁
  -- Transport integrability and the integral through the common observation measure.
  have hIG : Integrable G ((brownianChamberEntranceHistoryLaw N t (k + 1)).map V) :=
    (integrable_map_measure hG.aestronglyMeasurable hV.aemeasurable).2 hI
  refine ⟨?_, hD, hsum, ?_⟩
  · rw [← hH]
    exact ((integrable_map_measure hG.aestronglyMeasurable hE.aemeasurable).1 (hobs.symm ▸ hIG))
  · rw [← hH, Function.comp_def, ← integral_map hE.aemeasurable hG.aestronglyMeasurable, hobs,
      integral_map hV.aemeasurable hG.aestronglyMeasurable]
    exact heq

end PathLaws.DL

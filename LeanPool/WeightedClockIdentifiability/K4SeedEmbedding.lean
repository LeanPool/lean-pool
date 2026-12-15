/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.TwoPortSeedEmbedding
public import LeanPool.WeightedClockIdentifiability.SupportedForestControlledTransfers
public import LeanPool.WeightedClockIdentifiability.K4FullInverse

/-! Embed the actual six labelled K4 rates in an arbitrary ambient
edge set, including unused and parallel labels. The isolated generator and
normalization coordinates are conclusions, not seed-equality assumptions. -/

@[expose] public section

namespace CXS6106n.K4SeedEmbedding
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open PartialLocalFactors CellFactorization TwoPortSeedEmbedding
open SupportedForestBoundary SupportedForestTransfers
open SupportedForestControlledTransfers CellObservationUniqueness
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Only the selected actual labels receive rates. -/
def seedRate (cell : Fin 6 → E) (a : Fin 6 → ℝ) : E → ℝ :=
  fun e => ∑ k : Fin 6, if cell k = e then a k else 0

omit [Fintype E] in
lemma seedRate_selected (cell : Fin 6 → E) (hc : Function.Injective cell)
    (a : Fin 6 → ℝ) (k : Fin 6) : seedRate cell a (cell k) = a k := by
  simp [seedRate,hc.eq_iff]

omit [Fintype E] in
lemma seedRate_unselected (cell : Fin 6 → E) (a : Fin 6 → ℝ) (e : E)
    (he : ∀ k, cell k ≠ e) : seedRate cell a e = 0 := by
  simp [seedRate,he]

omit [Fintype E] in
lemma seedRate_nonneg (cell : Fin 6 → E) (a : Fin 6 → ℝ)
    (ha : ∀ k, 0 ≤ a k) : ∀ e, 0 ≤ seedRate cell a e := by
  intro e
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact ha k
  · exact le_refl 0

lemma sum_seedRate (cell : Fin 6 → E) (a : Fin 6 → ℝ) (g : E → ℝ) :
    (∑ e : E, g e * seedRate cell a e) = ∑ k : Fin 6, g (cell k) * a k := by
  unfold seedRate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite]

/-- Ambient rate sums collapse to the actual selected labels. -/
lemma seed_generator_sum (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : Fin 6 → ℝ) (i j : Fin (n + 1)) :
    rateGenerator src dst (seedRate cell f) (seedRate cell r) i j =
      ∑ k : Fin 6, edgeIncidence src dst i (cell k) *
        (-f k * (if j = src (cell k) then 1 else 0) +
          r k * (if j = dst (cell k) then 1 else 0)) := by
  unfold rateGenerator
  rw [Matrix.mul_apply]
  simp only [edgeRateTranspose]
  calc
    _ = -(∑ e : E, (edgeIncidence src dst i e *
          (if j = src e then 1 else 0)) * seedRate cell f e) +
        ∑ e : E, (edgeIncidence src dst i e *
          (if j = dst e then 1 else 0)) * seedRate cell r e := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = -(∑ k : Fin 6, (edgeIncidence src dst i (cell k) *
          (if j = src (cell k) then 1 else 0)) * f k) +
        ∑ k : Fin 6, (edgeIncidence src dst i (cell k) *
          (if j = dst (cell k) then 1 else 0)) * r k := by
      rw [sum_seedRate, sum_seedRate]
    _ = _ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [Fintype E] [DecidableEq E] in
lemma selected_core (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (k : Fin 6) :
    corePredicate w (src (cell k)) ∧ corePredicate w (dst (cell k)) := by
  rw [hs,hd]
  exact ⟨vertexMap_core w _,vertexMap_core w _⟩

omit [Fintype E] [DecidableEq E] in
lemma outside_core_unselected (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (e : E) (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    ∀ k, cell k ≠ e := by
  intro k hk
  apply he
  rw [← hk]
  exact selected_core src dst cell w hs hd k

omit [Fintype E] in
theorem seed_supported (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    SeedSupported src dst (corePredicate w) (seedRate cell f) (seedRate cell r) := by
  intro e he
  have h := outside_core_unselected src dst cell w hs hd e he
  exact ⟨seedRate_unselected cell f e h, seedRate_unselected cell r e h⟩

/-- The actual core generator equals the isolated K4 generator. -/
theorem actual_core_generator (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    (rateGenerator src dst (seedRate cell f) (seedRate cell r)).submatrix
      (vertexMap w) (vertexMap w) = rateGenerator cellTail cellHead f r := by
  ext i j
  rw [Matrix.submatrix_apply,seed_generator_sum]
  change _ = ∑ k : Fin 6,
    edgeIncidence cellTail cellHead i k * edgeRateTranspose cellTail cellHead f r k j
  apply Finset.sum_congr rfl
  intro k _
  simp only [edgeIncidence,edgeRateTranspose,hs,hd,(vertexMap_injective w hw).eq_iff]

theorem coreBlock_reindex (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)).submatrix
      (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw) =
        killed (rateGenerator cellTail cellHead f r) := by
  ext i j
  change rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ (w j).succ =
    rateGenerator cellTail cellHead f r i.succ j.succ
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) j.succ
  simpa only [Matrix.submatrix_apply,vertexMap_succ] using h

theorem coreInjections_reindex (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r) ∘
      hiddenCoreEquiv w hw = injections (rateGenerator cellTail cellHead f r) := by
  funext i
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) 0
  change -rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ 0 = _
  rw [← vertexMap_succ w i,← vertexMap_zero w]
  exact congrArg Neg.neg h

theorem core_normalizer_eq (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) =
    normalizer (killed (rateGenerator cellTail cellHead f r))
      (injections (rateGenerator cellTail cellHead f r)) := by
  let S := coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let a := coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let e := hiddenCoreEquiv w hw
  have hi : (S⁻¹).submatrix e e = (killed (rateGenerator cellTail cellHead f r))⁻¹ := by
    have h := congrArg (fun M => M⁻¹) (coreBlock_reindex src dst cell w hw hs hd f r)
    rw [Matrix.inv_submatrix_equiv] at h
    exact h
  have ha : a ∘ e = injections (rateGenerator cellTail cellHead f r) :=
    coreInjections_reindex src dst cell w hw hs hd f r
  change normalizer S a = _
  unfold normalizer injectionSolve
  simp only [Matrix.mulVec,dotProduct]
  congr 1
  rw [← e.sum_comp (fun i => ∑ j, S⁻¹ i j * a j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp (fun j => S⁻¹ (e i) j * a j)]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (fun x y : ℝ => x*y)
    (congrFun (congrFun hi i) j) (congrFun ha j)

theorem coreBlock_isUnit (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ)
    (hu : IsUnit (killed (rateGenerator cellTail cellHead f r))) :
    IsUnit (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) := by
  apply (Matrix.isUnit_submatrix_equiv (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw)).mp
  rw [coreBlock_reindex src dst cell w hw hs hd f r]
  exact hu

theorem core_normalizer_ne_zero (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ)
    (ht : normalizer (killed (rateGenerator cellTail cellHead f r))
      (injections (rateGenerator cellTail cellHead f r)) ≠ 0) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) ≠ 0 := by
  rw [core_normalizer_eq src dst cell w hw hs hd f r]
  exact ht

theorem core_normalization_reindex (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))).submatrix
      (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw) =
    normalizationMatrix (killed (rateGenerator cellTail cellHead f r))
      (injections (rateGenerator cellTail cellHead f r)) := by
  have hb := coreBlock_reindex src dst cell w hw hs hd f r
  have ha := coreInjections_reindex src dst cell w hw hs hd f r
  have h : (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))).submatrix
      (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw) =
    normalizationMatrix
      ((coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)).submatrix
        (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r) ∘
        hiddenCoreEquiv w hw) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [h,hb,ha]

/-- Unconditional inverse-coordinate transport, including singular matrices.
Seed invertibility remains a separate numerical/scientific prerequisite. -/
theorem core_root_inverse_eq (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
      (Sum.inl ()) (Sum.inl ()) = (normalized (rateGenerator cellTail cellHead f r))⁻¹ 0 0 := by
  have hi := congrArg (fun M => M⁻¹) (core_normalization_reindex src dst cell w hw hs hd f r)
  rw [Matrix.inv_submatrix_equiv] at hi
  have he := congrFun (congrFun hi (Sum.inl ())) (Sum.inl ())
  change (normalizationMatrix
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
    (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
    (Sum.inl ()) (Sum.inl ()) = _ at he
  rw [he]
  have hj := congrArg (fun M => M⁻¹)
    (ActualHiddenTransfer.actual_normalization_coordinates cellTail cellHead f r)
  rw [Matrix.inv_submatrix_equiv] at hj
  exact (congrFun (congrFun hj (Sum.inl ())) (Sum.inl ())).symm

omit [Fintype E] [DecidableEq E] in
/-- Actual selected core incidence, in the three isolated hidden coordinates. -/
theorem coreIncidence_reindex (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) :
    (coreIncidence src dst (corePredicate w) cell).submatrix (hiddenCoreEquiv w hw) id =
      hiddenRows (edgeIncidence cellTail cellHead (K := ℝ)) := by
  ext i k
  change edgeIncidence src dst (w i).succ (cell k) = edgeIncidence cellTail cellHead i.succ k
  rw [← vertexMap_succ w i]
  simp only [edgeIncidence,hs,hd,(vertexMap_injective w hw).eq_iff]

omit [Fintype E] in
/-- Actual selected core rate rows, not a supplied row certificate. -/
theorem coreRateRows_reindex (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell).submatrix
      id (hiddenCoreEquiv w hw) = hiddenCols (edgeRateTranspose cellTail cellHead f r) := by
  ext k i
  change edgeRateTranspose src dst (seedRate cell f) (seedRate cell r) (cell k) (w i).succ =
    edgeRateTranspose cellTail cellHead f r k i.succ
  rw [← vertexMap_succ w i]
  simp only [edgeRateTranspose,hs,hd,seedRate_selected cell hc,(vertexMap_injective w hw).eq_iff]

omit [Fintype E] in
theorem coreRootRates_eq (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    coreRootRates src dst (seedRate cell f) (seedRate cell r) cell =
      ActualRankOneOrigin.rootRate cellTail cellHead f r := by
  funext k
  change edgeRateTranspose src dst (seedRate cell f) (seedRate cell r) (cell k) 0 =
    edgeRateTranspose cellTail cellHead f r k 0
  rw [← vertexMap_zero w]
  simp only [edgeRateTranspose,hs,hd,seedRate_selected cell hc,(vertexMap_injective w hw).eq_iff]

theorem core_transferB_eq (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    transferB (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)
      (coreIncidence src dst (corePredicate w) cell) = physicalB cellTail cellHead f r := by
  unfold transferB
  have h := Matrix.submatrix_mul
    (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell *
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))⁻¹)
    (coreIncidence src dst (corePredicate w) cell) id (hiddenCoreEquiv w hw) id
    (hiddenCoreEquiv w hw).bijective
  rw [Matrix.submatrix_id_id] at h
  rw [h,Matrix.submatrix_mul _ _ id (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw)
    (hiddenCoreEquiv w hw).bijective,← Matrix.inv_submatrix_equiv,
    coreBlock_reindex src dst cell w hw hs hd f r,
    coreRateRows_reindex src dst cell hc w hw hs hd f r,
    coreIncidence_reindex src dst cell w hw hs hd]
  rfl

theorem core_transferA_eq (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (f r : Fin 6 → ℝ) :
    transferA (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell)
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)
      (coreIncidence src dst (corePredicate w) cell) = physicalA cellTail cellHead f r := by
  rw [ActualRankOneOrigin.actual_denominator]
  unfold transferA
  have hv : (fromCols (column (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell))
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)).submatrix
      id (coreNormalizationEquiv w hw) =
    fromCols (column (ActualRankOneOrigin.rootRate cellTail cellHead f r))
      (hiddenCols (edgeRateTranspose cellTail cellHead f r)) := by
    have hroot := coreRootRates_eq src dst cell hc w hw hs hd f r
    have hhidden := coreRateRows_reindex src dst cell hc w hw hs hd f r
    ext k i
    cases i with
    | inl i => cases i; exact congrFun hroot k
    | inr i => exact congrFun (congrFun hhidden k) i
  have hu : (fromRows (0 : Matrix Unit (Fin 6) ℝ)
      (coreIncidence src dst (corePredicate w) cell)).submatrix
      (coreNormalizationEquiv w hw) id =
    fromRows (0 : Matrix Unit (Fin 6) ℝ)
      (hiddenRows (edgeIncidence cellTail cellHead (K := ℝ))) := by
    ext i k
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (congrFun (coreIncidence_reindex src dst cell w hw hs hd) i) k
  have h := Matrix.submatrix_mul
    (fromCols (column (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell))
        (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell) *
      (normalizationMatrix (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
        (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹)
    (fromRows (0 : Matrix Unit (Fin 6) ℝ) (coreIncidence src dst (corePredicate w) cell))
    id (coreNormalizationEquiv w hw) id (coreNormalizationEquiv w hw).bijective
  rw [Matrix.submatrix_id_id] at h
  rw [h,Matrix.submatrix_mul _ _ id (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw)
    (coreNormalizationEquiv w hw).bijective,← Matrix.inv_submatrix_equiv,
    core_normalization_reindex src dst cell w hw hs hd f r,hv,hu]

lemma cellTail_eq_src : cellTail = K4ObservationBridge.src := rfl
lemma cellHead_eq_dst : cellHead = K4ObservationBridge.dst := rfl

/-- The positive isolated K4 discharges all killed/normalizer prerequisites. -/
theorem isolated_prerequisites (f r : Fin 6 → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    IsUnit (killed (rateGenerator cellTail cellHead f r)) ∧
      normalizer (killed (rateGenerator cellTail cellHead f r))
        (injections (rateGenerator cellTail cellHead f r)) ≠ 0 := by
  have hL := rateGenerator_positive_sensor K4ObservationBridge.src K4ObservationBridge.dst
    f r hf hr K4ObservationBridge.k4_sensor_support
  have h := positive_generator_rankone_prerequisites _ hL
  exact ⟨h.1,ne_of_gt h.2.1⟩

lemma law_root_inverse (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    CXS61.PartialStationarity.law L 0 = (normalized L)⁻¹ 0 0 := by
  rw [CXS61.PartialStationarity.law]
  simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- A single real multiplier on each actual selected label, with all other labels fixed. -/
def liftMultiplier (cell : Fin 6 → E) (b : Fin 6 → ℝ) : E → ℝ :=
  fun e => 1 + ∑ k : Fin 6, if cell k = e then b k - 1 else 0

omit [Fintype E] in
lemma liftMultiplier_selected (cell : Fin 6 → E) (hc : Function.Injective cell)
    (b : Fin 6 → ℝ) (k : Fin 6) : liftMultiplier cell b (cell k) = b k := by
  simp [liftMultiplier,hc.eq_iff]

omit [Fintype E] in
lemma liftMultiplier_unselected (cell : Fin 6 → E) (b : Fin 6 → ℝ) (e : E)
    (he : ∀ k, cell k ≠ e) : liftMultiplier cell b e = 1 := by
  simp [liftMultiplier,he]

omit [Fintype E] in
lemma liftMultiplier_positive (cell : Fin 6 → E) (hc : Function.Injective cell)
    (b : Fin 6 → ℝ) (hb : ∀ k, 0 < b k) : ∀ e, 0 < liftMultiplier cell b e := by
  intro e
  by_cases he : ∃ k, cell k = e
  · obtain ⟨k,rfl⟩ := he
    rw [liftMultiplier_selected cell hc b k]
    exact hb k
  · rw [liftMultiplier_unselected cell b e (by simpa using he)]
    norm_num

omit [Fintype E] in
theorem controlled_seedRate (cell : Fin 6 → E) (hc : Function.Injective cell)
    (b a : Fin 6 → ℝ) :
    (fun e => liftMultiplier cell b e * seedRate cell a e) =
      seedRate cell (fun k => b k*a k) := by
  funext e
  unfold seedRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : cell k = e
  · subst e
    simp [liftMultiplier_selected cell hc b k]
  · simp [he]

omit [Fintype E] in
lemma liftMultiplier_outside_core (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) (b : Fin 6 → ℝ) (e : E)
    (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    liftMultiplier cell b e = 1 :=
  liftMultiplier_unselected cell b e (outside_core_unselected src dst cell w hs hd e he)

/-- The full killed generator is a unit for the actually constructed forest. -/
theorem actual_killed_isUnit (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (s : Selection src dst (corePredicate w)) (f r : Fin 6 → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    IsUnit (killed (rateGenerator src dst
      (forward src dst (corePredicate w) s (seedRate cell f))
      (reverse src dst (corePredicate w) s (seedRate cell r)))) := by
  apply (Matrix.isUnit_submatrix_equiv (hiddenEquiv (corePredicate w))
    (hiddenEquiv (corePredicate w))).mp
  unfold hiddenEquiv
  rw [actual_killed_boundary src dst (corePredicate w) s (seedRate cell f) (seedRate cell r)
    (seed_supported src dst cell w hs hd f r)]
  exact TransientCoreInvariance.boundary_isUnit _ _ _
    (coreBlock_isUnit src dst cell w hw hs hd f r (isolated_prerequisites f r hf hr).1)
    (hiddenExteriorBlock_isUnit src dst (corePredicate w) s (core_root w))

/-- Actual selected A/B are exactly the isolated K4 transfers. -/
theorem actual_transfers (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (s : Selection src dst (corePredicate w)) (f r : Fin 6 → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    (physicalA src dst (forward src dst (corePredicate w) s (seedRate cell f))
      (reverse src dst (corePredicate w) s (seedRate cell r))).submatrix cell cell =
        physicalA cellTail cellHead f r ∧
    (physicalB src dst (forward src dst (corePredicate w) s (seedRate cell f))
      (reverse src dst (corePredicate w) s (seedRate cell r))).submatrix cell cell =
        physicalB cellTail cellHead f r := by
  obtain ⟨hS,ht⟩ := isolated_prerequisites f r hf hr
  have hcS := coreBlock_isUnit src dst cell w hw hs hd f r hS
  have hct := core_normalizer_ne_zero src dst cell w hw hs hd f r ht
  have hseed := seed_supported src dst cell w hs hd f r
  have hends := selected_core src dst cell w hs hd
  constructor
  · exact (actual_selected_A src dst (corePredicate w) s (seedRate cell f) (seedRate cell r)
      cell hseed (core_root w) hends hcS hct).trans
        (core_transferA_eq src dst cell hc w hw hs hd f r)
  · exact (actual_selected_B src dst (corePredicate w) s (seedRate cell f) (seedRate cell r)
      cell hseed (core_root w) hends hcS).trans
        (core_transferB_eq src dst cell hc w hw hs hd f r)

/-- Every positive local multiplier preserves the exact actual isolated root law,
with both full inverses certified. This includes all prescribed singleton/pair controls. -/
theorem actual_controlled_law (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (s : Selection src dst (corePredicate w)) (f r b : Fin 6 → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) (hb : ∀ k, 0 < b k) :
    let F := fun e =>
      liftMultiplier cell b e * forward src dst (corePredicate w) s (seedRate cell f) e
    let R := fun e =>
      liftMultiplier cell b e * reverse src dst (corePredicate w) s (seedRate cell r) e
    IsUnit (killed (rateGenerator src dst F R)) ∧
      IsUnit (normalized (rateGenerator src dst F R)) ∧
      CXS61.PartialStationarity.law (rateGenerator src dst F R) 0 =
        CXS61.PartialStationarity.law
          (rateGenerator cellTail cellHead (fun k => b k*f k) (fun k => b k*r k)) 0 := by
  dsimp only
  obtain ⟨hF,hR⟩ := barrier_commutes src dst (corePredicate w) s
    (seedRate cell f) (seedRate cell r) (liftMultiplier cell b)
    (liftMultiplier_outside_core src dst cell w hs hd b)
  rw [hF,hR,controlled_seedRate cell hc b f,controlled_seedRate cell hc b r]
  have hbf : ∀ k, 0 < b k*f k := fun k => mul_pos (hb k) (hf k)
  have hbr : ∀ k, 0 < b k*r k := fun k => mul_pos (hb k) (hr k)
  obtain ⟨hS,ht⟩ := isolated_prerequisites _ _ hbf hbr
  have hcS := coreBlock_isUnit src dst cell w hw hs hd _ _ hS
  have hct := core_normalizer_ne_zero src dst cell w hw hs hd _ _ ht
  have hseed := seed_supported src dst cell w hs hd (fun k => b k*f k) (fun k => b k*r k)
  refine ⟨actual_killed_isUnit src dst cell w hw hs hd s _ _ hbf hbr,
    actual_normalization_isUnit src dst (corePredicate w) s _ _ hseed (core_root w) hcS hct,?_⟩
  rw [actual_root_law src dst (corePredicate w) s _ _ hseed (core_root w) hcS hct,
    core_root_inverse_eq src dst cell w hw hs hd,law_root_inverse]

/-- Ordinary connected topology yields one actual nonnegative assignment
whose six selected physical transfers equal the normalized prime K4 seed.
Every positive local intervention has actual killed/normalized units and the
same root occupation as the isolated K4. Unused and parallel labels are allowed. -/
theorem connected_topology_seed (src dst : E → Fin (n + 1))
    (hconn : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (cell : Fin 6 → E) (hc : Function.Injective cell)
    (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) :
    ∃ f r : E → ℝ,
      (∀ e, 0 ≤ f e ∧ 0 ≤ r e) ∧
      (∀ k, f (cell k) = K4FullInverse.normalizedForward k ∧
        r (cell k) = K4FullInverse.normalizedReverse k) ∧
      IsUnit (killed (rateGenerator src dst f r)) ∧
      IsUnit (normalized (rateGenerator src dst f r)) ∧
      (physicalA src dst f r).submatrix cell cell = K4SeedUniqueness.seedA ∧
      (physicalB src dst f r).submatrix cell cell = K4SeedUniqueness.seedB ∧
      (∀ b : Fin 6 → ℝ, (∀ k, 0 < b k) →
        IsUnit (killed (rateGenerator src dst (fun e => liftMultiplier cell b e*f e)
          (fun e => liftMultiplier cell b e*r e))) ∧
        IsUnit (normalized (rateGenerator src dst (fun e => liftMultiplier cell b e*f e)
          (fun e => liftMultiplier cell b e*r e))) ∧
        CXS61.PartialStationarity.law (rateGenerator src dst
          (fun e => liftMultiplier cell b e*f e) (fun e => liftMultiplier cell b e*r e)) 0 =
        CXS61.PartialStationarity.law (rateGenerator K4ObservationBridge.src K4ObservationBridge.dst
          (fun k => b k*K4FullInverse.normalizedForward k)
          (fun k => b k*K4FullInverse.normalizedReverse k)) 0) := by
  let s := select src dst (corePredicate w) hconn (core_root w)
  let f := forward src dst (corePredicate w) s (seedRate cell K4FullInverse.normalizedForward)
  let r := reverse src dst (corePredicate w) s (seedRate cell K4FullInverse.normalizedReverse)
  have hp := K4FullInverse.normalized_rates_positive
  have hcontrol := actual_controlled_law src dst cell hc w hw hs hd s
    K4FullInverse.normalizedForward K4FullInverse.normalizedReverse (fun _ => 1)
    hp.1 hp.2 (by intro k; norm_num)
  have hb : liftMultiplier cell (fun _ => 1) = fun _ => 1 := by
    funext e; simp [liftMultiplier]
  simp only [hb,one_mul] at hcontrol
  have htr := actual_transfers src dst cell hc w hw hs hd s
    K4FullInverse.normalizedForward K4FullInverse.normalizedReverse hp.1 hp.2
  refine ⟨f,r,actual_nonneg src dst (corePredicate w) s _ _
      (seedRate_nonneg cell _ (fun k => le_of_lt (hp.1 k)))
      (seedRate_nonneg cell _ (fun k => le_of_lt (hp.2 k))),?_,hcontrol.1,hcontrol.2.1,
      htr.1.trans K4FullInverse.normalized_seed_transfers.1,
      htr.2.trans K4FullInverse.normalized_seed_transfers.2,?_⟩
  · intro k
    obtain ⟨hf,hr⟩ := core_rates_preserved src dst (corePredicate w) s
      (seedRate cell K4FullInverse.normalizedForward)
      (seedRate cell K4FullInverse.normalizedReverse)
      (cell k) (selected_core src dst cell w hs hd k)
    exact ⟨hf.trans (seedRate_selected cell hc _ k),hr.trans (seedRate_selected cell hc _ k)⟩
  · intro b hpos
    exact actual_controlled_law src dst cell hc w hw hs hd s
      K4FullInverse.normalizedForward K4FullInverse.normalizedReverse b hp.1 hp.2 hpos

omit [Fintype E] in
lemma seedRate_singleton (cell : Fin 6 → E) (i : Fin 6) (d : ℝ) :
    seedRate cell (SparseDeterminants.singletonIncrement i d) =
      SparseDeterminants.singletonIncrement (cell i) d := by
  funext e
  unfold seedRate
  rw [Finset.sum_eq_single i]
  · simp [SparseDeterminants.singletonIncrement,eq_comm]
  · intro k _ hk
    simp [SparseDeterminants.singletonIncrement,hk]
  · simp

lemma pairIncrement_eq_add_singletons {I : Type*} [DecidableEq I]
    (i j : I) (hij : i ≠ j) (d : ℝ) :
    SparseDeterminants.pairIncrement i j d =
      SparseDeterminants.singletonIncrement i d + SparseDeterminants.singletonIncrement j d := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [SparseDeterminants.pairIncrement,SparseDeterminants.singletonIncrement,hij]
  · by_cases hj : k = j
    · subst k
      simp [SparseDeterminants.pairIncrement,SparseDeterminants.singletonIncrement,hi]
    · simp [SparseDeterminants.pairIncrement,SparseDeterminants.singletonIncrement,hi,hj]

omit [Fintype E] in
lemma seedRate_add (cell : Fin 6 → E) (a b : Fin 6 → ℝ) :
    seedRate cell (a+b) = seedRate cell a + seedRate cell b := by
  funext e
  simp only [seedRate,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

omit [Fintype E] in
lemma liftMultiplier_singleton (cell : Fin 6 → E) (i : Fin 6) (d : ℝ) :
    liftMultiplier cell (fun k => 1 + SparseDeterminants.singletonIncrement i d k) =
      fun e => 1 + SparseDeterminants.singletonIncrement (cell i) d e := by
  have h := seedRate_singleton cell i d
  funext e
  simp only [liftMultiplier,add_sub_cancel_left]
  exact congrArg (fun x : ℝ => 1+x) (congrFun h e)

omit [Fintype E] in
lemma liftMultiplier_pair (cell : Fin 6 → E) (hc : Function.Injective cell)
    (i j : Fin 6) (hij : i ≠ j) (d : ℝ) :
    liftMultiplier cell (fun k => 1 + SparseDeterminants.pairIncrement i j d k) =
      fun e => 1 + SparseDeterminants.pairIncrement (cell i) (cell j) d e := by
  have hp := pairIncrement_eq_add_singletons i j hij d
  have hp' := pairIncrement_eq_add_singletons (cell i) (cell j) (fun h => hij (hc h)) d
  have h : seedRate cell (SparseDeterminants.pairIncrement i j d) =
      SparseDeterminants.pairIncrement (cell i) (cell j) d := by
    rw [hp,seedRate_add,seedRate_singleton,seedRate_singleton,hp']
  funext e
  simp only [liftMultiplier,add_sub_cancel_left]
  exact congrArg (fun x : ℝ => 1+x) (congrFun h e)

/-- The isolated inverse law agrees with the physical positive-law definition
used by the pinned 43 observations. -/
theorem isolated_law_eq_positiveLaw (f r : Fin 6 → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    CXS61.PartialStationarity.law (rateGenerator cellTail cellHead f r) =
      positiveLaw (rateGenerator cellTail cellHead f r) := by
  have hL := rateGenerator_positive_sensor K4ObservationBridge.src K4ObservationBridge.dst
    f r hf hr K4ObservationBridge.k4_sensor_support
  have hu : IsUnit (normalized (rateGenerator cellTail cellHead f r)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (positive_generator_determinants _ hL).1)
  exact (positiveLaw_stationary_unique _ hL).2.2 _
    (law_stationary_of_normalized_unit _ (rateGenerator_column_sum _ _ _ _) hu)

end
end CXS6106n.K4SeedEmbedding

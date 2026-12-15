/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109EnergyModel
public import LeanPool.WeightedClockIdentifiability.SupportedForestControlledTransfers

/-! Pad any positive isolated controlled cycle with a transient forest on
the fixed exterior topology. The selected transfers and all controlled
readings are invariant. Generalizes the existing K4 seed embedding. -/

@[expose] public section

namespace C109ExteriorEmbedding
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open C109ControlledOrigin C109IsolatedIncidence
open CXS6106n
open SupportedForestBoundary SupportedForestTransfers
open SupportedForestControlledTransfers CellObservationUniqueness
open scoped BigOperators
noncomputable section
variable {len n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Only the selected actual labels receive rates. -/
def seedRate (cell : Control len → E) (a : Control len → ℝ) : E → ℝ :=
  fun e => ∑ k : Control len, if cell k = e then a k else 0

omit [Fintype E] in
lemma seedRate_selected (cell : Control len → E) (hc : Function.Injective cell)
    (a : Control len → ℝ) (k : Control len) : seedRate cell a (cell k) = a k := by
  simp [seedRate,hc.eq_iff]

omit [Fintype E] in
lemma seedRate_unselected (cell : Control len → E) (a : Control len → ℝ) (e : E)
    (he : ∀ k, cell k ≠ e) : seedRate cell a e = 0 := by
  simp [seedRate,he]

omit [Fintype E] in
lemma seedRate_nonneg (cell : Control len → E) (a : Control len → ℝ)
    (ha : ∀ k, 0 ≤ a k) : ∀ e, 0 ≤ seedRate cell a e := by
  intro e
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact ha k
  · exact le_refl 0

lemma sum_seedRate (cell : Control len → E) (a : Control len → ℝ) (g : E → ℝ) :
    (∑ e : E, g e * seedRate cell a e) = ∑ k : Control len, g (cell k) * a k := by
  unfold seedRate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite]

/-- Embed the root and all retained hidden coordinates into the given exterior. -/
def vertexMap (w : Vertex len → Fin n) : Fin (len + 4) → Fin (n + 1) :=
  Fin.cases 0 (fun i ↦ (w i).succ)

/-- Membership in the core consisting of the sensor and the selected path vertices. -/
def corePredicate (w : Vertex len → Fin n) (i : Fin (n + 1)) : Prop :=
  i = 0 ∨ ∃ j : Vertex len, (w j).succ = i

instance corePredicateDecidable (w : Vertex len → Fin n) : DecidablePred (corePredicate w) :=
  fun _ => Classical.propDecidable _

lemma core_root (w : Vertex len → Fin n) : corePredicate w 0 := Or.inl rfl

lemma vertexMap_zero (w : Vertex len → Fin n) : vertexMap w 0 = 0 := rfl

lemma vertexMap_succ (w : Vertex len → Fin n) (j : Vertex len) :
    vertexMap w j.succ = (w j).succ := by
  rfl

lemma vertexMap_injective (w : Vertex len → Fin n) (hw : Function.Injective w) :
    Function.Injective (vertexMap w) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · intro h
      rw [vertexMap_zero, vertexMap_succ] at h
      exact (Fin.succ_ne_zero (w j) h.symm).elim
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      rw [vertexMap_succ, vertexMap_zero] at h
      exact (Fin.succ_ne_zero (w i) h).elim
    · intro h
      rw [vertexMap_succ, vertexMap_succ] at h
      exact congrArg Fin.succ (hw (Fin.succ_inj.mp h))

lemma vertexMap_core (w : Vertex len → Fin n) (i : Fin (len + 4)) :
    corePredicate w (vertexMap w i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact core_root w
  · exact Or.inr ⟨j, (vertexMap_succ w j).symm⟩

/-- Derived actual hidden-core coordinates; no supplied core bijection. -/
def hiddenCoreEquiv (w : Vertex len → Fin n) (hw : Function.Injective w) :
    Vertex len ≃ {i : Fin n // corePredicate w i.succ} :=
  Equiv.ofBijective (fun j => ⟨w j,Or.inr ⟨j,rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact hw (congrArg Subtype.val hij)
    · intro x
      rcases x.property with hx | ⟨j,hj⟩
      · exact (Fin.succ_ne_zero x.val hx).elim
      · exact ⟨j,Subtype.ext (Fin.succ_inj.mp hj)⟩)

/-- Relabel normalization coordinates by the embedded core while fixing the sensor. -/
def coreNormalizationEquiv (w : Vertex len → Fin n) (hw : Function.Injective w) :
    (Unit ⊕ Vertex len) ≃ (Unit ⊕ {i : Fin n // corePredicate w i.succ}) :=
  Equiv.sumCongr (Equiv.refl Unit) (hiddenCoreEquiv w hw)

/-- Ambient rate sums collapse to the actual selected labels. -/
lemma seed_generator_sum (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (f r : Control len → ℝ) (i j : Fin (n + 1)) :
    rateGenerator src dst (seedRate cell f) (seedRate cell r) i j =
      ∑ k : Control len, edgeIncidence src dst i (cell k) *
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
    _ = -(∑ k : Control len, (edgeIncidence src dst i (cell k) *
          (if j = src (cell k) then 1 else 0)) * f k) +
        ∑ k : Control len, (edgeIncidence src dst i (cell k) *
          (if j = dst (cell k) then 1 else 0)) * r k := by
      rw [sum_seedRate, sum_seedRate]
    _ = _ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

omit [Fintype E] [DecidableEq E] in
lemma selected_core (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (k : Control len) :
    corePredicate w (src (cell k)) ∧ corePredicate w (dst (cell k)) := by
  rw [hs,hd]
  exact ⟨vertexMap_core w _,vertexMap_core w _⟩

omit [Fintype E] [DecidableEq E] in
lemma outside_core_unselected (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (e : E) (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    ∀ k, cell k ≠ e := by
  intro k hk
  apply he
  rw [← hk]
  exact selected_core src dst cell w hs hd k

omit [Fintype E] in
theorem seed_supported (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    SeedSupported src dst (corePredicate w) (seedRate cell f) (seedRate cell r) := by
  intro e he
  have h := outside_core_unselected src dst cell w hs hd e he
  exact ⟨seedRate_unselected cell f e h, seedRate_unselected cell r e h⟩

/-- The actual core generator equals the isolated path-and-chord graph generator. -/
theorem actual_core_generator (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    (rateGenerator src dst (seedRate cell f) (seedRate cell r)).submatrix
      (vertexMap w) (vertexMap w) =
    rateGenerator (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r := by
  ext i j
  rw [Matrix.submatrix_apply,seed_generator_sum]
  change _ = ∑ k : Control len,
    edgeIncidence (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len)) i k *
      edgeRateTranspose (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
        f r k j
  apply Finset.sum_congr rfl
  intro k _
  simp only [edgeIncidence,edgeRateTranspose,hs,hd,(vertexMap_injective w hw).eq_iff]

theorem coreBlock_reindex (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)).submatrix
      (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw) =
    killed (rateGenerator (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r) := by
  ext i j
  change rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ (w j).succ =
    rateGenerator (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r i.succ j.succ
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) j.succ
  simpa only [Matrix.submatrix_apply,vertexMap_succ] using h

theorem coreInjections_reindex (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r) ∘
      hiddenCoreEquiv w hw =
    injections (rateGenerator (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r) := by
  funext i
  have h := congrFun (congrFun (actual_core_generator src dst cell w hw hs hd f r) i.succ) 0
  change -rateGenerator src dst (seedRate cell f) (seedRate cell r) (w i).succ 0 = _
  rw [← vertexMap_succ w i,← vertexMap_zero w]
  exact congrArg Neg.neg h

theorem core_normalizer_eq (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) =
    normalizer
      (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))
      (injections (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r)) := by
  let S := coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let a := coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)
  let e := hiddenCoreEquiv w hw
  have hi : (S⁻¹).submatrix e e =
      (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))⁻¹ := by
    have h := congrArg (fun M => M⁻¹) (coreBlock_reindex src dst cell w hw hs hd f r)
    rw [Matrix.inv_submatrix_equiv] at h
    exact h
  have ha : a ∘ e =
      injections (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r) :=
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

theorem coreBlock_isUnit (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ)
    (hu : IsUnit (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r))) :
    IsUnit (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) := by
  apply (Matrix.isUnit_submatrix_equiv (hiddenCoreEquiv w hw) (hiddenCoreEquiv w hw)).mp
  rw [coreBlock_reindex src dst cell w hw hs hd f r]
  exact hu

theorem core_normalizer_ne_zero (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ)
    (ht : normalizer
      (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))
      (injections (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r)) ≠ 0) :
    normalizer (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)) ≠ 0 := by
  rw [core_normalizer_eq src dst cell w hw hs hd f r]
  exact ht

theorem core_normalization_reindex (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))).submatrix
      (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw) =
    normalizationMatrix
      (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))
      (injections (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r)) := by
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
theorem core_root_inverse_eq (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    (normalizationMatrix
      (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
      (Sum.inl ()) (Sum.inl ()) =
    (normalized (rateGenerator (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r))⁻¹ 0 0 := by
  have hi := congrArg (fun M => M⁻¹) (core_normalization_reindex src dst cell w hw hs hd f r)
  rw [Matrix.inv_submatrix_equiv] at hi
  have he := congrFun (congrFun hi (Sum.inl ())) (Sum.inl ())
  change (normalizationMatrix
    (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
    (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹
    (Sum.inl ()) (Sum.inl ()) = _ at he
  rw [he]
  have hj := congrArg (fun M => M⁻¹)
    (ActualHiddenTransfer.actual_normalization_coordinates (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r)
  rw [Matrix.inv_submatrix_equiv] at hj
  exact (congrFun (congrFun hj (Sum.inl ())) (Sum.inl ())).symm

omit [Fintype E] [DecidableEq E] in
/-- Actual selected core incidence, in the isolated path coordinates. -/
theorem coreIncidence_reindex (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k)) :
    (coreIncidence src dst (corePredicate w) cell).submatrix (hiddenCoreEquiv w hw) id =
    hiddenRows (edgeIncidence (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) (K := ℝ)) := by
  ext i k
  change edgeIncidence src dst (w i).succ (cell k) =
    edgeIncidence (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      i.succ k
  rw [← vertexMap_succ w i]
  simp only [edgeIncidence,hs,hd,(vertexMap_injective w hw).eq_iff]

omit [Fintype E] in
/-- Actual selected core rate rows, not a supplied row certificate. -/
theorem coreRateRows_reindex (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell).submatrix
      id (hiddenCoreEquiv w hw) =
    hiddenCols (edgeRateTranspose (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r) := by
  ext k i
  change edgeRateTranspose src dst (seedRate cell f) (seedRate cell r) (cell k) (w i).succ =
    edgeRateTranspose (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r k i.succ
  rw [← vertexMap_succ w i]
  simp only [edgeRateTranspose,hs,hd,seedRate_selected cell hc,(vertexMap_injective w hw).eq_iff]

omit [Fintype E] in
theorem coreRootRates_eq (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    coreRootRates src dst (seedRate cell f) (seedRate cell r) cell =
    ActualRankOneOrigin.rootRate (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r := by
  funext k
  change edgeRateTranspose src dst (seedRate cell f) (seedRate cell r) (cell k) 0 =
    edgeRateTranspose (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r k 0
  rw [← vertexMap_zero w]
  simp only [edgeRateTranspose,hs,hd,seedRate_selected cell hc,(vertexMap_injective w hw).eq_iff]

theorem core_transferB_eq (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    transferB (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)
      (coreIncidence src dst (corePredicate w) cell) =
    physicalB (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r := by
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

theorem core_transferA_eq (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (f r : Control len → ℝ) :
    transferA (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
      (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell)
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)
      (coreIncidence src dst (corePredicate w) cell) =
    physicalA (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
      f r := by
  rw [ActualRankOneOrigin.actual_denominator]
  unfold transferA
  have hv : (fromCols (column (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell))
      (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell)).submatrix
      id (coreNormalizationEquiv w hw) =
    fromCols
      (column (ActualRankOneOrigin.rootRate (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))
      (hiddenCols (edgeRateTranspose (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r)) := by
    have hroot := coreRootRates_eq src dst cell hc w hw hs hd f r
    have hhidden := coreRateRows_reindex src dst cell hc w hw hs hd f r
    ext k i
    cases i with
    | inl i => cases i; exact congrFun hroot k
    | inr i => exact congrFun (congrFun hhidden k) i
  have hu : (fromRows (0 : Matrix Unit (Control len) ℝ)
      (coreIncidence src dst (corePredicate w) cell)).submatrix
      (coreNormalizationEquiv w hw) id =
    fromRows (0 : Matrix Unit (Control len) ℝ)
      (hiddenRows (edgeIncidence (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) (K := ℝ))) := by
    ext i k
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (congrFun (coreIncidence_reindex src dst cell w hw hs hd) i) k
  have h := Matrix.submatrix_mul
    (fromCols (column (coreRootRates src dst (seedRate cell f) (seedRate cell r) cell))
        (coreRateRows src dst (corePredicate w) (seedRate cell f) (seedRate cell r) cell) *
      (normalizationMatrix (coreBlock src dst (corePredicate w) (seedRate cell f) (seedRate cell r))
        (coreInjections src dst (corePredicate w) (seedRate cell f) (seedRate cell r)))⁻¹)
    (fromRows (0 : Matrix Unit (Control len) ℝ) (coreIncidence src dst (corePredicate w) cell))
    id (coreNormalizationEquiv w hw) id (coreNormalizationEquiv w hw).bijective
  rw [Matrix.submatrix_id_id] at h
  rw [h,Matrix.submatrix_mul _ _ id (coreNormalizationEquiv w hw) (coreNormalizationEquiv w hw)
    (coreNormalizationEquiv w hw).bijective,← Matrix.inv_submatrix_equiv,
    core_normalization_reindex src dst cell w hw hs hd f r,hv,hu]

/-- Positivity on the isolated controlled topology supplies both units. -/
theorem isolated_prerequisites (f r : Control len → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    IsUnit (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
      (head (C109EnergyModel.vertexId len)) f r)) ∧
    normalizer
      (killed (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r))
      (injections (rateGenerator (tail (C109EnergyModel.vertexId len))
        (head (C109EnergyModel.vertexId len)) f r)) ≠ 0 := by
  have hcol := rateGenerator_column_sum (tail (C109EnergyModel.vertexId len))
    (head (C109EnergyModel.vertexId len)) f r
  have hoff := rateGenerator_offdiag_nonpos (tail (C109EnergyModel.vertexId len))
    (head (C109EnergyModel.vertexId len)) f r
    (fun e ↦ le_of_lt (hf e)) (fun e ↦ le_of_lt (hr e))
  have hp := ConnectedEdgeResponse.positive_paths (tail (C109EnergyModel.vertexId len))
    (head (C109EnergyModel.vertexId len)) f r hf hr
    (C109EnergyModel.graph_connected len)
  have hd := CXS61.PartialStationarity.connected_determinants _ hcol hoff hp
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.2.1), ne_of_gt hd.2.2⟩

lemma law_root_inverse (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    CXS61.PartialStationarity.law L 0 = (normalized L)⁻¹ 0 0 := by
  rw [CXS61.PartialStationarity.law]
  simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- A single real multiplier on each actual selected label, with all other labels fixed. -/
def liftMultiplier (cell : Control len → E) (b : Control len → ℝ) : E → ℝ :=
  fun e => 1 + ∑ k : Control len, if cell k = e then b k - 1 else 0

omit [Fintype E] in
lemma liftMultiplier_selected (cell : Control len → E) (hc : Function.Injective cell)
    (b : Control len → ℝ) (k : Control len) : liftMultiplier cell b (cell k) = b k := by
  simp [liftMultiplier,hc.eq_iff]

omit [Fintype E] in
lemma liftMultiplier_unselected (cell : Control len → E) (b : Control len → ℝ) (e : E)
    (he : ∀ k, cell k ≠ e) : liftMultiplier cell b e = 1 := by
  simp [liftMultiplier,he]

omit [Fintype E] in
lemma liftMultiplier_positive (cell : Control len → E) (hc : Function.Injective cell)
    (b : Control len → ℝ) (hb : ∀ k, 0 < b k) : ∀ e, 0 < liftMultiplier cell b e := by
  intro e
  by_cases he : ∃ k, cell k = e
  · obtain ⟨k,rfl⟩ := he
    rw [liftMultiplier_selected cell hc b k]
    exact hb k
  · rw [liftMultiplier_unselected cell b e (by simpa using he)]
    norm_num

omit [Fintype E] in
theorem controlled_seedRate (cell : Control len → E) (hc : Function.Injective cell)
    (b a : Control len → ℝ) :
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
lemma liftMultiplier_outside_core (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (b : Control len → ℝ) (e : E)
    (he : ¬(corePredicate w (src e) ∧ corePredicate w (dst e))) :
    liftMultiplier cell b e = 1 :=
  liftMultiplier_unselected cell b e (outside_core_unselected src dst cell w hs hd e he)

/-- The full killed generator is a unit for the actually constructed forest. -/
theorem actual_killed_isUnit (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (s : Selection src dst (corePredicate w)) (f r : Control len → ℝ)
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

/-- Actual selected A/B are exactly the isolated path-and-chord graph transfers. -/
theorem actual_transfers (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (s : Selection src dst (corePredicate w)) (f r : Control len → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) :
    (physicalA src dst (forward src dst (corePredicate w) s (seedRate cell f))
      (reverse src dst (corePredicate w) s (seedRate cell r))).submatrix cell cell =
      physicalA (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
        f r ∧
    (physicalB src dst (forward src dst (corePredicate w) s (seedRate cell f))
      (reverse src dst (corePredicate w) s (seedRate cell r))).submatrix cell cell =
      physicalB (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
        f r := by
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
theorem actual_controlled_law (src dst : E → Fin (n + 1)) (cell : Control len → E)
    (hc : Function.Injective cell) (w : Vertex len → Fin n) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w ((tail (C109EnergyModel.vertexId len)) k))
    (hd : ∀ k, dst (cell k) = vertexMap w ((head (C109EnergyModel.vertexId len)) k))
    (s : Selection src dst (corePredicate w)) (f r b : Control len → ℝ)
    (hf : ∀ k, 0 < f k) (hr : ∀ k, 0 < r k) (hb : ∀ k, 0 < b k) :
    let F := fun e =>
      liftMultiplier cell b e * forward src dst (corePredicate w) s (seedRate cell f) e
    let R := fun e =>
      liftMultiplier cell b e * reverse src dst (corePredicate w) s (seedRate cell r) e
    IsUnit (killed (rateGenerator src dst F R)) ∧
      IsUnit (normalized (rateGenerator src dst F R)) ∧
      CXS61.PartialStationarity.law (rateGenerator src dst F R) 0 =
        CXS61.PartialStationarity.law
          (rateGenerator (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
            (fun k => b k*f k) (fun k => b k*r k)) 0 := by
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

/-- The isolated tail followed by the rooted vertex embedding is the
actual labeled tail in the full graph. -/
theorem tail_transport (w : Vertex len ↪ Fin n) (e : Control len) :
    vertexMap w (tail (C109EnergyModel.vertexId len) e) = tail w e := by
  rcases e with i | i
  · fin_cases i <;> rfl
  · rfl

theorem head_transport (w : Vertex len ↪ Fin n) (e : Control len) :
    vertexMap w (head (C109EnergyModel.vertexId len) e) = head w e := by
  rcases e with i | i
  · fin_cases i <;> rfl
  · rfl

/-- The transient forest transports any positive core rates to nonnegative
rates on the fixed ambient topology, retaining both exact selected transfers
and the normalized stationary root occupation at every positive setting. -/
theorem layout_boundary (src dst : E → Fin (n + 1))
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (p : Layout (n := len) src dst) (f r : Control len → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    ∃ F R : E → ℝ,
      (∀ e, 0 ≤ F e ∧ 0 ≤ R e) ∧
      (physicalA src dst F R).submatrix p.edge p.edge =
        physicalA (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
          f r ∧
      (physicalB src dst F R).submatrix p.edge p.edge =
        physicalB (tail (C109EnergyModel.vertexId len)) (head (C109EnergyModel.vertexId len))
          f r ∧
      ∀ b : Control len → ℝ, (∀ k, 0 < b k) →
        IsUnit (killed (rateGenerator src dst (fun e ↦ liftMultiplier p.edge b e * F e)
          (fun e ↦ liftMultiplier p.edge b e * R e))) ∧
        IsUnit (normalized (rateGenerator src dst (fun e ↦ liftMultiplier p.edge b e * F e)
          (fun e ↦ liftMultiplier p.edge b e * R e))) ∧
        CXS61.PartialStationarity.law (rateGenerator src dst
          (fun e ↦ liftMultiplier p.edge b e * F e)
          (fun e ↦ liftMultiplier p.edge b e * R e)) 0 =
        CXS61.PartialStationarity.law (rateGenerator (tail (C109EnergyModel.vertexId len))
          (head (C109EnergyModel.vertexId len)) (fun k ↦ b k * f k) (fun k ↦ b k * r k)) 0 := by
  let s := select src dst (corePredicate p.vertex) hc (core_root p.vertex)
  let F := forward src dst (corePredicate p.vertex) s (seedRate p.edge f)
  let R := reverse src dst (corePredicate p.vertex) s (seedRate p.edge r)
  have hs (e : Control len) : src (p.edge e) =
      vertexMap p.vertex (tail (C109EnergyModel.vertexId len) e) :=
    (p.source e).trans (tail_transport p.vertex e).symm
  have hd (e : Control len) : dst (p.edge e) =
      vertexMap p.vertex (head (C109EnergyModel.vertexId len) e) :=
    (p.target e).trans (head_transport p.vertex e).symm
  have ht := actual_transfers src dst p.edge p.edge.injective p.vertex p.vertex.injective
    hs hd s f r hf hr
  exact ⟨F,R,actual_nonneg src dst (corePredicate p.vertex) s _ _
      (seedRate_nonneg p.edge _ (fun k ↦ (hf k).le))
      (seedRate_nonneg p.edge _ (fun k ↦ (hr k).le)),
    ht.1, ht.2, fun b hb ↦ actual_controlled_law src dst p.edge p.edge.injective
      p.vertex p.vertex.injective hs hd s f r b hf hr hb⟩

end
end C109ExteriorEmbedding
end

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteBlockEntry
public import LeanPool.HalflineCapacityBounds.C112OrthonormalSynthesis
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! Six orthogonal coordinate embeddings for the three residue blocks in (A.5). -/

@[expose] public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace C112

/-- Square-summable complex coordinates for one Hermite subsequence. -/
abbrev HermiteCoords := lp (fun _ : ℕ => ℂ) 2

instance hermiteEvenPhysicalDecidable (s : Fin 3) (j : ℕ) :
    Decidable (hermiteEvenPhysical s j) := by
  unfold hermiteEvenPhysical
  infer_instance

/-- The full oscillator index corresponding to a physical even input. -/
def hermiteFullEvenIndex (s : Fin 3) (j : ℕ) : ℕ := 2 * hermiteEvenIndex s j

/-- The full oscillator index for an odd input. -/
def hermiteFullOddIndex (s : Fin 3) (t : ℕ) : ℕ := 2 * hermiteOddIndex s t + 1

theorem hermiteFullEvenIndex_injective {s r : Fin 3} {j k : ℕ}
    (hj : hermiteEvenPhysical s j) (hk : hermiteEvenPhysical r k)
    (h : hermiteFullEvenIndex s j = hermiteFullEvenIndex r k) :
    s = r ∧ j = k := by
  have hs := s.isLt
  have hr := r.isLt
  unfold hermiteEvenPhysical at hj hk
  unfold hermiteFullEvenIndex hermiteEvenIndex at h
  exact ⟨Fin.ext (by omega), by omega⟩

theorem hermiteFullOddIndex_injective {s r : Fin 3} {j k : ℕ}
    (h : hermiteFullOddIndex s j = hermiteFullOddIndex r k) :
    s = r ∧ j = k := by
  have hs := s.isLt
  have hr := r.isLt
  unfold hermiteFullOddIndex hermiteOddIndex at h
  exact ⟨Fin.ext (by omega), by omega⟩

theorem hermiteFullEvenIndex_ne_odd (s r : Fin 3) (j k : ℕ) :
    hermiteFullEvenIndex s j ≠ hermiteFullOddIndex r k := by
  unfold hermiteFullEvenIndex hermiteFullOddIndex
  omega

/-- Every oscillator index belongs to a physical entry. The preceding
injectivity and parity lemmas give uniqueness. -/
theorem hermiteFullIndex_cover (n : ℕ) :
    (∃ s : Fin 3, ∃ j, hermiteEvenPhysical s j ∧ hermiteFullEvenIndex s j = n) ∨
      (∃ s : Fin 3, ∃ j, hermiteFullOddIndex s j = n) := by
  by_cases hn : n % 2 = 0
  · let m := n / 2
    let s : Fin 3 := ⟨(m + 1) % 3, Nat.mod_lt _ (by decide)⟩
    refine Or.inl ⟨s, (m + 1) / 3, ?_⟩
    simp only [hermiteEvenPhysical, hermiteFullEvenIndex, hermiteEvenIndex, s, m]
    omega
  · let m := n / 2
    let s : Fin 3 := ⟨m % 3, Nat.mod_lt _ (by decide)⟩
    refine Or.inr ⟨s, m / 3, ?_⟩
    simp only [hermiteFullOddIndex, hermiteOddIndex, s, m]
    omega

/-- The projection P_s is the identity except for the deleted even
coordinate zero in the block s = 0. -/
def hermiteEvenProjection (s : Fin 3) : HermiteCoords →L[ℂ] HermiteCoords :=
  if s = 0 then 1 - rankOne ℂ (lp.single 2 0 (1 : ℂ)) (lp.single 2 0 (1 : ℂ)) else 1

theorem hermiteEvenProjection_coord (s : Fin 3) (x : HermiteCoords) (j : ℕ) :
    hermiteEvenProjection s x j = if hermiteEvenPhysical s j then x j else 0 := by
  by_cases hs : s = 0
  · subst s
    simp only [hermiteEvenPhysical_iff, hermiteEvenProjection, ite_true, sub_apply,
      rankOne_apply, lp.inner_single_left]
    change x j - ⟪(1 : ℂ), x 0⟫_ℂ • ((lp.single 2 0 (1 : ℂ)) : HermiteCoords) j = _
    by_cases hj : j = 0
    · subst j
      simp [RCLike.inner_apply]
    · rw [lp.single_apply_ne _ _ _ hj, smul_zero, sub_zero]
      simp [hj]
  · simp [hermiteEvenProjection, hermiteEvenPhysical_iff, hs]

theorem hermiteEvenProjection_single (s : Fin 3) (j : ℕ) (z : ℂ) :
    hermiteEvenProjection s (lp.single 2 j z) =
      if hermiteEvenPhysical s j then lp.single 2 j z else 0 := by
  have he (k : ℕ) :
      (if hermiteEvenPhysical s j then lp.single 2 j z else (0 : HermiteCoords)) k =
        if hermiteEvenPhysical s j then (lp.single 2 j z : HermiteCoords) k else 0 := by
    by_cases hp : hermiteEvenPhysical s j <;> simp [hp]
  apply Subtype.ext
  funext k
  change hermiteEvenProjection s (lp.single 2 j z) k =
    (if hermiteEvenPhysical s j then lp.single 2 j z else (0 : HermiteCoords)) k
  rw [hermiteEvenProjection_coord, he]
  by_cases h : k = j
  · subst k
    rfl
  · simp [h]

/-- A padded family is used solely to define the even map on all of ℓ².
The projection kills its one auxiliary coordinate before synthesis. -/
def paddedEvenIndex (s : Fin 3) (j : ℕ) : ℕ :=
  if hermiteEvenPhysical s j then hermiteFullEvenIndex s j else 1

theorem paddedEvenIndex_injective (s : Fin 3) : Function.Injective (paddedEvenIndex s) := by
  intro a b hab
  by_cases ha : hermiteEvenPhysical s a <;> by_cases hb : hermiteEvenPhysical s b
  · simp only [paddedEvenIndex, ite_eq_left ha, ite_eq_left hb] at hab
    exact (hermiteFullEvenIndex_injective ha hb hab).2
  · simp [paddedEvenIndex, ha, hb, hermiteFullEvenIndex] at hab
  · simp [paddedEvenIndex, ha, hb, hermiteFullEvenIndex] at hab
    omega
  · rw [hermiteEvenPhysical_iff] at ha hb
    simp only [not_not] at ha hb
    exact ha.2.trans hb.2.symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The even residue embedding with the exceptional even coordinate removed. -/
def hermiteEvenEmbedding (b : HilbertBasis ℕ ℂ E) (s : Fin 3) : HermiteCoords →L[ℂ] E :=
  (orthonormalSynthesis (b.orthonormal.comp (paddedEvenIndex s) (paddedEvenIndex_injective
    s))).toContinuousLinearMap.comp
    (hermiteEvenProjection s)

/-- The odd residue embedding, retaining all its local indices. -/
def hermiteOddEmbedding (b : HilbertBasis ℕ ℂ E) (s : Fin 3) : HermiteCoords →L[ℂ] E :=
  (orthonormalSynthesis (b.orthonormal.comp (hermiteFullOddIndex s) fun _ _ h =>
    (hermiteFullOddIndex_injective (s := s) (r := s) h).2)).toContinuousLinearMap

theorem hermiteEvenEmbedding_single (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (j : ℕ) (z : ℂ) :
    hermiteEvenEmbedding b s (lp.single 2 j z) =
      if hermiteEvenPhysical s j then z • b (hermiteFullEvenIndex s j) else 0 := by
  unfold hermiteEvenEmbedding
  rw [comp_apply, hermiteEvenProjection_single]
  by_cases h : hermiteEvenPhysical s j
  · simp only [h, ite_true]
    rw [LinearIsometry.coe_toContinuousLinearMap, orthonormalSynthesis_single]
    simp [paddedEvenIndex, h]
  · simp [h]

theorem hermiteOddEmbedding_single (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (j : ℕ) (z : ℂ) :
    hermiteOddEmbedding b s (lp.single 2 j z) = z • b (hermiteFullOddIndex s j) := by
  unfold hermiteOddEmbedding
  rw [LinearIsometry.coe_toContinuousLinearMap, orthonormalSynthesis_single]
  rfl

theorem hermiteEvenEmbedding_adjoint_coord (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (x : E) (j : ℕ) :
    (hermiteEvenEmbedding b s).adjoint x j =
      if hermiteEvenPhysical s j then ⟪b (hermiteFullEvenIndex s j), x⟫_ℂ else 0 := by
  have h₁ : ⟪lp.single 2 j (1 : ℂ), (hermiteEvenEmbedding b s).adjoint x⟫_ℂ =
      (hermiteEvenEmbedding b s).adjoint x j := by simp [lp.inner_single_left, RCLike.inner_apply]
  rw [← h₁, adjoint_inner_right, hermiteEvenEmbedding_single]
  split <;> simp

theorem hermiteOddEmbedding_adjoint_coord (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (x : E) (j : ℕ) :
    (hermiteOddEmbedding b s).adjoint x j = ⟪b (hermiteFullOddIndex s j), x⟫_ℂ := by
  have h₁ : ⟪lp.single 2 j (1 : ℂ), (hermiteOddEmbedding b s).adjoint x⟫_ℂ =
      (hermiteOddEmbedding b s).adjoint x j := by simp [lp.inner_single_left, RCLike.inner_apply]
  rw [← h₁, adjoint_inner_right, hermiteOddEmbedding_single, one_smul]

theorem hermiteEvenEmbedding_adjoint_basis (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (n j : ℕ) :
    (hermiteEvenEmbedding b s).adjoint (b n) j =
      if hermiteEvenPhysical s j ∧ hermiteFullEvenIndex s j = n then 1 else 0 := by
  rw [hermiteEvenEmbedding_adjoint_coord, orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : hermiteEvenPhysical s j <;> simp [h]

theorem hermiteOddEmbedding_adjoint_basis (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (n j : ℕ) :
    (hermiteOddEmbedding b s).adjoint (b n) j =
      if hermiteFullOddIndex s j = n then 1 else 0 := by
  rw [hermiteOddEmbedding_adjoint_coord, orthonormal_iff_ite.mp b.orthonormal]

private theorem norm_sq_eq_sum (x : HermiteCoords) :
    ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x

theorem hermiteEvenProjection_norm_le (s : Fin 3) : ‖hermiteEvenProjection s‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  have hs (v : HermiteCoords) : Summable (fun j => ‖v j‖ ^ 2) := by
    simpa using (lp.memℓp v).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  apply Summable.tsum_le_tsum _ (hs _) (hs x)
  intro j
  rw [hermiteEvenProjection_coord]
  split <;> simp

theorem hermiteEvenEmbedding_norm_le (b : HilbertBasis ℕ ℂ E) (s : Fin 3) :
    ‖hermiteEvenEmbedding b s‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  unfold hermiteEvenEmbedding
  rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul]
  exact ((hermiteEvenProjection s).le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right (hermiteEvenProjection_norm_le s) (norm_nonneg x))

theorem hermiteOddEmbedding_norm_le (b : HilbertBasis ℕ ℂ E) (s : Fin 3) :
    ‖hermiteOddEmbedding b s‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

theorem hermiteEvenEmbedding_adjoint_selected (b : HilbertBasis ℕ ℂ E)
    (s : Fin 3) (j : ℕ) (h : hermiteEvenPhysical s j) :
    (hermiteEvenEmbedding b s).adjoint (b (hermiteFullEvenIndex s j)) =
      lp.single 2 j (1 : ℂ) := by
  apply Subtype.ext
  funext k
  change (hermiteEvenEmbedding b s).adjoint (b (hermiteFullEvenIndex s j)) k =
    (lp.single 2 j (1 : ℂ) : HermiteCoords) k
  rw [hermiteEvenEmbedding_adjoint_basis]
  by_cases hkj : k = j
  · subst k
    simp [h]
  · have he : ¬(hermiteEvenPhysical s k ∧ hermiteFullEvenIndex s k =
        hermiteFullEvenIndex s j) := fun hk =>
        hkj (hermiteFullEvenIndex_injective hk.1 h hk.2).2
    rw [lp.single_apply_ne _ _ _ hkj]
    simp [he]

theorem hermiteOddEmbedding_adjoint_selected (b : HilbertBasis ℕ ℂ E)
    (s : Fin 3) (j : ℕ) :
    (hermiteOddEmbedding b s).adjoint (b (hermiteFullOddIndex s j)) =
      lp.single 2 j (1 : ℂ) := by
  apply Subtype.ext
  funext k
  change (hermiteOddEmbedding b s).adjoint (b (hermiteFullOddIndex s j)) k =
    (lp.single 2 j (1 : ℂ) : HermiteCoords) k
  rw [hermiteOddEmbedding_adjoint_basis]
  by_cases hkj : k = j
  · subst k
    simp
  · have he : hermiteFullOddIndex s k ≠ hermiteFullOddIndex s j := fun hk =>
      hkj (hermiteFullOddIndex_injective hk).2
    rw [lp.single_apply_ne _ _ _ hkj]
    simp [he]

theorem hermiteEvenEmbedding_adjoint_absent (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (n : ℕ)
    (h : ∀ j, hermiteEvenPhysical s j → hermiteFullEvenIndex s j ≠ n) :
    (hermiteEvenEmbedding b s).adjoint (b n) = 0 := by
  apply Subtype.ext
  funext j
  change (hermiteEvenEmbedding b s).adjoint (b n) j = (0 : HermiteCoords) j
  rw [hermiteEvenEmbedding_adjoint_basis, FunLike.coe_zero]
  simp only [Pi.zero_apply]
  by_cases hj : hermiteEvenPhysical s j ∧ hermiteFullEvenIndex s j = n
  · exact (h j hj.1 hj.2).elim
  · simp [hj]

theorem hermiteOddEmbedding_adjoint_absent (b : HilbertBasis ℕ ℂ E) (s : Fin 3) (n : ℕ)
    (h : ∀ j, hermiteFullOddIndex s j ≠ n) :
    (hermiteOddEmbedding b s).adjoint (b n) = 0 := by
  apply Subtype.ext
  funext j
  change (hermiteOddEmbedding b s).adjoint (b n) j = (0 : HermiteCoords) j
  rw [hermiteOddEmbedding_adjoint_basis, FunLike.coe_zero]
  simp [h j]

/-- The coordinate Hilbert basis, with one in precisely the selected entry. -/
def hermiteCoordinateBasis : HilbertBasis ℕ ℂ HermiteCoords :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

@[simp] theorem hermiteCoordinateBasis_apply (j : ℕ) :
    hermiteCoordinateBasis j = lp.single 2 j (1 : ℂ) := by
  rw [← hermiteCoordinateBasis.repr_symm_single]
  rfl

private theorem coordinateMap_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : HermiteCoords →L[ℂ] F}
    (h : ∀ j, A (lp.single 2 j (1 : ℂ)) = B (lp.single 2 j (1 : ℂ))) : A = B := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hermiteCoordinateBasis.dense_span)
  rintro _ ⟨j, rfl⟩
  simpa only [hermiteCoordinateBasis_apply] using h j

theorem hermiteEvenEmbedding_initialProjection (b : HilbertBasis ℕ ℂ E) (s : Fin 3) :
    (hermiteEvenEmbedding b s).adjoint.comp (hermiteEvenEmbedding b s) =
      hermiteEvenProjection s := by
  apply coordinateMap_ext
  intro j
  rw [comp_apply, hermiteEvenEmbedding_single, hermiteEvenProjection_single]
  by_cases h : hermiteEvenPhysical s j
  · simp only [h, ite_true, one_smul]
    exact hermiteEvenEmbedding_adjoint_selected b s j h
  · simp [h]

theorem hermiteOddEmbedding_initialProjection (b : HilbertBasis ℕ ℂ E) (s : Fin 3) :
    (hermiteOddEmbedding b s).adjoint.comp (hermiteOddEmbedding b s) = 1 := by
  apply coordinateMap_ext
  intro j
  rw [comp_apply, hermiteOddEmbedding_single, one_smul,
    hermiteOddEmbedding_adjoint_selected]
  rfl

private theorem adjoint_even_odd_comp (b : HilbertBasis ℕ ℂ E) (s r : Fin 3) :
    (hermiteOddEmbedding b r).adjoint.comp (hermiteEvenEmbedding b s) = 0 := by
  apply coordinateMap_ext
  intro j
  rw [comp_apply, hermiteEvenEmbedding_single]
  by_cases h : hermiteEvenPhysical s j
  · simp only [h, ite_true, one_smul, zero_apply]
    exact hermiteOddEmbedding_adjoint_absent b r _ fun k =>
      (hermiteFullEvenIndex_ne_odd s r j k).symm
  · simp [h]

/-- The two parity families have orthogonal ranges. -/
theorem hermiteEvenOddEmbedding_orthogonal (b : HilbertBasis ℕ ℂ E) (s r : Fin 3)
    (x y : HermiteCoords) :
    ⟪hermiteEvenEmbedding b s x, hermiteOddEmbedding b r y⟫_ℂ = 0 := by
  rw [← adjoint_inner_left]
  change ⟪((hermiteOddEmbedding b r).adjoint.comp (hermiteEvenEmbedding b s)) x, y⟫_ℂ = 0
  rw [adjoint_even_odd_comp, zero_apply, inner_zero_left]

/-- Distinct even sectors have orthogonal ranges. -/
theorem hermiteEvenEmbedding_orthogonal (b : HilbertBasis ℕ ℂ E) {s r : Fin 3} (hsr : s ≠ r)
    (x y : HermiteCoords) :
    ⟪hermiteEvenEmbedding b s x, hermiteEvenEmbedding b r y⟫_ℂ = 0 := by
  have hc : (hermiteEvenEmbedding b r).adjoint.comp (hermiteEvenEmbedding b s) = 0 := by
    apply coordinateMap_ext
    intro j
    rw [comp_apply, hermiteEvenEmbedding_single]
    by_cases h : hermiteEvenPhysical s j
    · simp only [h, ite_true, one_smul, zero_apply]
      exact hermiteEvenEmbedding_adjoint_absent b r _ fun k hk he =>
        hsr (hermiteFullEvenIndex_injective h hk he.symm).1
    · simp [h]
  rw [← adjoint_inner_left]
  change ⟪((hermiteEvenEmbedding b r).adjoint.comp (hermiteEvenEmbedding b s)) x, y⟫_ℂ = 0
  rw [hc, zero_apply, inner_zero_left]

/-- Distinct odd sectors have orthogonal ranges. -/
theorem hermiteOddEmbedding_orthogonal (b : HilbertBasis ℕ ℂ E) {s r : Fin 3} (hsr : s ≠ r)
    (x y : HermiteCoords) :
    ⟪hermiteOddEmbedding b s x, hermiteOddEmbedding b r y⟫_ℂ = 0 := by
  have hc : (hermiteOddEmbedding b r).adjoint.comp (hermiteOddEmbedding b s) = 0 := by
    apply coordinateMap_ext
    intro j
    rw [comp_apply, hermiteOddEmbedding_single, one_smul, zero_apply]
    exact hermiteOddEmbedding_adjoint_absent b r _ fun k he =>
      hsr (hermiteFullOddIndex_injective he.symm).1
  rw [← adjoint_inner_left]
  change ⟪((hermiteOddEmbedding b r).adjoint.comp (hermiteOddEmbedding b s)) x, y⟫_ℂ = 0
  rw [hc, zero_apply, inner_zero_left]

/-- The six projected oscillator blocks resolve the identity. -/
theorem hermiteEmbedding_cover (b : HilbertBasis ℕ ℂ E) :
    (∑ s : Fin 3, ((hermiteEvenEmbedding b s).comp (hermiteEvenEmbedding b s).adjoint +
      (hermiteOddEmbedding b s).comp (hermiteOddEmbedding b s).adjoint)) = 1 := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨n, rfl⟩
  change ((∑ s : Fin 3, ((hermiteEvenEmbedding b s).comp (hermiteEvenEmbedding b s).adjoint +
      (hermiteOddEmbedding b s).comp (hermiteOddEmbedding b s).adjoint)) :
        E →L[ℂ] E) (b n) = b n
  rw [sum_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_add_distrib]
  rcases hermiteFullIndex_cover n with ⟨s, j, hj, hn⟩ | ⟨s, j, hn⟩
  · subst n
    have ho (r : Fin 3) : (hermiteOddEmbedding b r).adjoint (b (hermiteFullEvenIndex s j)) = 0 :=
      hermiteOddEmbedding_adjoint_absent b r _ (fun k => (hermiteFullEvenIndex_ne_odd s r j k).symm)
    simp only [ho, map_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single s]
    · rw [hermiteEvenEmbedding_adjoint_selected b s j hj, hermiteEvenEmbedding_single]
      simp [hj]
    · intro r _ hrs
      have he := hermiteEvenEmbedding_adjoint_absent b r (hermiteFullEvenIndex s j)
        (fun k hk he => hrs (hermiteFullEvenIndex_injective hk hj he).1)
      rw [he, map_zero]
    · simp
  · subst n
    have he (r : Fin 3) : (hermiteEvenEmbedding b r).adjoint (b (hermiteFullOddIndex s j)) = 0 :=
      hermiteEvenEmbedding_adjoint_absent b r _ (fun k _ => hermiteFullEvenIndex_ne_odd r s k j)
    simp only [he, map_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single s]
    · rw [hermiteOddEmbedding_adjoint_selected, hermiteOddEmbedding_single, one_smul]
    · intro r _ hrs
      have ho := hermiteOddEmbedding_adjoint_absent b r (hermiteFullOddIndex s j)
        (fun k ho => hrs (hermiteFullOddIndex_injective ho).1)
      rw [ho, map_zero]
    · simp

/-- Parseval for the six physical oscillator blocks. -/
theorem hermiteEmbedding_parseval (b : HilbertBasis ℕ ℂ E) (x : E) :
    (∑ s : Fin 3, (‖(hermiteEvenEmbedding b s).adjoint x‖ ^ 2 +
        ‖(hermiteOddEmbedding b s).adjoint x‖ ^ 2)) = ‖x‖ ^ 2 := by
  have hform (A : HermiteCoords →L[ℂ] E) :
      (⟪x, A (A.adjoint x)⟫_ℂ).re = ‖A.adjoint x‖ ^ 2 := by
    rw [← adjoint_inner_left]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have h := congrArg (fun A : E →L[ℂ] E => (⟪x, A x⟫_ℂ).re) (hermiteEmbedding_cover b)
  change (⟪x, ((∑ s : Fin 3,
    ((hermiteEvenEmbedding b s).comp (hermiteEvenEmbedding b s).adjoint +
    (hermiteOddEmbedding b s).comp (hermiteOddEmbedding b s).adjoint)) : E →L[ℂ] E) x⟫_ℂ).re =
      (⟪x, x⟫_ℂ).re at h
  simpa only [sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_sum, inner_add_right, Complex.re_sum,
    Complex.add_re, hform, hself] using h

end C112

end

end

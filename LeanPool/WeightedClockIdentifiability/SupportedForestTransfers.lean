/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.SupportedForestBoundary
public import LeanPool.WeightedClockIdentifiability.ActualRankOneOrigin

/-! Actual normalization/root law and controlled transfer joins for the supported
forest boundary. Core seed invertibility/normalizer are supplied seed facts;
the exterior, its support and invertibility are constructed from topology. -/

@[expose] public section

namespace CXS6106n.SupportedForestTransfers
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open SupportedForestBoundary ConnectedEdgeResponse
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
variable (src dst : E → Fin (n + 1)) (p : Fin (n + 1) → Prop) [DecidablePred p]
variable (s : Selection src dst p)

/-- The equivalence separating the core and exterior hidden indices. -/
def hiddenEquiv : ({i : Fin n // p i.succ} ⊕ {i : Fin n // ¬p i.succ}) ≃ Fin n :=
  Equiv.sumCompl (fun i : Fin n => p i.succ)

/-- The equivalence separating the core and exterior indices of the full graph. -/
def fullEquiv : (Unit ⊕ ({i : Fin n // p i.succ} ⊕ {i : Fin n // ¬p i.succ})) ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl Unit) (hiddenEquiv p)).trans rootEquiv

/-- The injection entries retained on the selected core. -/
def coreInjections (f₀ r₀ : E → ℝ) : {i : Fin n // p i.succ} → ℝ :=
  fun i => -rateGenerator src dst f₀ r₀ i.val.succ 0

lemma actual_injection_coordinates (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0) :
    injections (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)) ∘
        hiddenEquiv p = TransientCoreInvariance.injections (coreInjections src dst p f₀ r₀) := by
  funext i
  cases i with
  | inl i =>
    change -rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀) i.val.succ 0 =
      -rateGenerator src dst f₀ r₀ i.val.succ 0
    rw [forward,reverse,rateGenerator_add]
    simp only [Matrix.add_apply]
    rw [exterior_core_column src dst p s _ _ hroot,add_zero]
  | inr i =>
    change -rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀) i.val.succ 0 = 0
    have hz := root_injection_zero src dst p s f₀ r₀ hs hroot ⟨i.val.succ,i.property⟩
    rw [hz,neg_zero]

lemma normalization_reindex (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    (normalizationMatrix S a).submatrix
      (Equiv.sumCongr (Equiv.refl Unit) (hiddenEquiv p))
      (Equiv.sumCongr (Equiv.refl Unit) (hiddenEquiv p)) =
    normalizationMatrix (S.submatrix (hiddenEquiv p) (hiddenEquiv p)) (a ∘ hiddenEquiv p) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- The actual row-replaced full generator, in root/core/exterior coordinates. -/
theorem actual_normalization_coordinates (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0) :
    (normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      (fullEquiv p) (fullEquiv p) =
    normalizationMatrix
      (TransientCoreInvariance.boundary (coreBlock src dst p f₀ r₀)
        (coupling src dst p s f₀ r₀) (hiddenExteriorBlock src dst p s))
      (TransientCoreInvariance.injections (coreInjections src dst p f₀ r₀)) := by
  change ((normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s
    r₀))).submatrix
      rootEquiv rootEquiv).submatrix
      (Equiv.sumCongr (Equiv.refl Unit) (hiddenEquiv p))
      (Equiv.sumCongr (Equiv.refl Unit) (hiddenEquiv p)) = _
  rw [ActualHiddenTransfer.actual_normalization_coordinates,normalization_reindex]
  have hb : (killed (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s
    r₀))).submatrix
      (hiddenEquiv p) (hiddenEquiv p) =
      TransientCoreInvariance.boundary (coreBlock src dst p f₀ r₀)
        (coupling src dst p s f₀ r₀) (hiddenExteriorBlock src dst p s) :=
    actual_killed_boundary src dst p s f₀ r₀ hs
  rw [hb,actual_injection_coordinates src dst p s f₀ r₀ hs hroot]

/-- Full normalization invertibility is derived from the constructed exterior
and supplied isolated seed prerequisites. -/
theorem actual_normalization_isUnit (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    IsUnit (normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s
      r₀))) := by
  apply (Matrix.isUnit_submatrix_equiv (fullEquiv p) (fullEquiv p)).mp
  rw [actual_normalization_coordinates src dst p s f₀ r₀ hs hroot]
  exact TransientCoreInvariance.boundary_normalization_isUnit _ _ _ _ hS
    (hiddenExteriorBlock_isUnit src dst p s hroot) ht

/-- Exact sensor occupation computed by the actual full normalization inverse. -/
theorem actual_root_inverse (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    (normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)))⁻¹ 0 0 =
    (normalizationMatrix (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀))⁻¹
      (Sum.inl ()) (Sum.inl ()) := by
  have hi := congrArg (fun M => M⁻¹)
    (actual_normalization_coordinates src dst p s f₀ r₀ hs hroot)
  rw [Matrix.inv_submatrix_equiv] at hi
  have he := congrFun (congrFun hi (Sum.inl ())) (Sum.inl ())
  change (normalized (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s
    r₀)))⁻¹ 0 0 = _ at he
  rw [he]
  exact TransientCoreInvariance.root_occupation_eq _ _ _ _ hS
    (hiddenExteriorBlock_isUnit src dst p s hroot) ht

/-- The root reading uses the actual normalized-system law, not an assumed
stationary response formula. -/
theorem actual_root_law (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    CXS61.PartialStationarity.law
      (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)) 0 =
    (normalizationMatrix (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀))⁻¹
      (Sum.inl ()) (Sum.inl ()) := by
  rw [CXS61.PartialStationarity.law]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact actual_root_inverse src dst p s f₀ r₀ hs hroot hS ht

lemma law_stationary_of_normalized_unit (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, ∑ i, L i j = 0) (hu : IsUnit (normalized L)) :
    IsNormalizedStationary L (CXS61.PartialStationarity.law L) := by
  have hs : normalized L *ᵥ CXS61.PartialStationarity.law L = Pi.single 0 1 := by
    rw [CXS61.PartialStationarity.law, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_mulVec]
  have hsum : ∑ i, CXS61.PartialStationarity.law L i = 1 := by
    simpa [normalized, Matrix.mulVec, dotProduct] using congrFun hs 0
  have hhidden : ∀ i : Fin n, (L *ᵥ CXS61.PartialStationarity.law L) i.succ = 0 := by
    intro i
    simpa [normalized, Matrix.mulVec, dotProduct, Fin.succ_ne_zero] using congrFun hs i.succ
  have hall : ∑ i, (L *ᵥ CXS61.PartialStationarity.law L) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hcol,zero_mul,Finset.sum_const_zero]
  rw [Fin.sum_univ_succ] at hall
  simp only [hhidden,Finset.sum_const_zero,add_zero] at hall
  refine ⟨?_,hsum⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hall
  · exact hhidden j

theorem actual_stationary_law (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    IsNormalizedStationary
      (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))
      (CXS61.PartialStationarity.law
        (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))) :=
  law_stationary_of_normalized_unit _ (rateGenerator_column_sum _ _ _ _)
    (actual_normalization_isUnit src dst p s f₀ r₀ hs hroot hS ht)


/-- Exact root law for every core-supported intervention. The unchanged
exterior construction is the same single assignment at all settings. -/
theorem actual_controlled_root_law (f₀ r₀ b : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hb : ∀ e, ¬(p (src e) ∧ p (dst e)) → b e = 1)
    (hS : IsUnit (coreBlock src dst p (fun e => b e * f₀ e) (fun e => b e * r₀ e)))
    (ht : normalizer (coreBlock src dst p (fun e => b e * f₀ e) (fun e => b e * r₀ e))
      (coreInjections src dst p (fun e => b e * f₀ e) (fun e => b e * r₀ e)) ≠ 0) :
    CXS61.PartialStationarity.law
      (rateGenerator src dst (fun e => b e*forward src dst p s f₀ e)
        (fun e => b e*reverse src dst p s r₀ e)) 0 =
    (normalizationMatrix (coreBlock src dst p (fun e => b e*f₀ e) (fun e => b e*r₀ e))
      (coreInjections src dst p (fun e => b e*f₀ e) (fun e => b e*r₀ e)))⁻¹
      (Sum.inl ()) (Sum.inl ()) := by
  obtain ⟨hf,hr⟩ := barrier_commutes src dst p s f₀ r₀ b hb
  rw [hf,hr]
  exact actual_root_law src dst p s _ _ (seed_supported_barrier src dst p f₀ r₀ b hs) hroot hS ht

omit [DecidableEq E] in
/-- Ordinary connected topology gives an ACTUAL nonnegative supported
boundary with preserved isolated-core root occupation. No parent map, forest,
exterior unit, block generator or reading equality is an input. -/
theorem connected_topology_boundary (hc : ConnectedToSensor src dst)
    (f₀ r₀ : E → ℝ) (hs : SeedSupported src dst p f₀ r₀) (hroot : p 0)
    (hf : ∀ e, 0 ≤ f₀ e) (hr : ∀ e, 0 ≤ r₀ e)
    (hS : IsUnit (coreBlock src dst p f₀ r₀))
    (ht : normalizer (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀) ≠ 0) :
    ∃ f r : E → ℝ, (∀ e, 0 ≤ f e ∧ 0 ≤ r e) ∧
      (∀ e, p (src e) ∧ p (dst e) → f e = f₀ e ∧ r e = r₀ e) ∧
      IsUnit (normalized (rateGenerator src dst f r)) ∧
      IsNormalizedStationary (rateGenerator src dst f r) (CXS61.PartialStationarity.law
        (rateGenerator src dst f r)) ∧
      CXS61.PartialStationarity.law (rateGenerator src dst f r) 0 =
        (normalizationMatrix (coreBlock src dst p f₀ r₀) (coreInjections src dst p f₀ r₀))⁻¹
          (Sum.inl ()) (Sum.inl ()) := by
  classical
  let s := select src dst p hc hroot
  refine ⟨forward src dst p s f₀,reverse src dst p s r₀,actual_nonneg src dst p s f₀ r₀ hf
    hr,?_,?_,?_,?_⟩
  · intro e he; exact core_rates_preserved src dst p s f₀ r₀ e he
  · exact actual_normalization_isUnit src dst p s f₀ r₀ hs hroot hS ht
  · exact actual_stationary_law src dst p s f₀ r₀ hs hroot hS ht
  · exact actual_root_law src dst p s f₀ r₀ hs hroot hS ht


end
end CXS6106n.SupportedForestTransfers

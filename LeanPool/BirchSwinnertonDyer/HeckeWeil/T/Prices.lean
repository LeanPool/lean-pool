/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.API
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Parity.Correction
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Exact.Exists
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Spec
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Proof

/-! # Dense embeddings and exact prices at places -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

open NumberField InfinitePlace Completion

open scoped Classical in
/-- Choice of completion fields using Place.Completion. -/
def actual (v : Place K) : Coeff v where
  F := v.Completion
  emb := algebraMap K _
  isom := v.norm_algebraMap
  ultra := v.isUltrametricDist

open scoped Classical in
lemma actual_dense (v : Place K) : DenseRange (actual v).emb := v.denseRange_algebraMap

open scoped Classical in
lemma completion_dense [IsTotallyComplex K] (v : Place K) :
    DenseRange (completion v).emb := by
  cases v with
  | inf v =>
    change DenseRange v.embedding
    apply ((surjective_extensionEmbedding_of_isComplex
      (IsTotallyComplex.isComplex v)).denseRange.comp
          (AbsoluteValue.Completion.denseRange_coe v.val)
      (isometry_extensionEmbedding v).continuous).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (extensionEmbedding_coe v x).symm⟩
  | fin v => exact v.place.denseRange_algebraMap

open scoped Classical in
lemma big_dense [IsTotallyComplex K] (v : Place K) (hv : v.IsInf) :
    DenseRange (big v).emb := by
  cases v with
  | inf v => exact completion_dense _
  | fin => simp [Place.IsInf] at hv

open Schanuel

open scoped Classical in
lemma anchor [Nontrivial E] : ∃ H : ExactPrice E K, Anchor H := by
  apply anchor_exists
  obtain ⟨p, h⟩ := Flats.API.exists_price (Module.finrank ℝ E)
  refine ⟨p.pull (stdOrthonormalBasis ℝ E).repr, ?_⟩
  funext x y
  rw [TensorPrice.Price.d_pull, h]
  exact LinearIsometryEquiv.dist_map _ _ _

open scoped Classical in
instance : TargetAPI where
  arithmeticPrices := by
    intro K _ _ _ d hd
    have : NeZero d := ⟨by omega⟩
    obtain ⟨H, h⟩ := anchor (E := EuclideanSpace ℝ (Fin d)) (K := K)
    exact ⟨H, fun _ ht => h.thermal completion ht (fun v _ => completion_dense v)⟩
  bigArithmeticPrices := by
    intro K _ _ _ E _ _ _ hE
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨H, h⟩ := anchor (E := E) (K := K)
    exact ⟨H, fun _ ht => h.thermal big ht big_dense⟩

end OAI.NumberTheory.HeckeWeil.T

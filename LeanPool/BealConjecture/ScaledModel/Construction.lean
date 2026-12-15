/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.ScaledModel
public import LeanPool.BealConjecture.LocalModel.Construction
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Value

/-! Constructor for zoom laboratories. -/

@[expose] public section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal.ScaledModel
open Cone

variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)

open RingOfIntegers

open scoped Classical in
/-- The make base for the scaled local model, given by `Finset.univ.image fun i => emb (basis K
  i)`. -/
@[no_expose] def makeBase : Finset B :=
  Finset.univ.image fun i => emb (basis K i)

variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))

open scoped Classical in
theorem make_mem (P : PriceAt B) (hp : P.av v.resPrime.val < 1)
    (x : 𝓞 K) (j : LocalModel.ι B) :
    emb x ∈ (LocalModel.make v.resPrime P hp hq (makeBase emb)).S j := by
  let e := emb.comp (algebraMap (𝓞 K) K)
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  · exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  · exact LocalModel.mem_O_of_isIntegral _ (IsIntegral.map e.toIntAlgHom
    (RingOfIntegers.isIntegral _))

open scoped Classical in
/-- Zoom lab from any family of prices, given the heated absolute value
identity and an algebraic closure of the rationals in the arena field. -/
def ofPrices {I : Type} (u : Ultrafilter I)
    (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i)
    (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ))
    (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B := B
  emb := emb
  I := I
  u := u
  lab i := LocalModel.make _ (P i) (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one (t_pos i))
    hq (makeBase emb)
  b := b
  t := t
  b_pos := b_pos
  t_pos := t_pos
  tendsto_b := tendsto_b
  tendsto_bt := tendsto_bt
  bt_eq := bt_eq
  av_emb := av_emb
  emb_mem x i j := make_mem _ _ _ _ _ x j

end OAI.NumberTheory.Beal.ScaledModel

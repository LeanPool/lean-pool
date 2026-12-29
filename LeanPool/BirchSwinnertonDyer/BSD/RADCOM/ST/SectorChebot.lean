/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Frob
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.LogChebot
import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Green.Embeddings
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.ChebotProof

/-!
# Chebotarev in log windows: restriction to subfields; sectors
-/

@[expose] public section
noncomputable section
open Function Filter Topology Set

namespace OAI.NumberTheory.BSD.RADCOM

namespace LogChebot

open OAI.NumberTheory.RankCircuits Module
open scoped BigOperators

section General

variable {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Field F] [NumberField F]

open scoped Classical in
lemma expect_emb_comp (i : K →+* F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ 𝔼 σ : FinEmb F p, if frobeniusAt (σ.comp i) = g then pWeight p else 0)
      (1 / finrank ℚ K) := by
  have h := (density g).const_mul (finrank ℚ K : ℝ)⁻¹
  rw [mul_one, ← one_div] at h
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  beta_reduce
  rw [OAI.NumberTheory.ShaFiniteness.expect_embeddings_restrict i
      (fun σ : FinEmb K p ↦ if frobeniusAt σ = g then pWeight p else 0)]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_mul_eq_mul_div, one_mul]

open scoped Classical in
lemma emb_comp (i : K →+* F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ ∑ σ : FinEmb F p, if frobeniusAt (σ.comp i) = g then pWeight p else 0)
      ((finrank ℚ F : ℝ) / finrank ℚ K) := by
  have h := (expect_emb_comp i g).const_mul (finrank ℚ F : ℝ)
  rw [mul_one_div] at h
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  have hF : 0 < finrank ℚ F := finrank_pos
  beta_reduce
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    mul_div_cancel₀ _ (by positivity)]

open scoped Classical in
lemma sector_comp (i : K →+* F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ ∑ v : AV F (some p),
        if (v.comp i).frob = g then v.weight * pWeight p else 0)
      (1 / finrank ℚ K) := by
  refine (expect_emb_comp i g).congr (Eventually.of_forall fun p ↦ ?_)
  beta_reduce
  have h := AV.sum_weight_mul
    (fun v : AV F (some p) ↦ if (v.comp i).frob = g then pWeight p else 0)
  simp only [mul_ite, mul_zero] at h
  refine Eq.trans ?_ h.symm
  refine Finset.expect_congr rfl (fun σ _ ↦ ?_)
  rw [← AV.frob_av (p := p) (σ.comp i)]
  rfl

end General

variable {K F : NF} [IsGalois ℚ K]

open scoped Classical in
lemma emb_down (h : K ≤ F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ ∑ σ : FinEmb F p,
        if frobeniusAt (σ.comp (NF.incl h).toRingHom) = g then pWeight p else 0)
      ((finrank ℚ F : ℝ) / finrank ℚ K) :=
  emb_comp (NF.incl h).toRingHom g

open scoped Classical in
lemma sector_down (h : K ≤ F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ ∑ v : Sector F (some p),
        if (v.down h).frob = g then v.weight * pWeight p else 0)
      (1 / finrank ℚ K) :=
  sector_comp (NF.incl h).toRingHom g

end LogChebot
end OAI.NumberTheory.BSD.RADCOM

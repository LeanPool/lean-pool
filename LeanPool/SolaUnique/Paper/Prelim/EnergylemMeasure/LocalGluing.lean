/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs

import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Capacity.Representative.Unique

/-! # Energylem Measure: Local Gluing -/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace PLaplace.Paper.energylem_measure

private theorem ae_zero_off_compact {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Q : Opens (Fin n → ℝ)) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {ν : Measure Q}
    (hν : ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → ν E = 0)
    {w f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f)
    (hfw : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w)
    (hw : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → w x = 0) :
    ∀ᵐ x : Q ∂ν, x.val ∉ K → f x.val = 0 := by
  let U : Opens (Fin n → ℝ) := ⟨(Q : Set (Fin n → ℝ)) \ K, Q.isOpen.sdiff hK.isClosed⟩
  have hUQ : (U : Set (Fin n → ℝ)) ⊆ Q := sdiff_subset
  have hfU : IsQuasiContinuousOn p (U : Set (Fin n → ℝ)) f := by
    intro ε hε
    obtain ⟨O, hO, hOc, hcont⟩ := hf ε hε
    exact ⟨O, hO, hOc, hcont.mono (sdiff_subset_sdiff_left hUQ)⟩
  have hzero : f =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] (fun _ => 0) := by
    have hle := Measure.restrict_mono hUQ (le_refl (volume : Measure (Fin n → ℝ)))
    filter_upwards [ae_mono hle hfw, ae_mono hle hw, ae_restrict_mem U.isOpen.measurableSet]
      with x h₁ h₂ hx
    exact h₁.trans (h₂ hx.2)
  have hqe := Capacity.qe_eq_of_ae_eq hp U hfU
    (isQuasiContinuousOn_of_continuous hp _ continuous_const) hzero
  apply Capacity.ae_of_qe_of_diffuse hp _ Q.isOpen.measurableSet hν
  refine isPolar_mono ?_ hqe
  rintro _ ⟨x, hx, rfl⟩
  push Not at hx
  exact ⟨⟨x.property, hx.1⟩, hx.2⟩

private theorem integrable_piece {n : ℕ} (Q : Opens (Fin n → ℝ))
    {ν : Measure Q} {B : Opens (Fin n → ℝ)} {η f : (Fin n → ℝ) → ℝ}
    (hη : tsupport η ⊆ B)
    (hI : IntegrableOn (fun x : Q => η x.val * f x.val) (Subtype.val ⁻¹' (B : Set (Fin n → ℝ))) ν) :
    Integrable (fun x : Q => η x.val * f x.val) ν ∧
      (∫ x in (Subtype.val ⁻¹' (B : Set (Fin n → ℝ))), η (x : Q).val * f x.val ∂ν) =
        ∫ x : Q, η x.val * f x.val ∂ν := by
  have hBm : MeasurableSet (Subtype.val ⁻¹' (B : Set (Fin n → ℝ)) : Set Q) :=
    measurable_subtype_coe B.isOpen.measurableSet
  have heq : (Subtype.val ⁻¹' (B : Set (Fin n → ℝ)) : Set Q).indicator
      (fun x => η x.val * f x.val) = fun x : Q => η x.val * f x.val := by
    funext x
    by_cases hx : x ∈ (Subtype.val ⁻¹' (B : Set (Fin n → ℝ)) : Set Q)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hs => hx (hη hs)),
        zero_mul]
  exact ⟨heq ▸ hI.integrable_indicator hBm, by rw [← integral_indicator hBm, heq]⟩

/-- `energylem-measure#local-gluing`. For any finite ball
cover and subordinate smooth partition of unity near the compact support of a bounded Sobolev
test, the sum of the ballwise actions is the single signed integral over the carrier. -/
theorem local_gluing {n : ℕ} (Q : Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (p : ℝ) (hp : 2 < p) (_hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0 ∧ m.neg E = 0) →
    ∀ (w G) (_hw : MemSobolev Q p (le_of_lt (one_lt_two.trans hp)) w G)
      (_hb : MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))))
      (K : Set (Fin n → ℝ)), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → w x = 0) →
    ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
    ∀ {N : ℕ} (z : Fin N → (Fin n → ℝ)) (r : Fin N → ℝ),
      (∀ i, 0 < r i ∧ {y | len (y - z i) ≤ r i} ⊆ (Q : Set (Fin n → ℝ))) →
      K ⊆ ⋃ i, (euclidBall (z i) (r i) : Set (Fin n → ℝ)) →
    ∀ (η : Fin N → (Fin n → ℝ) → ℝ),
      (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i) ∧
        tsupport (η i) ⊆ (euclidBall (z i) (r i) : Set (Fin n → ℝ)) ∧ ∀ x, 0 ≤ η i x) →
      (∀ x, ∑ i, η i x ≤ 1) →
      (∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ∑ i, η i x = 1) →
    ∀ (A : Fin N → ℝ),
      (∀ i, let B : Set Q := Subtype.val ⁻¹' (euclidBall (z i) (r i) : Set (Fin n → ℝ))
        IntegrableOn (fun x : Q => η i x.val * f x.val) B m.pos ∧
        IntegrableOn (fun x : Q => η i x.val * f x.val) B m.neg ∧
        A i = (∫ x in B, η i (x : Q).val * f x.val ∂m.pos) -
          (∫ x in B, η i (x : Q).val * f x.val ∂m.neg)) →
      Integrable (fun x : Q => f x.val) m.pos ∧ Integrable (fun x : Q => f x.val) m.neg ∧
      ∑ i, A i = (∫ x : Q, f x.val ∂m.pos) - ∫ x : Q, f x.val ∂m.neg := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro hd w G hw hb K hK hKQ hSupp f hf hfw N z r hB hCov η hη hηle hηsum A hA
  obtain ⟨V, _, hKV, hV⟩ := hηsum
  have hs : ∀ x ∈ K, ∑ i, η i x = 1 := fun x hx => hV x (hKV hx)
  have assemble (ν : Measure Q)
      (hν : ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → ν E = 0) :
      (fun x : Q => ∑ i, η i x.val * f x.val) =ᵐ[ν] (fun x => f x.val) := by
    filter_upwards [ae_zero_off_compact (one_lt_two.trans hp) Q hK hν hf hfw hSupp] with x hx
    rw [← Finset.sum_mul]
    by_cases hxK : x.val ∈ K
    · rw [hs _ hxK, one_mul]
    · rw [hx hxK, mul_zero]
  have hpos := assemble m.pos (fun E hE he => (hd E hE he).1)
  have hneg := assemble m.neg (fun E hE he => (hd E hE he).2)
  have hpI (i : Fin N) := integrable_piece Q (hη i).2.2.1 (hA i).1
  have hnI (i : Fin N) := integrable_piece Q (hη i).2.2.1 (hA i).2.1
  refine ⟨(integrable_finsetSum _ (fun i _ => (hpI i).1)).congr hpos,
    (integrable_finsetSum _ (fun i _ => (hnI i).1)).congr hneg, ?_⟩
  rw [← integral_congr_ae hpos, ← integral_congr_ae hneg,
    integral_finsetSum _ (fun i _ => (hpI i).1),
    integral_finsetSum _ (fun i _ => (hnI i).1), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (hA i).2.2.trans (congrArg₂ (· - ·) (hpI i).2 (hnI i).2)

end PLaplace.Paper.energylem_measure

end

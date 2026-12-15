/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.C182Rank.SpectralCount
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith

/-! # Finite Prefix Pairing -/

@[expose] public section
noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace C181Broader

variable {HS HD AS AD : Type*}
  [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS]
  [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
  [NormedAddCommGroup AS] [InnerProductSpace ℂ AS] [CompleteSpace AS]
  [NormedAddCommGroup AD] [InnerProductSpace ℂ AD] [CompleteSpace AD]
  {I J : Type*}

/-- Finite matching step for the fixed-body transfer. The two Gram operators are
formed from aperture restrictions, so their defect forms are the total norm
squared minus the inside norm squared. The transported energy inequalities are
the only interface with the padded physical maps, in either direction. The
destination labels are distinct even when several eigenvalues coincide. -/
theorem finite_prefix_pairing
    (sourceInside : HS →L[ℂ] AS) (destInside : HD →L[ℂ] AD)
    (transfer : HS →L[ℂ] HD) {C : ℝ} (hC : 4 ≤ C)
    (sourceBasis : HilbertBasis I ℂ HS) (destBasis : HilbertBasis J ℂ HD)
    (sourceLambda : I → ℝ) (destLambda : J → ℝ)
    (sourceEig : ∀ i,
      (sourceInside.adjoint ∘L sourceInside) (sourceBasis i) =
        (sourceLambda i : ℂ) • sourceBasis i)
    (destEig : ∀ j,
      (destInside.adjoint ∘L destInside) (destBasis j) =
        (destLambda j : ℂ) • destBasis j)
    (sourceContract : ∀ i, sourceLambda i ≤ 1)
    (physicalTransfer : ∀ (q : ℝ), 0 ≤ q → q ≤ 1 / 4 → ∀ v : HS,
      ‖v‖ ^ 2 - ‖sourceInside v‖ ^ 2 ≤ q * ‖v‖ ^ 2 →
      ‖v‖ ^ 2 / 4 ≤ ‖transfer v‖ ^ 2 ∧
        ‖transfer v‖ ^ 2 - ‖destInside (transfer v)‖ ^ 2 ≤ (C * q) * ‖transfer v‖ ^ 2)
    (s : Finset I) (deep : ∀ i ∈ s, 1 - sourceLambda i < 1 / C) :
    ∃ f : s → J, Function.Injective f ∧
      ∀ i : s, 1 - destLambda (f i) ≤ C * (1 - sourceLambda i.val) := by
  classical
  let sourceQ : I → ℝ := fun i => 1 - sourceLambda i
  let destQ : J → ℝ := fun j => 1 - destLambda j
  let sourceG := sourceInside.adjoint ∘L sourceInside
  let destG := destInside.adjoint ∘L destInside
  let sourceB := ContinuousLinearMap.id ℂ HS - sourceG
  let destB := ContinuousLinearMap.id ℂ HD - destG
  have sourceSymm : sourceB.IsSymmetric := by
    apply LinearMap.IsSymmetric.id.sub
    intro v w
    change inner ℂ (sourceInside.adjoint (sourceInside v)) w =
      inner ℂ v (sourceInside.adjoint (sourceInside w))
    rw [adjoint_inner_left, adjoint_inner_right]
  have destSymm : destB.IsSymmetric := by
    apply LinearMap.IsSymmetric.id.sub
    intro v w
    change inner ℂ (destInside.adjoint (destInside v)) w =
      inner ℂ v (destInside.adjoint (destInside w))
    rw [adjoint_inner_left, adjoint_inner_right]
  have sourceDefectEig (i : I) :
      sourceB (sourceBasis i) = (sourceQ i : ℂ) • sourceBasis i := by
    change sourceBasis i - sourceG (sourceBasis i) = _
    rw [show sourceG (sourceBasis i) = _ from sourceEig i]
    simp only [sourceQ, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have destDefectEig (j : J) :
      destB (destBasis j) = (destQ j : ℂ) • destBasis j := by
    change destBasis j - destG (destBasis j) = _
    rw [show destG (destBasis j) = _ from destEig j]
    simp only [destQ, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have sourceEnergy (v : HS) :
      (inner ℂ v (sourceB v)).re = ‖v‖ ^ 2 - ‖sourceInside v‖ ^ 2 := by
    change (inner ℂ v (v - sourceG v)).re = _
    rw [inner_sub_right, Complex.sub_re]
    change RCLike.re (inner ℂ v v) - RCLike.re (inner ℂ v (sourceG v)) = _
    rw [inner_self_eq_norm_sq, ← sourceInside.apply_norm_sq_eq_inner_adjoint_right v]
  have destEnergy (v : HD) :
      (inner ℂ v (destB v)).re = ‖v‖ ^ 2 - ‖destInside v‖ ^ 2 := by
    change (inner ℂ v (v - destG v)).re = _
    rw [inner_sub_right, Complex.sub_re]
    change RCLike.re (inner ℂ v v) - RCLike.re (inner ℂ v (destG v)) = _
    rw [inner_self_eq_norm_sq, ← destInside.apply_norm_sq_eq_inner_adjoint_right v]
  change ∃ f : s → J, Function.Injective f ∧ ∀ i : s, destQ (f i) ≤ C * sourceQ i.val
  change ∀ i ∈ s, sourceQ i < 1 / C at deep
  revert deep
  refine s.strongInductionOn ?_
  intro t ih ht
  by_cases hne : t.Nonempty
  · obtain ⟨k, hk, hmax⟩ := t.exists_max_image sourceQ hne
    let e := t.erase k
    have hsub : e ⊂ t := Finset.erase_ssubset hk
    obtain ⟨f, hf, hpair⟩ := ih e hsub (fun i hi => ht i (Finset.mem_of_mem_erase hi))
    have hq0 : 0 ≤ sourceQ k := sub_nonneg.mpr (sourceContract k)
    have hq : sourceQ k ≤ 1 / 4 := (ht k hk).le.trans
      (one_div_le_one_div_of_le (by norm_num) hC)
    let gen : t → HS := fun i => sourceBasis i.val
    let V := Submodule.span ℂ (Set.range gen)
    have hV : Module.finrank ℂ V = t.card := by
      have hLI : LinearIndependent ℂ gen :=
        (sourceBasis.orthonormal.comp (fun i : t => i.val) Subtype.val_injective).linearIndependent
      exact (finrank_span_eq_card hLI).trans (Fintype.card_coe _)
    have trialSource (v : HS) (hv : v ∈ V) :
        ‖v‖ ^ 2 - ‖sourceInside v‖ ^ 2 ≤ sourceQ k * ‖v‖ ^ 2 := by
      have zeroCoord (i : I) (hi : i ∉ t) : sourceBasis.repr v i = 0 := by
        refine Submodule.span_induction (p := fun w _ => sourceBasis.repr w i = 0)
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨a, rfl⟩
          change sourceBasis.repr (sourceBasis a.val) i = 0
          rw [sourceBasis.repr_self]
          have hia : i ≠ a.val := by
            intro eq
            apply hi
            rw [eq]
            exact a.property
          rw [lp.single_apply, Pi.single_eq_of_ne hia]
        · simp
        · intro x y hx hy hx0 hy0
          rw [map_add]
          change sourceBasis.repr x i + sourceBasis.repr y i = 0
          rw [hx0, hy0, add_zero]
        · intro c x hx hx0
          rw [map_smul]
          change c • sourceBasis.repr x i = 0
          rw [hx0, smul_zero]
      rw [← sourceEnergy]
      exact hasSum_le (fun i => by
        by_cases hi : i ∈ t
        · exact mul_le_mul_of_nonneg_right (hmax i hi) (sq_nonneg _)
        · simp only [zeroCoord i hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl])
        (C182Rank.spectral_energy_hasSum sourceBasis sourceB sourceSymm sourceQ sourceDefectEig v)
        ((C182Rank.spectral_mass_hasSum sourceBasis v).mul_left (sourceQ k))
    let T : V →ₗ[ℂ] HD := transfer.toLinearMap.comp V.subtype
    have applyT (v : V) : T v = transfer v.val := rfl
    have hT : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hz
      have lower := (physicalTransfer (sourceQ k) hq0 hq v.val
        (trialSource v.val v.property)).1
      rw [← applyT, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at lower
      apply Subtype.ext
      change v.val = 0
      by_contra hv0
      have pos := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      linarith only [lower, pos]
    have trialDest (w : HD) (hw : w ∈ LinearMap.range T) :
        (inner ℂ w (destB w)).re ≤ (C * sourceQ k) * ‖w‖ ^ 2 := by
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      rw [destEnergy, applyT]
      exact (physicalTransfer (sourceQ k) hq0 hq v.val
        (trialSource v.val v.property)).2
    let excluded : Finset J := Finset.univ.image f
    have hcard : excluded.card < Module.finrank ℂ (LinearMap.range T) := by
      rw [LinearMap.finrank_range_of_inj hT, hV]
      calc
        excluded.card = e.card := by
          dsimp only [excluded]
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
        _ < t.card := Finset.card_lt_card hsub
    obtain ⟨j, hj, hjq⟩ := C182Rank.exists_new_low_mode destBasis destB destSymm
      destQ destDefectEig (C * sourceQ k) (LinearMap.range T) trialDest excluded hcard
    let old (i : t) (hi : i.val ≠ k) : e := ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
    let g (i : t) : J := if h : i.val = k then j else f (old i h)
    have fresh (i : e) : j ≠ f i := by
      intro heq
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    refine ⟨g, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val = k <;> by_cases hb : b.val = k
      · exact Subtype.ext (ha.trans hb.symm)
      · exact False.elim (fresh (old b hb) (by simpa only [g, dite_eq_left ha, dite_eq_right hb]
        using hab))
      · exact False.elim (fresh (old a ha) (by simpa only [g, dite_eq_right ha, dite_eq_left hb]
        using hab.symm))
      · have hh : f (old a ha) = f (old b hb) := by
          simpa only [g, dite_eq_right ha, dite_eq_right hb] using hab
        exact Subtype.ext (congrArg (fun v : e => v.val) (hf hh))
    · intro i
      by_cases hi : i.val = k
      · simpa only [g, dite_eq_left hi, hi] using hjq
      · simpa only [g, dite_eq_right hi] using hpair (old i hi)
  · exact ⟨fun i => (hne ⟨i.val, i.property⟩).elim,
      fun a _ _ => (hne ⟨a.val, a.property⟩).elim,
      fun a => (hne ⟨a.val, a.property⟩).elim⟩

end C181Broader

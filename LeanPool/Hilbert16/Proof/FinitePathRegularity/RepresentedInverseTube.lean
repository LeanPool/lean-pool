/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FinitePathRegularity.RepresentedInverse
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import Mathlib.Topology.Compactness.Compact

/-! # Common interval tubes for a finite family of represented inverse maps

Source: §3.3, lines 350–355, finite freezing in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity
open Set

/-- Finitely many locally represented inverse pairs have a common interval tube.
Source: §3.3, lines 350–355. Intersect the finitely many open forward and backward domains
with the required open spatial set C. The compact tube lemma supplies a rectangle around
{0}×[a,b]. Endpoint neighborhoods enlarge [a,b] to an open interval inside that rectangle.
On that interval word equality transfers strict increase and positive derivatives from
legal words. The separate forward and backward hypotheses give both moving-image clauses. -/
theorem representedInverse_finite_tube {ι : Type*} [Finite ι]
    (a b : ℝ) (hab : a ≤ b) (C : Set ℝ) (hC : IsOpen C)
    (hIC : Icc a b ⊆ C)
    (f g : ι → ℝ → ℝ → ℝ) (A B : ι → ℝ → PositiveWord)
    (hf : ∀ i, RepresentedInverse (Icc a b) (f i) (g i) (A i) (B i))
    (hg : ∀ i, RepresentedInverse (Icc a b) (g i) (f i) (B i) (A i)) :
    let Regular := fun (f g : ℝ → ℝ → ℝ) (W G : ℝ → PositiveWord)
      (ε : ℝ) (U : Set ℝ) ↦
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
      ∀ η : ℝ, |η| < ε →
        (W η).LegalOn U ∧ (G η).LegalOn U ∧
        EqOn (W η).eval (f η) U ∧ EqOn (G η).eval (g η) U ∧
        (W η).LegalOn (g η '' U) ∧ (G η).LegalOn (f η '' U) ∧
        EqOn (W η).eval (f η) (g η '' U) ∧ EqOn (G η).eval (g η) (f η '' U) ∧
        StrictMonoOn (f η) U ∧ StrictMonoOn (g η) U ∧
        (∀ z ∈ U, 0 < deriv (f η) z ∧ 0 < deriv (g η) z) ∧
        (∀ z ∈ U, g η (f η z) = z ∧ f η (g η z) = z)
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧ OrdConnected U ∧
      Icc a b ⊆ U ∧ U ⊆ C ∧ ∀ i, Regular (f i) (g i) (A i) (B i) ε U := by
  intro Regular
  classical
  choose S hSo hS0 hSf using fun i ↦ (hf i).2
  choose T hTo hT0 hTg using fun i ↦ (hg i).2
  let D : Set (ℝ × ℝ) := {q | q.2 ∈ C} ∩ ⋂ i, S i ∩ T i
  have hDo : IsOpen D := (hC.preimage continuous_snd).inter
    (isOpen_iInter_of_finite (fun i ↦ (hSo i).inter (hTo i)))
  have hD0 : ({0} : Set ℝ) ×ˢ Icc a b ⊆ D := by
    rintro ⟨η, x⟩ ⟨rfl, hx⟩
    exact ⟨hIC hx, mem_iInter.mpr (fun i ↦ ⟨hS0 i x hx, hT0 i x hx⟩)⟩
  obtain ⟨P, V, hP, hV, h0P, hIV, hPV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hDo hD0
  have hVC : V ⊆ C := fun x hx ↦ (hPV (show (0, x) ∈ P ×ˢ V from ⟨h0P (by simp), hx⟩)).1
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.mp hP 0 (h0P (by simp))
  obtain ⟨l, ra, haI, hIa⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hV.mem_nhds (hIV (left_mem_Icc.mpr hab)))
  obtain ⟨lb, r, hbI, hIb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hV.mem_nhds (hIV (right_mem_Icc.mpr hab)))
  have hUV : Ioo l r ⊆ V := by
    intro x hx
    by_cases hxa : x < a
    · exact hIa ⟨hx.1, hxa.trans haI.2⟩
    by_cases hbx : b < x
    · exact hIb ⟨hbI.1.trans hbx, hx.2⟩
    exact hIV ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
  have hpt (η x : ℝ) (hη : |η| < ε) (hx : x ∈ Ioo l r) : (η, x) ∈ D :=
    hPV ⟨hεP (by simpa [Metric.mem_ball, Real.dist_eq] using hη), hUV hx⟩
  refine ⟨ε, hε, Ioo l r, isOpen_Ioo, ordConnected_Ioo,
    Icc_subset_Ioo haI.1 hbI.2, hUV.trans hVC, ?_⟩
  intro i
  have hF (η x : ℝ) (hη : |η| < ε) (hx : x ∈ Ioo l r) :=
    hSf i (η, x) ((mem_iInter.mp (hpt η x hη hx).2 i).1)
  have hG (η x : ℝ) (hη : |η| < ε) (hx : x ∈ Ioo l r) :=
    hTg i (η, x) ((mem_iInter.mp (hpt η x hη hx).2 i).2)
  refine ⟨fun q hq ↦ (hF q.1 q.2 (abs_lt.mpr hq.1) hq.2).1,
    fun q hq ↦ (hG q.1 q.2 (abs_lt.mpr hq.1) hq.2).1, ?_⟩
  intro η hη
  have hA : (A i η).LegalOn (Ioo l r) := fun x hx k hk ↦
    (hF η x hη hx).2.1 x rfl k hk
  have hB : (B i η).LegalOn (Ioo l r) := fun x hx k hk ↦
    (hG η x hη hx).2.1 x rfl k hk
  have heA : EqOn (A i η).eval (f i η) (Ioo l r) := fun x hx ↦
    (hF η x hη hx).2.2.1
  have heB : EqOn (B i η).eval (g i η) (Ioo l r) := fun x hx ↦
    (hG η x hη hx).2.2.1
  have reg (W : PositiveWord) (h : ℝ → ℝ) (hW : W.LegalOn (Ioo l r))
      (he : EqOn W.eval h (Ioo l r)) :
      StrictMonoOn h (Ioo l r) ∧ ∀ x ∈ Ioo l r, 0 < deriv h x := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := PositiveWord.word_legal_domain W
    obtain ⟨O, _, hIO, _, _, _, hd⟩ :=
      PositiveWord.exists_open_legal_neighborhood W (Ioo l r) hW
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro x hx y hy hxy
      rw [← he hx, ← he hy]
      exact hm (hW.mono (singleton_subset_iff.mpr hx))
        (hW.mono (singleton_subset_iff.mpr hy)) hxy
    · rw [← he.deriv isOpen_Ioo hx]
      exact (hd x (hIO hx)).2
  obtain ⟨hmA, hdA⟩ := reg (A i η) (f i η) hA heA
  obtain ⟨hmB, hdB⟩ := reg (B i η) (g i η) hB heB
  refine ⟨hA, hB, heA, heB, ?_, ?_, ?_, ?_, hmA, hmB,
    fun x hx ↦ ⟨hdA x hx, hdB x hx⟩, ?_⟩
  · rintro y ⟨x, hx, rfl⟩ k hk
    exact (hG η x hη hx).2.2.2.1 _ rfl k hk
  · rintro y ⟨x, hx, rfl⟩ k hk
    exact (hF η x hη hx).2.2.2.1 _ rfl k hk
  · rintro y ⟨x, hx, rfl⟩
    exact (hG η x hη hx).2.2.2.2.1
  · rintro y ⟨x, hx, rfl⟩
    exact (hF η x hη hx).2.2.2.2.1
  · intro x hx
    exact ⟨(hF η x hη hx).2.2.2.2.2, (hG η x hη hx).2.2.2.2.2⟩

end Hilbert16.FinitePathRegularity

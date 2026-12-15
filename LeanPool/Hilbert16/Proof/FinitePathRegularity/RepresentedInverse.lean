/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.RestrictLegality
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Finite composition of legally represented analytic local inverses

Source: the finite freezing argument in §3.3, lines 330–355 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity
open Set PositiveWord

/-- A represented analytic map near the zero-time slice, with its specified inverse
represented and legal on the actual moving output. The zero-time map is identity. -/
def RepresentedInverse (Z : Set ℝ) (f g : ℝ → ℝ → ℝ)
    (A B : ℝ → PositiveWord) : Prop :=
  (∀ x ∈ Z, f 0 x = x) ∧
  ∃ S : Set (ℝ × ℝ), IsOpen S ∧ (∀ x ∈ Z, (0, x) ∈ S) ∧
    ∀ q ∈ S,
      AnalyticAt ℝ (fun r : ℝ × ℝ ↦ f r.1 r.2) q ∧
      (A q.1).LegalOn {q.2} ∧ (A q.1).eval q.2 = f q.1 q.2 ∧
      (B q.1).LegalOn {f q.1 q.2} ∧
      (B q.1).eval (f q.1 q.2) = g q.1 (f q.1 q.2) ∧
      g q.1 (f q.1 q.2) = q.2

/-- Composition preserves represented local inverses.
Source: §3.3, finite composition. Intersect the first domain with the pullback of
the second; compose analytic germs and append legal words. Cancel in reverse order. -/
theorem RepresentedInverse.comp {Z : Set ℝ} {f g h k : ℝ → ℝ → ℝ}
    {A B C D : ℝ → PositiveWord}
    (hh : RepresentedInverse Z h k C D) (hf : RepresentedInverse Z f g A B) :
    RepresentedInverse Z (fun η x ↦ h η (f η x)) (fun η x ↦ g η (k η x))
      (fun η ↦ A η ++ C η) (fun η ↦ D η ++ B η) := by
  obtain ⟨hf0, S, hS, hS0, hSf⟩ := hf
  obtain ⟨hh0, T, hT, hT0, hTh⟩ := hh
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, f q.1 q.2)
  have hFa : AnalyticOnNhd ℝ F S := fun q hq ↦ analyticAt_fst.prod (hSf q hq).1
  refine ⟨fun x hx ↦ by simp only [hf0 x hx, hh0 x hx],
    S ∩ F ⁻¹' T, hFa.continuousOn.isOpen_inter_preimage hS hT, ?_, ?_⟩
  · intro x hx
    exact ⟨hS0 x hx, by simpa [F, hf0 x hx] using hT0 x hx⟩
  · intro q hq
    obtain ⟨ha, hA, heA, hB, heB, hiB⟩ := hSf q hq.1
    obtain ⟨hc, hC, heC, hD, heD, hiD⟩ := hTh (F q) hq.2
    dsimp only [F] at hC hD
    change k q.1 (h q.1 (f q.1 q.2)) = f q.1 q.2 at hiD
    change (C q.1).eval (f q.1 q.2) = h q.1 (f q.1 q.2) at heC
    change (D q.1).eval (h q.1 (f q.1 q.2)) = k q.1 (h q.1 (f q.1 q.2)) at heD
    refine ⟨hc.comp_of_eq (hFa q hq.1) rfl, ?_, ?_, ?_, ?_, ?_⟩
    · apply hA.append
      simpa [heA] using hC
    · rw [eval_append, heA, heC]
    · apply hD.append
      simpa [heD, hiD] using hB
    · simp only [eval_append, heD, hiD, heB]
    · simp only [hiD, hiB]

/-- The empty word gives the identity local inverse on any positive set.
Source: §1.1's empty-word convention. Use the open positive half line. -/
theorem representedInverse_id (Z : Set ℝ) (hZ : Z ⊆ Ioi 0) :
    RepresentedInverse Z (fun _ x ↦ x) (fun _ x ↦ x) (fun _ ↦ []) (fun _ ↦ []) := by
  refine ⟨fun _ _ ↦ rfl, {q | 0 < q.2}, isOpen_lt continuous_const continuous_snd,
    fun x hx ↦ hZ hx, ?_⟩
  intro q hq
  have hl : PositiveWord.LegalOn [] {q.2} := by
    intro x hx n hn
    simpa [mem_singleton_iff.mp hx, prefixEval, eval] using hq
  exact ⟨analyticAt_snd, hl, rfl, hl, rfl, rfl⟩

/-- Finite sequences preserve the specified expression and reversed-word representation.
Source: §3.3, lines 330–355. Induct on the list using composition; reversing a cons
puts its inverse after the reversed tail. No compact invariance is needed. -/
theorem representedInverse_sequence {α : Type*} (Z : Set ℝ) (hZ : Z ⊆ Ioi 0)
    (f : α → ℝ → ℝ → ℝ) (A : α → ℝ → PositiveWord) (rev : α → α)
    (c : List α) (hc : ∀ s ∈ c, RepresentedInverse Z (f s) (f (rev s)) (A s) (A (rev s))) :
    RepresentedInverse Z
      (fun η x ↦ c.foldl (fun y s ↦ f s η y) x)
      (fun η x ↦ (c.reverse.map rev).foldl (fun y s ↦ f s η y) x)
      (fun η ↦ c.flatMap (fun s ↦ A s η))
      (fun η ↦ (c.reverse.map rev).flatMap (fun s ↦ A s η)) := by
  induction c with
  | nil => simpa using representedInverse_id Z hZ
  | cons s c ih =>
    have ht := ih (fun t ht ↦ hc t (by simp [ht]))
    have hs := hc s (by simp)
    simpa [List.foldl_append, List.flatMap_append] using ht.comp hs

/-- A genuine outer chart transports a represented local inverse.
Source: §3.3, the χ-coordinate change. Restrict to χ(V), pull back the source domain,
and require the output to belong to V. Append the two chart words; chart cancellation
transports the exact inverse identity and all moving-image representation clauses. -/
theorem RepresentedInverse.conjugate {Z : Set ℝ} {f g : ℝ → ℝ → ℝ}
    {A B : ℝ → PositiveWord} (hf : RepresentedInverse Z f g A B)
    (χ : OpenPartialHomeomorph ℝ ℝ) (X Xi : PositiveWord)
    (V : Set ℝ) (hV : IsOpen V) (hZV : Z ⊆ V) (hVS : V ⊆ χ.source)
    (hχ : AnalyticOnNhd ℝ (fun x ↦ χ x) χ.source)
    (hχi : AnalyticOnNhd ℝ (fun x ↦ χ.symm x) χ.target)
    (hX : X.LegalOn V) (hXi : Xi.LegalOn (χ '' V))
    (heX : EqOn X.eval (fun x ↦ χ x) V)
    (heXi : EqOn Xi.eval (fun x ↦ χ.symm x) (χ '' V)) :
    RepresentedInverse (χ '' Z)
      (fun η z ↦ χ (f η (χ.symm z))) (fun η z ↦ χ (g η (χ.symm z)))
      (fun η ↦ Xi ++ A η ++ X) (fun η ↦ Xi ++ B η ++ X) := by
  obtain ⟨hf0, S, hS, hS0, hSf⟩ := hf
  have hIm : χ '' V ⊆ χ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact χ.map_source (hVS hx)
  have hBack (z : ℝ) (hz : z ∈ χ '' V) : χ.symm z ∈ V := by
    rcases hz with ⟨x, hx, rfl⟩
    simpa [χ.left_inv (hVS hx)] using hx
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, χ.symm q.2)
  let D : Set (ℝ × ℝ) := {q | q.2 ∈ χ '' V} ∩ T ⁻¹' S
  have hTa : AnalyticOnNhd ℝ T {q | q.2 ∈ χ '' V} := fun q hq ↦
    analyticAt_fst.prod ((hχi q.2 (hIm hq)).comp_of_eq analyticAt_snd rfl)
  have hDo : IsOpen D := hTa.continuousOn.isOpen_inter_preimage
    ((χ.isOpen_image_of_subset_source hV hVS).preimage continuous_snd) hS
  let F : ℝ × ℝ → ℝ := fun q ↦ f q.1 (χ.symm q.2)
  have hFa : AnalyticOnNhd ℝ F D := fun q hq ↦
    (hSf (T q) hq.2).1.comp_of_eq (hTa q hq.1) rfl
  refine ⟨?_, D ∩ F ⁻¹' V, hFa.continuousOn.isOpen_inter_preimage hDo hV, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [χ.left_inv (hVS (hZV hx)), hf0 x hx]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨⟨x, hZV hx, rfl⟩, ?_⟩, ?_⟩
    · simpa [T, χ.left_inv (hVS (hZV hx))] using hS0 x hx
    · simpa [F, χ.left_inv (hVS (hZV hx)), hf0 x hx] using hZV hx
  · intro q hq
    obtain ⟨ha, hA, heA, hB, heB, hi⟩ := hSf (T q) hq.1.2
    dsimp only [T] at hA heA hB heB hi
    have hx := hBack q.2 hq.1.1
    have hy : f q.1 (χ.symm q.2) ∈ V := hq.2
    have hc : χ.symm (χ (f q.1 (χ.symm q.2))) = f q.1 (χ.symm q.2) :=
      χ.left_inv (hVS hy)
    have hz : χ (χ.symm q.2) = q.2 := χ.right_inv (hIm hq.1.1)
    have hA' : (A q.1).eval (χ.symm q.2) = f q.1 (χ.symm q.2) := heA
    have hB' : (B q.1).eval (f q.1 (χ.symm q.2)) = χ.symm q.2 := heB.trans hi
    refine ⟨(hχ _ (hVS hy)).comp_of_eq (hFa q hq.1) rfl, ?_, ?_, ?_, ?_, ?_⟩
    · apply ((hXi.mono (singleton_subset_iff.mpr hq.1.1)).append ?_).append ?_
      · simpa [heXi hq.1.1] using hA
      · simpa [eval_append, heXi hq.1.1, hA'] using
          hX.mono (singleton_subset_iff.mpr hy)
    · simp only [eval_append, heXi hq.1.1, hA', heX hy]
    · apply ((hXi.mono (singleton_subset_iff.mpr (mem_image_of_mem χ hy))).append ?_).append ?_
      · simpa [heXi (mem_image_of_mem χ hy), hc] using hB
      · simpa [eval_append, heXi (mem_image_of_mem χ hy), hc, hB'] using
          hX.mono (singleton_subset_iff.mpr hx)
    · simp only [eval_append, heXi (mem_image_of_mem χ hy), hc, hB', heX hx]
      exact congrArg χ hi.symm
    · simpa only [hc, hz] using congrArg χ hi

end Hilbert16.FinitePathRegularity

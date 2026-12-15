/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Compactness.Compact

/-! # Analytic Inverse Tube -/

@[expose] public section

namespace Hilbert16.PositiveWord
variable {α : Type*} (A : α → ℝ → PositiveWord) (rev : α → α) (Z : Set ℝ)
    (hZpos : Z ⊆ Set.Ioi 0)
    (hatom : ∀ a : α, ∃ S : Set (ℝ × ℝ), IsOpen S ∧
      (∀ z ∈ Z, (0, z) ∈ S) ∧
      ∀ q ∈ S,
        AnalyticAt ℝ (fun r : ℝ × ℝ ↦ eval (A a r.1) r.2) q ∧
        LegalOn (A a q.1) {q.2} ∧
        LegalOn (A (rev a) q.1) {eval (A a q.1) q.2} ∧
        eval (A (rev a) q.1) (eval (A a q.1) q.2) = q.2)
    (hzero : ∀ a : α, ∀ z ∈ Z, eval (A a 0) z = z)

include hZpos hatom hzero

/-- Finite compositions of parameter-dependent words are analytic and invertible near zero time.
Source: §3.3, lines 330–355; generic form of the finite-composition argument.
Induct over the list. Intersect the first word's supplied open domain
with the inverse image of the tail's open domain. Analyticity makes that inverse image
relatively open. At zero time every block is the identity on Z. The inverse tail returns to the
first output, where the first inverse is legal and returns to the original input. -/
theorem analytic_inverse_sequence_neighborhood (c : List α) :
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧
      (∀ z ∈ Z, (0, z) ∈ S) ∧
      ∀ q ∈ S,
        AnalyticAt ℝ (fun r : ℝ × ℝ ↦ eval (c.flatMap (fun a ↦ A a r.1)) r.2) q ∧
        LegalOn (c.flatMap (fun a ↦ A a q.1)) {q.2} ∧
        LegalOn ((c.reverse.map rev).flatMap (fun a ↦ A a q.1))
          {eval (c.flatMap (fun a ↦ A a q.1)) q.2} ∧
        eval ((c.reverse.map rev).flatMap (fun a ↦ A a q.1))
          (eval (c.flatMap (fun a ↦ A a q.1)) q.2) = q.2 := by
  induction c with
  | nil =>
    refine ⟨{q | 0 < q.2}, isOpen_lt continuous_const continuous_snd,
      fun z hz ↦ hZpos hz, ?_⟩
    intro q hq
    refine ⟨analyticAt_snd, ?_, ?_, rfl⟩ <;>
      simpa [LegalOn, prefixEval, eval] using hq
  | cons κ c ih =>
    obtain ⟨S, hS, hSzero, hgood⟩ := ih
    obtain ⟨D, hD, hDzero, hDgood⟩ := hatom κ
    let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, eval (A κ q.1) q.2)
    have hT (q : ℝ × ℝ) (hq : q ∈ D) : AnalyticAt ℝ T q :=
      analyticAt_fst.prod (hDgood q hq).1
    have hTc : ContinuousOn T D := fun q hq ↦ (hT q hq).continuousAt.continuousWithinAt
    refine ⟨D ∩ T ⁻¹' S, hTc.isOpen_inter_preimage hD hS, ?_, ?_⟩
    · intro z hz
      refine ⟨hDzero z hz, ?_⟩
      simpa [T, hzero κ z hz] using hSzero z hz
    · intro q hq
      obtain ⟨ha, hf, hg, hi⟩ := hgood (T q) hq.2
      obtain ⟨_, hfirst, hlast, hinv⟩ := hDgood q hq.1
      have hseq (η : ℝ) : (κ :: c).flatMap (fun a ↦ A a η) =
          A κ η ++ c.flatMap (fun a ↦ A a η) := by
        simp
      have hrev (η : ℝ) : ((κ :: c).reverse.map rev).flatMap (fun a ↦ A a η) =
          (c.reverse.map rev).flatMap (fun a ↦ A a η) ++ A (rev κ) η := by
        simp
      have hforward : LegalOn ((κ :: c).flatMap (fun a ↦ A a q.1)) {q.2} := by
        rw [hseq]
        apply hfirst.append
        simpa [T] using hf
      refine ⟨?_, hforward, ?_, ?_⟩
      · convert ha.comp_of_eq (hT q hq.1) rfl using 1
        ext r
        simp [T, hseq, eval_append]
      · rw [hrev, hseq, eval_append]
        apply hg.append
        simpa only [Set.image_singleton, hi] using hlast
      · rw [hrev, hseq, eval_append, eval_append]
        simpa only [T] using (congrArg (eval (A (rev κ) q.1)) hi).trans hinv

/-- Finitely many compositions share an open zero-time neighborhood.
Source: §3.3's finite freezing step, lines 350–355. Intersect the open neighborhoods
constructed by `analytic_inverse_sequence_neighborhood`, using the zero-time slice over Z for the
empty inventory. A finite intersection still contains that slice. -/
theorem analytic_inverse_inventory_neighborhood (inventory : List (List α)) :
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧
      (∀ z ∈ Z, (0, z) ∈ S) ∧
      ∀ c ∈ inventory, ∀ q ∈ S,
        AnalyticAt ℝ (fun r : ℝ × ℝ ↦ eval (c.flatMap (fun a ↦ A a r.1)) r.2) q ∧
        LegalOn (c.flatMap (fun a ↦ A a q.1)) {q.2} ∧
        LegalOn ((c.reverse.map rev).flatMap (fun a ↦ A a q.1))
          {eval (c.flatMap (fun a ↦ A a q.1)) q.2} ∧
        eval ((c.reverse.map rev).flatMap (fun a ↦ A a q.1))
          (eval (c.flatMap (fun a ↦ A a q.1)) q.2) = q.2 := by
  induction inventory with
  | nil => exact ⟨Set.univ, isOpen_univ, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨S, hS, hSzero, hSgood⟩ :=
      analytic_inverse_sequence_neighborhood A rev Z hZpos hatom hzero c
    obtain ⟨U, hU, hUzero, hUgood⟩ := ih
    refine ⟨S ∩ U, hS.inter hU, fun z hz ↦ ⟨hSzero z hz, hUzero z hz⟩, ?_⟩
    intro d hd q hq
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hSgood q hq.1
    · exact hUgood d hd q hq.2

/-- A common legal tube for every listed flow prefix and its inverse.
Source: §3.3, lines 330–355. Apply analytic_inverse_inventory_neighborhood to the finite list
of all prefixes. Its open set contains the compact zero-time slice. The generalized
tube lemma gives a product neighborhood; a small interval around zero and the positive
part of the spatial neighborhood give the assertion. Pointwise legality implies legality
on the neighborhood and on each moving image. This includes empty inventories and compacts. -/
theorem analytic_inverse_inventory_tube (inventory : List (List α)) (K : Set ℝ)
    (hK : IsCompact K) (hKZ : K ⊆ Z) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ K ⊆ O ∧ O ⊆ Set.Ioi 0 ∧
        ∀ c ∈ inventory, ∀ j : ℕ, j ≤ c.length →
          let f := fun η ↦ (c.take j).flatMap (fun a ↦ A a η)
          let g := fun η ↦ ((c.take j).reverse.map rev).flatMap (fun a ↦ A a η)
          AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (f q.1) q.2)
            (Set.Ioo (-ε) ε ×ˢ O) ∧
          ∀ η : ℝ, |η| < ε →
            LegalOn (f η) O ∧ LegalOn (g η) (eval (f η) '' O) ∧
            ∀ x ∈ O, eval (g η) (eval (f η) x) = x := by
  let prefixes : List (List α) := inventory.flatMap
    (fun c ↦ (List.range (c.length + 1)).map (fun j ↦ c.take j))
  obtain ⟨S, hS, hzero, hgood⟩ :=
    analytic_inverse_inventory_neighborhood A rev Z hZpos hatom hzero prefixes
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ S := by
    rintro ⟨η, z⟩ ⟨hη, hz⟩
    have hη' : η = 0 := hη
    subst η
    exact hzero z (hKZ hz)
  obtain ⟨U, V, hU, hV, hUzero, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hS hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 (hUzero (by simp))
  refine ⟨ε, hε, V ∩ Set.Ioi 0, hV.inter isOpen_Ioi,
    fun z hz ↦ ⟨hKV hz, hZpos (hKZ hz)⟩, fun z hz ↦ hz.2, ?_⟩
  intro c hc j hj
  have hprefix : c.take j ∈ prefixes := by
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hpoint (η z : ℝ) (hη : |η| < ε) (hz : z ∈ V ∩ Set.Ioi 0) : (η, z) ∈ S := by
    apply hUV
    exact ⟨hεU (by simpa [Metric.mem_ball, Real.dist_eq] using hη), hz.1⟩
  constructor
  · intro q hq
    exact (hgood (c.take j) hprefix q
      (hpoint q.1 q.2 (abs_lt.mpr hq.1) hq.2)).1
  · intro η hη
    refine ⟨?_, ?_, ?_⟩
    · intro x hx k hk
      exact (hgood (c.take j) hprefix (η, x) (hpoint η x hη hx)).2.1 x rfl k hk
    · rintro y ⟨x, hx, rfl⟩ k hk
      exact (hgood (c.take j) hprefix (η, x) (hpoint η x hη hx)).2.2.1 _ rfl k hk
    · intro x hx
      exact (hgood (c.take j) hprefix (η, x) (hpoint η x hη hx)).2.2.2

end Hilbert16.PositiveWord

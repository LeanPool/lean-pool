/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A changed edge on a strict route receives its weight from an opposite-label
edge at its prescribed destination (power.tex, lines 371–381). -/

public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem powTransfer_offer_eq (n : ℕ) (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ)
    (lag : ℝ) (ω : Config 1) (x : Vertex 1) :
    offerTime 0 n ω (I.image (vtx 0)) (fun s => g₁ (s.2 0)) x =
      (powCompetition n I J g₁ g₂ f).A₁ ω x ∧
    offerTime 0 n ω (J.image (vtx 0)) (fun s => g₂ (s.2 0) + lag) x =
      (powCompetition n I J g₁ g₂ f).A₂ ω lag x :=
  ⟨powPatch_offerTime_eq_famArrival n ω I g₁ x,
    powPatch_offerTime_eq_famArrival n ω J (fun k => g₂ k + lag) x⟩

private theorem powTransfer_label_true {a b : ℤ} {ω : Config 1}
    {S T : Finset (Vertex 1)} {g h : Vertex 1 → ℝ} {e : Edge 1}
    (hs : ∀ x ∈ e.val, offerTime a b ω S g x < offerTime a b ω T h x) :
    edgeLabel a b ω S g T h e = true := by
  classical
  unfold edgeLabel
  apply decide_eq_true
  let D := fun x => min (offerTime a b ω S g x) (offerTime a b ω T h x)
  have hm : ∃ x ∈ e.val, ∀ y ∈ e.val, D x ≤ D y := by
    induction e.val using Sym2.inductionOn with
    | _ u v =>
      rcases le_total (D u) (D v) with huv | hvu
      · exact ⟨u, Sym2.mem_mk_left _ _, fun y hy =>
          (Sym2.mem_iff.mp hy).elim (fun h => h ▸ le_rfl) (fun h => h ▸ huv)⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, fun y hy =>
          (Sym2.mem_iff.mp hy).elim (fun h => h ▸ hvu) (fun h => h ▸ le_rfl)⟩
  obtain ⟨x, hx, hm⟩ := hm
  exact ⟨x, hx, hs x hx, hm⟩

theorem powTransfer_label_eq {a b : ℤ} {ω : Config 1} {S T : Finset (Vertex 1)}
    {g h : Vertex 1 → ℝ} {e : Edge 1} (move : Bool)
    (hs : ∀ x ∈ e.val, if move then offerTime a b ω S g x < offerTime a b ω T h x
      else offerTime a b ω T h x < offerTime a b ω S g x) :
    edgeLabel a b ω S g T h e = move := by
  classical
  cases move
  · unfold edgeLabel
    apply decide_eq_false
    rintro ⟨x, hx, hlt, _⟩
    exact (show offerTime a b ω T h x < offerTime a b ω S g x from hs x hx).not_gt hlt
  · exact powTransfer_label_true hs

theorem powTransfer_label_witness {a b : ℤ} {ω : Config 1} {S T : Finset (Vertex 1)}
    {g h : Vertex 1 → ℝ} {e : Edge 1}
    (hnt : ∀ x ∈ e.val, offerTime a b ω S g x ≠ offerTime a b ω T h x) :
    ∃ x ∈ e.val, if edgeLabel a b ω S g T h e then offerTime a b ω S g x < offerTime a b ω T h x
      else offerTime a b ω T h x < offerTime a b ω S g x := by
  classical
  cases hl : edgeLabel a b ω S g T h e with
  | false =>
    by_contra! hnone
    have hh := powTransfer_label_true (fun x hx =>
      (le_of_not_gt fun hlt => hnone x hx (by simpa only [Bool.false_eq_true, ite_false] using
        hlt)).lt_of_ne
        (hnt x hx))
    rw [hl] at hh
    contradiction
  | true =>
    unfold edgeLabel at hl
    obtain ⟨x, hx, hlt, _⟩ := of_decide_eq_true hl
    exact ⟨x, hx, hlt⟩

private theorem powTransfer_shiftDest_injective (s : ℤ) (move : Bool) :
    Function.Injective (shiftDest s move) := by
  cases move
  · exact Function.injective_id
  · exact (CurvatureVariance.Infra.Percolation.latticeShift ((0 : ℤ), fun _ =>
    s)).mapEdgeSet.injective

theorem powTransfer_shiftDest_pair (s : ℤ) (move : Bool) {e : Edge 1} {u v : Vertex 1}
    (he : e.val = Sym2.mk u v) :
    (shiftDest s move e).val =
      Sym2.mk (u + (if move then vtx 0 s else 0)) (v + (if move then vtx 0 s else 0)) := by
  cases move
  · simpa only [shiftDest, Bool.false_eq_true, ite_false, add_zero] using he
  · change Sym2.map (· + vtx 0 s) e.val = Sym2.mk (u + vtx 0 s) (v + vtx 0 s)
    rw [he]
    rfl

theorem powTransfer_edgeExcess_eq (move : Bool) (m : ℕ) (ω ξ : Config 1)
    {e : Edge 1} {u v : Vertex 1} (he : e.val = Sym2.mk u v) :
    powEdgeExcess move m ω ξ u v =
      ENNReal.ofReal ((ξ (shiftDest (-(m : ℤ)) move e) : ℝ) - ω e) := by
  classical
  let d := shiftDest (-(m : ℤ)) move e
  have hd := powTransfer_shiftDest_pair (-(m : ℤ)) move he
  unfold powEdgeExcess
  dsimp only
  rw [tsum_eq_single e]
  · rw [tsum_eq_single d]
    · exact ite_eq_left ⟨he, hd⟩
    · intro d' hd'
      exact ite_eq_right (fun h => hd' (Subtype.ext (h.2.trans hd.symm)))
  · intro e' he'
    have hh : ∀ d' : Edge 1, ¬ (e'.val = Sym2.mk u v ∧
        d'.val = Sym2.mk (u + (if move then vtx 0 (-(m : ℤ)) else 0))
          (v + (if move then vtx 0 (-(m : ℤ)) else 0))) :=
      fun _ h => he' (Subtype.ext (h.1.trans he.symm))
    simp only [hh, ite_false, tsum_zero]

theorem powTransfer_copy_donor {n m : ℕ} {I J : Finset ℤ} {g₁ g₂ : ℤ → ℝ}
    {lag : ℝ} {ω : Config 1} {copy : Edge 1 → Option (Edge 1)}
    (hc : PowCopyTrace n m I J g₁ g₂ lag ω copy) {e : Edge 1}
    (he : e ∈ stripEdgeSet 0 n) (ξ : Config 1) :
    let label := edgeLabel 0 n ω (I.image (vtx 0)) (fun x => g₁ (x.2 0))
      (J.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
    let d := shiftDest (-(m : ℤ)) (label e) e
    powFill copy ω ξ d = ω e ∨
      ∃ e', e' ∈ stripEdgeSet 0 n ∧ label e' ≠ label e ∧
        shiftDest (-(m : ℤ)) (label e') e' = d ∧ powFill copy ω ξ d = ω e' := by
  dsimp only
  let label := edgeLabel 0 n ω (I.image (vtx 0)) (fun x => g₁ (x.2 0))
    (J.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
  let d := shiftDest (-(m : ℤ)) (label e) e
  change powFill copy ω ξ d = ω e ∨ ∃ e', e' ∈ stripEdgeSet 0 n ∧ label e' ≠ label e ∧
    shiftDest (-(m : ℤ)) (label e') e' = d ∧ powFill copy ω ξ d = ω e'
  obtain ⟨rank, _, hc⟩ := hc
  by_cases hmin : ∀ e', (e' ∈ stripEdgeSet 0 n ∧ d = shiftDest (-(m : ℤ)) (label e') e') →
      rank e ≤ rank e'
  · have hh := (hc e d).mpr ⟨⟨he, rfl⟩, hmin⟩
    exact Or.inl (by simp only [powFill, hh, Option.elim_some])
  · push Not at hmin
    let B := {r : ℕ | ∃ e', e' ∈ stripEdgeSet 0 n ∧
      d = shiftDest (-(m : ℤ)) (label e') e' ∧ rank e' = r}
    have hB : B.Nonempty := ⟨rank e, e, he, rfl, rfl⟩
    obtain ⟨e', he', hd', hrank⟩ := Nat.sInf_mem hB
    have hrankmin (e'' : Edge 1) (he'' : e'' ∈ stripEdgeSet 0 n ∧
        d = shiftDest (-(m : ℤ)) (label e'') e'') : rank e' ≤ rank e'' := by
      rw [hrank]
      exact Nat.sInf_le (show rank e'' ∈ B from ⟨e'', he''.1, he''.2, rfl⟩)
    have hlabel : label e' ≠ label e := by
      intro hl
      have heq : e' = e := powTransfer_shiftDest_injective (-(m : ℤ)) (label e) (by simpa only [hl,
        d] using hd'.symm)
      obtain ⟨e'', he'', hr⟩ := hmin
      exact hr.not_ge (heq ▸ hrankmin e'' he'')
    have hh := (hc e' d).mpr ⟨⟨he', hd'⟩, hrankmin⟩
    exact Or.inr ⟨e', he', hlabel, hd'.symm, by simp only [powFill, hh, Option.elim_some]⟩

end FPPLattice

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Explore.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowCopy.Product
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The first-request shift coupling of power.tex l.359–367, with the predictable
read trace as an explicit premise. -/

public section

open MeasureTheory Set Filter FPPFluctuations.Explore
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem powFirstCopy_rank {J : Type*} [Countable J] (source : ℕ → J)
    (hs : Function.Injective source) :
    ∃ rank : J → ℕ, Function.Injective rank ∧ ∀ k, rank (source k) = 2 * k := by
  classical
  obtain ⟨index, hindex⟩ := Countable.exists_injective_nat J
  let rank (e : J) : ℕ :=
    if h : ∃ k, source k = e then 2 * Nat.find h else 2 * index e + 1
  refine ⟨rank, ?_, ?_⟩
  · intro e f hef
    by_cases he : ∃ k, source k = e <;> by_cases hf : ∃ k, source k = f
    · simp only [rank, dite_eq_left he, dite_eq_left hf] at hef
      have hfind : Nat.find he = Nat.find hf := by omega
      exact (Nat.find_spec he).symm.trans ((congrArg source hfind).trans (Nat.find_spec hf))
    · simp only [rank, dite_eq_left he, dite_eq_right hf] at hef
      omega
    · simp only [rank, dite_eq_right he, dite_eq_left hf] at hef
      omega
    · simp only [rank, dite_eq_right he, dite_eq_right hf] at hef
      exact hindex (by omega)
  · intro k
    let h : ∃ l, source l = source k := ⟨k, rfl⟩
    dsimp only [rank]
    rw [dite_eq_left h, hs (Nat.find_spec h)]

private theorem powFirstCopy_matches_rank {J : Type*} [Countable J] {S : Set J}
    (source dest : ℕ → J) (target : J → J) (hs : Function.Injective source)
    (hstrip : ∀ k, source k ∈ S) (hexhaust : ∀ e ∈ S, ∃ k, source k = e)
    (hd : ∀ k, dest k = target (source k)) :
    ∃ rank : J → ℕ, Function.Injective rank ∧ ∀ e d,
      powFirstCopy source dest d = some e ↔
        (e ∈ S ∧ d = target e) ∧ ∀ e', (e' ∈ S ∧ d = target e') → rank e ≤ rank e' := by
  obtain ⟨rank, hrank, hr⟩ := powFirstCopy_rank source hs
  refine ⟨rank, hrank, fun e d => ?_⟩
  rw [powFirstCopy_eq_some_iff]
  constructor
  · rintro ⟨k, hk, rfl, hfirst⟩
    refine ⟨⟨hstrip k, hk.symm.trans (hd k)⟩, ?_⟩
    rintro e' ⟨he', hde'⟩
    obtain ⟨l, rfl⟩ := hexhaust e' he'
    rw [hr k, hr l]
    have hkl : k ≤ l := le_of_not_gt fun hl => hfirst l hl ((hd l).trans hde'.symm)
    omega
  · rintro ⟨⟨he, hde⟩, hmin⟩
    obtain ⟨k, rfl⟩ := hexhaust e he
    refine ⟨k, (hd k).trans hde.symm, rfl, fun l hl hld => ?_⟩
    have hkl := hmin (source l) ⟨hstrip l, hld.symm.trans (hd l)⟩
    rw [hr k, hr l] at hkl
    omega

theorem pow_exists_predictableCopy_of_readTrace
    (P : Measure (Config 1))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (htrace : ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ (R : FPPFluctuations.Explore.ReadingRule (stripEdgeSet 0 n) ℝ≥0)
          (label : (j : ℕ) → (Fin j → ℝ≥0) → Bool),
          (∀ j, Measurable (label j)) ∧
          (∀ᵐ ω ∂P,
            Function.Surjective (FPPFluctuations.Explore.readIndex R (stripRestrict 0 n ω)) ∧
            ∀ j : ℕ,
              label j (FPPFluctuations.Explore.readPrefix R (stripRestrict 0 n ω) j) =
                edgeLabel 0 n ω (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
                  (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
                  (FPPFluctuations.Explore.readIndex R (stripRestrict 0 n ω) j).val)) :
    ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P := by
  intro n hn m _ I₁ I₂ hI₁ hI₂ g₁ g₂
  filter_upwards [htrace n hn I₁ I₂ hI₁ hI₂ g₁ g₂] with lag hlag
  obtain ⟨R, label, hlabel, hrun⟩ := hlag
  let emb : stripEdgeSet 0 n ↪ Edge 1 := ⟨Subtype.val, Subtype.val_injective⟩
  let D (k : ℕ) (v : Fin k → ℝ≥0) : Edge 1 :=
    shiftDest (-(m : ℤ)) (label k v) (emb (R.next k v))
  let source (ω : Config 1) (k : ℕ) : Edge 1 :=
    emb (readIndex R (stripRestrict 0 n ω) k)
  let dest (ω : Config 1) (k : ℕ) : Edge 1 :=
    D k (readPrefix R (stripRestrict 0 n ω) k)
  let copy (ω : Config 1) := powFirstCopy (source ω) (dest ω)
  have hD (k : ℕ) (d : Edge 1) : MeasurableSet {v : Fin k → ℝ≥0 | D k v = d} := by
    let _ : MeasurableSpace (stripEdgeSet 0 n) := ⊤
    let _ : MeasurableSpace (Edge 1) := ⊤
    have hnext : Measurable (R.next k) := measurable_to_countable' (R.measurableSet_next k)
    have hshift : Measurable (fun p : stripEdgeSet 0 n × Bool =>
        shiftDest (-(m : ℤ)) p.2 (emb p.1)) := measurable_of_countable _
    exact (hshift.comp (hnext.prodMk (hlabel k))) (measurableSet_singleton d)
  have hfill : MeasurePreserving
      (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) (P.prod P) P := by
    rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
    exact measurePreserving_powFirstCopy_fill R emb D F hD
  refine ⟨copy, ?_, hfill.measurable, hfill.map_eq⟩
  filter_upwards [hrun] with ω hω
  obtain ⟨hsurj, hlabels⟩ := hω
  let target (e : Edge 1) :=
    shiftDest (-(m : ℤ)) (edgeLabel 0 n ω
      (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
      (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag) e) e
  have hsource : Function.Injective (source ω) := by
    intro k l he
    have hread := emb.injective he
    rcases lt_trichotomy k l with h | h | h
    · exact (readIndex_ne_of_lt R (stripRestrict 0 n ω) h hread.symm).elim
    · exact h
    · exact (readIndex_ne_of_lt R (stripRestrict 0 n ω) h hread).elim
  have hexhaust (e : Edge 1) (he : e ∈ stripEdgeSet 0 n) : ∃ k, source ω k = e := by
    obtain ⟨k, hk⟩ := hsurj ⟨e, he⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hdest (k : ℕ) : dest ω k = target (source ω k) := by
    change shiftDest (-(m : ℤ)) (label k (readPrefix R (stripRestrict 0 n ω) k))
      (source ω k) = target (source ω k)
    rw [hlabels k]
    rfl
  exact powFirstCopy_matches_rank (source ω) (dest ω) target hsource
    (fun k => (readIndex R (stripRestrict 0 n ω) k).property) hexhaust hdest

end FPPLattice

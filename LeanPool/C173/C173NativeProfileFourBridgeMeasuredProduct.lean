/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
public import LeanPool.C173.C173NativeProfileFourProbeWickInjection
import LeanPool.C173.C173NativeProfileFourObservedBlock
import Mathlib.Data.List.OfFn

/-! # Exact measured bright four-probe Wick contraction at actual dates -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

/-- Ordered physical probe/observation assignments, retaining the exact
chooseOne multiplicity when dates happen to coincide. -/
def nativeProfileFourCrossInjection (C : Fin 4 → Fin 4 → ℝ) :
    List (Fin 4) → List (Fin 4) → ℝ
  | [], _ => 1
  | i::u, v => ((Call17.chooseOne v).map (fun p ↦
    C i p.1 * nativeProfileFourCrossInjection C u p.2)).sum

private theorem observed_choose_relabel {A B : Type} (f : A → B) (l : List A) :
    Call17.chooseOne (l.map f) = (Call17.chooseOne l).map (fun q ↦ (f q.1, q.2.map f)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Call17.chooseOne, ih, List.map_map, Function.comp_def]

private theorem observed_probe_injection_bind {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (p s : Fin 4 → J) (u v : List (Fin 4)) (h : u.length = v.length) :
    nativeProfileProbeInjection V (u.map p) (v.map s) =
      nativeProfileFourCrossInjection (fun i j ↦ V (p i) (s j)) u v := by
  induction u generalizing v with
  | nil =>
    have hz : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    simp [nativeProfileProbeInjection, nativeProfileFourCrossInjection,
      gaussianOccurrenceMoment, Call29.occurrenceProduct]
  | cons i u ih =>
    simp only [List.map_cons, nativeProfileProbeInjection, observed_choose_relabel,
      nativeProfileFourCrossInjection, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    have hn := Call17.chooseOne_length v q hq
    have he : u.length = q.2.length := by
      simpa only [List.length_cons] using Nat.add_right_cancel (h.trans hn.symm)
    rw [ih q.2 he]

private theorem cross_occurrence_product (f : Fin 4 → ℝ) :
    Call29.occurrenceProduct f (List.finRange 4) = ∏ i, f i := by
  have h (l : List (Fin 4)) :
      Call29.occurrenceProduct f l = (l.map f).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [Call29.occurrenceProduct, List.map_cons, List.prod_cons, ih]
  rw [h, ← List.ofFn_eq_map, List.prod_ofFn]

/-- The actual original harmonic observed window has the exact bright
Wick contraction of four orthogonal bridge probes with four physical
observation times. The scalar covariance in each of the 24 assignments
is the original bridge covariance, with no replaced Gaussian law. -/
theorem nativeProfile_four_bridge_measured_product_exact {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (t : Fin 4 → Horizon (H : ℝ)) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, W y * (∏ i, y (t i)) ∂ν) =
      nativeProfileFourCrossInjection
        (fun i j ↦ brightBridgeCovariance α T (a i) (b i) (c i) (t j))
        (List.finRange 4) (List.finRange 4) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let z (ω : Ω) := Call34.observe (R.stateSegment H ω)
  let X := nativeProfileFourBridgeBlock α a b c t z
  let V := Matrix.of (fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])
  let p (i : Fin 4) : FourBridgeBlockIndex (Fin 4) := Sum.inl i
  let s (i : Fin 4) : FourBridgeBlockIndex (Fin 4) := Sum.inr (Sum.inr i)
  obtain ⟨hPSD, hLaw, hX, hP⟩ :=
    nativeProfile_four_bridge_observed_block G h16 hα hκ hT R hRi hH a b c hab hbc hsep t
  have hOrth : (List.ofFn p).Pairwise (fun i j ↦ V i j = 0) :=
    List.pairwise_ofFn.mpr (fun i j hij ↦ hP i j hij.ne)
  have hReadback :=
    nativeProfile_four_bridge_observed_occurrence_integral (α := α) R hH a b c t (List.finRange 4)
  change (∫ y, W y * Call29.occurrenceProduct (fun i ↦ y (t i)) (List.finRange 4) ∂ν) =
    ∫ ω, Call29.occurrenceProduct (fun j ↦ X ω j) (List.ofFn p ++ (List.finRange 4).map s) ∂P
    at hReadback
  simp only [cross_occurrence_product, ← List.ofFn_eq_map] at hReadback
  change (∫ y, W y * ∏ i, y (t i) ∂ν) = _
  rw [hReadback]
  have hinj := (nativeProfile_measured_probe_injection hPSD hLaw (List.ofFn p) (List.ofFn s)
    hOrth).2
  rw [hinj, List.ofFn_eq_map, List.ofFn_eq_map, observed_probe_injection_bind V p s _ _ rfl,
    funext (fun i ↦ funext (hX i))]

end C173.Call47

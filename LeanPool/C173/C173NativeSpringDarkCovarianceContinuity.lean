/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkOddEvenCov
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # C173 Native Spring Dark Covariance Continuity -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

private theorem continuous_wick_list_sum {S A : Type*} [TopologicalSpace S]
    (F : A → S → ℝ) (h : ∀ i, Continuous (F i)) (l : List A) :
    Continuous (fun s => (l.map (fun i => F i s)).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (h a).fun_add ih

/-- Finite native Wick recursion is polynomial in continuously varying
entries, with the same original fuel and label list. -/
private theorem continuous_native_wickFuel {S : Type*} {L : Type} [TopologicalSpace S]
    (m : L → S → ℝ) (C : L → L → S → ℝ)
    (hm : ∀ i, Continuous (m i)) (hC : ∀ i j, Continuous (C i j))
    (n : ℕ) (l : List L) :
    Continuous (fun s => Call17.wickFuel (fun i => m i s) (fun i j => C i j s) n l) := by
  induction n generalizing l with
  | zero =>
    cases l <;> exact continuous_const
  | succ n ih =>
    cases l with
    | nil => exact continuous_const
    | cons i l =>
      let F (p : L × List L) (s : S) : ℝ :=
        C i p.1 s * Call17.wickFuel (fun j => m j s) (fun j k => C j k s) n p.2
      have hF (p : L × List L) : Continuous (F p) := (hC i p.1).fun_mul (ih p.2)
      exact ((hm i).fun_mul (ih l)).fun_add
        (continuous_wick_list_sum F hF (Call17.chooseOne l))

private theorem native_dark_occ_append {L : Type} (z : L → ℝ) (l r : List L) :
    Call29.occurrenceProduct z (l++r) =
      Call29.occurrenceProduct z l * Call29.occurrenceProduct z r := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons j l ih => simp [Call29.occurrenceProduct, ih, mul_assoc]

private theorem native_darkCovEntry_continuous_along
    {S : Type*} [TopologicalSpace S] (G : PairGraph) (α κ T : ℝ)
    (s t : S → ℝ) (hs : Continuous s) (ht : Continuous t)
    (a b : Fin 2) (i j : Site) :
    Continuous (fun v => darkCovEntry G α κ T (s v) (t v) a b i j) := by
  have ht' (r : ℝ) : Continuous (fun v => temporal T r (s v) (t v) a b) := by
    unfold temporal
    exact (Real.continuous_exp.comp ((ht.fun_sub hs).abs.const_mul (-r))).const_mul
      ((T/r) * r ^ a.val * r ^ b.val)
  unfold darkCovEntry
  exact ((ht' (darkRate α κ true)).mul_const (darkColumn G true j i)).fun_add
    ((ht' (darkRate α κ false)).mul_const (darkColumn G false j i))

/-- Actual kernel coefficient between two native dark products is
continuous in all chosen physical dates, including on the diagonal.
No supplied Gaussian law or supplied continuous covariance is used. -/
theorem native_spring_dark_occurrence_covariance_continuous
    {Ω : Type*} {L S : Type} [MeasurableSpace Ω] [Finite L]
    [TopologicalSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (d : L → S → Horizon (H : ℝ))
    (hD : ∀ j, Continuous (d j)) (l r : List L) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let F (q : List L) (u : S) (x : StatePath Site H) :=
      Call29.occurrenceProduct (pairLabels G α κ a i (fun j => d j u) x) q
    Continuous (fun u => cov[F l u, F r u;μ]) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α κ 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let F (q : List L) (u : S) (x : StatePath Site H) :=
    Call29.occurrenceProduct (pairLabels G α κ a i (fun j => d j u) x) q
  let C (p q : L) (u : S) :=
    darkCovEntry G α κ T ((d p u) : ℝ) ((d q u) : ℝ) (a p) (a q) (i p) (i q)
  let W (q : List L) (u : S) :=
    Call17.wickFuel (fun _ : L => 0) (fun p q => C p q u) q.length q
  have hC (p q : L) : Continuous (C p q) :=
    native_darkCovEntry_continuous_along G α κ T _ _
      (continuous_subtype_val.comp (hD p)) (continuous_subtype_val.comp (hD q))
      (a p) (a q) (i p) (i q)
  have wC (q : List L) : Continuous (W q) :=
    continuous_native_wickFuel (fun _ : L => fun _ : S => 0) C
      (fun _ => continuous_const) hC _ _
  have hF (q : List L) (u : S) : MemLp (F q u) 2 μ :=
    native_spring_dark_occurrence_memLp_two G hK hT path hind hH a i (fun j => d j u) q
  have eq (q : List L) (u : S) : (∫ x, F q u x ∂μ) = W q u := by
    have e := native_pair_conditional_occurrence G hK hα hκ hT
      path hind hH (0 : Call34.BrightPath H) a i (fun j => d j u) q
    simpa only [F, W, C, μ, ContinuousMap.zero_apply, zero_div, mul_zero] using e
  have h (u : S) : cov[F l u, F r u;μ] = W (l++r) u-W l u * W r u := by
    rw [covariance_eq_sub (hF l u) (hF r u), eq l u, eq r u, ←eq (l++r) u]
    apply congrArg (fun z : ℝ => z-W l u * W r u)
    apply integral_congr_ae
    filter_upwards with x
    change F l u x * F r u x = F (l++r) u x
    exact (native_dark_occ_append _ l r).symm
  change Continuous (fun u => cov[F l u, F r u;μ])
  have e : (fun u => cov[F l u, F r u;μ]) =
      (fun u => W (l++r) u-W l u * W r u) := funext h
  rw [e]
  exact (wC (l++r)).fun_sub ((wC l).fun_mul (wC r))

end C173.SpringBridge

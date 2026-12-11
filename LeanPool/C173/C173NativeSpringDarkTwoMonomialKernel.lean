/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkMonomialVertexCovariance
public import LeanPool.C173.C173NativeSpringDarkCovarianceContinuity

/-! # C173 Native Spring Dark Two Monomial Kernel -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

private theorem native_spring_occurrenceProduct_map {L R : Type}
    (x : R → ℝ) (f : L → R) (l : List L) :
    Call29.occurrenceProduct x (l.map f) =
      Call29.occurrenceProduct (fun i => x (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, Call29.occurrenceProduct, ih]

/-- Original kernel between two independently indexed physical dark
monomials, continuous on the whole actual two-clock domain. When the
two words have opposite parity (left odd), it vanishes identically. -/
theorem native_spring_dark_two_monomial_kernel
    {Ω : Type*} {L R : Type} [MeasurableSpace Ω]
    [Finite L] [Finite R]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (l : List L)
    (b : R → Fin 2) (j : R → Site) (r : List R) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let J := nativeSpringDarkClockMonomial (H := H) G α κ a i l
    let K := nativeSpringDarkClockMonomial (H := H) G α κ b j r
    let f (p : Horizon (H : ℝ) × Horizon (H : ℝ)) := cov[J p.1, K p.2;μ]
    Continuous f ∧
      (l.length % 2 = 1 → r.length % 2 = 0 → ∀ p, f p = 0) := by
  classical
  let S := Horizon (H : ℝ) × Horizon (H : ℝ)
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let J := nativeSpringDarkClockMonomial (H := H) G α κ a i l
  let K := nativeSpringDarkClockMonomial (H := H) G α κ b j r
  let A : (L ⊕ R) → Fin 2 := Sum.elim a b
  let I : (L ⊕ R) → Site := Sum.elim i j
  let d : (L ⊕ R) → S → Horizon (H : ℝ) :=
    Sum.elim (fun _ => Prod.fst) (fun _ => Prod.snd)
  let ℓ : List (L ⊕ R) := l.map Sum.inl
  let q : List (L ⊕ R) := r.map Sum.inr
  let Y (p : S) (x : StatePath Site H) := pairLabels G α κ A I (fun m => d m p) x
  have hD (k : L ⊕ R) : Continuous (d k) := by
    cases k with
    | inl _ => exact continuous_fst
    | inr _ => exact continuous_snd
  have hJ (p : S) :
      (fun x => Call29.occurrenceProduct (Y p x) ℓ) = J p.1 := by
    funext x
    change Call29.occurrenceProduct (Y p x) (l.map Sum.inl) = J p.1 x
    exact native_spring_occurrenceProduct_map (Y p x) Sum.inl l
  have hK' (p : S) :
      (fun x => Call29.occurrenceProduct (Y p x) q) = K p.2 := by
    funext x
    change Call29.occurrenceProduct (Y p x) (r.map Sum.inr) = K p.2 x
    exact native_spring_occurrenceProduct_map (Y p x) Sum.inr r
  have read (p : S) :
      cov[fun x => Call29.occurrenceProduct (Y p x) ℓ,
          fun x => Call29.occurrenceProduct (Y p x) q;μ] = cov[J p.1, K p.2;μ] := by
    rw [hJ p, hK' p]
  change Continuous (fun p : S => cov[J p.1, K p.2;μ]) ∧
    (l.length%2=1 → r.length%2=0 → ∀ p : S, cov[J p.1, K p.2;μ] = 0)
  constructor
  · have C := native_spring_dark_occurrence_covariance_continuous G hK hα hκ hT path
      hind hH A I d hD ℓ q
    change Continuous (fun p : S =>
        cov[fun x => Call29.occurrenceProduct (Y p x) ℓ,
          fun x => Call29.occurrenceProduct (Y p x) q;μ]) at C
    have E := funext read
    rw [E] at C
    exact C
  · intro ho he p
    have ho' : ℓ.length % 2 = 1 := by simpa only [ℓ, List.length_map] using ho
    have he' : q.length % 2 = 0 := by simpa only [q, List.length_map] using he
    rw [← read p]
    exact native_spring_dark_odd_even_covariance G hK hα hκ hT path hind hH A I
      (fun m => d m p) ℓ q ho' he'

end C173.SpringBridge

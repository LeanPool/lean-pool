/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSevenClockIdentity
public import LeanPool.C173.C173NativeSpringActualClockTermPairZero

/-! # C173 Native Spring Actual Seven Row Remainder -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43

private theorem clock_list_sum_map_eq_fin {A : Type*} (f : A → ℝ) (l : List A) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change f a + (l.map f).sum = ∑ i : Fin (l.length + 1), f ((a::l).get i)
    rw [Fin.sum_univ_succ]
    simpa only [List.get_cons_zero, List.get_cons_succ'] using congrArg (f a+·) ih

/-- The exact original row/word table meets the true measured
elimination gates for every physical row pair except (4,4). -/
theorem native_spring_seven_word_pair_kills {α T : ℝ} (i j : Fin 7)
    (hne : (i, j) ≠ (4, 4)) {v w : NativeSpringClockTerm}
    (hv : v ∈ nativeSpringRowClockTerms α T i)
    (hw : w ∈ nativeSpringRowClockTerms α T j) :
    nativeSpringClockTermKillsFirst v w ∨ nativeSpringClockTermKillsFirst w v ∨
      nativeSpringClockTermOddEven v w ∨ nativeSpringClockTermOddEven w v := by
  have vi := native_spring_native_clock_table_member i v hv
  have wj := native_spring_native_clock_table_member j w hw
  rcases native_spring_seven_action_pair_cases i j with hi|hj|hi|hj|h55|h45|h54|h44
  · exact Or.inl (Or.inr (Or.inr (Or.inr (vi.1 hi))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (wj.1 hj)))))
  · exact Or.inl (Or.inl (vi.2.1 hi))
  · exact Or.inr (Or.inl (Or.inl (wj.2.1 hj)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl
      ⟨(vi.2.2.2 h55.1).2.1, (wj.2.2.2 h55.2).2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr
      ⟨(wj.2.2.2 h45.2).2.2, (vi.2.2.1 h45.1).2.2⟩))
  · exact Or.inr (Or.inr (Or.inl
      ⟨(vi.2.2.2 h54.1).2.2, (wj.2.2.1 h54.2).2.2⟩))
  · exact (hne (Prod.ext h44.1 h44.2)).elim

/-- Off the unique force-square row pair, the measured pairing of
the actual original seven-action covariance vanishes with absolute
integrability on the original harmonic reference. -/
theorem native_spring_actual_seven_row_covariance_off_survivor
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (C173.StaticEq30.pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (i j : Fin 7) (hne : (i, j) ≠ (4, 4)) :
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let A (x : Ω) := nativeSpringSevenActionComponents G α k T (Y x) i
    let B (x : Ω) := nativeSpringSevenActionComponents G α k T (Y x) j
    Integrable (fun x => W x * cov[A x, B x;μ]) P ∧
      (∫ x, W x * cov[A x, B x;μ] ∂P) = 0 := by
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
    (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT shifted hShifted hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α k 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let I := nativeSpringRowClockTerms α T i
  let J := nativeSpringRowClockTerms α T j
  let F (t : Fin I.length) (x : Ω) := nativeSpringClockTermValue G α k (Y x) (I.get t)
  let E (t : Fin J.length) (x : Ω) := nativeSpringClockTermValue G α k (Y x) (J.get t)
  let A (x : Ω) := nativeSpringSevenActionComponents G α k T (Y x) i
  let B (x : Ω) := nativeSpringSevenActionComponents G α k T (Y x) j
  let D (x : Ω) (v : Fin I.length) (w : Fin J.length) := W x * cov[F v x, E w x;μ]
  have fa (x : Ω) : A x = fun z => ∑ t : Fin I.length, F t x z := by
    funext z
    exact (native_spring_seven_component_eq_row_clock_terms G α k T (Y x) i z).trans
      (clock_list_sum_map_eq_fin (fun t => nativeSpringClockTermValue G α k (Y x) t z) I)
  have fb (x : Ω) : B x = fun z => ∑ t : Fin J.length, E t x z := by
    funext z
    exact (native_spring_seven_component_eq_row_clock_terms G α k T (Y x) j z).trans
      (clock_list_sum_map_eq_fin (fun t => nativeSpringClockTermValue G α k (Y x) t z) J)
  have fI (x : Ω) (t : Fin I.length) : MemLp (F t x) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH (Y x) (I.get t) (I.get t)).1
  have eI (x : Ω) (t : Fin J.length) : MemLp (E t x) 2 μ :=
    (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted
      hShifted hH (Y x) (J.get t) (J.get t)).1
  have ex (x : Ω) : W x * cov[A x, B x;μ] =
      ∑ v : Fin I.length, ∑ w : Fin J.length, D x v w := by
    rw [fa x, fb x, covariance_fun_sum_fun_sum (fI x) (eI x)]
    simp only [D, Finset.mul_sum]
  have hK' (v : Fin I.length) (w : Fin J.length) :
      nativeSpringClockTermKillsFirst (I.get v) (J.get w) ∨
      nativeSpringClockTermKillsFirst (J.get w) (I.get v) ∨
      nativeSpringClockTermOddEven (I.get v) (J.get w) ∨
      nativeSpringClockTermOddEven (J.get w) (I.get v) :=
    native_spring_seven_word_pair_kills i j hne (List.get_mem I v) (List.get_mem J w)
  have each (v : Fin I.length) (w : Fin J.length) :
      Integrable (fun x => D x v w) P ∧ (∫ x, D x v w ∂P) = 0 :=
    native_spring_actual_clock_term_pair_zero G hα hκ hk hT hK path shifted
      hind hShifted hH a b c p q r hab hbc hsep hpq hqr (I.get v) (J.get w) (hK' v w)
  have hi (v : Fin I.length) : Integrable (fun x => ∑ w : Fin J.length, D x v w) P :=
    integrable_finsetSum _ (fun w _ => (each v w).1)
  have hf : Integrable (fun x => ∑ v : Fin I.length, ∑ w : Fin J.length, D x v w) P :=
    integrable_finsetSum _ (fun v _ => hi v)
  change Integrable (fun x => W x * cov[A x, B x;μ]) P ∧
    (∫ x, W x * cov[A x, B x;μ] ∂P) = 0
  simp_rw [ex]
  refine ⟨hf, ?_⟩
  rw [integral_finsetSum _ (fun v _ => hi v)]
  refine Finset.sum_eq_zero (fun v _ => ?_)
  rw [integral_finsetSum _ (fun w _ => (each v w).1)]
  exact Finset.sum_eq_zero (fun w _ => (each v w).2)

end C173.SpringBridge

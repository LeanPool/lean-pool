/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourRegularProbeZero
public import LeanPool.C173.C173NativeSpringClockTermCovarianceSiteSum
public import LeanPool.C173.C173NativeSpringDarkTwoMonomialKernel
import LeanPool.C173.C173StaticEq30ScalarKernel
import LeanPool.C173.C173Call44NativeFubiniCandidate

/-! # Exact four-probe nullity of the physical dark two-clock covariances -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory

namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge
open Call38 (PairGraph Site pairStiffness)
open Call40 (VertexKind vertexTimeMeasure)
open C173.StaticEq30 (pairSimpleGraph)

private theorem four_cov_repeat {D : Type} (f : D → ℝ) (d : D) (n : ℕ) :
    Call29.occurrenceProduct f (List.replicate n d) = f d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ']

private theorem four_cov_append {D : Type} (f : D → ℝ) (l r : List D) :
    Call29.occurrenceProduct f (l++r) =
      Call29.occurrenceProduct f l * Call29.occurrenceProduct f r := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons i l ih => rw [List.cons_append, Call29.occurrenceProduct, ih,
    Call29.occurrenceProduct, mul_assoc]

/-- An integrable exact zero pairing is preserved by a finite sum. -/
theorem NativeProbeZero.finset_sum {X J : Type} [MeasurableSpace X] {ν : Measure X}
    {W : X → ℝ} (s : Finset J) (F : J → X → ℝ)
    (h : ∀ j ∈ s, NativeProbeZero ν W (F j)) :
    NativeProbeZero ν W (fun y ↦ ∑ j ∈ s, F j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NativeProbeZero]
  | insert a s ha ih =>
    have q := (h a (Finset.mem_insert_self a s)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert ha] using q

/-- The exact shifted conditional dark covariance of two physical clock
rows has only two date slots. Its four-probe pairing vanishes without
any restriction on the dark/bright degrees of the two rows. -/
theorem nativeProfile_four_probe_actual_clock_covariance_zero
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (v w : NativeSpringClockTerm) :
    let ν := homogeneousObservedLaw (H := H) path
    let W := nativeProfileFourBridgeProbe α a b c
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    NativeProbeZero ν W (fun y ↦ cov[nativeSpringClockTermValue G α k y v,
      nativeSpringClockTermValue G α k y w; μ]) := by
  let Γ := pairSimpleGraph G
  let ν := homogeneousObservedLaw (H := H) path
  let W := nativeProfileFourBridgeProbe α a b c
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
    (0 : Call34.BrightPath H)
  let S := Horizon (H : ℝ) × Horizon (H : ℝ)
  let ν₁ := vertexTimeMeasure H v.kind
  let ν₂ := vertexTimeMeasure H w.kind
  let _ : IsFiniteMeasure ν₁ := Call44.vertex_time_finite H v.kind
  let _ : IsFiniteMeasure ν₂ := Call44.vertex_time_finite H w.kind
  let m := v.brightDegree
  let n := w.brightDegree
  let d (i : Bool) (p : S) := if i then p.2 else p.1
  have hd (i : Bool) : Measurable (d i) := by
    cases i <;> first | exact measurable_fst | exact measurable_snd
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have hsite (i j : Site) : NativeProbeZero ν W (fun y ↦ cov[
      nativeSpringClockSiteUnscaled G α k y v i, nativeSpringClockSiteUnscaled G α k y w j;μ]) := by
    let J := nativeSpringDarkClockMonomial (H := H) G α k (id : Fin 2 → Fin 2) (fun _ ↦ i) v.flags
    let K := nativeSpringDarkClockMonomial (H := H) G α k (id : Fin 2 → Fin 2) (fun _ ↦ j) w.flags
    let C (p : S) := cov[J p.1, K p.2;μ]
    have hC : Continuous C := (native_spring_dark_two_monomial_kernel G hK hα hk hT shifted
      hShifted hH (id : Fin 2 → Fin 2) (fun _ ↦ i) v.flags
      (id : Fin 2 → Fin 2) (fun _ ↦ j) w.flags).1
    obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set
      S)).exists_bound_of_continuousOn hC.continuousOn
    have e (y : Call34.BrightPath H) :
        cov[nativeSpringClockSiteUnscaled G α k y v i,
          nativeSpringClockSiteUnscaled G α k y w j;μ] =
          ∫ p : S, (y p.1) ^ m * (y p.2) ^ n * C p ∂(ν₁.prod ν₂) :=
      (native_spring_dark_monomial_vertex_covariance G hK hα hk hT shifted
        hShifted hH (id : Fin 2 → Fin 2) (fun _ ↦ i) v.flags
        (id : Fin 2 → Fin 2) (fun _ ↦ j) w.flags v.kind w.kind (fun s ↦ (y s) ^ m)
        (fun s ↦ (y s) ^ n) (y.continuous.pow m) (y.continuous.pow n)).2.2
    have q := nativeProfile_four_probe_low_slot_clock_zero (τ := ν₁.prod ν₂)
      Γ h16 hα hκ hT path hind hH a b c hab hbc hsep d hd
      (List.replicate m false ++ List.replicate n true) (by decide) C hC.measurable M (fun p
        ↦ hM p trivial)
    refine q.ae_congr (Eventually.of_forall fun y ↦ ?_)
    change (∫ p : S, C p * Call29.occurrenceProduct (fun i ↦ y (d i p))
      (List.replicate m false ++ List.replicate n true) ∂ν₁.prod ν₂) = cov[
        nativeSpringClockSiteUnscaled G α k y v i, nativeSpringClockSiteUnscaled G α k y w j;μ]
    rw [e y]
    apply integral_congr_ae
    filter_upwards with p
    rw [four_cov_append, four_cov_repeat, four_cov_repeat]
    change C p * ((y p.1) ^ m * (y p.2) ^ n) = _
    ring
  have hs : NativeProbeZero ν W (fun y ↦ ∑ i : Site, ∑ j : Site, cov[
      nativeSpringClockSiteUnscaled G α k y v i, nativeSpringClockSiteUnscaled G α k y w j;μ]) :=
    NativeProbeZero.finset_sum _ _ (fun i _ ↦ NativeProbeZero.finset_sum _ _ (fun j _ ↦ hsite i j))
  refine (hs.const_mul ((v.coefficient/(16 : ℝ) ^ m) * (w.coefficient/(16 : ℝ) ^ n))).ae_congr
    (Eventually.of_forall fun y ↦ ?_)
  exact (native_spring_actual_clock_term_covariance_site_sum G hK hα hk hT shifted hShifted
    hH y v w).2.2.symm

end C173.Call47

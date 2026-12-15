/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourMeasuredClockWord
public import LeanPool.C173.C173NativeProfileFourVisibleForceKernel
public import LeanPool.C173.C173NativeProfileQ4PhysicalTuplePairing
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact measured native q4 equals the physical four-time force contraction -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath Call35 Call40 Call41 Call44
open Call38 (PairGraph Site pairStiffness)

private theorem native_force_word_member (n : ℕ) (w : List VertexKind)
    (hw : w ∈ words (List.replicate n linearKinds)) :
    ∀ k ∈ w, k ∈ linearKinds := by
  induction n generalizing w with
  | zero =>
    have h : w = [] := by simpa [words] using hw
    subst w
    simp
  | succ n ih =>
    simp only [List.replicate_succ, words, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨k, hk, t, ht, rfl⟩ := hw
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · exact h.symm ▸ hk
    · exact ih t ht j h

private theorem native_force_word_sum_sub {A : Type} (l : List A) (f g : A → ℝ) :
    sumRows f l - sumRows g l = sumRows (fun a ↦ f a - g a) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    change (f a + sumRows f l)-(g a + sumRows g l) = (f a-g a) + sumRows (fun a ↦ f a-g a) l
    rw [← ih]
    ring

private theorem native_force_word_sum_mul {A : Type} (l : List A) (f : A → ℝ) (z : ℝ) :
    z * sumRows f l = sumRows (fun a ↦ z * f a) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    change z * (f a + sumRows f l) = z * f a + sumRows (fun a ↦ z * f a) l
    rw [mul_add, ih]

private theorem native_force_word_integral_sum {A X : Type} [MeasurableSpace X] (μ : Measure X)
    (l : List A) (f : A → X → ℝ) (h : ∀ a ∈ l, Integrable (f a) μ) :
    (∫ x, sumRows (fun a ↦ f a x) l ∂μ) = sumRows (fun a ↦ ∫ x, f a x ∂μ) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    have hInt (l : List A) (h : ∀ a ∈ l, Integrable (f a) μ) :
        Integrable (fun x ↦ sumRows (fun a ↦ f a x) l) μ := by
      induction l with
      | nil => simp [sumRows]
      | cons a l ih =>
        exact (h a List.mem_cons_self).add (ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb)))
    change (∫ x, f a x + sumRows (fun b ↦ f b x) l ∂μ) = _
    rw [integral_add (h a List.mem_cons_self) (hInt l (fun b hb ↦ h b (List.mem_cons_of_mem a hb))),
      ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))]
    rfl

private def nativeClockWordContrast {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {α κ T : ℝ} {H : ℝ≥0}
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    {n : ℕ} (kind : Fin n → VertexKind) (y : Call34.BrightPath H) : ℝ :=
  let μR := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let μS := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
  (∫ t, hierarchyTupleIntegrand (pairStiffness .rook α κ) T μR kind t ∂tupleTimeMeasure H kind) -
    (∫ t, hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T μS kind t
      ∂tupleTimeMeasure H kind)

private theorem nativeClockWordContrast_cast {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {α κ T : ℝ} {H : ℝ≥0}
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    {n m : ℕ} (h : n = m) (kind : Fin n → VertexKind) (y : Call34.BrightPath H) :
    nativeClockWordContrast R S (fun i : Fin m ↦ kind (Fin.cast h.symm i)) y =
      nativeClockWordContrast R S kind y := by
  subst m
  rfl

private def nativeGibbsStiffnessCast {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} (h : K = K') (R : GibbsQuarticPath P K 0 0 T) :
    GibbsQuarticPath P K' 0 0 T := h ▸ R

private theorem nativeGibbsStiffnessCast_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} {H : ℝ≥0} (h : K = K') (R : GibbsQuarticPath P K 0 0 T) :
    homogeneousObservedLaw (H := H) (nativeGibbsStiffnessCast h R) = homogeneousObservedLaw
      (H := H) R := by
  subst K'
  rfl

private theorem nativeGibbsStiffnessCast_initial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} (h : K = K') (R : GibbsQuarticPath P K 0 0 T)
    (hR : R.InitialNoiseIndependent) : (nativeGibbsStiffnessCast h R).InitialNoiseIndependent := by
  subst K'
  exact hR

/-- Exact whole measured F10 contraction before Wick in the scalar bright
path: the original frozen centered q4 pairs with the actual four-date
witness as the literal E8 four-time kernel, at exact factor 81T²/8192.
Every original endpoint and trace clock has been discarded by measured
annihilation, and the single ordered all-force word remains. -/
theorem nativeProfile_actual_q4_four_probe_force_contraction {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hRi : R.InitialNoiseIndependent) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    let τ := tupleTimeMeasure H (fun _ : Fin 4 ↦ VertexKind.force)
    (∫ y, W y * nativePathFourth (H := H) R S y ∂ν) =
      (81 * T ^ 2/8192) * ∫ y, (∫ t, W y * (∏ i, y (t i)) *
        nativeProfileFourTimeKernel α κ (fun i ↦ (t i : ℝ)) ∂τ) ∂ν := by
  classical
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let τ := tupleTimeMeasure H (fun _ : Fin 4 ↦ VertexKind.force)
  let G := StaticEq30.pairSimpleGraph .rook
  have hKG : (pairStiffness .rook α κ : Site → Site → ℝ) = harmonicGraphMatrix G α κ :=
    StaticEq30.pairStiffness_eq_harmonicGraphMatrix .rook α κ
  let R₀ := nativeGibbsStiffnessCast hKG R
  have hLaw : homogeneousObservedLaw (H := H) R₀ = ν := nativeGibbsStiffnessCast_law hKG R
  have hInit := nativeGibbsStiffnessCast_initial hKG R hRi
  have hL : MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0 := by
    rw [← hLaw]
    exact nativeProfile_four_bridge_observed_memLp_centered G (by decide) hα hκ hT R₀ hInit
      hH a b c hab hbc hsep
  have hWord := nativeProfile_four_probe_clock_word_reduction G (by decide) hα hκ hT R S hRi hSi
    R₀ hInit hH a b c hab hbc hsep hInterior
  dsimp only at hWord
  rw [hLaw] at hWord
  let lw := words (List.replicate 4 linearKinds)
  let forceWord := List.replicate 4 VertexKind.force
  let F (w : List VertexKind) (y : Call34.BrightPath H) := W y * nativeClockWordContrast R S w.get y
  let J := ∫ y, (∫ t, W y * (∏ i, y (t i)) * nativeProfileFourTimeKernel α κ (fun i ↦ (t i :
    ℝ)) ∂τ) ∂ν
  have hKind (w : List VertexKind) (hw : w ∈ lw) :
      ∃ kind : Fin 4 → VertexKind,
        (∀ i, kind i ∈ linearKinds) ∧
        (∀ y : Call34.BrightPath H, nativeClockWordContrast R S kind y =
          nativeClockWordContrast R S w.get y) ∧
        (kind = (fun _ ↦ .force) ↔ w = forceWord) := by
    have hlen : w.length = 4 := by
      simpa only [List.length_replicate] using words_length _ _ hw
    let kind (i : Fin 4) := w.get (Fin.cast hlen.symm i)
    refine ⟨kind, (fun i ↦ native_force_word_member 4 w hw _ (List.get_mem w _)),
      (fun y ↦ nativeClockWordContrast_cast R S hlen w.get y), ?_⟩
    constructor
    · intro he
      apply List.ext_get (by simpa only [forceWord, List.length_replicate] using hlen)
      intro i hi hj
      have hi' : i < 4 := hlen ▸ hi
      have hh := congrFun he (⟨i, hi'⟩ : Fin 4)
      change w.get ⟨i, hi⟩ = VertexKind.force at hh
      simpa only [forceWord, List.get_eq_getElem, List.getElem_replicate] using hh
    · intro he
      subst w
      funext i
      change (List.replicate 4 VertexKind.force).get _ = VertexKind.force
      exact List.getElem_replicate _
  have hFi (w : List VertexKind) (hw : w ∈ lw) : Integrable (F w) ν := by
    obtain ⟨kind, hk, hEq, _⟩ := hKind w hw
    have hi := (hWord kind hk).1
    change Integrable (fun y ↦ W y * nativeClockWordContrast R S kind y) ν at hi
    exact hi.congr (Eventually.of_forall (fun y ↦ congrArg (W y * ·) (hEq y)))
  have hFval (w : List VertexKind) (hw : w ∈ lw) :
      (∫ y, F w y ∂ν) =
        if w = forceWord then ((2 * T)⁻¹) ^ 4 * 192 * (T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * J else 0 := by
    obtain ⟨kind, hk, hEq, hIff⟩ := hKind w hw
    have he : F w = fun y ↦ W y * nativeClockWordContrast R S kind y := by
      funext y
      change W y * nativeClockWordContrast R S w.get y = _
      rw [hEq y]
    rw [he]
    have hW := (hWord kind hk).2
    change (∫ y, W y * nativeClockWordContrast R S kind y ∂ν) = _ at hW
    rw [hW]
    by_cases hF : kind = (fun _ ↦ .force)
    · have hFF := hIff.mp hF
      rw [hF, ite_eq_left hFF]
      simp only [hierarchyVertexWeight, Call40.vertexWeight, Finset.prod_const, Finset.card_fin]
      let f (y : Call34.BrightPath H) (t : Fin 4 → Horizon (H : ℝ)) :=
        W y * (∏ i, y (t i)) * nativeProfileFourTimeKernel α κ (fun i ↦ (t i : ℝ))
      have hK (y : Call34.BrightPath H) (t : Fin 4 → Horizon (H : ℝ)) :=
        nativeProfile_four_visible_physical_force_kernel hα hκ T t y
      dsimp only at hK
      let src (r : Row (Fin 4 × Bool)) :=
        literalK4 (r.map nativeProfileCenterAtom) ∧ (4 ≤ (nativeProfileRowOccupied r).card ∧ True)
      have hhfilter (d : ∀ r, Decidable (src r)) :
          (fun r ↦ @decide (src r) (d r)) =
            (fun r ↦ @decide (nativeProfileFourVisibleTagged r) (Classical.propDecidable _)) := by
        funext r
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          have hp := @of_decide_eq_true (src r) (d r) h
          exact @decide_eq_true (nativeProfileFourVisibleTagged r) (Classical.propDecidable
            _) ⟨hp.1, hp.2.1⟩
        · intro h
          have hp := @of_decide_eq_true (nativeProfileFourVisibleTagged r)
            (Classical.propDecidable _) h
          exact @decide_eq_true (src r) (d r) ⟨hp.1, hp.2, True.intro⟩
      have hK' (d : ∀ r, Decidable (src r)) (y : Call34.BrightPath H) (t : Fin 4 → Horizon
        (H : ℝ)) :
          sumRows (rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t))
            ((coloredRows (tupleLegs (fun _ : Fin 4 ↦ VertexKind.force)).length
              (tupleLegs (fun _ : Fin 4 ↦ VertexKind.force))).filter (fun r ↦ @decide (src
                r) (d r))) =
          (T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * (∏ i, y (t i)) * nativeProfileFourTimeKernel α κ
            (fun i ↦ (t i : ℝ)) := by
        rw [hhfilter]
        exact hK y t
      unfold src at hK'
      conv_lhs =>
        arg 2
        arg 2
        intro y
        arg 2
        intro t
        arg 2
        tactic => exact hK' _ y t
      have hh (y t) : nativeProfileFourBridgeProbe α a b c y * ((T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4)
        * (∏ i, y (t i)) *
          nativeProfileFourTimeKernel α κ (fun i ↦ (t i : ℝ))) = (T ^ 6 * (6 : ℝ) ^ 4/16 ^
            4) * f y t := by
        unfold f W
        ring
      conv_lhs =>
        arg 2
        arg 2
        intro y
        arg 2
        intro t
        tactic => exact hh y t
      simp_rw [integral_const_mul]
      change ((2 * T)⁻¹) ^ 4 * 192 * ((T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * J) = _
      ring
    · have hn : w ≠ forceWord := fun h ↦ hF (hIff.mpr h)
      simp [hF, hn, sumRows]
  have hPair := nativeProfile_q4_pairing_eq_physical_tuples hα hκ hT R S hRi hSi hH W hL.1 hL.2
  dsimp only
  rw [hPair]
  have hPoint (y : Call34.BrightPath H) :
      W y * (nativeProfileActualFourthTuple R y-nativeProfileActualFourthTuple S y) =
        (1/24 : ℝ) * sumRows (fun w ↦ F w y) lw := by
    unfold nativeProfileActualFourthTuple
    have hs := native_force_word_sum_sub lw
      (fun w ↦ ∫ t, hierarchyTupleIntegrand (pairStiffness .rook α κ) T
        (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) w.get t
        ∂tupleTimeMeasure H w.get)
      (fun w ↦ ∫ t, hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T
        (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) w.get t
        ∂tupleTimeMeasure H w.get)
    change W y * ((sumRows _ lw)/24-(sumRows _ lw)/24) = _
    rw [← sub_div, hs]
    change W y * (sumRows (fun w ↦ nativeClockWordContrast R S w.get y) lw/24) = _
    rw [← native_force_word_sum_mul]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, native_force_word_integral_sum ν lw F hFi]
  let C := ((2 * T)⁻¹) ^ 4 * 192 * (T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * J
  have hSum : sumRows (fun w ↦ ∫ y, F w y ∂ν) lw =
      sumRows (fun w ↦ if w = forceWord then C else 0) lw := by
    unfold sumRows
    apply congrArg List.sum
    exact List.map_congr_left hFval
  rw [hSum]
  have count_one : ∀ Z : ℝ, sumRows (fun w ↦ if w = forceWord then Z else 0) lw = Z := by
    intro Z
    have hc : lw.count forceWord = 1 := by decide +kernel
    have h_aux (l : List (List VertexKind)) :
        sumRows (fun w ↦ if w = forceWord then Z else 0) l = (l.count forceWord : ℝ) * Z := by
      induction l with
      | nil => simp [sumRows]
      | cons x l ih =>
        by_cases hx : x = forceWord
        · simp only [sumRows, hx, List.map_cons, ↓reduceIte, List.sum_cons,
            List.count_cons_self, Nat.cast_add, Nat.cast_one] at ih ⊢
          rw [ih]
          ring
        · simp only [sumRows, List.map_cons, hx, ↓reduceIte, List.sum_cons, zero_add,
            ne_eq, not_false_eq_true, List.count_cons_of_ne] at ih ⊢
          rw [ih]
    rw [h_aux, hc, Nat.cast_one, one_mul]
  rw [count_one]
  change (1/24 : ℝ) * (((2 * T)⁻¹) ^ 4 * 192 * (T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * J) = (81 * T ^
    2/8192) * J
  field_simp; ring

end C173.Call47

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerHistoryEntropy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-! # The history law of the actual sampled signed Euler nodes -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace C201.AppendixB.Path

/-- The literal tuple of the original driven Euler nodes at the first n+1
physical grid times, with the original initial sample at coordinate zero. -/
noncomputable def nativeSampledEulerHistory {Ω d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (T : ℕ → ℝ) (W : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) (n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    d → ℝ :=
  nativeSignedLiftEulerNode sign β v σ T W Y k ω

private theorem measurable_sampledEuler_append {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable
      (fun p : (Fin (n + 1) → X) × X ↦ Fin.snoc (α := fun _ : Fin (n + 2) ↦ X) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable (Prod.snd : (Fin (n + 1) → X) × X → X))
  · simp only [Fin.snoc_castSucc]
    change
      Measurable
        ((fun z : Fin (n + 1) → X ↦ z j) ∘
          (Prod.fst : (Fin (n + 1) → X) × X → (Fin (n + 1) → X)))
    exact (measurable_pi_apply j).comp measurable_fst

private theorem gaussianEuler_product_map_eq_compProd {A d I : Type*} [MeasurableSpace A]
    [Fintype I] (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0) (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (μ : Measure A) [IsProbabilityMeasure μ]
    (last : A → d → ℝ) (hLast : Measurable last) :
    (μ.prod (Measure.pi fun _ : I ↦ gaussianReal 0 h)).map
        (fun p ↦ (p.1, nativeSignedLiftEulerStep sign β v σ (last p.1) h p.2)) =
      μ ⊗ₘ (nativeGaussianEulerKernel sign β v σ h).comap last hLast := by
  let K := nativeGaussianEulerKernel sign β v σ h
  let _ : IsMarkovKernel K := nativeGaussianEulerKernel_isMarkov sign β v σ h hβ hv hσ
  have hF := measurable_nativeSignedLiftEulerStep_state_driver sign β v σ hβ hv hσ h
  have hp :
    Measurable
      (fun p : A × (I → ℝ) ↦ (p.1, nativeSignedLiftEulerStep sign β v σ (last p.1) h p.2)) :=
    measurable_fst.prodMk (hF.comp ((hLast.comp measurable_fst).prodMk measurable_snd))
  ext s hs
  rw [Measure.map_apply hp hs, Measure.prod_apply (hp hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [Kernel.comap_apply, nativeGaussianEulerKernel_apply sign β v σ h hβ hv hσ]
  unfold nativeGaussianEulerStepLaw
  rw [Measure.map_apply (measurable_nativeSignedLiftEulerStep_driver sign β v σ (last a) h)
      (measurable_prodMk_left hs)]
  rfl

/-- At every finite grid length, the history of the actual nodes has the
native Gaussian Euler kernel law. The increment hypotheses give the true
vector law and independence from the actual sampled past fields. -/
theorem nativeSampledEulerHistory_hasLaw {Ω d I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (T : ℕ → ℝ) (W : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) (h : ℝ≥0) (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (hFle : ∀ k ≤ n, F k ≤ mΩ) (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (hY : @Measurable Ω (d → ℝ) (F 0) _ Y)
    (hW : ∀ k ≤ n, @Measurable Ω (I → ℝ) (F k) _ (W (T k)))
    (hT : ∀ k < n, T (k + 1) - T k = (h : ℝ))
    (hFresh :
      ∀ k < n,
        Indep (F k)
          ((inferInstance : MeasurableSpace (I → ℝ)).comap
            (fun ω j ↦ W (T (k + 1)) ω j - W (T k) ω j))
          P)
    (hLaw :
      ∀ k < n,
        HasLaw (fun ω j ↦ W (T (k + 1)) ω j - W (T k) ω j)
          (Measure.pi fun _ : I ↦ gaussianReal 0 h) P) :
    HasLaw (nativeSampledEulerHistory sign β v σ T W Y n)
      (nativeGaussianEulerHistoryLaw sign β v σ h (P.map Y) n) P := by
  let X := nativeSignedLiftEulerNode sign β v σ T W Y
  let Z (k : ℕ) (ω : Ω) (j : I) := W (T (k + 1)) ω j - W (T k) ω j
  let γ := Measure.pi fun _ : I ↦ gaussianReal 0 h
  have hStep := measurable_nativeSignedLiftEulerStep_state_driver sign β v σ hβ hv hσ h
  have hY' := hY.mono (hFle 0 (Nat.zero_le n)) le_rfl
  have hNode (k : ℕ) : k ≤ n → @Measurable Ω (d → ℝ) (F k) _ (X k) := by
    induction k with
    | zero => intro _; exact hY
    | succ k ih =>
      intro hk
      have hkn := (Nat.le_succ k).trans hk
      have hlt : k < n := Nat.lt_of_succ_le hk
      have hle := hFmono (Nat.le_succ k)
      let : MeasurableSpace Ω := F (k + 1)
      have hΔ : Measurable (Z k) :=
        Measurable.of_eval fun j ↦
          ((hW (k + 1) hk).eval (a := j)).sub (((hW k hkn).mono hle le_rfl).eval (a := j))
      have hX : X (k + 1) = fun ω ↦ nativeSignedLiftEulerStep sign β v σ (X k ω) h (Z k ω) := by
        funext ω
        change nativeSignedLiftEulerStep sign β v σ (X k ω) (T (k + 1) - T k) (Z k ω) = _
        rw [hT k hlt]
      rw [hX]
      exact hStep.comp (((ih hkn).mono hle le_rfl).prodMk hΔ)
  have hPast (k : ℕ) (hk : k ≤ n) :
    @Measurable Ω (Fin (k + 1) → d → ℝ) (F k) _
      (nativeSampledEulerHistory sign β v σ T W Y k) := by
    let : MeasurableSpace Ω := F k
    apply Measurable.of_eval
    intro j
    exact
      (hNode j ((Nat.le_of_lt_succ j.isLt).trans hk)).mono (hFmono (Nat.le_of_lt_succ j.isLt))
        le_rfl
  have hAmbient (k : ℕ) (hk : k ≤ n) :
    Measurable (nativeSampledEulerHistory sign β v σ T W Y k) :=
    (hPast k hk).mono (hFle k hk) le_rfl
  refine ⟨(hAmbient n le_rfl).aemeasurable, ?_⟩
  suffices hMap :
    ∀ k ≤ n,
      P.map (nativeSampledEulerHistory sign β v σ T W Y k) =
        nativeGaussianEulerHistoryLaw sign β v σ h (P.map Y) k
    from hMap n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have hZero : nativeSampledEulerHistory sign β v σ T W Y 0 = (fun ω (_ : Fin 1) ↦ Y ω) := by
      funext ω i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    rw [hZero]
    unfold nativeGaussianEulerHistoryLaw
    rw [nativeEulerNodeHistory]
    have hConst : Measurable (fun y : d → ℝ ↦ fun _ : Fin 1 ↦ y) :=
      Measurable.of_eval fun _ ↦ measurable_id
    exact (Measure.map_map hConst hY').symm
  | succ k ih =>
    intro hk
    have hkn := (Nat.le_succ k).trans hk
    have hlt : k < n := Nat.lt_of_succ_le hk
    let A := nativeSampledEulerHistory sign β v σ T W Y k
    let μ := nativeGaussianEulerHistoryLaw sign β v σ h (P.map Y) k
    let K := nativeGaussianEulerKernel sign β v σ h
    let last (a : Fin (k + 1) → d → ℝ) := a (Fin.last k)
    let out (p : (Fin (k + 1) → d → ℝ) × (I → ℝ)) :=
      (p.1, nativeSignedLiftEulerStep sign β v σ (last p.1) h p.2)
    let append (p : (Fin (k + 1) → d → ℝ) × (d → ℝ)) : Fin (k + 2) → d → ℝ := Fin.snoc p.1 p.2
    let _ : IsMarkovKernel K := nativeGaussianEulerKernel_isMarkov sign β v σ h hβ hv hσ
    let _ : IsProbabilityMeasure μ :=
      nativeEulerNodeHistory_isProbabilityMeasure K (P.map Y) k
    have hLast : Measurable last := measurable_pi_apply (Fin.last k)
    have hZ : HasLaw (Z k) γ P := hLaw k hlt
    have hIndep : IndepFun A (Z k) P :=
      (IndepFun_iff_Indep A (Z k) P).2
        (indep_of_indep_of_le_left (hFresh k hlt) (hPast k hkn).comap_le)
    have hPair : P.map (fun ω ↦ (A ω, Z k ω)) = μ.prod γ := by
      rw [hIndep.map_prod_eq_prod_map_map (hAmbient k hkn).aemeasurable hZ.aemeasurable,
        ih hkn, hZ.map_eq]
    have hOut : Measurable out :=
      measurable_fst.prodMk (hStep.comp ((hLast.comp measurable_fst).prodMk measurable_snd))
    have hAppend : Measurable append := measurable_sampledEuler_append k
    have hNext :
      nativeSampledEulerHistory sign β v σ T W Y (k + 1) =
        (append ∘ out) ∘ (fun ω ↦ (A ω, Z k ω)) := by
      funext ω j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Function.comp_apply, append, out, Fin.snoc_last]
        change X (k + 1) ω = nativeSignedLiftEulerStep sign β v σ (X k ω) h (Z k ω)
        change nativeSignedLiftEulerStep sign β v σ (X k ω) (T (k + 1) - T k) (Z k ω) = _
        rw [hT k hlt]
      · simp only [Function.comp_apply, append, out, Fin.snoc_castSucc]
        rfl
    rw [hNext, ←
      (hAppend.comp hOut).aemeasurable.map_map_of_aemeasurable
        ((hAmbient k hkn).aemeasurable.prodMk hZ.aemeasurable),
      hPair, ← Measure.map_map hAppend hOut]
    rw [gaussianEuler_product_map_eq_compProd sign β v σ h hβ hv hσ μ last hLast]
    rfl

/-- The sampled-history physical entropy bound, with the charge evaluated
directly on the original forward samples. -/
theorem nativeSampledEulerHistory_klDiv_le_energy_of_hasLaw {Ω d I : Type*}
    [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype I] (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → Matrix d I ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) (h : ℝ≥0)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (hh : 0 < h)
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef)
    (hPlus :
      HasLaw (nativeSampledEulerHistory .forward β v σ T W Y n)
        (nativeGaussianEulerHistoryLaw .forward β v σ h (P.map Y) n) P)
    (hMinus :
      HasLaw (nativeSampledEulerHistory .reversed β v σ T W Y n)
        (nativeGaussianEulerHistoryLaw .reversed β v σ h (P.map Y) n) P) :
    klDiv (P.map (nativeSampledEulerHistory .forward β v σ T W Y n))
        (P.map (nativeSampledEulerHistory .reversed β v σ T W Y n)) ≤
      ∫⁻ ω,
        ∑ k : Fin n,
          nativeGaussianEulerEnergyCharge v σ h
            (nativeSignedLiftEulerNode .forward β v σ T W Y k ω) ∂P := by
  let charge (p : Fin (n + 1) → d → ℝ) : ℝ≥0∞ :=
    ∑ k : Fin n, nativeGaussianEulerEnergyCharge v σ h (p k.castSucc)
  have hCharge : Measurable charge :=
    Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_nativeGaussianEulerEnergyCharge v σ h hv hσ).comp
        (measurable_pi_apply k.castSucc)
  have hMain :=
    nativeGaussianEulerHistoryLaw_klDiv_le_energy β v σ h (P.map Y) hβ hv hσ hh hM n
  change _ ≤ ∫⁻ ω, charge (nativeSampledEulerHistory .forward β v σ T W Y n ω) ∂P
  rw [← lintegral_map' hCharge.aemeasurable hPlus.aemeasurable, hPlus.map_eq, hMinus.map_eq]
  exact hMain

end C201.AppendixB.Path

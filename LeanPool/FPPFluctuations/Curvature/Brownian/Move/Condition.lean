/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Splitting off one Gaussian coordinate in the noisy minimum of pl:3108–3116. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The noisy minimum of h:gauss (pl:3108–3112): the centred noise on interval `l` is added
to the prices of all sites strictly to its right. The profile is recentred at zero. -/
@[expose] noncomputable def noisyMin (P : Measure (Config 1)) {j : ℕ}
    (G : Config 1 → ℤ → ℝ) (y : Fin j → ℤ) (u : Fin j → ℝ) (v : Fin j → ℝ≥0) : ℝ :=
  ∫ z, ⨅ l : Fin j, (u l + ∑ i ∈ Finset.Iio l, z.2 i + G z.1 (y l) - G z.1 0)
    ∂(P.prod (Measure.pi fun i : Fin j => gaussianReal 0 (v i)))

private theorem move_integrable_iInf {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    [Nonempty ι] {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun z => ⨅ i, f i z) P := by
  classical
  let := Fintype.ofFinite ι
  have hb (z : Ω) (i : ι) : |f i z| ≤ ∑ j, |f j z| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j z)) (Finset.mem_univ i)
  apply (integrable_finsetSum Finset.univ fun i _ => (hf i).abs).mono'
  · exact (AEMeasurable.iInf fun i => (hf i).aemeasurable).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_ciInf fun i => (neg_le_neg (hb z i)).trans (neg_abs_le _), ?_⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (ciInf_le (Finite.bddBelow_range (fun j => f j z)) i).trans
      ((le_abs_self _).trans (hb z i))

private theorem move_gaussian_integrable (v : ℝ≥0) :
    Integrable (fun c : ℝ => c) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal' 1 (by simp) (μ := 0) (v := v)).integrable le_rfl

private theorem move_noisy_integrable (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} [NeZero j] (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin j → ℤ) (u : Fin j → ℝ) (v : Fin j → ℝ≥0) :
    Integrable (fun (z : Config 1 × (Fin j → ℝ)) =>
      ⨅ l : Fin j, u l + ∑ i ∈ Finset.Iio l, z.2 i + G z.1 (y l) - G z.1 0)
      (P.prod (Measure.pi fun i => gaussianReal 0 (v i))) := by
  refine move_integrable_iInf fun l => ?_
  let ν := Measure.pi fun i : Fin j => gaussianReal 0 (v i)
  have hi (i : Fin j) : Integrable (fun (z : Config 1 × (Fin j → ℝ)) => z.2 i)
      (P.prod (Measure.pi fun i => gaussianReal 0 (v i))) :=
    ((measurePreserving_eval (μ := fun i : Fin j => gaussianReal 0 (v i))
    i).integrable_comp_of_integrable
        (move_gaussian_integrable (v i))).comp_snd P
  exact (((integrable_const (u l)).add (integrable_finsetSum _ fun i _ => hi i)).add
    ((hG (y l)).comp_fst ν)).sub ((hG 0).comp_fst ν)

private theorem move_condition (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {n : ℕ} (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin (n + 1) → ℤ) (u : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ≥0)
    (i : Fin (n + 1)) :
    let ν := Measure.pi fun r : Fin n => gaussianReal 0 (v (i.succAbove r))
    let f := fun (b : Fin n → ℝ) (c : ℝ) (ω : Config 1) =>
      ⨅ l : Fin (n + 1), u l + ∑ r ∈ Finset.Iio l, i.insertNth c b r + G ω (y l) - G ω 0
    Integrable (fun b => ∫ c, ∫ ω, f b c ω ∂P ∂gaussianReal 0 (v i)) ν ∧
    noisyMin P G y u v = ∫ b, ∫ c, ∫ ω, f b c ω ∂P ∂gaussianReal 0 (v i) ∂ν := by
  dsimp only
  let ν := Measure.pi fun r : Fin n => gaussianReal 0 (v (i.succAbove r))
  let ρ := gaussianReal 0 (v i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  let r : (Fin n → ℝ) × (ℝ × Config 1) ≃ᵐ Config 1 × (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
        ((MeasurableEquiv.prodComm).trans ((MeasurableEquiv.refl _).prodCongr e)))
  have he : MeasurePreserving e (ρ.prod ν) (Measure.pi fun r => gaussianReal 0 (v r)) :=
    (measurePreserving_piFinSuccAbove (fun r => gaussianReal 0 (v r)) i).symm _
  have hr : MeasurePreserving r (ν.prod (ρ.prod P))
      (P.prod (Measure.pi fun r => gaussianReal 0 (v r))) :=
    ((MeasurePreserving.id P).prod he).comp
      (Measure.measurePreserving_swap.comp
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id P)).comp
          ((measurePreserving_prodAssoc ν ρ P).symm _)))
  let f := fun (b : Fin n → ℝ) (c : ℝ) (ω : Config 1) =>
    ⨅ l : Fin (n + 1), u l + ∑ r ∈ Finset.Iio l, i.insertNth c b r + G ω (y l) - G ω 0
  have hf : Integrable (fun z : (Fin n → ℝ) × (ℝ × Config 1) => f z.1 z.2.1 z.2.2)
      (ν.prod (ρ.prod P)) :=
    hr.integrable_comp_of_integrable (move_noisy_integrable P G hG y u v)
  have heq : ∀ᵐ b ∂ν, (∫ z, f b z.1 z.2 ∂(ρ.prod P)) =
      ∫ c, ∫ ω, f b c ω ∂P ∂ρ :=
    hf.prod_right_ae.mono fun _ hb => integral_prod _ hb
  refine ⟨hf.integral_prod_left.congr heq, ?_⟩
  unfold noisyMin
  rw [← hr.integral_comp' (f := r)]
  change (∫ z : (Fin n → ℝ) × (ℝ × Config 1), f z.1 z.2.1 z.2.2 ∂(ν.prod (ρ.prod P))) = _
  rw [integral_prod _ hf]
  exact integral_congr_ae heq

private theorem move_insert_noise_sum {n : ℕ} (i l : Fin (n + 1)) (c : ℝ)
    (b : Fin n → ℝ) :
    (∑ r ∈ Finset.Iio l, i.insertNth c b r) =
      (∑ r ∈ Finset.Iio l, i.insertNth (α := fun _ => ℝ) 0 b r) + if i < l then c else 0 := by
  classical
  have he : ∀ r : Fin (n + 1),
      i.insertNth (α := fun _ => ℝ) c b r = i.insertNth (α := fun _ => ℝ) 0 b r +
        if r = i then c else 0 := by
    rw [i.forall_iff_succAbove]
    constructor
    · simp [Fin.insertNth_apply_same]
    · intro j
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  conv_lhs => arg 2; ext r; rw [he r]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Iio]

private noncomputable def movePrices {j : ℕ} (z : Fin j → ℤ) (p : Fin j → ℝ)
    (w : ℤ) : ℝ :=
  ∑ l : Fin j, if z l = w then p l else 0

private theorem movePrices_apply {j : ℕ} {z : Fin j → ℤ} (hz : Function.Injective z)
    (p : Fin j → ℝ) (l : Fin j) : movePrices z p (z l) = p l := by
  classical
  simp [movePrices, hz.eq_iff]

/-- Finite group minima inherit integrability from the profile values. -/
theorem move_groupValue_integrable (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {L m : ℕ} {q : ℝ} (hG : ∀ y, Integrable (fun ω => (layeredProfile L m q ω y).toReal) P)
    {I : Finset ℤ} (hI : I.Nonempty) (f : ℤ → ℝ) (s : ℤ) :
    Integrable (groupValue L m q I f s) P := by
  let : Nonempty I := hI.to_subtype
  exact move_integrable_iInf fun y => (integrable_const (f y)).add (hG (y - s))

private theorem move_min_split {j : ℕ} [NeZero j] (i : Fin j) (hi : ∃ l, i < l)
    (L m d : ℕ) (q : ℝ) (y : Fin j → ℤ) (hy : StrictMono y)
    (p : Fin j → ℝ) (s : ℤ) (c : ℝ) (ω : Config 1) :
    let z := fun l => y l + (d : ℤ)
    let IA := ((Finset.univ : Finset (Fin j)).filter fun l => l ≤ i).image z
    let IB := ((Finset.univ : Finset (Fin j)).filter fun l => i < l).image y
    (⨅ l : Fin j, p l + (layeredProfile L m q ω (if l ≤ i then z l - s else y l)).toReal
        + (if i < l then c else 0)) =
      min (groupValue L m q IA (movePrices z p) s ω)
        (groupValue L m q IB (movePrices y p) 0 ω + c) := by
  dsimp only
  let z := fun l => y l + (d : ℤ)
  let IA := ((Finset.univ : Finset (Fin j)).filter fun l => l ≤ i).image z
  let IB := ((Finset.univ : Finset (Fin j)).filter fun l => i < l).image y
  let G := fun w => (layeredProfile L m q ω w).toReal
  let f := fun l => p l + G (if l ≤ i then z l - s else y l) + if i < l then c else 0
  let A := groupMin IA (movePrices z p) (fun w => G (w - s))
  let B := groupMin IB (movePrices y p) (fun w => G (w - 0))
  have hz : Function.Injective z := fun a b h => hy.injective (add_right_cancel h)
  have hmemA (l : Fin j) (hl : l ≤ i) : z l ∈ IA := Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  have hmemB (l : Fin j) (hl : i < l) : y l ∈ IB := Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  change (⨅ l, f l) = min A (B + c)
  refine le_antisymm ?_ (le_ciInf fun l => ?_)
  · obtain ⟨a, ha, hea⟩ := exists_eq_groupMin ⟨z i, hmemA i le_rfl⟩
      (movePrices z p) (fun w => G (w - s))
    obtain ⟨b, hb⟩ := hi
    obtain ⟨w, hw, hew⟩ := exists_eq_groupMin ⟨y b, hmemB b hb⟩ (movePrices y p) G
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    have hl' := (Finset.mem_filter.mp hl).2
    have hr' := (Finset.mem_filter.mp hr).2
    have hfa : f l = A := by
      simp only [f, A, ite_eq_left hl', ite_eq_right (not_lt.mpr hl'), add_zero, hea,
      movePrices_apply hz]
    have hfb : f r = B + c := by
      simp only [f, B, sub_zero, ite_eq_right (not_le.mpr hr'), ite_eq_left hr', hew,
      movePrices_apply hy.injective]
    exact le_min ((ciInf_le (Finite.bddBelow_range f) l).trans_eq hfa)
      ((ciInf_le (Finite.bddBelow_range f) r).trans_eq hfb)
  · by_cases hl : l ≤ i
    · have h := groupMin_le (movePrices z p) (fun w => G (w - s)) (hmemA l hl)
      exact (min_le_left _ _).trans (by
        simpa only [f, ite_eq_left hl, ite_eq_right (not_lt.mpr hl), add_zero, movePrices_apply hz]
        using h)
    · have hl' := lt_of_not_ge hl
      have h := groupMin_le (movePrices y p) (fun w => G (w - 0)) (hmemB l hl')
      exact (min_le_right _ _).trans (by
        simpa only [f, B, sub_zero, ite_eq_right hl, ite_eq_left hl', movePrices_apply hy.injective]
        using add_le_add_left h c)

/-- The expected lagged minimum is integrable against any centered Gaussian. -/
theorem move_minLag_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {UA UB : Ω → ℝ} (hA : Integrable UA P) (hB : Integrable UB P)
    (v : ℝ≥0) : Integrable (minLagMean P UA UB) (gaussianReal 0 v) := by
  have hi : Integrable (fun z : ℝ × Ω => min (UA z.2) (UB z.2 + z.1))
      ((gaussianReal 0 v).prod P) :=
    (hA.comp_snd _).inf ((hB.comp_snd _).add ((move_gaussian_integrable v).comp_fst _))
  exact hi.integral_prod_left

/-- A uniform conditional bound on the lagged group minima bounds the noisy minimum. -/
theorem noisyMin_move_of_conditioned_bound (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {L m : ℕ} {q : ℝ} (G : Config 1 → ℤ → ℝ)
    (hG : ∀ y, Integrable (G · y) P)
    {n : ℕ} (y : Fin (n + 1) → ℤ) (hy : StrictMono y)
    (i : Fin (n + 1)) (hi : ∃ l, i < l) (d : ℕ) (u : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → ℝ≥0) (τ : ℝ≥0)
    (hprofile : G = fun ω w => (layeredProfile L m q ω w).toReal)
    (E : ℝ)
    (hcond :
      let z := fun l => y l + (d : ℤ)
      let IA := ((Finset.univ : Finset (Fin (n + 1))).filter fun l => l ≤ i).image z
      let IB := ((Finset.univ : Finset (Fin (n + 1))).filter fun l => i < l).image y
      ∀ fA fB : ℤ → ℝ,
      |(∫ c, minLagMean P (groupValue L m q IA fA 0)
          (groupValue L m q IB fB 0) c ∂gaussianReal 0 (v i + τ)) -
        (∫ c, minLagMean P (groupValue L m q IA fA d)
          (groupValue L m q IB fB 0) c ∂gaussianReal 0 (v i))| ≤ E) :
    |noisyMin P G (fun l => if l ≤ i then y l + d else y l) u
        (fun l => if l = i then v l + τ else v l) - noisyMin P G y u v| ≤ E := by
  let y' := fun l => if l ≤ i then y l + (d : ℤ) else y l
  let v' := fun l => if l = i then v l + τ else v l
  let ν := Measure.pi fun r : Fin n => gaussianReal 0 (v (i.succAbove r))
  let f (z : Fin (n + 1) → ℤ) (b : Fin n → ℝ) (c : ℝ) (ω : Config 1) :=
    ⨅ l : Fin (n + 1), u l + ∑ r ∈ Finset.Iio l, i.insertNth c b r + G ω (z l) - G ω 0
  have hν : (Measure.pi fun r : Fin n => gaussianReal 0 (v' (i.succAbove r))) = ν := by
    simp [ν, v', Fin.succAbove_ne]
  have hvi : v' i = v i + τ := by simp [v']
  obtain ⟨hOld, hold⟩ := move_condition P G hG y u v i
  obtain ⟨hNew, hnew⟩ := move_condition P G hG y' u v' i
  dsimp only at hNew hnew
  rw [hν, hvi] at hNew hnew
  change |noisyMin P G y' u v' - noisyMin P G y u v| ≤ E
  rw [hnew, hold, ← integral_sub hNew hOld, ← Real.norm_eq_abs]
  have hpoint (b : Fin n → ℝ) :
      |(∫ c, ∫ ω, f y' b c ω ∂P ∂gaussianReal 0 (v i + τ)) -
        (∫ c, ∫ ω, f y b c ω ∂P ∂gaussianReal 0 (v i))| ≤ E := by
    let z := fun l => y l + (d : ℤ)
    let IA := ((Finset.univ : Finset (Fin (n + 1))).filter fun l => l ≤ i).image z
    let IB := ((Finset.univ : Finset (Fin (n + 1))).filter fun l => i < l).image y
    let p : Fin (n + 1) → ℝ := fun l =>
      u l + ∑ r ∈ Finset.Iio l, i.insertNth (α := fun _ => ℝ) 0 b r
    let A := fun s => groupValue L m q IA (movePrices z p) s
    let B := groupValue L m q IB (movePrices y p) 0
    have hsplit (s : ℤ) (c : ℝ) (ω : Config 1) :
        f (fun l => if l ≤ i then z l - s else y l) b c ω =
          min (A s ω) (B ω + c) - G ω 0 := by
      have h := move_min_split i hi L m d q y hy p s c ω
      dsimp only at h
      rw [← h]
      let e : ℝ ≃o ℝ := OrderIso.addRight (-G ω 0)
      rw [sub_eq_add_neg]
      change _ = e (⨅ l, _)
      rw [e.map_ciInf (Finite.bddBelow_range _)]
      unfold f
      congr 1
      funext l
      rw [show (∑ r ∈ Finset.Iio l, i.insertNth c b r) = _ from move_insert_noise_sum i l c b]
      simp only [e, OrderIso.addRight_apply, p, sub_eq_add_neg]
      rw [hprofile]
      ring
    have hmean (s : ℤ) (w : ℝ≥0) :
        (∫ c, ∫ ω, f (fun l => if l ≤ i then z l - s else y l) b c ω ∂P ∂gaussianReal 0 w) =
        (∫ c, minLagMean P (A s) B c ∂gaussianReal 0 w) - ∫ ω, G ω 0 ∂P := by
      have hIA : IA.Nonempty := ⟨z i, Finset.mem_image.mpr
        ⟨i, by simp, rfl⟩⟩
      obtain ⟨r, hr⟩ := hi
      have hIB : IB.Nonempty := ⟨y r, Finset.mem_image.mpr
        ⟨r, by simp [hr], rfl⟩⟩
      have hGp (w : ℤ) : Integrable (fun ω => (layeredProfile L m q ω w).toReal) P := by
        simpa only [hprofile] using hG w
      have hA := move_groupValue_integrable P hGp hIA (movePrices z p) s
      have hB := move_groupValue_integrable P hGp hIB (movePrices y p) 0
      have he (c : ℝ) : (∫ ω, f (fun l => if l ≤ i then z l - s else y l) b c ω ∂P) =
          minLagMean P (A s) B c - ∫ ω, G ω 0 ∂P := by
        simp_rw [hsplit]
        exact integral_sub (hA.inf (hB.add (integrable_const c))) (hG 0)
      simp_rw [he]
      rw [integral_sub (move_minLag_integrable hA hB w) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    have hy' : (fun l => if l ≤ i then z l - 0 else y l) = y' := by simp [z, y']
    have hy₀ : (fun l => if l ≤ i then z l - (d : ℤ) else y l) = y := by simp [z]
    have hnew' := hmean 0 (v i + τ)
    have hold' := hmean (d : ℤ) (v i)
    rw [hy'] at hnew'
    rw [hy₀] at hold'
    rw [hnew', hold', sub_sub_sub_cancel_right]
    exact hcond (movePrices z p) (movePrices y p)
  calc
    ‖∫ b, (∫ c, ∫ ω, f y' b c ω ∂P ∂gaussianReal 0 (v i + τ)) -
        ∫ c, ∫ ω, f y b c ω ∂P ∂gaussianReal 0 (v i) ∂ν‖ ≤ ∫ _b, E ∂ν :=
      norm_integral_le_of_norm_le (integrable_const E)
        (ae_of_all _ fun b => by simpa only [Real.norm_eq_abs] using hpoint b)
    _ = E := by simp


end FPPCurvature

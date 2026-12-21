/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalFutureEndpoint
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanTwoSidedWorkload
import Mathlib.Tactic

/-! # Pitman near chamber inversion -/

@[expose] public section

open Set Filter
open scoped NNReal

namespace PathLaws.DL

/-- Auxiliary compact estimate from the §5.3 root formulas: a running gap
minimum changes by at most twice the uniform coordinate error. -/
theorem runningGapMinimum_compact_bound (f g f' g' : NonnegativePath) (t : ℝ≥0)
    (δ : ℝ) (hf : ∀ u ≤ t, |f u - f' u| ≤ δ) (hg : ∀ u ≤ t, |g u - g' u| ≤ δ) :
    |runningGapMinimum f g t - runningGapMinimum f' g' t| ≤ 2 * δ := by
  -- Evaluate each minimum at a minimizer of the other gap.
  obtain ⟨u, hu, hmin, _⟩ := runningGapMinimum_attained f g t
  obtain ⟨v, hv, hmin', _⟩ := runningGapMinimum_attained f' g' t
  have ha := runningGapMinimum_le f g t v hv.2
  have hb := runningGapMinimum_le f' g' t u hu.2
  have hfu := abs_le.mp (hf u hu.2)
  have hgu := abs_le.mp (hg u hu.2)
  have hfv := abs_le.mp (hf v hv.2)
  have hgv := abs_le.mp (hg v hv.2)
  apply abs_le.mpr
  exact ⟨by linarith, by linarith⟩

/-- Auxiliary compact estimate from the §5.3 root formulas: each Q root is
uniformly Lipschitz on compact prefixes. -/
theorem futureWordQ_compact_bound {n : ℕ} (p q : Fin n)
    (f g : Fin n → NonnegativePath) (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i t, t ≤ T → |f i t - g i t| ≤ δ) :
    ∀ i t, t ≤ T → |futureWordQ p q f i t - futureWordQ p q g i t| ≤ 3 * δ := by
  intro i t ht
  -- The gap minimum has twice the coordinate error, and the root has size at most one.
  have hm := abs_le.mp (runningGapMinimum_compact_bound (f q) (f p) (g q) (g p) t δ
    (fun u hu => h q u (hu.trans ht)) (fun u hu => h p u (hu.trans ht)))
  have hs := abs_le.mp (h ((Equiv.swap p q) i) t ht)
  simp only [futureWordQ, ContinuousMap.coe_mk]
  unfold futureWordRoot
  apply abs_le.mpr
  constructor <;> split_ifs <;> simp_all <;> linarith

/-- Auxiliary compact estimate from the §5.3 root formulas: an adjacent Pitman
step is compactly Lipschitz. -/
theorem pitmanStep_compact_bound {n : ℕ} (j : ℕ) (f g : Fin n → NonnegativePath)
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i t, t ≤ T → |f i t - g i t| ≤ δ) :
    ∀ i t, t ≤ T → |pitmanStep j f i t - pitmanStep j g i t| ≤ 4 * δ := by
  -- Bound the two updated coordinates using their gap and initial values.
  intro i t ht
  by_cases hj : j + 1 < n
  · let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j + 1, hj⟩
    change |pitmanStep j f i t - pitmanStep j g i t| ≤ 4 * δ
    simp only [pitmanStep, dite_eq_left hj]
    change |adjacentPitmanUpdate a hj f i t - adjacentPitmanUpdate a hj g i t| ≤ 4 * δ
    have hm := abs_le.mp (runningGapMinimum_compact_bound (f a) (f b) (g a) (g b) t δ
      (fun u hu => h a u (hu.trans ht)) (fun u hu => h b u (hu.trans ht)))
    by_cases hia : i = a
    · subst i
      rw [adjacentPitmanUpdate_first, adjacentPitmanUpdate_first]
      change |(f a t - f b 0 - runningGapMinimum (f a) (f b) t) -
        (g a t - g b 0 - runningGapMinimum (g a) (g b) t)| ≤ 4 * δ
      have h1 := abs_le.mp (h a t ht)
      have h2 := abs_le.mp (h b 0 zero_le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · by_cases hib : i = b
      · subst i
        rw [adjacentPitmanUpdate_second, adjacentPitmanUpdate_second]
        change |(f b t - f a 0 + runningGapMinimum (f a) (f b) t) -
          (g b t - g a 0 + runningGapMinimum (g a) (g b) t)| ≤ 4 * δ
        have h1 := abs_le.mp (h b t ht)
        have h2 := abs_le.mp (h a 0 zero_le)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [adjacentPitmanUpdate_other a i hj f hia hib, adjacentPitmanUpdate_other a i hj g hia
        hib]
        exact (h i t ht).trans (by linarith)
  · simp only [pitmanStep, dite_eq_right hj]
    exact (h i t ht).trans (by linarith)

/-- Auxiliary compact estimate from the §5.3 root formulas iterated along a
finite word. -/
theorem pitmanWordAction_compact_bound {n : ℕ} (w : List ℕ) (f g : Fin n → NonnegativePath)
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i t, t ≤ T → |f i t - g i t| ≤ δ) :
    ∀ i t, t ≤ T → |pitmanWordAction w f i t - pitmanWordAction w g i t| ≤ (4 : ℝ)^w.length * δ
      := by
  -- Iterate the compact bound for one adjacent step.
  induction w generalizing f g δ with
  | nil => simpa [pitmanWordAction] using h
  | cons j w ih =>
    simp only [pitmanWordAction, List.foldl_cons, List.length_cons]
    have hs := pitmanStep_compact_bound j f g T hδ h
    have := ih (pitmanStep j f) (pitmanStep j g) (show 0 ≤ 4 * δ by positivity) hs
    simpa only [pitmanWordAction, pow_succ, mul_assoc] using this


/-- Auxiliary quantitative bound from the §5.3 root formulas for a finite
word acting on a near-chamber path. -/
theorem pitmanWordAction_gap_bound {n : ℕ} (w : List ℕ) (f : Fin n → NonnegativePath)
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (hzero : ∀ i, f i 0 = 0)
    (hnear : ∀ i j : Fin n, i ≤ j → ∀ t ≤ T, f j t ≤ f i t + δ) :
    ∀ i t, t ≤ T → |pitmanWordAction w f i t - f i t| ≤ ((4 : ℝ)^w.length + 1) * δ := by
  classical
  -- Use the descending envelope as a fixed point near the input.
  let hI (i : Fin n) : (Finset.Ici i).Nonempty := ⟨i, Finset.mem_Ici.mpr le_rfl⟩
  let g : Fin n → NonnegativePath := fun i =>
    ⟨fun t => (Finset.Ici i).sup' (hI i) (fun j => f j t),
      Continuous.finset_sup'_apply (hI i) (fun j _ => (f j).continuous)⟩
  have hgzero (i : Fin n) : g i 0 = 0 := by
    change (Finset.Ici i).sup' (hI i) (fun j => f j 0) = 0
    simp [hzero]
  have horder (i j : Fin n) (hij : i ≤ j) (t : ℝ≥0) : g j t ≤ g i t := by
    apply Finset.sup'_le (hI j)
    intro k hk
    exact Finset.le_sup' (fun k => f k t)
      (Finset.mem_Ici.mpr (hij.trans (Finset.mem_Ici.mp hk)))
  have hclose (i : Fin n) (t : ℝ≥0) (ht : t ≤ T) : |f i t - g i t| ≤ δ := by
    have hl : f i t ≤ g i t :=
      Finset.le_sup' (fun j => f j t) (Finset.mem_Ici.mpr le_rfl)
    have hu : g i t ≤ f i t + δ := by
      apply Finset.sup'_le (hI i)
      intro k hk
      exact hnear i k (Finset.mem_Ici.mp hk) t ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- The ordered envelope is fixed by every adjacent step.
  have hstep (j : ℕ) : pitmanStep j g = g := by
    by_cases h : j + 1 < n
    · simp only [pitmanStep, dite_eq_left h]
      apply adjacentPitmanUpdate_fixed _ h g hgzero
      exact horder ⟨j, by omega⟩ ⟨j + 1, h⟩ (show j ≤ j + 1 by omega)
    · simp [pitmanStep, h]
  have hfix : pitmanWordAction w g = g := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      change pitmanWordAction w (pitmanStep j g) = _
      rw [hstep, ih]
  -- Transfer the word bound through the envelope.
  intro i t ht
  have h := pitmanWordAction_compact_bound w f g T hδ hclose i t ht
  rw [hfix] at h
  calc
    _ = |(pitmanWordAction w f i t - g i t) + (g i t - f i t)| := by
      congr 1
      ring
    _ ≤ (4 : ℝ)^w.length * δ + δ := by
      have hgf : |g i t - f i t| ≤ δ := by simpa only [abs_sub_comm] using hclose i t ht
      exact (abs_add_le _ _).trans (add_le_add h hgf)
    _ = _ := by ring


/-- Auxiliary sum of the successive finite future-root centering shifts,
using the endpoint identity (5.4). -/
noncomputable def futureWordTotalShift {n : ℕ} (T : ℝ≥0)
    (σ : Equiv.Perm (Fin n)) : List ℕ → (Fin n → NonnegativePath) → ℝ
  | [], _ => 0
  | i :: w, f => if hi : i + 1 < n then
      let τ := (futureWordFinSwap n i).trans σ
      let g := futureWordDAction T τ w f
      futureWordTotalShift T τ w f -
        runningGapMinimum (g (σ ⟨i, by omega⟩)) (g (σ ⟨i + 1, hi⟩)) T
    else futureWordTotalShift T σ w f

/-- Auxiliary decreasing coordinate weights used with Lemma 5.2 to bound
positive root shifts. -/
def rootCoordinateWeight {n : ℕ} (i : Fin n) : ℝ := n - i.val

private theorem rootCoordinateWeight_nonneg {n : ℕ} (i : Fin n) :
    0 ≤ rootCoordinateWeight i :=
  sub_nonneg.mpr (by exact_mod_cast i.isLt.le)

private theorem rootCoordinateWeight_sum {n : ℕ} (p q : Fin n) :
    (∑ i : Fin n, rootCoordinateWeight i * futureWordRoot p q i) =
      (q.val : ℝ) - p.val := by
  -- Only the two coordinates in the root survive the sum.
  classical
  unfold futureWordRoot
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold rootCoordinateWeight
  ring

private theorem futureWordTotalShift_le_weightedOffset {n : ℕ} (T : ℝ≥0)
    (σ : Equiv.Perm (Fin n)) (w : List ℕ) (f : Fin n → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0)
    (hpos : ∀ u v i, w = u ++ i :: v → ∃ hi : i + 1 < n,
      σ (futureWordFinSwaps n u ⟨i, by omega⟩) < σ (futureWordFinSwaps n u ⟨i + 1, hi⟩)) :
    futureWordTotalShift T σ w f ≤
      ∑ j, rootCoordinateWeight j * futureWordTerminalOffset T σ w f j := by
  -- Each positive root contributes at least its shift to the weighted offset.
  induction w generalizing σ with
  | nil => simp [futureWordTotalShift, futureWordTerminalOffset]
  | cons i w ih =>
    obtain ⟨hi, hroot⟩ := hpos [] w i rfl
    simp only [futureWordFinSwaps, Equiv.refl_apply] at hroot
    let τ := (futureWordFinSwap n i).trans σ
    let p := σ ⟨i, by omega⟩
    let q := σ ⟨i + 1, hi⟩
    let g := futureWordDAction T τ w f
    let a := -runningGapMinimum (g p) (g q) T
    have htail : ∀ u v i', w = u ++ i' :: v → ∃ hi' : i' + 1 < n,
        τ (futureWordFinSwaps n u ⟨i', by omega⟩) <
          τ (futureWordFinSwaps n u ⟨i' + 1, hi'⟩) := by
      intro u v j hw
      obtain ⟨hj, h⟩ := hpos (i :: u) v j (by simp [hw])
      exact ⟨hj, h⟩
    have ha : 0 ≤ a := (futureWordD_terminal T g p q
      (futureWordDAction_zero T τ w f hzero)).2
    have hpq : (1 : ℝ) ≤ (q.val : ℝ) - p.val := by
      have hnat : p.val + 1 ≤ q.val := hroot
      have hreal : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast hnat
      linarith
    have ha' : a ≤ a * (∑ j : Fin n, rootCoordinateWeight j * futureWordRoot p q j) := by
      rw [rootCoordinateWeight_sum]
      exact le_trans (by rw [mul_one]) (mul_le_mul_of_nonneg_left hpq ha)
    simp only [futureWordTotalShift, futureWordTerminalOffset, dite_eq_left hi]
    change futureWordTotalShift T τ w f + a ≤
      ∑ j, rootCoordinateWeight j * (futureWordTerminalOffset T τ w f j + a * futureWordRoot p q j)
    simp only [mul_add, Finset.sum_add_distrib, ← mul_left_comm (a := a), ← Finset.mul_sum]
    exact add_le_add (ih τ htail) ha'

/-- An auxiliary near-chamber shift-sum estimate derived from the terminal
displacement identity in BBO Lemma 5.2 and the §5.3 root formulas. -/
theorem canonicalFutureWordTotalShift_le_near_chamber (n : ℕ) (T : ℝ≥0)
    (f : Fin (n + 1) → NonnegativePath) (hzero : ∀ i, f i 0 = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnear : ∀ i j : Fin (n + 1), i ≤ j → ∀ t ≤ T, f j t ≤ f i t + δ) :
    futureWordTotalShift T (Equiv.refl _) (pitmanCanonicalWord (n + 1)).reverse f ≤
      (∑ j : Fin (n + 1), rootCoordinateWeight j) *
        (((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1) * δ) := by
  -- Positivity of transported roots controls the total shift by the terminal offset.
  have hpos : ∀ u v i, (pitmanCanonicalWord (n + 1)).reverse = u ++ i :: v →
      ∃ hi : i + 1 < n + 1,
        (Equiv.refl (Fin (n + 1))) (futureWordFinSwaps (n + 1) u ⟨i, by omega⟩) <
        (Equiv.refl (Fin (n + 1))) (futureWordFinSwaps (n + 1) u ⟨i + 1, hi⟩) :=
    futureWordFinSwaps_canonical_positive (n + 1)
  apply (futureWordTotalShift_le_weightedOffset T (Equiv.refl _) _ f hzero hpos).trans
  -- The endpoint identity transfers the near-chamber word bound to each offset.
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (rootCoordinateWeight_nonneg i)
  have he := pitmanCanonicalAction_future_terminal_offset n T f hzero i
  have h := pitmanWordAction_gap_bound (pitmanCanonicalWord (n + 1)) f T hδ hzero hnear i T le_rfl
  change |pitmanCanonicalAction f i T - f i T| ≤ _ at h
  exact le_trans (by rw [he, add_sub_cancel_left]; exact le_abs_self _) h


/-- Auxiliary construction: extend a finite gap linearly beyond both ends of
its horizon, as used with Lemma 5.5. -/
noncomputable def pitmanLinearTailExtension (f : NonnegativePath) (T : ℝ≥0) : C(ℝ, ℝ) :=
  ⟨fun s => f (min s.toNNReal T) + min s 0 + max (s - (T : ℝ)) 0, by fun_prop⟩

private theorem pitmanLinearTailExtension_on (f : NonnegativePath) {T t : ℝ≥0} (ht : t ≤ T) :
    pitmanLinearTailExtension f T (t : ℝ) = f t := by
  -- The linear corrections vanish inside the horizon.
  change f (min ((t : ℝ).toNNReal) T) + min (t : ℝ) 0 + max ((t : ℝ) - (T : ℝ)) 0 = _
  have ht' : (t : ℝ) ≤ (T : ℝ) := ht
  simp [min_eq_left ht, max_eq_right (sub_nonpos.mpr ht')]

private theorem pitmanLinearTailExtension_left (f : NonnegativePath) (T : ℝ≥0)
    (hf : f 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    pitmanLinearTailExtension f T t = t := by
  -- On the negative half-line the extension is the identity.
  change f (min t.toNNReal T) + min t 0 + max (t - (T : ℝ)) 0 = _
  rw [Real.toNNReal_of_nonpos ht, min_eq_left (show (0 : ℝ≥0) ≤ T from zero_le), hf, min_eq_left ht,
    max_eq_right (sub_nonpos.mpr (ht.trans T.coe_nonneg)), zero_add, add_zero]

private theorem pitmanLinearTailExtension_right (f : NonnegativePath) (T : ℝ≥0)
    {t : ℝ} (ht : (T : ℝ) ≤ t) :
    pitmanLinearTailExtension f T t = f T + (t - (T : ℝ)) := by
  -- On the positive tail the extension has slope one.
  change f (min t.toNNReal T) + min t 0 + max (t - (T : ℝ)) 0 = _
  have hT : T ≤ t.toNNReal := by
    exact_mod_cast (show (T : ℝ) ≤ (t.toNNReal : ℝ) by
      rw [Real.coe_toNNReal t (T.coe_nonneg.trans ht)]; exact ht)
  simp [min_eq_right hT, min_eq_right (T.coe_nonneg.trans ht), max_eq_left (sub_nonneg.mpr ht)]

private theorem pitmanLinearTailExtension_tails (f : NonnegativePath) (T : ℝ≥0) (h0 : f 0 = 0) :
    Tendsto (pitmanLinearTailExtension f T) atBot atBot ∧
    Tendsto (pitmanLinearTailExtension f T) atTop atTop := by
  -- Use the explicit linear formulas at both ends.
  constructor
  · apply tendsto_id.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (pitmanLinearTailExtension_left f T h0 ht).symm
  · have h : Tendsto (fun t : ℝ => (f T - (T : ℝ)) + t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    apply h.congr'
    filter_upwards [eventually_ge_atTop (T : ℝ)] with t ht
    rw [pitmanLinearTailExtension_right f T ht]
    ring

private theorem pitmanLinearTailExtension_futureInf (f : NonnegativePath) {T t : ℝ≥0}
    (ht : t ≤ T) :
    sInf (pitmanLinearTailExtension f T '' Ici (t : ℝ)) = sInf (f '' Icc t T) := by
  -- A compact minimizer remains minimal after extending the right tail.
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc : IsCompact (Icc t T)).exists_isMinOn
    ⟨t, le_rfl, ht⟩ f.continuous.continuousOn
  have hlower (s : ℝ) (hs : (t : ℝ) ≤ s) : f u ≤ pitmanLinearTailExtension f T s := by
    by_cases hb : s ≤ (T : ℝ)
    · have hs0 : 0 ≤ s := t.coe_nonneg.trans hs
      have hcast : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0
      have hmem : s.toNNReal ∈ Icc t T := by
        constructor
        · exact_mod_cast (hcast.symm ▸ hs)
        · exact_mod_cast (hcast.symm ▸ hb)
      rw [← hcast, pitmanLinearTailExtension_on f hmem.2]
      exact hmin hmem
    · have hT := le_of_not_ge hb
      rw [pitmanLinearTailExtension_right f T hT]
      exact (hmin ⟨ht, le_rfl⟩).trans (le_add_of_nonneg_right (sub_nonneg.mpr hT))
  have hsInf : sInf (f '' Icc t T) = f u :=
    le_antisymm (csInf_le (isCompact_Icc.bddBelow_image f.continuous.continuousOn)
      ⟨u, hu, rfl⟩)
      (le_csInf ⟨_, ⟨u, hu, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv))
  have hmem : f u ∈ pitmanLinearTailExtension f T '' Ici (t : ℝ) :=
    ⟨(u : ℝ), hu.1, pitmanLinearTailExtension_on f hu.2⟩
  rw [hsInf]
  exact le_antisymm (csInf_le ⟨f u, by rintro _ ⟨s, hs, rfl⟩; exact hlower s hs⟩ hmem)
    (le_csInf ⟨_, hmem⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hlower s hs))

private theorem pitman_inversion_offset (f : C(ℝ, ℝ)) (hneg : Tendsto f atBot atBot)
    (hpos : Tendsto f atTop atTop) (hzero : f 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let m := fun s => sInf (f '' Ici s)
    let g := fun s => 2 * m s - f s - 2 * m 0
    let A := sSup (g '' Icc 0 t)
    0 ≤ -g t + 2 * A - f t ∧ -g t + 2 * A - f t ≤ -2 * m 0 := by
  -- BBO Lemma 5.5 identifies the past supremum of the reflected gap.
  intro m g A
  have hsup (s : ℝ) : sSup (g '' Iic s) = m s - 2 * m 0 := by
    have h := pitman_two_sided_workload f hneg hpos s
    change sSup (g '' Iic s) - (2 * m s - f s - 2 * m 0) = f s - m s at h
    linarith
  have hbounded (s : ℝ) : BddAbove (g '' Iic s) := by
    change BddAbove ((fun u => 2 * sInf (f '' Ici u) - f u -
      2 * sInf (f '' Ici 0)) '' Iic s)
    exact pitman_reflected_past_bddAbove f hpos s
  have hsub : Icc 0 t ⊆ Iic t := fun _ h => h.2
  have hAbound := (hbounded t).mono (Set.image_mono hsub)
  have hg0 : g 0 = 0 := by
    change 2 * m 0 - f 0 - 2 * m 0 = 0
    rw [hzero]
    ring
  have hA0 : 0 ≤ A := by
    rw [← hg0]
    exact le_csSup hAbound ⟨0, ⟨le_rfl, ht⟩, rfl⟩
  have hAupper : A ≤ m t - 2 * m 0 := by
    rw [← hsup]
    apply csSup_le (show (g '' Icc 0 t).Nonempty from ⟨g 0, 0, ⟨le_rfl, ht⟩, rfl⟩)
    exact fun _ h => le_csSup (hbounded t) (Set.image_mono hsub h)
  -- Split the past supremum at zero to compare it with the compact supremum.
  have hAlower : m t - 2 * m 0 ≤ A - m 0 := by
    have hm0 : m 0 ≤ 0 := by
      have h : m 0 ≤ f 0 := csInf_le (pitman_future_ray_bddBelow f hpos 0)
        (mem_image_of_mem f (Set.mem_Ici.mpr (le_refl (0 : ℝ))))
      exact h.trans_eq hzero
    rw [← hsup]
    apply csSup_le (show (g '' Iic t).Nonempty from ⟨g t, t, Set.mem_Iic.mpr (le_refl t), rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    by_cases hu0 : u ≤ 0
    · have hgu := le_csSup (hbounded 0) (show g u ∈ g '' Iic 0 from ⟨u, hu0, rfl⟩)
      rw [hsup] at hgu
      linarith
    · have hgu := le_csSup hAbound (show g u ∈ g '' Icc 0 t from
        ⟨u, ⟨le_of_not_ge hu0, hu⟩, rfl⟩)
      linarith
  change 0 ≤ -(2 * m t - f t - 2 * m 0) + 2 * A - f t ∧
    -(2 * m t - f t - 2 * m 0) + 2 * A - f t ≤ -2 * m 0
  exact ⟨by linarith, by linarith⟩


/-- The finite D root formula identifies the gap with the reflected future
infimum of its linear-tail extension, preparing the use of BBO Lemma 5.5. -/
theorem futureWordD_gap_linearTail {n : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (f : Fin n → NonnegativePath) (p q : Fin n) (hpq : p ≠ q)
    (hzero : ∀ j, f j 0 = 0) :
    let F : NonnegativePath := f p - f q
    let E := pitmanLinearTailExtension F T
    futureWordD T p q f p t - futureWordD T p q f q t =
      2 * sInf (E '' Ici (t : ℝ)) - E (t : ℝ) - 2 * sInf (E '' Ici 0) := by
  intro F E
  -- The linear extension preserves each future infimum through the horizon.
  have he := pitmanLinearTailExtension_on F ht
  have hm := pitmanLinearTailExtension_futureInf F ht
  have hm0 := pitmanLinearTailExtension_futureInf F (show (0 : ℝ≥0) ≤ T from zero_le)
  -- Subtract the two coordinate formulas for the same transported root.
  rw [futureWordD_futureInf T t ht f p q p hzero,
    futureWordD_futureInf T t ht f p q q hzero]
  simp only [futureWordRoot, ↓reduceIte, hpq, Ne.symm hpq,
    sub_zero, zero_sub, Equiv.swap_apply_left, Equiv.swap_apply_right]
  norm_num only [NNReal.coe_zero] at hm0
  rw [hm, hm0, he]
  dsimp [F] at *
  have hfun : (⇑(f p) - ⇑(f q)) = (fun a => f p a - f q a) := by funext a; rfl
  rw [hfun]
  ring

/-- Auxiliary compact estimate from the §5.3 root formulas and Lemma 5.5:
Q after a finite D root differs from its input by at most its centering shift. -/
theorem futureWordQ_futureWordD_compact_bound {n : ℕ} (T : ℝ≥0)
    (f : Fin n → NonnegativePath) (p q : Fin n) (hpq : p ≠ q)
    (hzero : ∀ j, f j 0 = 0) (j : Fin n) (t : ℝ≥0) (ht : t ≤ T) :
    |futureWordQ p q (futureWordD T p q f) j t - f j t| ≤
      -runningGapMinimum (f p) (f q) T := by
  let F : NonnegativePath := f p - f q
  let E := pitmanLinearTailExtension F T
  let m : ℝ → ℝ := fun s => sInf (E '' Ici s)
  let G : ℝ → ℝ := fun s => 2 * m s - E s - 2 * m 0
  let d := futureWordD T p q f
  have hF0 : F 0 = 0 := by simp [F, hzero]
  have htends := pitmanLinearTailExtension_tails F T hF0
  -- The extension is zero at time zero and agrees with the finite D gap after reflection.
  have hE0 : E 0 = 0 := by
    simpa using (pitmanLinearTailExtension_left F T hF0 (show (0 : ℝ) ≤ 0 from le_rfl))
  have hgap (s : ℝ≥0) (hs : s ≤ t) : d p s - d q s = G s := by
    exact futureWordD_gap_linearTail T s (hs.trans ht) f p q hpq hzero
  -- The two descriptions of the running supremum have the same image.
  have himage : (fun s : ℝ≥0 => d p s - d q s) '' Icc 0 t =
      G '' Icc 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, ⟨s.coe_nonneg, hs.2⟩, (hgap s hs.2).symm⟩
    · rintro ⟨s, hs, rfl⟩
      let u : ℝ≥0 := ⟨s, hs.1⟩
      have hu : u ≤ t := hs.2
      exact ⟨u, ⟨zero_le, hu⟩, (hgap u hu)⟩
  have hs := pitman_inversion_offset E htends.1 htends.2 hE0 t t.coe_nonneg
  change 0 ≤ -G t + 2 * sSup (G '' Icc 0 (t : ℝ)) - E t ∧
    -G t + 2 * sSup (G '' Icc 0 (t : ℝ)) - E t ≤ -2 * m 0 at hs
  have hcoef : 0 ≤ sSup (G '' Icc 0 (t : ℝ)) - m t + m 0 ∧
      sSup (G '' Icc 0 (t : ℝ)) - m t + m 0 ≤ -m 0 := by
    dsimp [G] at hs
    constructor <;> linarith [hs.1, hs.2]
  -- The initial future infimum is the negative finite centering shift.
  have hm0 : m 0 = runningGapMinimum (f p) (f q) T := by
    have hm := pitmanLinearTailExtension_futureInf F (show (0 : ℝ≥0) ≤ T from zero_le)
    norm_num only [NNReal.coe_zero] at hm
    change sInf (E '' Ici 0) = _
    rw [hm]
    obtain ⟨u, hu, hval, hmin⟩ := runningGapMinimum_attained (f p) (f q) T
    apply le_antisymm
    · rw [hval]
      exact csInf_le (isCompact_Icc.bddBelow_image F.continuous.continuousOn) ⟨u, hu, rfl⟩
    · rw [hval]
      apply le_csInf (show (F '' Icc 0 T).Nonempty from ⟨F u, u, hu, rfl⟩)
      rintro _ ⟨v, hv, rfl⟩
      exact hmin v hv
  have hform := futureWordD_futureInf T t ht f p q ((Equiv.swap p q) j) hzero
  have hmin := pitmanLinearTailExtension_futureInf F ht
  have h0 := pitmanLinearTailExtension_futureInf F (show (0 : ℝ≥0) ≤ T from zero_le)
  norm_num only [NNReal.coe_zero] at h0
  have hFfun : (⇑F) = (fun s => f p s - f q s) := by funext s; rfl
  rw [hFfun] at hmin h0
  rw [← hmin, ← h0] at hform
  rw [futureWordQ_apply, himage, hform]
  simp only [Equiv.swap_apply_self]
  -- Swapping negates the root, leaving the bounded scalar coefficient.
  have hroot : futureWordRoot p q ((Equiv.swap p q) j) = -futureWordRoot p q j := by
    by_cases hjp : j = p
    · subst j
      simp [futureWordRoot, hpq, Ne.symm hpq]
    · by_cases hjq : j = q
      · subst j
        simp [futureWordRoot, hpq, Ne.symm hpq]
      · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]
        simp [futureWordRoot, hjp, hjq]
  rw [hroot]
  change |f j t + (-futureWordRoot p q j) * (m t - m 0) +
    futureWordRoot p q j * sSup (G '' Icc 0 (t : ℝ)) - f j t| ≤ _
  rw [← hm0]
  unfold futureWordRoot
  apply abs_le.mpr
  constructor <;> split_ifs <;> simp_all <;> linarith

/-- Auxiliary inverse-order Q recursion following the inverse-order step in
Lemma 5.3. -/
noncomputable def futureWordReverseQAction {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List ℕ → (Fin n → NonnegativePath) → Fin n → NonnegativePath
  | [], f => f
  | i :: w, f => if hi : i + 1 < n then
      futureWordReverseQAction ((futureWordFinSwap n i).trans σ) w
        (futureWordQ (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) f)
    else futureWordReverseQAction σ w f

/-- Auxiliary compact estimate from the §5.3 root formulas for the
inverse-order Q recursion. -/
theorem futureWordReverseQAction_compact_bound {n : ℕ} (w : List ℕ)
    (σ : Equiv.Perm (Fin n)) (f g : Fin n → NonnegativePath) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ j t, t ≤ T → |f j t - g j t| ≤ δ) :
    ∀ j t, t ≤ T →
      |futureWordReverseQAction σ w f j t - futureWordReverseQAction σ w g j t| ≤
        (3 : ℝ)^w.length * δ := by
  -- Iterate the root estimate along the recursion.
  induction w generalizing σ f g δ with
  | nil => simpa [futureWordReverseQAction] using h
  | cons i w ih =>
    by_cases hi : i + 1 < n
    · simp only [futureWordReverseQAction, dite_eq_left hi, List.length_cons]
      have hq := futureWordQ_compact_bound (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) f g T hδ h
      have hr := ih ((futureWordFinSwap n i).trans σ) _ _ (show 0 ≤ 3 * δ by positivity) hq
      simpa only [pow_succ, mul_assoc, mul_comm (3 : ℝ)] using hr
    · simp only [futureWordReverseQAction, dite_eq_right hi, List.length_cons]
      intro j t ht
      have hr := ih σ f g hδ h j t ht
      have hpow : 0 ≤ (3 : ℝ)^w.length * δ := mul_nonneg (by positivity) hδ
      calc
        _ ≤ (3 : ℝ)^w.length * δ := hr
        _ ≤ (3 : ℝ)^(w.length + 1) * δ := by rw [pow_succ]; nlinarith

/-- Auxiliary inverse-order compact error estimate using Lemma 5.3's inverse
order and the §5.3 root formulas. -/
theorem futureWordReverseQAction_DAction_bound {n : ℕ} (w : List ℕ)
    (σ : Equiv.Perm (Fin n)) (T : ℝ≥0) (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) :
    ∀ j t, t ≤ T →
      |futureWordReverseQAction σ w (futureWordDAction T σ w f) j t - f j t| ≤
        (3 : ℝ)^w.length * futureWordTotalShift T σ w f := by
  -- Remove the outermost D with its matching Q, then telescope the tail.
  induction w generalizing σ with
  | nil => simp [futureWordReverseQAction, futureWordDAction, futureWordTotalShift]
  | cons i w ih =>
    by_cases hi : i + 1 < n
    · let τ := (futureWordFinSwap n i).trans σ
      let p := σ ⟨i, by omega⟩
      let q := σ ⟨i + 1, hi⟩
      let g := futureWordDAction T τ w f
      let a := -runningGapMinimum (g p) (g q) T
      have hpq : p ≠ q := by
        intro h
        have h' := σ.injective h
        have hv := congrArg Fin.val h'
        simp at hv
      have hg : ∀ j, g j 0 = 0 := futureWordDAction_zero T τ w f hzero
      have ha : 0 ≤ a := (futureWordD_terminal T g p q hg).2
      have hroot : ∀ j t, t ≤ T → |futureWordQ p q (futureWordD T p q g) j t - g j t| ≤ a :=
        fun j t ht => futureWordQ_futureWordD_compact_bound T g p q hpq hg j t ht
      have hq := futureWordReverseQAction_compact_bound w τ _ g T ha hroot
      have htail := ih τ
      intro j t ht
      have h1 := hq j t ht
      have h2 := htail j t ht
      simp only [futureWordReverseQAction, futureWordDAction, futureWordTotalShift,
        dite_eq_left hi, List.length_cons]
      change |futureWordReverseQAction τ w (futureWordQ p q (futureWordD T p q g)) j t - f j t| ≤
        (3 : ℝ)^(w.length + 1) * (futureWordTotalShift T τ w f + a)
      calc
        _ ≤ (3 : ℝ)^w.length * a + (3 : ℝ)^w.length * futureWordTotalShift T τ w f := by
          calc
            _ ≤ |futureWordReverseQAction τ w (futureWordQ p q (futureWordD T p q g)) j t -
                  futureWordReverseQAction τ w g j t| +
                |futureWordReverseQAction τ w g j t - f j t| := by
                  calc
                    _ = |(futureWordReverseQAction τ w (futureWordQ p q (futureWordD T p q g)) j t -
                      futureWordReverseQAction τ w g j t) +
                      (futureWordReverseQAction τ w g j t - f j t)| := by congr 1; ring
                    _ ≤ _ := abs_add_le _ _
            _ ≤ _ := add_le_add h1 h2
        _ ≤ _ := by
          have hs : 0 ≤ futureWordTotalShift T τ w f := by
            have h := htail j t ht
            have hp : 0 < (3 : ℝ)^w.length := by positivity
            nlinarith [abs_nonneg (futureWordReverseQAction τ w g j t - f j t)]
          rw [pow_succ]
          have hp : 0 ≤ (3 : ℝ)^w.length := by positivity
          nlinarith
    · simp only [futureWordReverseQAction, futureWordDAction, futureWordTotalShift,
        dite_eq_right hi, List.length_cons]
      intro j t ht
      have h := ih σ j t ht
      have hs : 0 ≤ (3 : ℝ)^w.length * futureWordTotalShift T σ w f :=
        (abs_nonneg _).trans h
      calc
        _ ≤ (3 : ℝ)^w.length * futureWordTotalShift T σ w f := h
        _ ≤ (3 : ℝ)^(w.length + 1) * futureWordTotalShift T σ w f := by
          rw [pow_succ]
          nlinarith

end PathLaws.DL

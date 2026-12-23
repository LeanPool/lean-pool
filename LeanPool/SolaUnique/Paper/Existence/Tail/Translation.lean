/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail.TestIdentity
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Tail: Translation -/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

private theorem cumulative_limit {F : ℝ → ℝ} {a : ℝ}
    (hF : ∀ M : ℝ, 0 < M → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ M → |F t| ≤ C)
    (hBand : Tendsto (fun t => (F (2 * t) - F t) / t) atTop (𝓝 a)) :
    Tendsto (fun t => F t / t) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hBand _ hε₂)
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let d (t : ℝ) := F t - a * t
  have hStep (t : ℝ) (ht : M ≤ t) : |d (2 * t) - d t| ≤ (ε / 2) * t := by
    have ht₀ := hM.trans_le ht
    have h := hM₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, div_sub' ht₀.ne', abs_div, abs_of_pos ht₀, mul_comm t a] at h
    have he : d (2 * t) - d t = F (2 * t) - F t - a * t := by dsimp [d]; ring
    rw [he]
    exact (div_le_iff₀ ht₀).mp h.le
  obtain ⟨C, hC⟩ := hF (2 * M) (by positivity)
  let D := max C 0 + |a| * (2 * M)
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hdBase (s : ℝ) (hs : M ≤ s) (hs' : s ≤ 2 * M) : |d s| ≤ D :=
    calc
      |d s| ≤ |F s| + |a * s| := by
        simpa only [d, sub_eq_add_neg, abs_neg] using abs_add_le (F s) (-(a * s))
      _ ≤ D := by
        rw [abs_mul, abs_of_nonneg (hM.le.trans hs)]
        exact add_le_add ((hC s (hM.le.trans hs) hs').trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))
  have hdPow (s : ℝ) (hs : M ≤ s) (hs' : s ≤ 2 * M) (j : ℕ) :
      |d ((2 : ℝ) ^ j * s)| ≤ D + ε / 2 * ((2 : ℝ) ^ j * s) := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      exact (hdBase s hs hs').trans (le_add_of_nonneg_right (mul_nonneg hε₂.le (hM.le.trans hs)))
    | succ j ih =>
      let t := (2 : ℝ) ^ j * s
      have ht : M ≤ t := hs.trans (le_mul_of_one_le_left (hM.le.trans hs)
        (one_le_pow₀ (by norm_num)))
      have ht' : (2 : ℝ) ^ (j + 1) * s = 2 * t := by rw [pow_succ]; dsimp [t]; ring
      rw [ht']
      calc
        |d (2 * t)| ≤ |d (2 * t) - d t| + |d t| := by
          simpa only [sub_add_cancel] using abs_add_le (d (2 * t) - d t) (d t)
        _ ≤ ε / 2 * t + (D + ε / 2 * t) := add_le_add (hStep t ht) ih
        _ = D + ε / 2 * (2 * t) := by ring
  filter_upwards [eventually_ge_atTop (max M (D / (ε / 2) + 1))] with t ht
  have htM : M ≤ t := (le_max_left _ _).trans ht
  have ht₀ : 0 < t := hM.trans_le htM
  have htD : D / (ε / 2) < t := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans ht)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hM).2 htM) (by norm_num : (1 : ℝ) < 2)
  have hPow₀ : 0 < (2 : ℝ) ^ j := by positivity
  let s := t / (2 : ℝ) ^ j
  have hs : M ≤ s := (le_div_iff₀ hPow₀).2 (by
    rw [mul_comm]
    exact (le_div_iff₀ hM).1 hj)
  have hs' : s ≤ 2 * M := (div_le_iff₀ hPow₀).2 (by
    have h := (div_lt_iff₀ hM).1 hj'
    rw [pow_succ] at h
    linarith only [h, show (2 : ℝ) ^ j * 2 * M = 2 * M * (2 : ℝ) ^ j by ring])
  have he : (2 : ℝ) ^ j * s = t := by
    dsimp [s]
    field_simp
  have hb := hdPow s hs hs' j
  rw [he] at hb
  rw [Real.dist_eq, div_sub' ht₀.ne', abs_div, abs_of_pos ht₀, mul_comm t a]
  apply (div_lt_iff₀ ht₀).2
  have hlt : D < ε / 2 * t := by
    simpa only [mul_comm t] using (div_lt_iff₀ hε₂).1 htD
  change |d t| < _
  linarith only [hb, hlt]

private theorem translated_band {X : Type*} [MeasurableSpace X] {m : Measure X}
    (v g : X → ℝ) (hv : AEMeasurable v m)
    (hg : ∀ t : ℝ, 0 < t → IntegrableOn g {x | |v x| < t} m)
    (hz : ∀ t : ℝ, ∀ᵐ x ∂m, v x = t → g x = 0)
    {a : ℝ} (hlim : Tendsto (fun N => N⁻¹ *
      ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator g x ∂m) atTop (𝓝 a))
    (c : ℝ) :
    (∀ N : ℝ, 0 < N → Integrable
      ({y | N < v y + c ∧ v y + c < 2 * N}.indicator g) m) ∧
    Tendsto (fun N => N⁻¹ * ∫ x, {y | N < v y + c ∧ v y + c < 2 * N}.indicator g x ∂m)
      atTop (𝓝 a) := by
  let A (t : ℝ) := {x | 0 < v x ∧ v x < t}
  let F (t : ℝ) := ∫ x in A t, g x ∂m
  have hAm (t : ℝ) : NullMeasurableSet (A t) m :=
    (nullMeasurableSet_lt aemeasurable_const hv).inter (nullMeasurableSet_lt hv aemeasurable_const)
  have hAi (t : ℝ) (ht : 0 < t) : IntegrableOn g (A t) m :=
    (hg t ht).mono_set fun x hx => by
      change |v x| < t
      rw [abs_of_pos hx.1]
      exact hx.2
  have hDiff (s t : ℝ) (hs : 0 < s) (hst : s < t) :
      F t - F s = ∫ x, {y | s < v y ∧ v y < t}.indicator g x ∂m := by
    have h₁ := (integrable_indicator_iff₀ (hAm t)).2 (hAi t (hs.trans hst))
    have h₂ := (integrable_indicator_iff₀ (hAm s)).2 (hAi s hs)
    change (∫ x in A t, g x ∂m) - (∫ x in A s, g x ∂m) = _
    rw [← integral_indicator₀ (hAm t), ← integral_indicator₀ (hAm s), ← integral_sub h₁ h₂]
    apply integral_congr_ae
    filter_upwards [hz s] with x hx
    by_cases hlt : v x < s
    · by_cases hp : 0 < v x
      · simp only [indicator_of_mem (show x ∈ A t from ⟨hp, hlt.trans hst⟩),
          indicator_of_mem (show x ∈ A s from ⟨hp, hlt⟩), sub_self,
          indicator_of_notMem (show x ∉ {y | s < v y ∧ v y < t} from fun h => hlt.not_gt h.1)]
      · simp only [indicator_of_notMem (show x ∉ A t from fun h => hp h.1),
          indicator_of_notMem (show x ∉ A s from fun h => hp h.1), sub_zero,
          indicator_of_notMem (show x ∉ {y | s < v y ∧ v y < t} from fun h => hlt.not_gt h.1)]
    · by_cases he : v x = s
      · simp only [hx he, indicator_apply, ite_self, sub_zero]
      · have hv' : s < v x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he)
        have hno : x ∉ A s := fun h => hv'.not_gt h.2
        by_cases hu : v x < t
        · rw [indicator_of_mem (show x ∈ A t from ⟨hs.trans hv', hu⟩), indicator_of_notMem hno,
            sub_zero, indicator_of_mem (show x ∈ {y | s < v y ∧ v y < t} from ⟨hv', hu⟩)]
        · rw [indicator_of_notMem (show x ∉ A t from fun h => hu h.2), indicator_of_notMem hno,
            sub_zero, indicator_of_notMem (show x ∉ {y | s < v y ∧ v y < t} from fun h => hu h.2)]
  have hF (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ M → |F t| ≤ C := by
    refine ⟨∫ x in {x | |v x| < M}, ‖g x‖ ∂m, fun t _ ht => ?_⟩
    change ‖∫ x in A t, g x ∂m‖ ≤ _
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set (hg M hM).norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun x hx => show |v x| < M by
          rw [abs_of_pos hx.1]
          exact hx.2.trans_le ht))
  have hB : Tendsto (fun t => (F (2 * t) - F t) / t) atTop (𝓝 a) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hDiff t (2 * t) ht (by linarith), div_eq_inv_mul]
  have hFasym := cumulative_limit hF hB
  have hi (N : ℝ) (hN : 0 < N) : Integrable
      ({y | N < v y + c ∧ v y + c < 2 * N}.indicator g) m := by
    have hc : AEMeasurable (fun x => v x + c) m := hv.add aemeasurable_const
    have hS : NullMeasurableSet {y | N < v y + c ∧ v y + c < 2 * N} m :=
      (nullMeasurableSet_lt aemeasurable_const hc).inter (nullMeasurableSet_lt hc
          aemeasurable_const)
    refine (integrable_indicator_iff₀ hS).2 ((hg (2 * N + |c|) (by positivity)).mono_set ?_)
    intro x hx
    change N < v x + c ∧ v x + c < 2 * N at hx
    change |v x| < 2 * N + |c|
    exact abs_lt.mpr ⟨by linarith only [hx.1, le_abs_self c, hN],
      by linarith only [hx.2, neg_le_abs c]⟩
  refine ⟨hi, ?_⟩
  have hsc (b : ℝ) (hb : 0 < b) : Tendsto (fun t : ℝ => b * t - c) atTop atTop :=
    by simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-c) ((tendsto_const_mul_atTop_of_pos hb).2 tendsto_id)
  have hr (b : ℝ) : Tendsto (fun t : ℝ => (b * t - c) / t) atTop (𝓝 b) := by
    have hb' : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
    have h := hb'.sub (tendsto_inv_atTop_zero.const_mul c)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
  have hp (b : ℝ) (hb : 0 < b) : Tendsto (fun t => F (b * t - c) / t) atTop (𝓝 (a * b)) := by
    refine ((hFasym.comp (hsc b hb)).mul (hr b)).congr' ?_
    filter_upwards [(tendsto_atTop.1 (hsc b hb)) 1, eventually_gt_atTop (0 : ℝ)] with t h₁ h₂
    have hz' : b * t - c ≠ 0 := (zero_lt_one.trans_le h₁).ne'
    dsimp
    field_simp
  have h := (hp 2 (by norm_num)).sub (hp 1 one_pos)
  rw [show a * 2 - a * 1 = a by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max c 0)] with N hN
  have hN₀ : 0 < N := (le_max_right c 0).trans_lt hN
  have hNc : 0 < N - c := sub_pos.mpr ((le_max_left c 0).trans_lt hN)
  have heq : {y | N < v y + c ∧ v y + c < 2 * N} = {y | N - c < v y ∧ v y < 2 * N - c} := by
    ext x
    simp only [mem_ofPred_eq, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  simp only [one_mul, heq, ← hDiff (N - c) (2 * N - c) hNc (by linarith only [hN₀])]
  ring

private theorem trunc_shift (k : ℝ) (hk : 0 < k) (c s : ℝ) :
    trunc k hk (trunc (k + |c|) (by linarith [abs_nonneg c]) s + c) = trunc k hk (s + c) := by
  let K := k + |c|
  rcases le_or_gt s K with hs | hs
  · rcases le_or_gt (-K) s with hs' | hs'
    · unfold trunc
      rw [min_eq_left hs, max_eq_right hs']
    · have h₁ : -K + c ≤ -k := by dsimp [K]; linarith [le_abs_self c]
      have h₂ : s + c ≤ -k := by linarith only [h₁, hs']
      have h₃ : -K ≤ K := by dsimp [K]; linarith [abs_nonneg c]
      unfold trunc
      rw [min_eq_left hs, max_eq_left hs'.le, min_eq_left (by linarith : -K + c ≤ k),
        max_eq_left h₁, min_eq_left (by linarith : s + c ≤ k), max_eq_left h₂]
  · have h₁ : k ≤ K + c := by dsimp [K]; linarith [neg_le_abs c]
    have h₂ : k ≤ s + c := by linarith only [h₁, hs]
    have h₃ : -K ≤ K := by dsimp [K]; linarith [abs_nonneg c]
    unfold trunc
    rw [min_eq_right hs.le, max_eq_right h₃, min_eq_right h₁, min_eq_right h₂]

private theorem lipschitz_add_const (c : ℝ) : LipschitzWith 1 (fun s : ℝ => s + c) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]

private theorem trunc_shift_rep (hp : 2 < p) (hpn : p < n)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) {u ut : (Fin n → ℝ) → ℝ}
    (htrunc : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (hrep : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (c k : ℝ) (hk : 0 < k) :
    (∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x + c))) ∧
    ∀ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x + c)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x + c)) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp₁ : 1 < p := by linarith
  let K := k + |c|
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg c]
  let F (s : ℝ) := trunc k hk (s + c)
  have hF : LipschitzWith (1 * 1) F := (T4_lipschitzWith_trunc k hk).comp (lipschitz_add_const c)
  obtain ⟨v, hv⟩ := htrunc K hK
  let vt (x : Fin n → ℝ) := trunc K hK (ut x)
  have hvt : IsQuasiRepOn p .neumann Ω hΩb hΩL v vt := hrep K hK v hv
  have he : (fun x => F (v.value x)) =ᵐ[m] fun x => trunc k hk (u x + c) := by
    filter_upwards [hv] with x hx
    rw [hx]
    exact trunc_shift k hk c (u x)
  have ha := ((lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL v v vt vt hvt hvt).2.1 _ F hF
  obtain ⟨w, hw⟩ := ha.1
  refine ⟨⟨w, hw.trans he⟩, fun z hz => ?_⟩
  obtain ⟨zt, hzt, -⟩ := ((lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL).1 z
  have hq := ha.2 z (hz.trans he.symm) zt hzt
  have he' (x : Fin n → ℝ) : F (vt x) = trunc k hk (ut x + c) := trunc_shift k hk c (ut x)
  refine ⟨?_, ?_, fun V W hV hW => ?_⟩
  · simp_rw [← he']
    intro ε hε
    obtain ⟨O, hO, hcap, hcont⟩ := hvt.1 ε hε
    exact ⟨O, hO, hcap, hF.continuous.comp_continuousOn hcont⟩
  · filter_upwards [hvt.2.1, he, hz] with x h₁ h₂ h₃
    rw [← he' x]
    exact (congrArg F h₁).trans (h₂.trans h₃.symm)
  · have hq' := hzt.2.2 V W hV hW
    refine isPolar_mono (fun x hx => ?_) (isPolar_union hp₁ hq hq')
    by_cases h : zt x = F (vt x)
    · exact Or.inr ⟨hx.1, fun h' => hx.2 ((he' x).symm.trans (h.symm.trans h'))⟩
    · exact Or.inl ⟨hx.1, h⟩

omit [Fact (1 ≤ p)] in
private theorem finite_sublevel_energy
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p)
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hgrowth : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z,
      len (B x z) ≤ Λ * (1 + len z ^ (p - 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hEnergy : ∀ t : ℝ, 0 < t →
      ∫⁻ x in {x | |u x| < t}, ENNReal.ofReal (len (G x) ^ p)
        ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (C * (1 + t))) :
    ∀ t : ℝ, 0 < t → IntegrableOn (fun x => dot (B x (G x)) (G x)) {x | |u x| < t}
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  intro t ht
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let S := {x | |u x| < t}
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let f (x : Fin n → ℝ) := len (G x) ^ p
  have hf (x : Fin n → ℝ) : 0 ≤ f x := Real.rpow_nonneg (len_nonneg _) _
  have fInt : Integrable f (m.restrict S) := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).2
      ((hEnergy t ht).trans_lt ENNReal.ofReal_lt_top)⟩
    exact ((Real.continuous_rpow_const (zero_lt_one.trans hp).le).comp continuous_len)
      |>.comp_aestronglyMeasurable (hG.mono_measure Measure.restrict_le_self)
  have hdot : AEStronglyMeasurable (fun x => dot (B x (G x)) (G x)) m :=
    continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_flux hB hG).prodMk hG)
  refine (((integrable_const (μ := m.restrict S) (1 : ℝ)).add (fInt.const_mul 2)).const_mul Λ).mono'
    (hdot.mono_measure Measure.restrict_le_self) ?_
  have hco : ∀ᵐ x ∂m.restrict S, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
    ae_mono Measure.restrict_le_self hgrowth
  filter_upwards [hco] with x hx
  let y := len (G x)
  have hy : 0 ≤ y := len_nonneg _
  have hpow : y ^ (p - 1) * y = y ^ p := rpow_sub_one_mul hp hy
  have hlin : y ≤ 1 + y ^ p := by
    by_cases h : y ≤ 1
    · linarith only [h, Real.rpow_nonneg hy p]
    · exact (Real.self_le_rpow_of_one_le (le_of_not_ge h) hp.le).trans (le_add_of_nonneg_left
        zero_le_one)
  change |dot (B x (G x)) (G x)| ≤ Λ * (1 + 2 * y ^ p)
  calc
    |dot (B x (G x)) (G x)| ≤ len (B x (G x)) * y := abs_dot_le _ _
    _ ≤ (Λ * (1 + y ^ (p - 1))) * y := mul_le_mul_of_nonneg_right (hx (G x)) hy
    _ = Λ * (y + y ^ p) := by rw [mul_assoc, add_mul, one_mul, hpow]
    _ ≤ Λ * (1 + 2 * y ^ p) := mul_le_mul_of_nonneg_left (by linarith only [hlin]) hΛ

private theorem translated_weighted_band {X : Type*} [MeasurableSpace X] {m : Measure X}
    (v e ψ : X → ℝ) (hv : AEMeasurable v m)
    (he : ∀ t : ℝ, 0 < t → IntegrableOn e {x | |v x| < t} m)
    (hz : ∀ t : ℝ, ∀ᵐ x ∂m, v x = t → e x = 0)
    (hψ : AEStronglyMeasurable ψ m) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C)
    {a : ℝ} (hlim : Tendsto (fun N => N⁻¹ *
      ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator e x * ψ x ∂m) atTop (𝓝 a))
    (c : ℝ) :
    (∀ N : ℝ, 0 < N → Integrable
      (fun x => {y | N < v y + c ∧ v y + c < 2 * N}.indicator e x * ψ x) m) ∧
    Tendsto (fun N => N⁻¹ * ∫ x, {y | N < v y + c ∧ v y + c < 2 * N}.indicator e x * ψ x ∂m)
      atTop (𝓝 a) := by
  let g (x : X) := e x * ψ x
  have hg (t : ℝ) (ht : 0 < t) : IntegrableOn g {x | |v x| < t} m :=
    ((he t ht).bdd_mul (hψ.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall hC)).congr (Eventually.of_forall fun x => mul_comm _ _)
  have hz' (t : ℝ) : ∀ᵐ x ∂m, v x = t → g x = 0 :=
    (hz t).mono fun x hx ht => by simp only [g, hx ht, zero_mul]
  have hEq (S : Set X) : S.indicator g = fun x => S.indicator e x * ψ x := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have hlim' : Tendsto (fun N => N⁻¹ *
      ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator g x ∂m) atTop (𝓝 a) := by
    simpa only [hEq] using hlim
  simpa only [hEq] using translated_band v g hv hg hz' hlim' c

/-- `lem:tail#translation`: Neumann balance and preservation
of the absolute renormalized solution conditions under addition of a constant. -/
theorem lem_tail.translation (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ u) :
    IsNeumannBalanced Ω hΩb p μ ℒ ∧
      ∀ c : ℝ, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ (fun x => u x + c)
          := by
  classical
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := by linarith
  have henergy := (lem_tail.energy .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ ℒ u
      hu).1
  have htest := lem_tail.test_identity .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    B hB hgrowth μ ℒ u hu henergy
  obtain ⟨humeas, G, ut, μd, μp, μm, hdec, hs, hk, hr, hR4, hR5p, hR5m⟩ :=
    (show SatisfiesAbsoluteRenormalizedConditions .neumann Ω hΩb hΩL p hp hpn B μ ℒ u from hu)
  have hG := hs 1 le_rfl ((show (1 : ℝ) < p - 1 by linarith).trans (sStar_spec n p hp hpn).1)
  constructor
  · let : IsFiniteMeasure μ.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    let w : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have hw : (w : SobolevSpace Ω p).value =ᵐ[m] (fun _ => 1) :=
      (MemLp.coeFn_toLp (memLp_const (1 : ℝ)))
    have hd := (htest G hG ut hr μd μp μm hdec (fun _ => 1)
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩).2.1.2.2 w hw
    simpa [fderiv_const, dot, VectorMeasure.integral_const, IsNeumannBalanced, w] using hd.symm
  · intro c
    have hshift (k : ℝ) (hk₀ : 0 < k) :=
      trunc_shift_rep hp hpn hΩb hΩc hΩL hk hr c k hk₀
    let e (x : Fin n → ℝ) := dot (B x (G x)) (G x)
    have hgrowth' : ∀ᵐ x ∂m, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
      filter_upwards [hgrowth] with x hx z using (hx z 0 0).1
    obtain ⟨C, hC⟩ := henergy
    have he := finite_sublevel_energy hΩb hp₁ hB (hν.le.trans hνΛ.le) hgrowth'
      hG.2.1.aestronglyMeasurable (hC G hG).2
    have hGloc : MemSobolevLoc Ω 1 le_rfl u G :=
      ⟨fun _ _ hV => hG.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        fun _ _ hV => hG.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        hG.2.2⟩
    have hz (t : ℝ) : ∀ᵐ x ∂m, u x = t → e x = 0 := by
      filter_upwards [grad_zero_on_null_preimage le_rfl hGloc (measure_singleton (μ := volume) t)]
        with x hx hxe
      simp [e, hx (mem_singleton_iff.mpr hxe), dot]
    let ψ (φ : ↥(Problem.neumann.carrier Ω) →ᵇ ℝ) (x : Fin n → ℝ) :=
      if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0
    have hψ (φ : ↥(Problem.neumann.carrier Ω) →ᵇ ℝ) : AEStronglyMeasurable (ψ φ) m := by
      have hcont : ContinuousOn (ψ φ) (Problem.neumann.carrier Ω) := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        exact φ.continuous.congr fun x => by simp [ψ, x.property]
      exact (hcont.mono (show (Ω : Set (Fin n → ℝ)) ⊆ Problem.neumann.carrier Ω from
          subset_closure))
        |>.aestronglyMeasurable Ω.isOpen.measurableSet
    have hψB (φ : ↥(Problem.neumann.carrier Ω) →ᵇ ℝ) (x : Fin n → ℝ) : ‖ψ φ x‖ ≤ ‖φ‖ := by
      dsimp [ψ]
      split
      · exact φ.norm_coe_le_norm _
      · simp
    refine ⟨humeas.add aemeasurable_const, G, (fun x => ut x + c), μd, μp, μm, hdec,
      ?_, fun k hk₀ => (hshift k hk₀).1, fun k hk₀ => (hshift k hk₀).2, ?_, ?_, ?_⟩
    · intro s hs₁ hs₂
      have hJs := hs s hs₁ hs₂
      have hcs := memSobolev_const Ω hΩb hs₁ c
      refine ⟨hJs.1.add hcs.1, hJs.2.1, ?_⟩
      simpa only [add_zero] using hasWeakGradient_add hJs.2.2 hcs.2.2
    · rintro f ⟨L, hL⟩ hf η hη v hv ηt hηt
      exact hR4 (f ∘ (fun s : ℝ => s + c)) ⟨L * 1, hL.comp (lipschitz_add_const c)⟩
        (hf.comp_homeomorph (Homeomorph.addRight c)) η hη v hv ηt hηt
    · intro φ
      exact translated_weighted_band u e (ψ φ) humeas he hz (hψ φ) (hψB φ) (hR5p φ).2 c
    · intro φ
      have hi (t : ℝ) (ht : 0 < t) : IntegrableOn e {x | |-u x| < t} m := by
        simpa only [abs_neg] using he t ht
      have hz' (t : ℝ) : ∀ᵐ x ∂m, -u x = t → e x = 0 :=
        (hz (-t)).mono fun x hx ht => hx (by linarith only [ht])
      simpa only [neg_add] using
        translated_weighted_band (fun x => -u x) e (ψ φ) humeas.neg hi hz'
          (hψ φ) (hψB φ) (hR5m φ).2 (-c)

end PLaplace.Paper

end

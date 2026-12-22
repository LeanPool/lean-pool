/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Likelihood.Prob
public import LeanPool.PlanarHalvingLines.Likelihood.Num
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Likelihood ratio exceptions -/

@[expose] public section

namespace Halving.Likelihood

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- The pv given by `cavg μ g (ind fun x => s x = v) ω`. -/
noncomputable def pv {β κ : Type*} (μ : Ω → ℝ) (g : Ω → β) (s : Ω → κ) (v : κ) (ω : Ω) : ℝ :=
  cavg μ g (ind fun x => s x = v) ω

/-- The existence condition `∃ j ≤ N, (2:ℝ) ^ u * pv μ gF s v ω < pv μ (g j) s v ω`. -/
def RatioAt {γ δ κ : Type*} (μ : Ω → ℝ) (s : Ω → κ) (g : ℕ → Ω → γ) (gF : Ω → δ)
    (N : ℕ) (u : ℝ) (v : κ) (ω : Ω) : Prop :=
  ∃ j ≤ N, (2:ℝ) ^ u * pv μ gF s v ω < pv μ (g j) s v ω

/-- The existence condition `∃ j ≤ N, (2:ℝ) ^ u * pv μ gF s (s ω) ω < pv μ (g j) s (s ω) ω`. -/
def RatioExc {γ δ κ : Type*} (μ : Ω → ℝ) (s : Ω → κ) (g : ℕ → Ω → γ) (gF : Ω → δ)
    (N : ℕ) (u : ℝ) (ω : Ω) : Prop :=
  ∃ j ≤ N, (2:ℝ) ^ u * pv μ gF s (s ω) ω < pv μ (g j) s (s ω) ω

theorem pv_nonneg {β κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) (s : Ω → κ)
    (v : κ) (ω : Ω) : 0 ≤ pv μ g s v ω :=
  cavg_nonneg hμ (ind_nonneg _) g ω

theorem pv_le_one {β κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) (s : Ω → κ)
    (v : κ) (ω : Ω) : pv μ g s v ω ≤ 1 :=
  cavg_ind_le_one hμ _ g ω

theorem pv_own_pos {β κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) (s : Ω → κ)
    {ω : Ω} (hω : 0 < μ ω) : 0 < pv μ g s (s ω) ω :=
  cavg_ind_pos hμ g hω (E := fun x => s x = s ω) rfl

/-- The numerical pmax used in the likelihood estimate. -/
noncomputable def pmax {γ κ : Type*} (μ : Ω → ℝ) (s : Ω → κ) (g : ℕ → Ω → γ) (N : ℕ) (v : κ)
    (ω : Ω) : ℝ :=
  (Finset.range (N+1)).sup'
    (show (Finset.range (N+1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩)
    (fun j => pv μ (g j) s v ω)

theorem lt_pmax_iff {γ κ : Type*} (μ : Ω → ℝ) (s : Ω → κ) (g : ℕ → Ω → γ) (N : ℕ) (v : κ)
    (ω : Ω) (t : ℝ) : t < pmax μ s g N v ω ↔ ∃ j ≤ N, t < pv μ (g j) s v ω := by
  unfold pmax
  rw [Finset.lt_sup'_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩

theorem pv_le_pmax {γ κ : Type*} (μ : Ω → ℝ) (s : Ω → κ) (g : ℕ → Ω → γ) (N : ℕ) (v : κ)
    (ω : Ω) {j : ℕ} (hj : j ≤ N) : pv μ (g j) s v ω ≤ pmax μ s g N v ω := by
  unfold pmax
  exact Finset.le_sup' (fun j => pv μ (g j) s v ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem pmax_nonneg {γ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (N : ℕ) (v : κ) (ω : Ω) : 0 ≤ pmax μ s g N v ω :=
  le_trans (pv_nonneg hμ (g 0) s v ω) (pv_le_pmax μ s g N v ω (Nat.zero_le N))

theorem pmax_le_one {γ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (N : ℕ) (v : κ) (ω : Ω) : pmax μ s g N v ω ≤ 1 := by
  unfold pmax
  apply Finset.sup'_le
  intro j _
  exact pv_le_one hμ (g j) s v ω

theorem mass_pmax_gt_le {γ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (N : ℕ) (v : κ) (t : ℝ) :
    t * mass μ (fun ω => t < pmax μ s g N v ω) ≤ mass μ (fun x => s x = v) := by
  have e : (fun ω => t < pmax μ s g N v ω) =
      (fun ω => ∃ j ≤ N, t < cavg μ (g j) (ind fun x => s x = v) ω) :=
    funext fun ω => propext (lt_pmax_iff μ s g N v ω t)
  rw [e]
  refine le_trans (mass_high_le hμ (ind fun x => s x = v) g hnest N t) ?_
  change ex μ _ ≤ ex μ (ind fun x => s x = v)
  apply ex_mono hμ
  intro ω
  exact mul_le_of_le_one_left (ind_nonneg _ _) (ind_le_one _ _)

theorem antitone_mass_gt {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → ℝ) :
    Antitone (fun t : ℝ => mass μ (fun ω => t < f ω)) :=
  fun _ _ hab => mass_mono hμ (fun _ h => lt_of_le_of_lt hab h)

section LayerCake

open MeasureTheory

omit [Fintype Ω] in
theorem antitone_ind_lt (f : Ω → ℝ) (ω : Ω) :
    Antitone (fun t : ℝ => ind (fun x => t < f x) ω) := by
  intro a b hab
  change ind (fun x => b < f x) ω ≤ ind (fun x => a < f x) ω
  by_cases hb : b < f ω
  · rw [ind_pos (E := fun x => a < f x) (lt_of_le_of_lt hab hb),
      ind_pos (E := fun x => b < f x) hb]
  · rw [ind_neg (E := fun x => b < f x) hb]
    exact ind_nonneg _ _

omit [Fintype Ω] in
theorem integral_ind_lt (f : Ω → ℝ) (ω : Ω) (h0 : 0 ≤ f ω) (h1 : f ω ≤ 1) :
    ∫ t in (0:ℝ)..1, ind (fun x => t < f x) ω = f ω := by
  have hII : ∀ a b : ℝ,
      IntervalIntegrable (fun t : ℝ => ind (fun x => t < f x) ω) volume a b :=
    fun _ _ => (antitone_ind_lt f ω).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (f ω)) (hII (f ω) 1)]
  have hright : ∫ t in (f ω)..1, ind (fun x => t < f x) ω = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le h1] at ht
      exact ind_neg (E := fun x => t < f x) (not_lt.mpr ht.1)
  have hleft : ∫ t in (0:ℝ)..(f ω), ind (fun x => t < f x) ω = f ω := by
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ f ω := by
      rw [ae_iff]; simp
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) ?_]
    · simp
    · filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le h0] at hmem
      exact ind_pos (E := fun x => t < f x) (lt_of_le_of_ne hmem.2 ht)
  rw [hleft, hright, add_zero]

theorem ex_eq_integral_mass (μ : Ω → ℝ) (f : Ω → ℝ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    ex μ f = ∫ t in (0:ℝ)..1, mass μ (fun ω => t < f ω) := by
  have hint : ∀ ω, IntervalIntegrable (fun t : ℝ => μ ω * ind (fun x => t < f x) ω) volume 0 1 :=
    fun ω => ((antitone_ind_lt f ω).intervalIntegrable).const_mul (μ ω)
  unfold mass ex
  rw [intervalIntegral.integral_finsetSum (fun ω _ => hint ω)]
  apply Finset.sum_congr rfl
  intro ω _
  rw [intervalIntegral.integral_const_mul, integral_ind_lt f ω (h0 ω) (h1 ω)]

theorem integral_tail_le (φ : ℝ → ℝ) (hanti : Antitone φ) (m M : ℝ) (hm : 0 < m)
    (hmM : m ≤ M) (htail : ∀ t, 0 < t → t * φ t ≤ m) (hM : ∀ t, φ t ≤ M) :
    ∫ t in (0:ℝ)..1, φ t ≤ m * (1 + Real.log (M / m)) := by
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have ha0 : 0 < m / M := div_pos hm hMpos
  have ha1 : m / M ≤ 1 := (div_le_one hMpos).mpr hmM
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hanti.intervalIntegrable (a := 0) (b := m / M))
    (hanti.intervalIntegrable (a := m / M) (b := 1))]
  have h1 : ∫ t in (0:ℝ)..(m / M), φ t ≤ ∫ t in (0:ℝ)..(m / M), M :=
    intervalIntegral.integral_mono_on ha0.le hanti.intervalIntegrable intervalIntegrable_const
      (fun t _ => hM t)
  have h2 : ∫ t in (m / M)..1, φ t ≤ ∫ t in (m / M)..1, m * t⁻¹ := by
    apply intervalIntegral.integral_mono_on ha1 hanti.intervalIntegrable
    · refine (intervalIntegral.intervalIntegrable_inv (f := fun x => x) (fun x hx => ?_)
        continuousOn_id).const_mul m
      rw [Set.uIcc_of_le ha1] at hx
      exact (lt_of_lt_of_le ha0 hx.1).ne'
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha0 ht.1
      rw [← div_eq_mul_inv, le_div_iff₀ htpos, mul_comm]
      exact htail t htpos
  have e1 : ∫ t in (0:ℝ)..(m / M), M = m := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_mul_cancel₀ m hMpos.ne']
  have e2 : ∫ t in (m / M)..1, m * t⁻¹ = m * Real.log (M / m) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 one_pos, one_div_div]
  rw [mul_add, mul_one]
  linarith

end LayerCake

theorem mass_val_ratio_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (gF : Ω → δ) (N : ℕ) (hF : ∀ j ≤ N, Meas gF (g j)) (u : ℝ) (v : κ) :
    mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω)
      ≤ (2:ℝ) ^ (-u) * ex μ (pmax μ s g N v) := by
  have measA : Meas gF (RatioAt μ s g gF N u v) := by
    intro ω ω' e
    have h1 : pv μ gF s v ω = pv μ gF s v ω' := cavg_congr μ gF _ e
    have hj : ∀ j ≤ N, pv μ (g j) s v ω = pv μ (g j) s v ω' :=
      fun j hj => cavg_congr μ (g j) _ (hF j hj ω ω' e)
    apply propext
    constructor
    · rintro ⟨j, hjN, hlt⟩
      exact ⟨j, hjN, by rw [← h1, ← hj j hjN]; exact hlt⟩
    · rintro ⟨j, hjN, hlt⟩
      exact ⟨j, hjN, by rw [h1, hj j hjN]; exact hlt⟩
  have key : (2:ℝ) ^ (-u) * (2:ℝ) ^ u = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  calc mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω)
      = ex μ (fun ω => ind (RatioAt μ s g gF N u v) ω * ind (fun x => s x = v) ω) := by
        unfold mass
        apply ex_congr
        intro ω
        rw [ind_and]; ring
    _ = ex μ (fun ω => ind (RatioAt μ s g gF N u v) ω * pv μ gF s v ω) :=
        (ex_mul_cavg hμ (meas_ind measA) (ind fun x => s x = v)).symm
    _ ≤ ex μ (fun ω => (2:ℝ) ^ (-u) * pmax μ s g N v ω) := by
        apply ex_mono hμ
        intro ω
        by_cases hω : RatioAt μ s g gF N u v ω
        · rw [ind_pos hω, one_mul]
          obtain ⟨j, hjN, hlt⟩ := hω
          have hle := pv_le_pmax μ s g N v ω hjN
          calc pv μ gF s v ω = (2:ℝ) ^ (-u) * ((2:ℝ) ^ u * pv μ gF s v ω) := by
                rw [← mul_assoc, key, one_mul]
            _ ≤ (2:ℝ) ^ (-u) * pmax μ s g N v ω :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
        · rw [ind_neg hω, zero_mul]
          exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pmax_nonneg hμ s g N v ω)
    _ = (2:ℝ) ^ (-u) * ex μ (pmax μ s g N v) := ex_const_mul _ _ _

theorem ex_pmax_le {γ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (N : ℕ) (v : κ)
    (hm : 0 < mass μ (fun x => s x = v)) :
    ex μ (pmax μ s g N v) ≤ mass μ (fun x => s x = v) *
      (1 + Real.log (mass μ (fun _ => True) / mass μ (fun x => s x = v))) := by
  rw [ex_eq_integral_mass μ (pmax μ s g N v) (pmax_nonneg hμ s g N v) (pmax_le_one hμ s g N v)]
  exact integral_tail_le _ (antitone_mass_gt hμ _) _ _ hm (mass_le_univ hμ _)
    (fun t _ => mass_pmax_gt_le hμ s g hnest N v t) (fun _ => mass_le_univ hμ _)

theorem mass_ratioExc_le_of_vals {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ) (T : Finset κ) (hT : T.card ≤ 2 ^ B)
    (hvals : ∀ x, μ x ≠ 0 → s x ∈ T) (u : ℝ) :
    mass μ (RatioExc μ s g gF N u) ≤ ratioBound B u * mass μ (fun _ => True) := by
  classical
  have hsplit : mass μ (RatioExc μ s g gF N u) ≤
      ∑ v ∈ T, mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω) := by
    unfold mass ex
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ω _
    rw [← Finset.mul_sum]
    by_cases hμω : μ ω = 0
    · simp [hμω]
    · apply mul_le_mul_of_nonneg_left _ (hμ ω)
      by_cases hE : RatioExc μ s g gF N u ω
      · rw [ind_pos hE]
        calc (1:ℝ) = ind (fun ω' => s ω' = s ω ∧ RatioAt μ s g gF N u (s ω) ω') ω :=
              (ind_pos (E := fun ω' => s ω' = s ω ∧ RatioAt μ s g gF N u (s ω) ω')
                ⟨rfl, hE⟩).symm
          _ ≤ ∑ v ∈ T, ind (fun ω' => s ω' = v ∧ RatioAt μ s g gF N u v ω') ω :=
              Finset.single_le_sum
                (f := fun v => ind (fun ω' => s ω' = v ∧ RatioAt μ s g gF N u v ω') ω)
                (fun v _ => ind_nonneg _ _) (hvals ω hμω)
      · rw [ind_neg hE]
        exact Finset.sum_nonneg fun v _ => ind_nonneg _ _
  have hsum : ∑ v ∈ T, mass μ (fun x => s x = v) ≤ mass μ (fun _ => True) := by
    unfold mass ex
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ω _
    rw [← Finset.mul_sum, ind_pos (E := fun _ => True) trivial]
    apply mul_le_mul_of_nonneg_left _ (hμ ω)
    by_cases hsT : s ω ∈ T
    · rw [Finset.sum_eq_single_of_mem (s ω) hsT
        (fun v _ hv => ind_neg (E := fun x => s x = v) (fun h => hv h.symm))]
      exact ind_le_one _ _
    · rw [Finset.sum_eq_zero (fun v hv => ind_neg (E := fun x => s x = v)
        (fun h => hsT (h ▸ hv)))]
      norm_num
  have hval : ∀ v ∈ T, mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω) ≤
      (2:ℝ) ^ (-u) * (mass μ (fun x => s x = v) *
        (1 + Real.log (mass μ (fun _ => True) / mass μ (fun x => s x = v)))) := by
    intro v _
    rcases (mass_nonneg hμ (fun x => s x = v)).lt_or_eq with hmpos | hm0
    · exact le_trans (mass_val_ratio_le hμ s g gF N hF u v)
        (mul_le_mul_of_nonneg_left (ex_pmax_le hμ s g hnest N v hmpos)
          (Real.rpow_nonneg (by norm_num) _))
    · have h1 : mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω) ≤
          mass μ (fun x => s x = v) := mass_mono hμ (fun _ h => h.1)
      rw [← hm0] at h1 ⊢
      simpa using h1
  calc mass μ (RatioExc μ s g gF N u)
      ≤ ∑ v ∈ T, mass μ (fun ω => s ω = v ∧ RatioAt μ s g gF N u v ω) := hsplit
    _ ≤ ∑ v ∈ T, (2:ℝ) ^ (-u) * (mass μ (fun x => s x = v) *
          (1 + Real.log (mass μ (fun _ => True) / mass μ (fun x => s x = v)))) :=
        Finset.sum_le_sum hval
    _ = (2:ℝ) ^ (-u) * ∑ v ∈ T, mass μ (fun x => s x = v) *
          (1 + Real.log (mass μ (fun _ => True) / mass μ (fun x => s x = v))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2:ℝ) ^ (-u) * (mass μ (fun _ => True) * (1 + (B:ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left
          (entropy_sum_le T (fun v => mass μ (fun x => s x = v)) _ B
            (fun v _ => mass_nonneg hμ _) (fun v _ => mass_le_univ hμ _) hsum hT)
          (Real.rpow_nonneg (by norm_num) _)
    _ = ratioBound B u * mass μ (fun _ => True) := by
        unfold ratioBound; ring

theorem info_of_not_ratioExc {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Ω → κ)
    (g : ℕ → Ω → γ) (gF : Ω → δ) (N : ℕ) (u : ℝ) {ω : Ω} (hω : 0 < μ ω)
    (hne : ¬ RatioExc μ s g gF N u ω) {j : ℕ} (hj : j ≤ N) :
    -Real.logb 2 (pv μ gF s (s ω) ω) - u ≤ -Real.logb 2 (pv μ (g j) s (s ω) ω) := by
  have hratio : pv μ (g j) s (s ω) ω ≤ (2:ℝ) ^ u * pv μ gF s (s ω) ω := by
    unfold RatioExc at hne
    push Not at hne
    exact hne j hj
  have hF_pos : 0 < pv μ gF s (s ω) ω := pv_own_pos hμ gF s hω
  have hj_pos : 0 < pv μ (g j) s (s ω) ω := pv_own_pos hμ (g j) s hω
  have h2u : (0:ℝ) < (2:ℝ) ^ u := Real.rpow_pos_of_pos (by norm_num) _
  have hle : Real.logb 2 (pv μ (g j) s (s ω) ω) ≤
      Real.logb 2 ((2:ℝ) ^ u * pv μ gF s (s ω) ω) :=
    Real.logb_le_logb_of_le (by norm_num) hj_pos hratio
  rw [Real.logb_mul h2u.ne' hF_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hle
  linarith

end Halving.Likelihood

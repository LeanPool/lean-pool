/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Pseudofunction

/-!
# Hahn–Banach for pseudofunctions (PROOF.md, 1.5)

Every continuous linear functional on the pseudofunctions is `S ↦ ⟨f, S⟩` for some `f` in the Wiener
algebra (`c₀* = ℓ¹`). So a pseudofunction `T` that is not in the closure of a subspace `V` has
`⟨f, T⟩ ≠ 0` for some `f` that annihilates `V`. This is how approximations are proved later: in the
push-off lemma (8.3) and in the splitting theorem (9.4).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

open scoped ZeroAtInfty

/-- The unit vector `δ_m`: the pseudofunction with the coefficient `1` at `m` and `0` elsewhere. -/
noncomputable def δ (m : ℤ) : PF :=
  show C₀(ℤ, ℂ) from
    { toFun := fun n => if n = m then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(finite_singleton m).compl_mem_cofinite] with n hn
        rw [ite_eq_right (by simpa using hn)] }
/-- The coefficients of `δ_m`: `1` at `m`, and `0` elsewhere. -/
theorem δ_apply (m n : ℤ) : δ m n = if n = m then 1 else 0 := rfl

/-- The coefficients of a finite sum of pseudofunctions are the sums of the coefficients. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (T : ι → PF) (n : ℤ) :
    (∑ i ∈ s, T i) n = ∑ i ∈ s, T i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Every pseudofunction is the sum `∑ S(m) δ_m`, in norm. -/
theorem hasSum_δ (S : PF) : HasSum (fun m : ℤ => S m • δ m) S := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ n : ℤ in cofinite, ‖S n‖ < ε / 2 := by
    have := (tendsto_cofinite S).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hfin : {n : ℤ | ¬ ‖S n‖ < ε / 2}.Finite := h1
  refine ⟨hfin.toFinset, fun Λ hΛ => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_apply (C := ε / 2) (by positivity) fun n => ?_) (by linarith)
  have e : (∑ m ∈ Λ, S m • δ m - S) n = (∑ m ∈ Λ, S m • δ m) n - S n := rfl
  rw [e, sum_apply]
  simp only [PF_smul_apply, δ_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · simp only [sub_self, norm_zero, ge_iff_le]
    positivity
  · rw [zero_sub, norm_neg]
    by_contra hcon
    exact hn (hΛ (by simpa using le_of_lt (not_le.mp hcon)))

/-- (1.5 a) Every continuous linear functional on the pseudofunctions is `S ↦ ⟨f, S⟩` for some `f`
in the Wiener algebra. -/
theorem exists_repr (L : PF →L[ℂ] ℂ) : ∃ f : Wiener, ∀ S : PF, pair f S = L S := by
  have hsum : Summable fun m : ℤ => ‖L (δ (-m))‖ := by
    refine summable_of_sum_le (c := ‖L‖) (fun _ => norm_nonneg _) fun Λ => ?_
    let u : ℤ → ℂ := fun m =>
      if L (δ (-m)) = 0 then 0 else (starRingEnd ℂ) (L (δ (-m))) / ‖L (δ (-m))‖
    have hu : ∀ m, ‖u m‖ ≤ 1 := fun m => by
      simp only [u]; split_ifs with h
      · simp
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr h)]
    have hu2 : ∀ m, u m * L (δ (-m)) = (‖L (δ (-m))‖ : ℂ) := fun m => by
      simp only [u]; split_ifs with h
      · simp [h]
      · have h' : (‖L (δ (-m))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp
    have h1 : L (∑ m ∈ Λ, u m • δ (-m)) = ((∑ m ∈ Λ, ‖L (δ (-m))‖ : ℝ) : ℂ) := by
      rw [map_sum]; push_cast
      exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, hu2]
    have h2 : ‖∑ m ∈ Λ, u m • δ (-m)‖ ≤ 1 := by
      refine norm_le_of_apply zero_le_one fun n => ?_
      rw [sum_apply]
      simp only [PF_smul_apply, δ_apply, mul_ite, mul_one, mul_zero]
      have : ∀ m ∈ Λ, (if n = -m then u m else 0) = if m = -n then u m else 0 := fun m _ => by
        congr 1; simp only [eq_iff_iff]; constructor <;> intro h <;> omega
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs
      · exact hu _
      · simp
    have h3 := L.le_opNorm (∑ m ∈ Λ, u m • δ (-m))
    rw [h1, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h3
    exact h3.trans (by simpa using mul_le_mul_of_nonneg_left h2 (norm_nonneg L))
  obtain ⟨f, -, -, hf⟩ := exists_wiener_of_series (fun m : ℤ => L (δ (-m))) id hsum
  have hf' : ∀ k, coeff f k = L (δ (-k)) := fun k => by
    refine (hf k).unique ?_
    have := hasSum_ite_eq k (L (δ (-k)))
    have e : (fun i : ℤ => if id i = k then L (δ (-i)) else 0) =
        fun i => if i = k then L (δ (-k)) else 0 := funext fun i => by
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    rw [e]; exact this
  refine ⟨f, fun S => ?_⟩
  have h1 := (hasSum_smul_apply f S 0)
  have h2 := (hasSum_δ S).mapL L
  have h3 : HasSum (fun k : ℤ => coeff f k * S (0 - k)) (L S) := by
    rw [← (Equiv.neg ℤ).hasSum_iff] at h2
    have e : (fun k : ℤ => coeff f k * S (0 - k)) =
        (fun b : ℤ => L (S b • δ b)) ∘ (Equiv.neg ℤ) := funext fun k => by
      change _ = L (S (-k) • δ (-k))
      rw [map_smul, smul_eq_mul, hf', zero_sub, mul_comm]
    rw [e]; exact h2
  exact h1.unique h3

/-- (1.5) Hahn–Banach together with `c₀* = ℓ¹`: if `T` is not in the closure of the subspace `V`,
some `f` has `⟨f, T⟩ ≠ 0` and `⟨f, R⟩ = 0` for all `R ∈ V`. -/
theorem exists_pair_ne_zero (V : Submodule ℂ PF) (T : PF) (hT : T ∉ closure (V : Set PF)) :
    ∃ f : Wiener, pair f T ≠ 0 ∧ ∀ R ∈ V, pair f R = 0 := by
  have hconv : Convex ℝ (closure (V : Set PF)) := (V.restrictScalars ℝ).convex.closure
  obtain ⟨L, u, h1, h2⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hT
  have hu : 0 < u := by
    have := h1 0 (subset_closure V.zero_mem); simpa using this
  have hV : ∀ R ∈ V, L R = 0 := by
    intro R hR
    by_contra hne
    have hn : (0 : ℝ) < Complex.normSq (L R) := Complex.normSq_pos.mpr hne
    have h3 := h1 (((u / Complex.normSq (L R) : ℝ) : ℂ) • ((starRingEnd ℂ) (L R) • R))
      (subset_closure (V.smul_mem _ (V.smul_mem _ hR)))
    have h4 : L (((u / Complex.normSq (L R) : ℝ) : ℂ) • ((starRingEnd ℂ) (L R) • R)) = (u : ℂ) := by
      rw [L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, mul_comm ((starRingEnd ℂ) (L R)),
        Complex.mul_conj, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn.ne']
    rw [h4] at h3
    simp at h3
  obtain ⟨f, hf⟩ := exists_repr L
  refine ⟨f, ?_, fun R hR => by rw [hf, hV R hR]⟩
  rw [hf]; intro h; rw [h] at h2; simp at h2; linarith

end Uniq

/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeakVarianceCore

/-! # Finite energy identities and binned selection -/

@[expose] public section
namespace FourierBank

namespace WeakSelectionCore
open scoped BigOperators
open WeakVarianceCore

variable {ι τ σ : Type*} [Fintype ι] [Fintype τ] [Fintype σ]

/-- The weighted squared norm `∑ i, w i * normSq (z i)`. -/
def energy (w : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i, w i * Complex.normSq (z i)

theorem energy_nonneg (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ energy w z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _))

theorem energy_bound (w : ι → ℝ) (z : ι → ℂ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M) (hz : ∀ i, ‖z i‖ ≤ 1) :
    energy w z ≤ M := by
  calc
    energy w z ≤ ∑ i, w i := by
      unfold energy
      apply Finset.sum_le_sum
      intro i _
      have hs : Complex.normSq (z i) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z i), hz i]
      simpa using mul_le_mul_of_nonneg_left hs (hw i)
    _ ≤ M := hwM

private theorem lin_norm_le (w : ι → ℝ) (h z : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, ‖h i‖ ≤ 1) :
    ‖lin w h z‖ ≤ ∑ i, w i*‖z i‖ := by
  unfold lin
  calc
    ‖∑ i, (w i : ℂ)*h i*z i‖ ≤ ∑ i, ‖(w i : ℂ)*h i*z i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      have hh' : w i * ‖h i‖ ≤ w i := by
        simpa using mul_le_mul_of_nonneg_left (hh i) (hw i)
      exact mul_le_mul_of_nonneg_right hh' (norm_nonneg _)

/-- A bounded multiplier test has squared magnitude at most mass times vector energy. -/
theorem lin_sq_le_energy (w : ι → ℝ) (h z : ι → ℂ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, ‖h i‖ ≤ 1) (hwM : ∑ i, w i ≤ M) :
    Complex.normSq (lin w h z) ≤ M * energy w z := by
  have hl := lin_norm_le w h z hw hh
  have hsum : 0 ≤ ∑ i, w i*‖z i‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (norm_nonneg _))
  calc
    Complex.normSq (lin w h z) = ‖lin w h z‖^2 := Complex.normSq_eq_norm_sq _
    _ ≤ (∑ i, w i*‖z i‖)^2 := (sq_le_sq₀ (norm_nonneg _) hsum).mpr hl
    _ ≤ (∑ i, w i)*(∑ i, w i*‖z i‖^2) := weighted_CS w (fun i => ‖z i‖) hw
    _ = (∑ i, w i) * energy w z := by simp [energy, Complex.normSq_eq_norm_sq]
    _ ≤ M * energy w z :=
      mul_le_mul_of_nonneg_right hwM (energy_nonneg w z hw)

/-- Squared mean energy telescopes exactly across a finite mixture. -/
theorem energy_variance_identity (w : ι → ℝ) (q : σ → ℝ) (m : σ → ι → ℂ)
    (hq1 : ∑ s, q s = 1) :
    (∑ s, q s * energy w (fun i => m s i - vecMean q m i)) =
      (∑ s, q s*energy w (m s)) - energy w (vecMean q m) := by
  unfold energy
  have hleft :
      (∑ s, q s * ∑ i, w i * Complex.normSq (m s i - vecMean q m i)) =
      ∑ i, w i * variance q (fun s => m s i) := by
    simp only [variance, vecMean, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hleft]
  simp only [variance_second_moment q _ hq1, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Weak variance of the child means is bounded by mass times mean-energy gain. -/
theorem test_variance_le_energy_gain (w : ι → ℝ) (h : ι → ℂ)
    (q : σ → ℝ) (m : σ → ι → ℂ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M) (hh : ∀ i, ‖h i‖ ≤ 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) :
    variance q (fun s => lin w h (m s)) ≤
      M * ((∑ s, q s * energy w (m s)) - energy w (vecMean q m)) := by
  rw [variance_linear_centered, ← energy_variance_identity w q m hq1]
  have he (s : σ) :
      Complex.normSq (lin w h (fun i => m s i - vecMean q m i)) ≤
        M * energy w (fun i => m s i - vecMean q m i) :=
    lin_sq_le_energy w h _ M hw hh hwM
  calc
    _ ≤ ∑ s, q s * (M * energy w (fun i => m s i - vecMean q m i)) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (he s) (hq s))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

omit [Fintype ι] in
theorem vecMean_joint (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → ι → ℂ) :
    vecMean (joint q p) (fun st i => a st.1 st.2 i) =
      vecMean q (fun s => vecMean (p s) (a s)) := by
  funext i
  exact joint_mean q p (fun s t => a s t i)

/-- A split reducing within-bin scalar variance below α²/8 gains at least
α²/(2M) in the weighted squared vector-mean energy. All finite probabilities,
complex tests, conditional laws, and sum exchanges are explicit. -/
theorem split_energy_gain (w : ι → ℝ) (h : ι → ℂ)
    (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → ι → ℂ)
    (M α : ℝ) (hM : 0 < M)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M) (hh : ∀ i, ‖h i‖ ≤ 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp1 : ∀ s, ∑ t, p s t = 1)
    (hparent : α ^ 2 < variance (joint q p) (fun st => lin w h (a st.1 st.2)))
    (hwithin : ∀ s, variance (p s) (fun t => lin w h (a s t)) ≤ α ^ 2 / 8) :
    α^2/(2*M) ≤
      (∑ s, q s * energy w (vecMean (p s) (a s))) -
       energy w (vecMean (joint q p) (fun st i => a st.1 st.2 i)) := by
  let X : σ → τ → ℂ := fun s t => lin w h (a s t)
  let m : σ → ι → ℂ := fun s => vecMean (p s) (a s)
  have hmX : (fun s => cmean (p s) (X s)) = fun s => lin w h (m s) := by
    funext s
    exact lin_mean w h (p s) (a s)
  have htot := variance_mixture_identity q p X hq1 hp1
  rw [hmX] at htot
  have hinside : (∑ s, q s * variance (p s) (X s)) ≤ α^2/8 := by
    calc
      _ ≤ ∑ s, q s * (α^2/8) := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hwithin s) (hq s))
      _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]
  have hout : α^2/2 ≤ variance q (fun s => lin w h (m s)) := by
    change α^2 < variance (joint q p) (fun st => X st.1 st.2) at hparent
    rw [htot] at hparent
    nlinarith [sq_nonneg α]
  have hgain := test_variance_le_energy_gain w h q m M hw hwM hh hq hq1
  rw [vecMean_joint]
  change α^2/(2*M) ≤ (∑ s, q s * energy w (m s)) - energy w (vecMean q m)
  apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
  nlinarith only [hout, hgain]

/-- Greedy heavy child with energy gain, avoiding an expected-depth tree.
Give small children total possible contribution ≤g/4; at least one
remaining child must increase energy by at least g/2. -/
theorem heavy_energetic_child (q E : σ → ℝ) (parent M g β : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hparent0 : 0 ≤ parent) (hE : ∀ s, E s ≤ M) (hM : 0 ≤ M)
    (hg : 0 < g) (hβ : 0 ≤ β)
    (hbudget : (Fintype.card σ : ℝ) * β * M ≤ g / 4)
    (hgain : g ≤ ∑ s, q s * (E s - parent)) :
    ∃ s, β ≤ q s ∧ g/2 ≤ E s-parent := by
  by_contra hn
  have hpoint (s : σ) : q s*(E s-parent) ≤ β*M+q s*(g/2) := by
    by_cases hsmall : q s < β
    · have he : E s-parent ≤ M := by linarith [hE s]
      have h1 : q s*(E s-parent) ≤ β*M :=
        (mul_le_mul_of_nonneg_left he (hq s)).trans
          (mul_le_mul_of_nonneg_right hsmall.le hM)
      have h2 : 0 ≤ q s*(g/2) := mul_nonneg (hq s) (div_nonneg hg.le (by norm_num))
      linarith
    · have hlarge : β ≤ q s := le_of_not_gt hsmall
      have he : E s-parent < g/2 := by
        by_contra he
        exact hn ⟨s,hlarge,le_of_not_gt he⟩
      have h1 := mul_le_mul_of_nonneg_left he.le (hq s)
      have h2 : 0 ≤ β*M := mul_nonneg hβ hM
      linarith
  have hall : (∑ s, q s*(E s-parent)) ≤ ∑ s, (β*M+q s*(g/2)) :=
    Finset.sum_le_sum (fun s _ => hpoint s)
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hq1, one_mul] at hall
  nlinarith only [hgain, hall, hbudget, hg]

/-- Repeated heavy-child selection terminates by a bounded energy increase;
no tree counting or expected-depth argument is needed. -/
theorem bounded_greedy_descent {α : Type*} (terminal : α → Prop)
    (energy mass : α → ℝ) (M step β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hm : ∀ x, 0 ≤ mass x)
    (hE : ∀ x, energy x ≤ M)
    (hnext : ∀ x, ¬ terminal x → ∃ y,
      energy x + step ≤ energy y ∧ β * mass x ≤ mass y)
    (N : ℕ) (x : α) (hbudget : M < energy x + (N : ℝ) * step) :
    ∃ y, terminal y ∧ β^N*mass x ≤ mass y := by
  induction N generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hbudget
    exact False.elim (not_lt_of_ge (hE x) hbudget)
  | succ N ih =>
    by_cases hx : terminal x
    · refine ⟨x,hx,?_⟩
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hβ0 hβ1) (hm x)
    · obtain ⟨y,hyE,hym⟩ := hnext x hx
      have hybudget : M < energy y + (N:ℝ)*step := by
        push_cast at hbudget
        linarith
      obtain ⟨z,hz,hzm⟩ := ih y hybudget
      refine ⟨z,hz,?_⟩
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hym (pow_nonneg hβ0 _)).trans hzm

/-- Translating a scalar random variable preserves its variance. -/
theorem variance_shift (p : τ → ℝ) (X : τ → ℂ) (c : ℂ)
    (hp1 : ∑ t, p t = 1) :
    variance p (fun t => X t - c) = variance p X := by
  have hp1c : (∑ t, (p t : ℂ)) = 1 := by exact_mod_cast hp1
  have hm : cmean p (fun t => X t - c) = cmean p X - c := by
    simp [cmean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1c]
  unfold variance
  rw [hm]
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  ring

theorem variance_le_deviation (p : τ → ℝ) (X : τ → ℂ) (c : ℂ)
    (hp1 : ∑ t, p t = 1) :
    variance p X ≤ ∑ t, p t * Complex.normSq (X t-c) := by
  rw [← variance_shift p X c hp1, variance_second_moment _ _ hp1]
  exact sub_le_self _ (Complex.normSq_nonneg _)

section Partitions
variable {β : Type*} [Fintype β] [DecidableEq β] [DecidableEq τ]

/-- The uniform probability weights on the finite set `S`, zero outside it. -/
noncomputable def uniformOn (S : Finset τ) (t : τ) : ℝ :=
  if t ∈ S then 1/(S.card:ℝ) else 0

omit [Fintype τ] in
theorem uniformOn_nonneg (S : Finset τ) (t : τ) : 0 ≤ uniformOn S t := by
  unfold uniformOn
  split_ifs
  · positivity
  · exact le_rfl

theorem uniformOn_sum (S : Finset τ) (hS : S.Nonempty) :
    ∑ t, uniformOn S t = 1 := by
  classical
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  unfold uniformOn
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, hn]

/-- The elements of `S` falling in the bin `b`. -/
def child (S : Finset τ) (bin : τ → β) (b : β) : Finset τ :=
  S.filter (fun t => bin t = b)

omit [Fintype τ] [Fintype β] [DecidableEq τ] in
theorem child_nonempty (S : Finset τ) (bin : τ → β) (b : ↥(S.image bin)) :
    (child S bin b.val).Nonempty := by
  obtain ⟨t,ht,hb⟩ := Finset.mem_image.mp b.property
  exact ⟨t, Finset.mem_filter.mpr ⟨ht,hb⟩⟩

/-- The proportion of elements of `S` lying in the bin `b`. -/
noncomputable def childProb (S : Finset τ) (bin : τ → β) (b : ↥(S.image bin)) : ℝ :=
  ((child S bin b.val).card : ℝ)/(S.card:ℝ)

omit [Fintype τ] [Fintype β] [DecidableEq τ] in
theorem childProb_nonneg (S : Finset τ) (bin : τ → β) (b : ↥(S.image bin)) :
    0 ≤ childProb S bin b := by
  unfold childProb
  positivity

omit [Fintype τ] [Fintype β] in
theorem child_weight_product (S : Finset τ) (hS : S.Nonempty) (bin : τ → β)
    (b : ↥(S.image bin)) (t : τ) :
    childProb S bin b * uniformOn (child S bin b.val) t =
      if t∈S ∧ bin t=b.val then uniformOn S t else 0 := by
  have hc : ((child S bin b.val).card : ℝ) ≠ 0 := by
    exact_mod_cast (child_nonempty S bin b).card_ne_zero
  have hs : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  by_cases h : t∈S ∧ bin t=b.val
  · have ht : t ∈ child S bin b.val := Finset.mem_filter.mpr h
    rw [ite_eq_left h]
    simp only [childProb, uniformOn, ite_eq_left ht, ite_eq_left h.1]
    field_simp
  · have ht : t ∉ child S bin b.val := fun ht => h (Finset.mem_filter.mp ht)
    simp [uniformOn, ht, h]

omit [Fintype τ] [Fintype β] in
theorem child_weight_sum (S : Finset τ) (hS : S.Nonempty) (bin : τ → β) (t : τ) :
    (∑ b : ↥(S.image bin), childProb S bin b * uniformOn (child S bin b.val) t) =
      uniformOn S t := by
  classical
  simp only [child_weight_product S hS bin]
  by_cases ht : t∈S
  · let b0 : ↥(S.image bin) := ⟨bin t, Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩
    have he (b : ↥(S.image bin)) :
        (if t∈S ∧ bin t=b.val then uniformOn S t else 0) =
          if b=b0 then uniformOn S t else 0 := by
      by_cases h : b=b0
      · subst b
        simp [b0, ht]
      · have hne : bin t ≠ b.val := by
          intro he
          apply h
          apply Subtype.ext
          exact he.symm
        simp [ht,hne,h]
    rw [Finset.sum_congr rfl (fun b _ => he b)]
    simp
  · simp [ht, uniformOn]

omit [DecidableEq τ] [Fintype τ] in
omit [Fintype β] in
theorem childProb_sum [Finite τ] (S : Finset τ) (hS : S.Nonempty) (bin : τ → β) :
    ∑ b : ↥(S.image bin), childProb S bin b = 1 := by
  classical
  cases nonempty_fintype τ
  calc
    _ = ∑ b : ↥(S.image bin), ∑ t, childProb S bin b * uniformOn (child S bin b.val) t := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_sum, uniformOn_sum _ (child_nonempty S bin b), mul_one]
    _ = ∑ t, ∑ b : ↥(S.image bin), childProb S bin b * uniformOn (child S bin b.val) t :=
      Finset.sum_comm
    _ = _ := by simp only [child_weight_sum S hS bin, uniformOn_sum S hS]

omit [Fintype β] in
theorem child_joint_mean (S : Finset τ) (hS : S.Nonempty) (bin : τ → β) (X : τ → ℂ) :
    cmean (joint (childProb S bin) (fun b => uniformOn (child S bin b.val)))
      (fun st => X st.2) = cmean (uniformOn S) X := by
  unfold cmean joint
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ b : ↥(S.image bin), ((childProb S bin b * uniformOn (child S bin b.val) t : ℝ) : ℂ)*X
      t) = _
  have hsum : (∑ b : ↥(S.image bin),
      ((childProb S bin b * uniformOn (child S bin b.val) t : ℝ) : ℂ)) = (uniformOn S t : ℂ) := by
    exact_mod_cast child_weight_sum S hS bin t
  rw [← Finset.sum_mul, hsum]

omit [Fintype β] in
theorem child_joint_second_moment (S : Finset τ) (hS : S.Nonempty) (bin : τ → β)
    (X : τ → ℂ) :
    (∑ st, joint (childProb S bin) (fun b => uniformOn (child S bin b.val)) st *
      Complex.normSq (X st.2)) = ∑ t, uniformOn S t * Complex.normSq (X t) := by
  unfold joint
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ b : ↥(S.image bin),
      (childProb S bin b * uniformOn (child S bin b.val) t)*Complex.normSq (X t)) = _
  rw [← Finset.sum_mul, child_weight_sum S hS bin]

omit [Fintype β] in
theorem child_joint_variance (S : Finset τ) (hS : S.Nonempty) (bin : τ → β) (X : τ → ℂ) :
    variance (joint (childProb S bin) (fun b => uniformOn (child S bin b.val)))
      (fun st => X st.2) = variance (uniformOn S) X := by
  rw [variance_second_moment, variance_second_moment _ _ (uniformOn_sum S hS),
    child_joint_mean S hS bin, child_joint_second_moment S hS bin]
  exact joint_sum_one _ _ (childProb_sum S hS bin)
    (fun s => uniformOn_sum _ (child_nonempty S bin s))

omit [Fintype β] in
/-- Bin diameter is sufficient to bound each conditional variance. -/
theorem child_variance_bound (S : Finset τ) (bin : τ → β) (X : τ → ℂ)
    (D : ℝ)
    (hdiam : ∀ t r, t ∈ S → r ∈ S → bin t = bin r →
      Complex.normSq (X t - X r) ≤ D)
    (b : ↥(S.image bin)) :
    variance (uniformOn (child S bin b.val)) X ≤ D := by
  obtain ⟨r,hr⟩ := child_nonempty S bin b
  refine (variance_le_deviation _ X (X r) (uniformOn_sum _ (child_nonempty S bin b))).trans ?_
  calc
    _ ≤ ∑ t, uniformOn (child S bin b.val) t * D := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t∈child S bin b.val
      · have ht' := Finset.mem_filter.mp ht
        have hr' := Finset.mem_filter.mp hr
        exact mul_le_mul_of_nonneg_left (hdiam t r ht'.1 hr'.1
          (ht'.2.trans hr'.2.symm)) (uniformOn_nonneg _ t)
      · simp [uniformOn, ht]
    _ = D := by rw [← Finset.sum_mul, uniformOn_sum _ (child_nonempty S bin b), one_mul]

/-- One actual occupied-bin split: select a heavy bin with a definite
energy increase when a bounded scalar test has large variance. -/
theorem select_heavy_bin (w : ι → ℝ) (a : τ → ι → ℂ) (S : Finset τ)
    (hS : S.Nonempty) (bin : τ → β) (h : ι → ℂ)
    (M α bmass : ℝ) (hM : 0 < M) (hα : 0 < α) (hb : 0 ≤ bmass)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M) (ha : ∀ t i, ‖a t i‖ ≤ 1)
    (hh : ∀ i, ‖h i‖ ≤ 1)
    (hbad : α ^ 2 < variance (uniformOn S) (fun t => lin w h (a t)))
    (hdiam : ∀ t r, t ∈ S → r ∈ S → bin t = bin r →
      Complex.normSq (lin w h (a t) - lin w h (a r)) ≤ α ^ 2 / 8)
    (hbudget : (Fintype.card β : ℝ) * bmass * M ≤ (α ^ 2 / (2 * M)) / 4) :
    ∃ b : ↥(S.image bin), bmass ≤ childProb S bin b ∧
      energy w (vecMean (uniformOn S) a) + α^2/(4*M) ≤
      energy w (vecMean (uniformOn (child S bin b.val)) a) := by
  classical
  let q := childProb S bin
  let p : ↥(S.image bin) → τ → ℝ := fun b => uniformOn (child S bin b.val)
  let A : ↥(S.image bin) → τ → ι → ℂ := fun _ => a
  let E : ↥(S.image bin) → ℝ := fun b => energy w (vecMean (p b) a)
  let parent := energy w (vecMean (uniformOn S) a)
  have hq : ∀ b, 0 ≤ q b := fun b => childProb_nonneg S bin b
  have hq1 : ∑ b, q b = 1 := childProb_sum S hS bin
  have hp1 : ∀ b, ∑ t, p b t = 1 := fun b =>
    uniformOn_sum _ (child_nonempty S bin b)
  have hwithin : ∀ b, variance (p b) (fun t => lin w h (A b t)) ≤ α^2/8 :=
    fun b => child_variance_bound S bin _ _ hdiam b
  have hbad' : α^2 < variance (joint q p) (fun st => lin w h (A st.1 st.2)) := by
    change α^2 < variance (joint (childProb S bin) (fun b => uniformOn (child S bin b.val)))
      (fun st => lin w h (a st.2))
    rw [child_joint_variance S hS bin (fun t => lin w h (a t))]
    exact hbad
  have hm : vecMean (joint q p) (fun st i => A st.1 st.2 i) = vecMean (uniformOn S) a := by
    funext i
    exact child_joint_mean S hS bin (fun t => a t i)
  have hg := split_energy_gain w h q p A M α hM hw hwM hh hq hq1 hp1 hbad' hwithin
  rw [hm] at hg
  change α^2/(2*M) ≤ (∑ b, q b * E b) - parent at hg
  have hparent0 : 0 ≤ parent := energy_nonneg w _ hw
  have hE (b : ↥(S.image bin)) : E b ≤ M :=
    energy_bound w _ M hw hwM (vecMean_bound (p b) a (uniformOn_nonneg _) (hp1 b) ha)
  have hg' : α^2/(2*M) ≤ ∑ b, q b*(E b-parent) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
    exact hg
  have hcard : (Fintype.card ↥(S.image bin):ℝ) ≤ (Fintype.card β:ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_univ (S.image bin)
  have hbudget' : (Fintype.card ↥(S.image bin):ℝ)*bmass*M ≤ (α^2/(2*M))/4 := by
    calc
      _ ≤ (Fintype.card β:ℝ)*bmass*M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hb) hM.le
      _ ≤ _ := hbudget
  obtain ⟨b,hbq,hbe⟩ := heavy_energetic_child q E parent M (α^2/(2*M)) bmass
    hq hq1 hparent0 hE hM.le (by positivity) hb hbudget' hg'
  refine ⟨b,hbq,?_⟩
  change parent + α^2/(4*M) ≤ E b
  have he : (α^2/(2*M))/2 = α^2/(4*M) := by ring
  rw [he] at hbe
  linarith

omit [DecidableEq β] in
/-- Full finite weak selection from a diameter-bounded finite binning
procedure. The next section supplies the actual square-grid procedure. -/
theorem weak_selection_from_bins (w : ι → ℝ) (a : τ → ι → ℂ)
    (S0 : Finset τ) (hS0 : S0.Nonempty)
    (M α bmass : ℝ) (hM : 0 < M) (hα : 0 < α)
    (hb0 : 0 ≤ bmass) (hb1 : bmass ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M) (ha : ∀ t i, ‖a t i‖ ≤ 1)
    (hbin : ∀ h : ι → ℂ, (∀ i, ‖h i‖ ≤ 1) →
      ∃ bin : τ → β, ∀ t r, bin t=bin r →
        Complex.normSq (lin w h (a t)-lin w h (a r)) ≤ α^2/8)
    (hbudget : (Fintype.card β:ℝ)*bmass*M ≤ (α^2/(2*M))/4)
    (N : ℕ) (hN : M < (N:ℝ)*(α^2/(4*M))) :
    ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧ weakVariance w (uniformOn S) a (α^2) ∧
      bmass^N ≤ (S.card:ℝ)/(S0.card:ℝ) := by
  classical
  classical
  let State := {S : Finset τ // S⊆S0 ∧ S.Nonempty}
  let terminal : State → Prop := fun S => weakVariance w (uniformOn S.val) a (α^2)
  let E : State → ℝ := fun S => energy w (vecMean (uniformOn S.val) a)
  let mass : State → ℝ := fun S => (S.val.card:ℝ)/(S0.card:ℝ)
  have hmass (S : State) : 0 ≤ mass S := by
    unfold mass
    positivity
  have hE (S : State) : E S ≤ M :=
    energy_bound w _ M hw hwM (vecMean_bound (uniformOn S.val) a
      (uniformOn_nonneg _) (uniformOn_sum _ S.property.2) ha)
  have hE0 (S : State) : 0 ≤ E S := energy_nonneg w _ hw
  have hnext (S : State) : ¬terminal S → ∃ childS : State,
      E S + α^2/(4*M) ≤ E childS ∧ bmass*mass S ≤ mass childS := by
    intro hs
    change ¬weakVariance w (uniformOn S.val) a (α^2) at hs
    unfold weakVariance at hs
    push Not at hs
    obtain ⟨h,hh,hbad⟩ := hs
    obtain ⟨bin,hdiam⟩ := hbin h hh
    obtain ⟨b,hbq,hbe⟩ := select_heavy_bin w a S.val S.property.2 bin h M α bmass
      hM hα hb0 hw hwM ha hh hbad (fun t r _ _ => hdiam t r) hbudget
    let childSet := child S.val bin b.val
    have hsub : childSet⊆S.val := Finset.filter_subset _ _
    have hne : childSet.Nonempty := child_nonempty S.val bin b
    let childS : State := ⟨childSet,hsub.trans S.property.1,hne⟩
    refine ⟨childS,hbe,?_⟩
    have hs0 : (S0.card:ℝ) ≠ 0 := by exact_mod_cast hS0.card_ne_zero
    have hsS : (S.val.card:ℝ) ≠ 0 := by exact_mod_cast S.property.2.card_ne_zero
    change bmass*((S.val.card:ℝ)/(S0.card:ℝ)) ≤ (childSet.card:ℝ)/(S0.card:ℝ)
    change bmass ≤ (childSet.card:ℝ)/(S.val.card:ℝ) at hbq
    have hm' := mul_le_mul_of_nonneg_right hbq
      (by positivity : 0 ≤ (S.val.card:ℝ)/(S0.card:ℝ))
    refine hm'.trans_eq ?_
    field_simp
  let start : State := ⟨S0,Finset.Subset.rfl,hS0⟩
  have hN' : M < E start + (N:ℝ)*(α^2/(4*M)) := by linarith [hE0 start]
  obtain ⟨S,hterm,hfrac⟩ := bounded_greedy_descent terminal E mass M (α^2/(4*M))
    bmass hb0 hb1 hmass hE hnext N start hN'
  have hstart : mass start = 1 := by
    change (S0.card:ℝ)/(S0.card:ℝ) = 1
    exact div_self (by exact_mod_cast hS0.card_ne_zero)
  rw [hstart, mul_one] at hfrac
  exact ⟨S.val,S.property.1,S.property.2,hterm,hfrac⟩

end Partitions

/-- Square-grid bin coordinate. The modulo is inactive on the bounded range. -/
noncomputable def gridCoord (N : ℕ) (α x : ℝ) : Fin (2*N+1) :=
  Fin.ofNat (2*N+1) ((⌊4*x/α⌋ + (N:ℤ)).toNat)

theorem gridCoord_val (N : ℕ) (α M x : ℝ) (hα : 0 < α)
    (hN : 4 * M / α < (N : ℝ)) (hx : |x| ≤ M) :
    (gridCoord N α x).val = (⌊4*x/α⌋ + (N:ℤ)).toNat := by
  have hx' := abs_le.mp hx
  have hupper : 4*x/α < (N:ℝ) :=
    (div_le_div_of_nonneg_right (by linarith : 4*x ≤ 4*M) hα.le).trans_lt hN
  have hlow : -(N:ℝ) ≤ 4*x/α := by
    have h1 : - (4*M/α) ≤ 4*x/α := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    linarith
  have huZ : ⌊4*x/α⌋ < (N:ℤ) := (Int.floor_lt).2 (by exact_mod_cast hupper)
  have hlZ : -(N:ℤ) ≤ ⌊4*x/α⌋ := (Int.le_floor).2 (by exact_mod_cast hlow)
  have ht : (⌊4*x/α⌋ + (N:ℤ)).toNat < 2*N+1 := by omega
  unfold gridCoord
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht]

theorem gridCoord_floor_eq (N : ℕ) (α M x y : ℝ) (hα : 0 < α)
    (hN : 4 * M / α < (N : ℝ)) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (he : gridCoord N α x = gridCoord N α y) :
    ⌊4*x/α⌋ = ⌊4*y/α⌋ := by
  have heval := congrArg Fin.val he
  rw [gridCoord_val N α M x hα hN hx, gridCoord_val N α M y hα hN hy] at heval
  have hlo (u : ℝ) (hu : |u| ≤ M) : 0 ≤ ⌊4*u/α⌋ + (N:ℤ) := by
    have hu' := (abs_le.mp hu).1
    have h1 : -(4*M/α) ≤ 4*u/α := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have hl : -(N:ℝ) ≤ 4*u/α := by linarith
    have hf : -(N:ℤ) ≤ ⌊4*u/α⌋ := (Int.le_floor).2 (by exact_mod_cast hl)
    omega
  have hxZ := Int.toNat_of_nonneg (hlo x hx)
  have hyZ := Int.toNat_of_nonneg (hlo y hy)
  omega

theorem same_floor_distance (α x y : ℝ) (hα : 0 < α)
    (he : ⌊4 * x / α⌋ = ⌊4 * y / α⌋) : |x-y| ≤ α/4 := by
  have hx1 := Int.floor_le (4*x/α)
  have hx2 := Int.lt_floor_add_one (4*x/α)
  have hy1 := Int.floor_le (4*y/α)
  have hy2 := Int.lt_floor_add_one (4*y/α)
  rw [he] at hx1 hx2
  have hxy : (4*x-4*y)/α < 1 := by
    rw [sub_div]
    linarith
  have hyx : (4*y-4*x)/α < 1 := by
    rw [sub_div]
    linarith
  have hxy' := (div_lt_iff₀ hα).mp hxy
  have hyx' := (div_lt_iff₀ hα).mp hyx
  apply abs_le.mpr
  constructor <;> linarith

/-- The two-dimensional grid bin of a complex number, from the grid coordinates of its real and
imaginary parts. -/
noncomputable def complexBin (N : ℕ) (α : ℝ) (z : ℂ) :
    Fin (2*N+1) × Fin (2*N+1) :=
  (gridCoord N α z.re, gridCoord N α z.im)

theorem complexBin_diameter (N : ℕ) (α M : ℝ) (z w : ℂ)
    (hα : 0 < α) (hN : 4 * M / α < (N : ℝ))
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M)
    (he : complexBin N α z = complexBin N α w) :
    Complex.normSq (z-w) ≤ α^2/8 := by
  have hre : gridCoord N α z.re = gridCoord N α w.re := congrArg Prod.fst he
  have him : gridCoord N α z.im = gridCoord N α w.im := congrArg Prod.snd he
  have hre' := same_floor_distance α z.re w.re hα
    (gridCoord_floor_eq N α M _ _ hα hN ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) hre)
  have him' := same_floor_distance α z.im w.im hα
    (gridCoord_floor_eq N α M _ _ hα hN ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) him)
  have hre'' : (z.re - w.re)^2 ≤ (α/4)^2 := by
    have h := abs_le.mp hre'
    nlinarith [mul_nonneg (by linarith : 0 ≤ α/4-(z.re-w.re))
      (by linarith : 0 ≤ α/4+(z.re-w.re))]
  have him'' : (z.im - w.im)^2 ≤ (α/4)^2 := by
    have h := abs_le.mp him'
    nlinarith [mul_nonneg (by linarith : 0 ≤ α/4-(z.im-w.im))
      (by linarith : 0 ≤ α/4+(z.im-w.im))]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith only [hre'', him'']

theorem bounded_lin_norm (w : ι → ℝ) (h z : ι → ℂ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖lin w h z‖ ≤ M := by
  refine (lin_norm_le w h z hw hh).trans ?_
  calc
    _ ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_left (hz i) (hw i)
    _ ≤ _ := hwM

omit [Fintype τ] in
/-- The concrete square-grid procedure for every bounded scalar test. -/
theorem finite_grid_proc (w : ι → ℝ) (a : τ → ι → ℂ) (M α : ℝ) (N : ℕ)
    (hα : 0 < α) (hN : 4 * M / α < (N : ℝ))
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) :
    ∀ h : ι → ℂ, (∀ i, ‖h i‖ ≤ 1) →
      ∃ bin : τ → (Fin (2*N+1) × Fin (2*N+1)), ∀ t r, bin t=bin r →
        Complex.normSq (lin w h (a t)-lin w h (a r)) ≤ α^2/8 := by
  intro h hh
  use fun t => complexBin N α (lin w h (a t))
  intro t r he
  exact complexBin_diameter N α M _ _ hα hN
    (bounded_lin_norm w h (a t) M hw hwM hh (ha t))
    (bounded_lin_norm w h (a r) M hw hwM hh (ha r)) he

theorem weak_selection_explicit [DecidableEq τ] (w : ι → ℝ) (a : τ → ι → ℂ)
    (S0 : Finset τ) (hS0 : S0.Nonempty) (M α : ℝ)
    (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) :
    let G := ⌈4*M/α⌉₊ + 1
    let K : ℕ := (2*G+1)^2
    let b := α^2/(8*M^2*(K:ℝ))
    let N := ⌈4*M^2/α^2⌉₊ + 1
    ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧ weakVariance w (uniformOn S) a (α^2) ∧
      b^N ≤ (S.card:ℝ)/(S0.card:ℝ) := by
  classical
  dsimp
  let G := ⌈4*M/α⌉₊ + 1
  let K := (2*G+1)^2
  let b := α^2/(8*M^2*(K:ℝ))
  let N := ⌈4*M^2/α^2⌉₊ + 1
  change ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧
    weakVariance w (uniformOn S) a (α^2) ∧ b^N ≤ (S.card:ℝ)/(S0.card:ℝ)
  have hMp : 0 < M := by linarith
  have hG : 4*M/α < (G:ℝ) := by
    dsimp [G]
    push_cast
    linarith [Nat.le_ceil (4*M/α)]
  have hK : 1 ≤ (K:ℝ) := by
    have : 1 ≤ K := by dsimp [K]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*M^2*(K:ℝ))).2
    have hm2 : 1 ≤ M^2 := by nlinarith
    have ha2 : α^2 ≤ 1 := by nlinarith
    have hprod : 1 ≤ M^2*(K:ℝ) := calc
      1 ≤ (K:ℝ) := hK
      _ ≤ M^2*(K:ℝ) := by simpa using mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ (K:ℝ))
    nlinarith
  have hcard : Fintype.card (Fin (2*G+1) × Fin (2*G+1)) = K := by
    simp [K, pow_two]
  have hbudget : (Fintype.card (Fin (2*G+1) × Fin (2*G+1)):ℝ)*b*M ≤ (α^2/(2*M))/4 := by
    rw [hcard]
    dsimp [b]
    have hKp : 0 < (K:ℝ) := by linarith
    field_simp
    ring_nf
    norm_num
  have hN : M < (N:ℝ)*(α^2/(4*M)) := by
    have hn : 4*M^2/α^2 < (N:ℝ) := by
      dsimp [N]
      push_cast
      linarith [Nat.le_ceil (4*M^2/α^2)]
    have hp : 0 < α^2/(4*M) := by positivity
    have hh := mul_lt_mul_of_pos_right hn hp
    have heq : 4*M^2/α^2*(α^2/(4*M)) = M := by field_simp
    rw [heq] at hh
    exact hh
  exact weak_selection_from_bins w a S0 hS0 M α b hMp hα hb0 hb1 hw hwM ha
    (finite_grid_proc w a M α G hα hG hw hwM ha) hbudget N hN

end WeakSelectionCore


end FourierBank

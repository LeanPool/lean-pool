/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.MutualInfo.Tree
public import LeanPool.PlanarHalvingLines.MutualInfo.Numeric

/-! # The conditional information estimate of Lemma 7.3 -/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
variable {α β γ δ ε ζ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq ε] [DecidableEq ζ]

section Basics

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem Determines.trans {W : Ω → α} {V : Ω → β} {U : Ω → γ} (h₁ : Determines W V)
    (h₂ : Determines V U) : Determines W U :=
  fun ω ω' h => h₂ ω ω' (h₁ ω ω' h)

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem Determines.prod {W : Ω → α} {V : Ω → β} {U : Ω → γ} (h₁ : Determines W V)
    (h₂ : Determines W U) : Determines W (pr V U) :=
  fun ω ω' h => by
    change (V ω, U ω) = (V ω', U ω')
    rw [h₁ ω ω' h, h₂ ω ω' h]

omit [Fintype Ω] [DecidableEq α] in
theorem Determines.refl (W : Ω → α) : Determines W W := fun _ _ h => h

theorem cmi_comm (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) : cmi μ A Y Z = cmi μ Y A Z := by
  unfold cmi
  rw [cell_congr (μ := μ) (W := pr A (pr Y Z)) (V := pr Y (pr A Z))
    (fun ω ω' h => by
      have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
      change (Y ω, (A ω, Z ω)) = (Y ω', (A ω', Z ω')); rw [h1.1, h2.1, h2.2])
    (fun ω ω' h => by
      have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
      change (A ω, (Y ω, Z ω)) = (A ω', (Y ω', Z ω')); rw [h1.1, h2.1, h2.2])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mul_comm (cell μ (pr A Z) ω)]

theorem cmi_le_sub (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → α) (A : Ω → β) (Z : Ω → γ) {U' : Ω → δ}
    (h : Determines U' (pr A Z)) : cmi μ Y A Z ≤ condEnt μ Y Z - condEnt μ Y U' := by
  rw [cmi_eq_sub hμ]
  linarith [condEnt_anti hμ Y h]

theorem sum_sub_shift_le (h : ℕ → ℝ) (hanti : ∀ i, h (i + 1) ≤ h i) (hnn : ∀ i, 0 ≤ h i)
    (L N : ℕ) : ∑ i ∈ range N, (h i - h (i + L)) ≤ L * h 0 := by
  have key : ∑ i ∈ range N, (h i - h (i + L)) = ∑ i ∈ range L, (h i - h (N + i)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ∑ i ∈ range L, (h (N + i) - h (N + i + 1)) = h N - h (N + L) :=
        Finset.sum_range_sub' (fun i => h (N + i)) L
      have h2 : ∑ i ∈ range L, (h i - h (N + 1 + i)) =
          ∑ i ∈ range L, (h i - h (N + i)) + ∑ i ∈ range L, (h (N + i) - h (N + i + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show N + 1 + i = N + i + 1 by omega]; ring
      rw [h2, h1]
  have hant : Antitone h := antitone_nat_of_succ_le hanti
  rw [key]
  calc ∑ i ∈ range L, (h i - h (N + i)) ≤ ∑ i ∈ range L, h 0 :=
        Finset.sum_le_sum fun i _ => by linarith [hant (Nat.zero_le i), hnn (N + i)]
    _ = L * h 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [Fintype Ω] [DecidableEq γ] in
theorem determines_shift {U : ℕ → Ω → γ} (hU : ∀ i, Determines (U (i + 1)) (U i)) (i : ℕ) :
    ∀ k, Determines (U (i + k)) (U i)
  | 0 => Determines.refl _
  | k + 1 => (hU (i + k)).trans (determines_shift hU i k)

omit [Fintype Ω] [DecidableEq γ] in
theorem determines_zero {U : ℕ → Ω → γ} (hU : ∀ i, Determines (U (i + 1)) (U i)) (i : ℕ) :
    Determines (U i) (U 0) := by
  have := determines_shift hU 0 i
  rwa [zero_add] at this

theorem sum_cmi_le (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → α) (X0 : Ω → β) (U : ℕ → Ω → γ)
    (A : ℕ → Ω → δ) (L : ℕ) (hU : ∀ i, Determines (U (i + 1)) (U i))
    (hU0 : Determines (U 0) X0) (hA : ∀ i, Determines (U (i + L)) (A i)) (N : ℕ) :
    ∑ i ∈ range N, cmi μ Y (A i) (U i) ≤ L * condEnt μ Y X0 := by
  set h : ℕ → ℝ := fun i => condEnt μ Y (U i) with hh
  have h1 : ∀ i, cmi μ Y (A i) (U i) ≤ h i - h (i + L) :=
    fun i => cmi_le_sub hμ Y (A i) (U i) ((hA i).prod (determines_shift hU i L))
  calc ∑ i ∈ range N, cmi μ Y (A i) (U i) ≤ ∑ i ∈ range N, (h i - h (i + L)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ ≤ L * h 0 := sum_sub_shift_le h (fun i => condEnt_anti hμ Y (hU i))
        (fun i => condEnt_nonneg hμ Y _) L N
    _ ≤ L * condEnt μ Y X0 :=
        mul_le_mul_of_nonneg_left (condEnt_anti hμ Y hU0) (Nat.cast_nonneg L)

end Basics

section Restrict

/-- The restrict given by `fun ω => if P ω then μ ω else 0`. -/
def restrict (μ : Ω → ℝ) (P : Ω → Prop) [DecidablePred P] : Ω → ℝ :=
  fun ω => if P ω then μ ω else 0

/-- The uniform condition `∀ ω ω', Z ω = Z ω' → (P ω ↔ P ω')`. -/
def Respects (Z : Ω → α) (P : Ω → Prop) : Prop := ∀ ω ω', Z ω = Z ω' → (P ω ↔ P ω')

variable {P : Ω → Prop} [DecidablePred P]

omit [Fintype Ω] in
theorem restrict_nonneg (hμ : ∀ ω, 0 ≤ μ ω) : ∀ ω, 0 ≤ restrict μ P ω := fun ω => by
  unfold restrict; split_ifs <;> simp [hμ ω]

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidablePred P] in
theorem Respects.of_determines {Z : Ω → α} {W : Ω → β} (hP : Respects Z P)
    (h : Determines W Z) : Respects W P :=
  fun ω ω' hw => hP ω ω' (h ω ω' hw)

theorem mass_restrict {W : Ω → α} {b : α} (h : ∀ ω, W ω = b → P ω) :
    mass (restrict μ P) W b = mass μ W b := by
  unfold mass restrict
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hw : W ω = b
  · simp [hw, h ω hw]
  · simp [hw]

theorem cell_restrict {W : Ω → α} (hP : Respects W P) {ω : Ω} (hω : P ω) :
    cell (restrict μ P) W ω = cell μ W ω :=
  mass_restrict fun ω' hw => (hP ω' ω hw).2 hω

theorem klCond_restrict (A : Ω → α) (Y : Ω → β) {Z : Ω → γ} (hP : Respects Z P) {ω : Ω}
    (hω : P ω) : klCond (restrict μ P) A Y Z ω = klCond μ A Y Z ω := by
  have hYZ : ∀ ω', pr Y Z ω' = pr Y Z ω → P ω' := fun ω' h =>
    (hP ω' ω (Prod.mk.inj h).2).2 hω
  unfold klCond condProb cell
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mass_restrict (W := pr A (pr Y Z)) (fun ω' h => hYZ ω' (Prod.mk.inj h).2),
    mass_restrict hYZ,
    mass_restrict (W := pr A Z) (fun ω' h => (hP ω' ω (Prod.mk.inj h).2).2 hω),
    mass_restrict (W := Z) (fun ω' h => (hP ω' ω h).2 hω)]

theorem sum_restrict_klCond (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (Y : Ω → β) {Z : Ω → γ}
    (hP : Respects Z P) :
    ∑ ω, restrict μ P ω * klCond μ A Y Z ω = cmi (restrict μ P) A Y Z := by
  rw [← sum_klCond (restrict_nonneg hμ) A Y Z]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · rw [klCond_restrict A Y hP hω]
  · simp [restrict, hω]

theorem condEnt_restrict (X : Ω → α) {Y : Ω → β} (hP : Respects Y P) :
    condEnt (restrict μ P) X Y =
      ∑ ω, restrict μ P ω * logb 2 (cell μ Y ω / cell μ (pr X Y) ω) := by
  unfold condEnt
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · rw [cell_restrict hP hω, cell_restrict (hP.of_determines (determines_pr_snd X Y)) hω]
  · simp [restrict, hω]

theorem sum_restrict_condExp (hμ : ∀ ω, 0 ≤ μ ω) {G : Ω → α} (hP : Respects G P)
    (F : Ω → ℝ) :
    ∑ ω, restrict μ P ω * condExp μ G F ω = ∑ ω, restrict μ P ω * F ω := by
  rw [← sum_condExp (restrict_nonneg hμ) G F]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω
  · congr 1
    unfold condExp
    rw [cell_restrict hP hω]
    congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hg : G ω' = G ω
    · simp [restrict, hg, (hP ω' ω hg).2 hω]
    · simp [hg]
  · simp [restrict, hω]

end Restrict

section FirstTerm

open Classical in
theorem first_terms_le (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (X : ℕ → Ω → ℕ)
    (hX : DyadicCells X) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (r L J N : ℕ)
    (U : ℕ → ℕ → Ω → γ) (A : ℕ → ℕ → Ω → δ)
    (hU : ∀ j i, Determines (U j (i + 1)) (U j i)) (hU0 : ∀ j, Determines (U j 0) (X j))
    (hA : ∀ j i, Determines (U j (i + L)) (A j i)) :
    ∑ j ∈ range J, ∑ i ∈ range N, ∑ ω,
      (if (ofCells hμ hμ1 X hX).HeavyPair θ j (X j ω) then μ ω else 0) *
        klCond μ (A j i) (X (j + r)) (U j i) ω ≤
      L * (r * logb 2 (1 / θ) + 2 ^ (r + 1) / log 2) := by
  set T := ofCells hμ hμ1 X hX with hT
  have hj : ∀ j, ∑ i ∈ range N, ∑ ω,
      (if T.HeavyPair θ j (X j ω) then μ ω else 0) * klCond μ (A j i) (X (j + r)) (U j i) ω ≤
      L * ∑ n ∈ range (2 ^ j), (if T.HeavyPair θ j n then T.went r j n else 0) := by
    intro j
    set P : Ω → Prop := fun ω => T.HeavyPair θ j (X j ω) with hPdef
    have hPX : Respects (X j) P := fun ω ω' h => by simp only [hPdef, h]
    have hPU : ∀ i, Respects (U j i) P := fun i =>
      hPX.of_determines ((determines_zero (hU j) i).trans (hU0 j))
    have h1 : ∀ i, ∑ ω, (if T.HeavyPair θ j (X j ω) then μ ω else 0) *
        klCond μ (A j i) (X (j + r)) (U j i) ω = cmi (restrict μ P) (X (j +
            r)) (A j i) (U j i) := by
      intro i
      rw [← cmi_comm, ← sum_restrict_klCond hμ (A j i) (X (j + r)) (hPU i)]
      rfl
    simp only [h1]
    have h2 := sum_cmi_le (restrict_nonneg hμ (P := P)) (X (j + r)) (X j) (U j) (A j) L (hU j)
      (hU0 j) (hA j) N
    refine h2.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg L))
    rw [condEnt_restrict _ hPX]
    have hc : cell μ (pr (X (j + r)) (X j)) = cell μ (X (j + r)) :=
      cell_congr (determines_pr_fst _ _) (fun ω ω' h => by
        change (X (j + r) ω, X j ω) = (X (j + r) ω', X j ω')
        rw [← hX.anc j ω r, ← hX.anc j ω' r, h])
    rw [hc]
    exact sum_restrict_condInfo_eq hμ hμ1 X hX (fun n => T.HeavyPair θ j n) j r
  calc _ ≤ ∑ j ∈ range J, L * ∑ n ∈ range (2 ^ j),
      (if T.HeavyPair θ j n then T.went r j n else 0) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = L * ∑ j ∈ range J, ∑ n ∈ range (2 ^ j), (if T.HeavyPair θ j n then T.went r j n else 0) :=
        by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.sum_went_heavyPair_le hθ hθ1 r J) (Nat.cast_nonneg L)

end FirstTerm

section SecondTerm

theorem second_term_le (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → α) (A : Ω → β) (Y : Ω → γ) (V : Ω → δ)
    (ω : Ω) :
    condExp μ G (fun ω' => if V ω' = V ω then klCond μ A Y V ω' else 0) ω ≤
      condExp μ G (klCond μ A Y V) ω :=
  condExp_mono hμ G (fun ω' => by
    split_ifs
    · exact le_rfl
    · exact klCond_nonneg hμ A Y V ω') ω

theorem second_term_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → α) (A : Ω → β) (Y : Ω → γ) (V : Ω → δ)
    (ω : Ω) :
    0 ≤ condExp μ G (fun ω' => if V ω' = V ω then klCond μ A Y V ω' else 0) ω :=
  condExp_nonneg hμ G (fun ω' => by
    split_ifs
    · exact klCond_nonneg hμ A Y V ω'
    · exact le_rfl) ω

theorem condEnt_dyadic_le (hμ : ∀ ω, 0 ≤ μ ω) (S : ℕ → Ω → ℕ) (hS : DyadicCells S) (k r : ℕ) :
    condEnt μ (S (k + r)) (S k) ≤ r * ∑ ω, μ ω := by
  have h := condEnt_le_logb_card hμ (S (k + r)) (S k) (fun ω => S (k + r) ω % 2 ^ r)
    (range (2 ^ r)) (fun ω => Finset.mem_range.2 (Nat.mod_lt _ (by positivity)))
    (fun ω ω' hh => by
      have h1 := Prod.mk.inj hh
      have e1 := Nat.div_add_mod' (S (k + r) ω) (2 ^ r)
      have e2 := Nat.div_add_mod' (S (k + r) ω') (2 ^ r)
      rw [hS.anc k ω r] at e1
      rw [hS.anc k ω' r] at e2
      have h1a : S (k + r) ω % 2 ^ r = S (k + r) ω' % 2 ^ r := h1.1
      rw [← e1, ← e2, h1a, h1.2])
  rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
    (by norm_num), mul_one] at h
  exact h

open Classical in
theorem second_terms_le (hμ : ∀ ω, 0 ≤ μ ω) (S : ℕ → Ω → ℕ) (hS : DyadicCells S)
    (main : ℕ → ℕ → Prop) {K : ℝ} (r L I J : ℕ)
    (hK : ∀ ω, ∑ i ∈ range I, (if main i (S i ω) then (1 : ℝ) else 0) ≤ K)
    (V : ℕ → ℕ → Ω → γ) (Y : ℕ → ℕ → Ω → δ) (G : ℕ → ℕ → Ω → ε)
    (hV : ∀ i j, Determines (V i (j + 1)) (V i j)) (hV0 : ∀ i, Determines (V i 0) (S i))
    (hY : ∀ i j, Determines (V i (j + L)) (Y i j)) (hG : ∀ i j, Determines (G i j) (S i)) :
    ∑ i ∈ range I, ∑ j ∈ range J, ∑ ω, (if main i (S i ω) then μ ω else 0) *
      condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
        klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
      L * r * K * ∑ ω, μ ω := by
  have hi : ∀ i, ∑ j ∈ range J, ∑ ω, (if main i (S i ω) then μ ω else 0) *
      condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
        klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
      L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) := by
    intro i
    set P : Ω → Prop := fun ω => main i (S i ω) with hPdef
    have hPS : Respects (S i) P := fun ω ω' h => by simp only [hPdef, h]
    have hPV : ∀ j, Respects (V i j) P := fun j =>
      hPS.of_determines ((determines_zero (hV i) j).trans (hV0 i))
    have hj : ∀ j, ∑ ω, (if main i (S i ω) then μ ω else 0) *
        condExp μ (G i j) (fun ω' => if V i j ω' = V i j ω then
          klCond μ (S (i + r)) (Y i j) (V i j) ω' else 0) ω ≤
        cmi (restrict μ P) (S (i + r)) (Y i j) (V i j) := by
      intro j
      rw [← sum_restrict_klCond hμ (S (i + r)) (Y i j) (hPV j),
        ← sum_restrict_condExp hμ (hPS.of_determines (hG i j))]
      refine Finset.sum_le_sum fun ω _ => ?_
      exact mul_le_mul_of_nonneg_left (second_term_le hμ _ _ _ _ ω) (restrict_nonneg hμ (P := P) ω)
    calc _ ≤ ∑ j ∈ range J, cmi (restrict μ P) (S (i + r)) (Y i j) (V i j) :=
          Finset.sum_le_sum fun j _ => hj j
      _ ≤ L * condEnt (restrict μ P) (S (i + r)) (S i) :=
          sum_cmi_le (restrict_nonneg hμ) (S (i + r)) (S i) (V i) (Y i) L (hV i) (hV0 i) (hY i) J
      _ ≤ L * (r * ∑ ω, restrict μ P ω) :=
          mul_le_mul_of_nonneg_left (condEnt_dyadic_le (restrict_nonneg hμ) S hS i r)
            (Nat.cast_nonneg L)
      _ = L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) := by
          rw [mul_assoc]; rfl
  calc _ ≤ ∑ i ∈ range I, L * r * ∑ ω, (if main i (S i ω) then μ ω else 0) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = L * r * ∑ ω, μ ω * ∑ i ∈ range I, (if main i (S i ω) then (1:ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ ≤ L * r * ∑ ω, μ ω * K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hK ω) (hμ ω)) (by positivity)
    _ = L * r * K * ∑ ω, μ ω := by rw [← Finset.sum_mul]; ring

end SecondTerm

end Halving.MutualInfo

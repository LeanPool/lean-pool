/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Lemma5_2

/-! # Sweep coordinates in the segment estimate -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma62Flags

open Finset Filter Topology Flags

variable {N : ℕ} (S : StepSys N)

open Classical in
/-- The a v given by `S.exSlope α * S.x (S.out α) - S.y (S.out α)`. -/
def aV (α : ℕ) : ℝ := S.exSlope α * S.x (S.out α) - S.y (S.out α)

open Classical in
/-- The xm given by `(S.x (S.out α) + S.x (S.inn α)) / 2`. -/
def xm (α : ℕ) : ℝ := (S.x (S.out α) + S.x (S.inn α)) / 2

open Classical in
/-- The z v given by `aV S α - S.exSlope α * x0 + y0`. -/
def zV (x0 y0 : ℝ) (α : ℕ) : ℝ := aV S α - S.exSlope α * x0 + y0

open Classical in
/-- The ins s given by `if S.IsEx α then S.exSlope α - δ else S.σ α + δ`. -/
def insS (α : ℕ) (δ : ℝ) : ℝ := if S.IsEx α then S.exSlope α - δ else S.σ α + δ

open Classical in
/-- The ins t given by `if S.IsEx α then aV S α - δ * xm S α else S.θ α`. -/
def insT (α : ℕ) (δ : ℝ) : ℝ := if S.IsEx α then aV S α - δ * xm S α else S.θ α

open Classical in
/-- The ins ok data used by `Lemma6_2Flags`, carrying `lo`, `hi`, `mem`, `noTie`, `app`. -/
structure InsOK (x0 y0 : ℝ) (α : ℕ) (δ : ℝ) : Prop where
  lo : α < S.T → S.σ α < insS S α δ
  hi : α < S.T → insS S α δ < S.σ (α + 1)
  mem : α < S.T → ∀ i, (insT S α δ < insS S α δ * S.x i - S.y i ↔ i ∈ S.M α)
  noTie : α < S.T → ∀ i, insS S α δ * S.x i - S.y i ≠ insT S α δ
  app : S.IsEx α → zV S x0 y0 α ≠ 0 →
    |insT S α δ - insS S α δ * x0 + y0 - zV S x0 y0 α| ≤ |zV S x0 y0 α| / 2

open Classical in
theorem tendsto_lin (c d : ℝ) : Tendsto (fun δ : ℝ => c + δ * d) (𝓝[>] 0) (𝓝 c) := by
  have h : Tendsto (fun δ : ℝ => c + δ * d) (𝓝 0) (𝓝 (c + 0 * d)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

open Classical in
theorem ev_side {c d : ℝ} (hc : c ≠ 0) {P : Prop} (hP : 0 < c ↔ P) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 < c + δ * d ↔ P) ∧ c + δ * d ≠ 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · filter_upwards [(tendsto_lin c d).eventually_lt_const h] with δ hδ
    exact ⟨⟨fun h' => absurd h' (not_lt.2 hδ.le), fun hp => absurd (hP.2 hp) (not_lt.2 h.le)⟩,
      hδ.ne⟩
  · filter_upwards [(tendsto_lin c d).eventually_const_lt h] with δ hδ
    exact ⟨⟨fun _ => hP.1 h, fun _ => hδ⟩, hδ.ne'⟩

open Classical in
theorem exists_insOK (x0 y0 : ℝ) (α : ℕ) : ∃ δ, 0 < δ ∧ InsOK S x0 y0 α δ := by
  by_cases hT : α < S.T
  swap
  · exact ⟨1, one_pos, ⟨fun h => absurd h hT, fun h => absurd h hT, fun h => absurd h hT,
      fun h => absurd h hT, fun hx => absurd hx.1 hT⟩⟩
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  by_cases hx : S.IsEx α
  · have hm := S.exSlope_mem hx
    have hxo := S.x_out_lt_x_inn hx
    obtain ⟨ho1, ho2, hi1, hi2⟩ := S.ex_facts hx
    have hpt : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (0 < (S.exSlope α - δ) * S.x i - S.y i - (aV S α - δ * xm S α) ↔ i ∈ S.M α) ∧
        (S.exSlope α - δ) * S.x i - S.y i - (aV S α - δ * xm S α) ≠ 0 := by
      intro i
      have e : ∀ δ : ℝ, (S.exSlope α - δ) * S.x i - S.y i - (aV S α - δ * xm S α) =
          (S.exSlope α * S.x i - S.y i - aV S α) + δ * (xm S α - S.x i) := fun δ => by ring
      simp only [e]
      by_cases hio : i = S.out α
      · subst hio
        have h0 : S.exSlope α * S.x (S.out α) - S.y (S.out α) - aV S α = 0 := by
          unfold aV; ring
        have hd : 0 < xm S α - S.x (S.out α) := by unfold xm; linarith
        filter_upwards [hpos] with δ hδ
        rw [h0, zero_add]
        exact ⟨iff_of_true (mul_pos hδ hd) ho1, (mul_pos hδ hd).ne'⟩
      by_cases hii : i = S.inn α
      · subst hii
        have h0 : S.exSlope α * S.x (S.inn α) - S.y (S.inn α) - aV S α = 0 := by
          have := S.val_out_eq_val_inn hx
          unfold StepSys.val at this
          unfold aV
          linarith
        have hd : xm S α - S.x (S.inn α) < 0 := by unfold xm; linarith
        filter_upwards [hpos] with δ hδ
        rw [h0, zero_add]
        exact ⟨iff_of_false (not_lt.2 (mul_neg_of_pos_of_neg hδ hd).le) hi1,
          (mul_neg_of_pos_of_neg hδ hd).ne⟩
      · have hs := S.sep_at_exSlope hx i
        have hsucc := S.mem_succ_iff hT (i := i) (fun _ => ⟨hio, hii⟩)
        unfold StepSys.val at hs
        have hc : (0 < S.exSlope α * S.x i - S.y i - aV S α ↔ i ∈ S.M α) ∧
            S.exSlope α * S.x i - S.y i - aV S α ≠ 0 := by
          by_cases hM : i ∈ S.M α
          · have h1 := hs.1 hM (hsucc.2 hM)
            have h2 : 0 < S.exSlope α * S.x i - S.y i - aV S α := by unfold aV; linarith
            exact ⟨iff_of_true h2 hM, h2.ne'⟩
          · have h1 := hs.2 hM (fun h => hM (hsucc.1 h))
            have h2 : S.exSlope α * S.x i - S.y i - aV S α < 0 := by unfold aV; linarith
            exact ⟨iff_of_false (not_lt.2 h2.le) hM, h2.ne⟩
        exact ev_side hc.2 hc.1
    have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i,
        (0 < (S.exSlope α - δ) * S.x i - S.y i - (aV S α - δ * xm S α) ↔ i ∈ S.M α) ∧
        (S.exSlope α - δ) * S.x i - S.y i - (aV S α - δ * xm S α) ≠ 0 :=
      Filter.eventually_all.2 hpt
    have hlo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.σ α < S.exSlope α - δ := by
      filter_upwards [(tendsto_lin (S.exSlope α) (-1)).eventually_const_lt hm.1] with δ hδ
      linarith
    have happ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        zV S x0 y0 α ≠ 0 → δ * |x0 - xm S α| ≤ |zV S x0 y0 α| / 2 := by
      by_cases hz : zV S x0 y0 α = 0
      · exact Filter.Eventually.of_forall fun δ h => absurd hz h
      · have hz' : 0 < |zV S x0 y0 α| / 2 := by positivity
        filter_upwards [(tendsto_lin 0 |x0 - xm S α|).eventually_lt_const hz'] with δ hδ _
        linarith
    obtain ⟨δ, ⟨⟨hδ, hall⟩, hlo⟩, happ⟩ := (((hpos.and hall).and hlo).and happ).exists
    refine ⟨δ, hδ, ⟨fun _ => ?_, fun _ => ?_, fun _ i => ?_, fun _ i => ?_, fun _ hz => ?_⟩⟩
    · simp only [insS, ite_eq_left hx]; exact hlo
    · simp only [insS, ite_eq_left hx]; linarith [hm.2]
    · simp only [insS, insT, ite_eq_left hx]; rw [← sub_pos]; exact (hall i).1
    · simp only [insS, insT, ite_eq_left hx]; exact sub_ne_zero.1 (hall i).2
    · simp only [insS, insT, ite_eq_left hx]
      have e : aV S α - δ * xm S α - (S.exSlope α - δ) * x0 + y0 - zV S x0 y0 α =
          δ * (x0 - xm S α) := by
        unfold zV; ring
      rw [e, abs_mul, abs_of_pos hδ]
      exact happ hz
  · have hσ : S.σ α < S.σ (α + 1) := S.thr.mono α (Nat.zero_le _) hT
    have hpt : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (0 < (S.σ α + δ) * S.x i - S.y i - S.θ α ↔ i ∈ S.M α) ∧
        (S.σ α + δ) * S.x i - S.y i - S.θ α ≠ 0 := by
      intro i
      have e : ∀ δ : ℝ, (S.σ α + δ) * S.x i - S.y i - S.θ α =
          (S.σ α * S.x i - S.y i - S.θ α) + δ * S.x i := fun δ => by ring
      simp only [e]
      have hne : S.σ α * S.x i - S.y i - S.θ α ≠ 0 :=
        sub_ne_zero.2 (S.thr.noTie α (Nat.zero_le _) hT.le i)
      exact ev_side hne (by rw [sub_pos, S.mem_M])
    have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i,
        (0 < (S.σ α + δ) * S.x i - S.y i - S.θ α ↔ i ∈ S.M α) ∧
        (S.σ α + δ) * S.x i - S.y i - S.θ α ≠ 0 :=
      Filter.eventually_all.2 hpt
    have hhi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.σ α + δ < S.σ (α + 1) := by
      filter_upwards [(tendsto_lin (S.σ α) 1).eventually_lt_const hσ] with δ hδ
      linarith
    obtain ⟨δ, ⟨hδ, hall⟩, hhi⟩ := ((hpos.and hall).and hhi).exists
    refine ⟨δ, hδ, ⟨fun _ => ?_, fun _ => ?_, fun _ i => ?_, fun _ i => ?_, fun h => absurd h hx⟩⟩
    · simp only [insS, ite_eq_right hx]; linarith
    · simp only [insS, ite_eq_right hx]; exact hhi
    · simp only [insS, insT, ite_eq_right hx]; rw [← sub_pos]; exact (hall i).1
    · simp only [insS, insT, ite_eq_right hx]; exact sub_ne_zero.1 (hall i).2

open Classical in
/-- The δs given by `Classical.choose (exists_insOK S x0 y0 α)`. -/
def δs (x0 y0 : ℝ) (α : ℕ) : ℝ := Classical.choose (exists_insOK S x0 y0 α)

open Classical in
theorem δs_spec (x0 y0 : ℝ) (α : ℕ) : 0 < δs S x0 y0 α ∧ InsOK S x0 y0 α (δs S x0 y0 α) :=
  Classical.choose_spec (exists_insOK S x0 y0 α)

open Classical in
/-- The rσ given by `if k % 2 = 0 then S.σ (k / 2) else insS S (k / 2) (δs S x0 y0 (k / 2))`. -/
def rσ (x0 y0 : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then S.σ (k / 2) else insS S (k / 2) (δs S x0 y0 (k / 2))

open Classical in
/-- The rθ given by `if k % 2 = 0 then S.θ (k / 2) else insT S (k / 2) (δs S x0 y0 (k / 2))`. -/
def rθ (x0 y0 : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then S.θ (k / 2) else insT S (k / 2) (δs S x0 y0 (k / 2))

open Classical in
theorem rσ_even (x0 y0 : ℝ) (α : ℕ) : rσ S x0 y0 (2 * α) = S.σ α := by
  unfold rσ; rw [ite_eq_left (by omega), show 2 * α / 2 = α by omega]

open Classical in
theorem rσ_odd (x0 y0 : ℝ) (α : ℕ) :
    rσ S x0 y0 (2 * α + 1) = insS S α (δs S x0 y0 α) := by
  unfold rσ; rw [ite_eq_right (by omega), show (2 * α + 1) / 2 = α by omega]

open Classical in
theorem rθ_even (x0 y0 : ℝ) (α : ℕ) : rθ S x0 y0 (2 * α) = S.θ α := by
  unfold rθ; rw [ite_eq_left (by omega), show 2 * α / 2 = α by omega]

open Classical in
theorem rθ_odd (x0 y0 : ℝ) (α : ℕ) :
    rθ S x0 y0 (2 * α + 1) = insT S α (δs S x0 y0 α) := by
  unfold rθ; rw [ite_eq_right (by omega), show (2 * α + 1) / 2 = α by omega]

open Classical in
theorem rM (x0 y0 : ℝ) {k : ℕ} (hk : k ≤ 2 * S.T) :
    thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) k = S.M (k / 2) := by
  ext i
  rw [mem_thrSet]
  obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [rσ_even, rθ_even, show 2 * α / 2 = α by omega, S.mem_M]
  · rw [rσ_odd, rθ_odd, show (2 * α + 1) / 2 = α by omega]
    exact (δs_spec S x0 y0 α).2.mem (by omega) i

open Classical in
theorem refine_thr (x0 y0 : ℝ) : IsThr S.x S.y (rσ S x0 y0) (rθ S x0 y0) 0 (2 * S.T) where
  mono j _ hj := by
    obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [rσ_even, rσ_odd]
      exact (δs_spec S x0 y0 α).2.lo (by omega)
    · rw [show 2 * α + 1 + 1 = 2 * (α + 1) by ring, rσ_even, rσ_odd]
      exact (δs_spec S x0 y0 α).2.hi (by omega)
  noTie j _ hj i := by
    obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [rσ_even, rθ_even]
      exact S.thr.noTie α (Nat.zero_le _) (by omega) i
    · rw [rσ_odd, rθ_odd]
      exact (δs_spec S x0 y0 α).2.noTie (by omega) i
  rank j _ hj := by
    rw [rM S x0 y0 hj, rM S x0 y0 (Nat.zero_le _), Nat.zero_div]
    exact S.card_M _ (by omega)

open Classical in
theorem refine_step (x0 y0 : ℝ) : ∀ j < 2 * S.T,
    thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) (j + 1) = thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j ∨
      (S.out (j / 2) ∈ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j ∧
        S.inn (j / 2) ∉ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j ∧
        thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) (j + 1) =
          insert (S.inn (j / 2)) ((thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j).erase
            (S.out (j / 2)))) := by
  intro j hj
  rw [rM S x0 y0 (by omega : j + 1 ≤ 2 * S.T), rM S x0 y0 (by omega : j ≤ 2 * S.T)]
  obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' j
  · left
    rw [show (2 * α + 1) / 2 = 2 * α / 2 by omega]
  · rw [show (2 * α + 1 + 1) / 2 = α + 1 by omega, show (2 * α + 1) / 2 = α by omega]
    exact S.step α (by omega)

open Classical in
theorem refine_sep (x0 y0 : ℝ) : ∀ j < 2 * S.T,
    thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) (j + 1) ≠ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j →
    ∀ s ∈ Set.Icc (rσ S x0 y0 j) (rσ S x0 y0 (j + 1)), ∀ i,
      (i ∈ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j →
        i ∈ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) (j + 1) →
        min (s * S.x (S.out (j / 2)) - S.y (S.out (j / 2)))
          (s * S.x (S.inn (j / 2)) - S.y (S.inn (j / 2))) < s * S.x i - S.y i) ∧
      (i ∉ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) j →
        i ∉ thrSet S.x S.y (rσ S x0 y0) (rθ S x0 y0) (j + 1) →
        s * S.x i - S.y i < max (s * S.x (S.out (j / 2)) - S.y (S.out (j / 2)))
          (s * S.x (S.inn (j / 2)) - S.y (S.inn (j / 2)))) := by
  intro j hj hne s hs i
  rw [rM S x0 y0 (by omega : j + 1 ≤ 2 * S.T), rM S x0 y0 (by omega : j ≤ 2 * S.T)] at hne ⊢
  obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact absurd (by rw [show (2 * α + 1) / 2 = 2 * α / 2 by omega]) hne
  · rw [show (2 * α + 1 + 1) / 2 = α + 1 by omega, show (2 * α + 1) / 2 = α by omega] at hne ⊢
    rw [show 2 * α + 1 + 1 = 2 * (α + 1) by ring, rσ_even, rσ_odd] at hs
    have hs' : s ∈ Set.Icc (S.σ α) (S.σ (α + 1)) :=
      ⟨((δs_spec S x0 y0 α).2.lo (by omega)).le.trans hs.1, hs.2⟩
    exact S.sep α (by omega) hne s hs' i

open Classical in
/-- The numerical refine used in the lemma6 2 flags estimate. -/
def refine (x0 y0 : ℝ) : StepSys N where
  x := S.x
  y := S.y
  T := 2 * S.T
  σ := rσ S x0 y0
  θ := rθ S x0 y0
  out k := S.out (k / 2)
  inn k := S.inn (k / 2)
  hx := S.hx
  thr := refine_thr S x0 y0
  step := refine_step S x0 y0
  sep := refine_sep S x0 y0

variable (x0 y0 : ℝ)

open Classical in
theorem refine_M {k : ℕ} (hk : k ≤ 2 * S.T) : (refine S x0 y0).M k = S.M (k / 2) :=
  rM S x0 y0 hk
open Classical in
theorem refine_σ_odd (α : ℕ) : (refine S x0 y0).σ (2 * α + 1) = insS S α (δs S x0 y0 α) :=
  rσ_odd S x0 y0 α

open Classical in
theorem refine_θ_odd (α : ℕ) : (refine S x0 y0).θ (2 * α + 1) = insT S α (δs S x0 y0 α) :=
  rθ_odd S x0 y0 α

open Classical in
theorem refine_isEx (k : ℕ) : (refine S x0 y0).IsEx k ↔ k % 2 = 1 ∧ S.IsEx (k / 2) := by
  unfold StepSys.IsEx
  change k < 2 * S.T ∧ _ ↔ _
  constructor
  · rintro ⟨hk, hne⟩
    rw [refine_M S x0 y0 (by omega), refine_M S x0 y0 (by omega)] at hne
    obtain ⟨α, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact absurd (by rw [show (2 * α + 1) / 2 = 2 * α / 2 by omega]) hne
    · refine ⟨by omega, by omega, ?_⟩
      rwa [show (2 * α + 1 + 1) / 2 = (2 * α + 1) / 2 + 1 by omega] at hne
  · rintro ⟨hodd, hT, hne⟩
    refine ⟨by omega, ?_⟩
    rw [refine_M S x0 y0 (by omega), refine_M S x0 y0 (by omega),
      show (k + 1) / 2 = k / 2 + 1 by omega]
    exact hne

open Classical in
theorem refine_exSlope (k : ℕ) : (refine S x0 y0).exSlope k = S.exSlope (k / 2) := rfl

open Classical in
theorem mem_refine_exSteps {K : Set ℝ} {j : ℕ} :
    j ∈ (refine S x0 y0).exSteps K ↔ j % 2 = 1 ∧ j / 2 ∈ S.exSteps K := by
  rw [StepSys.mem_exSteps, StepSys.mem_exSteps, refine_isEx, refine_exSlope]
  tauto

open Classical in
theorem odd_mem_refine_exSteps {K : Set ℝ} {α : ℕ} (h : α ∈ S.exSteps K) :
    2 * α + 1 ∈ (refine S x0 y0).exSteps K := by
  rw [mem_refine_exSteps]
  exact ⟨by omega, by rwa [show (2 * α + 1) / 2 = α by omega]⟩

open Classical in
theorem refine_active (K : Set ℝ) : (refine S x0 y0).active K = S.active K := by
  ext i
  rw [StepSys.mem_active, StepSys.mem_active]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j / 2, ((mem_refine_exSteps S x0 y0).1 hj).2, h⟩
  · rintro ⟨α, hα, h⟩
    refine ⟨2 * α + 1, odd_mem_refine_exSteps S x0 y0 hα, ?_⟩
    change i = S.out ((2 * α + 1) / 2) ∨ i = S.inn ((2 * α + 1) / 2)
    rwa [show (2 * α + 1) / 2 = α by omega]

open Classical in
/-- The odd emb given by `⟨fun α => 2 * α + 1, fun a b h => by simp only at h; omega⟩`. -/
def oddEmb : ℕ ↪ ℕ := ⟨fun α => 2 * α + 1, fun a b h => by simp only at h; omega⟩

open Classical in
theorem refine_crossSteps (K : Set ℝ) (U : Finset (Fin N)) :
    (refine S x0 y0).crossSteps K U = (S.crossSteps K U).map oddEmb := by
  ext j
  rw [StepSys.mem_crossSteps, Finset.mem_map, mem_refine_exSteps]
  constructor
  · rintro ⟨⟨hj, hjK⟩, hU⟩
    refine ⟨j / 2, (S.mem_crossSteps).2 ⟨hjK, hU⟩, ?_⟩
    change 2 * (j / 2) + 1 = j
    omega
  · rintro ⟨α, hα, rfl⟩
    rw [StepSys.mem_crossSteps] at hα
    have e : (2 * α + 1) / 2 = α := by omega
    refine ⟨⟨by change (2 * α + 1) % 2 = 1; omega,
      by change (2 * α + 1) / 2 ∈ _; rw [e]; exact hα.1⟩,
      ?_⟩
    change S.out ((2 * α + 1) / 2) ∈ U ↔ S.inn ((2 * α + 1) / 2) ∉ U
    rw [e]
    exact hα.2

open Classical in
theorem refine_Xc (K : Set ℝ) (U : Finset (Fin N)) :
    (refine S x0 y0).Xc K U = S.Xc K U := by
  unfold StepSys.Xc
  rw [refine_active, refine_crossSteps, Finset.card_map]

open Classical in
theorem active_mono {K K' : Set ℝ} (h : K ⊆ K') : S.active K ⊆ S.active K' := by
  intro i hi
  rw [StepSys.mem_active] at hi ⊢
  obtain ⟨j, hj, h'⟩ := hi
  exact ⟨j, S.exSteps_mono h hj, h'⟩

open Classical in
theorem active_inter {K I : Set ℝ} (hKI : K ⊆ I) (U : Finset (Fin N)) :
    S.active K ∩ (U ∩ S.active I) = S.active K ∩ U := by
  ext i
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, active_mono S hKI h1⟩

open Classical in
theorem cross_inter {K I : Set ℝ} (hKI : K ⊆ I) (U : Finset (Fin N)) :
    S.crossSteps K (U ∩ S.active I) = S.crossSteps K U := by
  ext j
  rw [StepSys.mem_crossSteps, StepSys.mem_crossSteps]
  constructor
  · rintro ⟨hj, h⟩
    have ho : S.out j ∈ S.active I := (S.mem_active).2 ⟨j, S.exSteps_mono hKI hj, Or.inl rfl⟩
    have hi : S.inn j ∈ S.active I := (S.mem_active).2 ⟨j, S.exSteps_mono hKI hj, Or.inr rfl⟩
    simp only [Finset.mem_inter, ho, hi, and_true] at h
    exact ⟨hj, h⟩
  · rintro ⟨hj, h⟩
    have ho : S.out j ∈ S.active I := (S.mem_active).2 ⟨j, S.exSteps_mono hKI hj, Or.inl rfl⟩
    have hi : S.inn j ∈ S.active I := (S.mem_active).2 ⟨j, S.exSteps_mono hKI hj, Or.inr rfl⟩
    simp only [Finset.mem_inter, ho, hi, and_true]
    exact ⟨hj, h⟩

open Classical in
theorem Xc_inter {K I : Set ℝ} (hKI : K ⊆ I) (U : Finset (Fin N)) :
    S.Xc K (U ∩ S.active I) = S.Xc K U := by
  unfold StepSys.Xc
  rw [active_inter S hKI, cross_inter S hKI]

end Lemma62Flags
end Halving

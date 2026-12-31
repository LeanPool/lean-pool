/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClock
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleRecordEqAuxBasic

/-!
# Helpers for `concatRule_record_eq`

Source: Part V, Definition 3.2 and Section 3.3. For a concatenated rule read in two configurations
whose window patches
agree, the labels `S k` of the two roads differ by one integer `Δ` on the window patches. Hence the
vertices and the
nominal clocks of the two roads agree after the shift by `Δ` on the label window `[S k₀, S (k₁ +
1)]`, the first hit
of `a` and the end of the sublevel set of `b` differ by `Δ`, and the two records agree by
`ConcatRuleRecordEqAux.roadRecord_eq_of_shift`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleRecordEqAux

/-- The conditions of `hrule` on the labels `S` of one configuration. -/
def Spec (m : ℕ) (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z) (rule : Config → ParametrizedWalk)
    (ω : Config) (S : ℤ → ℤ) : Prop :=
  S 0 = 0 ∧
  (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
  (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
    (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
  (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
    (rule ω).val.2 u =
      ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)

/-- A point of a monotone chain of labels `T k₀ ≤ x ≤ T (k₁ + 1)` lies in some step `[T k, T (k +
1)]` with
`k₀ ≤ k ≤ k₁`. -/
theorem exists_label_Icc {α : Type*} [LinearOrder α] (T : ℤ → α) (k₀ k₁ : ℤ) (h01 : k₀ ≤ k₁) (x : α)
    (h0 : T k₀ ≤ x) (h1 : x ≤ T (k₁ + 1)) :
    ∃ k : ℤ, k₀ ≤ k ∧ k ≤ k₁ ∧ T k ≤ x ∧ x ≤ T (k + 1) := by
  induction k₁, h01 using Int.leInduction with
  | base => exact ⟨k₀, le_rfl, le_rfl, h0, h1⟩
  | succ n hn ih =>
    by_cases hx : x ≤ T (n + 1)
    · obtain ⟨k, hk0, hk1, hk2, hk3⟩ := ih hx
      exact ⟨k, hk0, by omega, hk2, hk3⟩
    · push Not at hx
      exact ⟨n + 1, by omega, le_rfl, hx.le, h1⟩

/-- The nominal window `[a, b]` is covered by the patches `k₀, …, k₁`, and they are exactly the
patches meeting it.
-/
theorem window {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (hab : a ≤ b) :
    ∃ k₀ k₁ : ℤ, k₀ ≤ k₁ ∧ (k₀ : ℝ) / m ≤ a ∧ b ≤ ((k₁ : ℝ) + 1) / m ∧
      ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ → (k : ℝ) / m ≤ b ∧ a ≤ ((k : ℝ) + 1) / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨⌈a * m⌉ - 1, ⌊b * m⌋, ?_, ?_, ?_, ?_⟩
  · have h1 : ⌈a * m⌉ ≤ ⌈b * m⌉ := Int.ceil_mono (mul_le_mul_of_nonneg_right hab hmpos.le)
    have h2 : ⌈b * m⌉ ≤ ⌊b * m⌋ + 1 := Int.ceil_le_floor_add_one _
    omega
  · rw [div_le_iff₀ hmpos]
    have := Int.ceil_lt_add_one (a * m)
    push_cast
    linarith
  · rw [le_div_iff₀ hmpos]
    have := Int.lt_floor_add_one (b * m)
    linarith
  · intro k hk0 hk1
    constructor
    · rw [div_le_iff₀ hmpos]
      have : (k : ℝ) ≤ b * m := (Int.le_floor.mp hk1)
      exact this
    · rw [le_div_iff₀ hmpos]
      have h1 : a * m ≤ ⌈a * m⌉ := Int.le_ceil _
      have h2 : (⌈a * m⌉ : ℝ) ≤ (k : ℝ) + 1 := by
        have : ⌈a * m⌉ ≤ k + 1 := by omega
        exact_mod_cast this
      linarith

variable {m : ℕ} {z : ℤ × ℤ} {γ : Config → grid.Walk 0 z} {rule : Config → ParametrizedWalk}
  {ω ω' : Config} {S S' : ℤ → ℤ}

/-- The labels of two configurations whose window patches agree differ by a constant on the window
labels.
-/
theorem label_sub_eq (hS : Spec m z γ rule ω S) (hS' : Spec m z γ rule ω' S') (k₀ k₁ : ℤ)
    (hagree : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z))) :
    ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ + 1 → S k - S' k = S k₀ - S' k₀ := by
  intro k hk
  induction k, hk using Int.leInduction with
  | base => intro _; rfl
  | succ n hn ih =>
    intro hn1
    have h1 := ih (by omega)
    rw [hS.2.1 n, hS'.2.1 n, hagree n hn (by omega)]
    omega

/-- The clock of a concatenated rule takes the value `k / m` at the label `S k`. -/
theorem clock_at_label (hS : Spec m z γ rule ω S) (k : ℤ) :
    (rule ω).val.2 (S k) = (k : ℝ) / m := by
  have hle : (S k : ℝ) ≤ (S (k + 1) : ℝ) := by
    have := hS.2.1 k
    have h2 : S k ≤ S (k + 1) := by omega
    exact_mod_cast h2
  rw [hS.2.2.2 k (S k : ℝ) le_rfl hle]
  simp

/-- The vertices of the two roads agree after the shift by `Δ` on the window labels. -/
theorem vertex_agree (hS : Spec m z γ rule ω S) (hS' : Spec m z γ rule ω' S') {k₀ k₁ : ℤ}
    (h01 : k₀ ≤ k₁)
    (hagree : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z)))
    (Δ : ℤ) (hΔ : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ + 1 → S k - S' k = Δ) :
    ∀ i : ℤ, S k₀ ≤ i → i ≤ S (k₁ + 1) → (rule ω).val.1 i = (rule ω').val.1 (i - Δ) := by
  intro i hi0 hi1
  obtain ⟨k, hk0, hk1, hSk, hSk1⟩ := exists_label_Icc S k₀ k₁ h01 i hi0 hi1
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = S k + j := ⟨(i - S k).toNat, by omega⟩
  have hg := hagree k hk0 hk1
  have hΔk := hΔ k hk0 (by omega)
  have hL := hS.2.1 k
  have hjL : j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length := by omega
  have hjL' : j ≤ (γ (ω' ∘ Bridge.edgeShift (k • z))).length := by
    rw [← hg]; exact hjL
  have e1 := hS.2.2.1 k j hjL
  have e2 := hS'.2.2.1 k j hjL'
  rw [show S k + (j : ℤ) - Δ = S' k + j by omega, e1, e2, hg]

/-- The clocks of the two roads agree after the shift by `Δ` on the window labels. -/
theorem clock_agree (hS : Spec m z γ rule ω S) (hS' : Spec m z γ rule ω' S') {k₀ k₁ : ℤ}
    (h01 : k₀ ≤ k₁)
    (hagree : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z)))
    (Δ : ℤ) (hΔ : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ + 1 → S k - S' k = Δ) :
    ∀ w : ℝ, (S k₀ : ℝ) ≤ w → w ≤ (S (k₁ + 1) : ℝ) → (rule ω).val.2 w = (rule ω').val.2 (w - Δ) :=
        by
  intro w hw0 hw1
  obtain ⟨k, hk0, hk1, hSk, hSk1⟩ :=
    exists_label_Icc (fun k : ℤ => (S k : ℝ)) k₀ k₁ h01 w hw0 hw1
  have hg := hagree k hk0 hk1
  have hΔk : (S' k : ℝ) = (S k : ℝ) - Δ := by
    have := hΔ k hk0 (by omega)
    have h2 : S' k = S k - Δ := by omega
    rw [h2]; push_cast; ring
  have hΔk1 : (S' (k + 1) : ℝ) = (S (k + 1) : ℝ) - Δ := by
    have := hΔ (k + 1) (by omega) (by omega)
    have h2 : S' (k + 1) = S (k + 1) - Δ := by omega
    rw [h2]; push_cast; ring
  have e1 := hS.2.2.2 k w hSk hSk1
  have e2 := hS'.2.2.2 k (w - Δ) (by rw [hΔk]; linarith) (by rw [hΔk1]; linarith)
  rw [e1, e2, ← hg, hΔk]
  congr 3
  ring

/-- The first hit of a nominal level inside the window differs by `Δ` between the two roads and lies
in the window
labels. -/
theorem cut_shift (hS : Spec m z γ rule ω S) (hS' : Spec m z γ rule ω' S') {k₀ k₁ : ℤ}
    (h01 : k₀ ≤ k₁)
    (hagree : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z)))
    (Δ : ℤ) (hΔ : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ + 1 → S k - S' k = Δ)
    (hsm : StrictMono (rule ω).val.2) (hsm' : StrictMono (rule ω').val.2) (t : ℝ)
    (ht0 : (k₀ : ℝ) / m ≤ t) (ht1 : t ≤ ((k₁ : ℝ) + 1) / m)
    (hcut : (rule ω).val.2 (cutParameter (rule ω) t) = t)
    (hcut' : (rule ω').val.2 (cutParameter (rule ω') t) = t) :
    cutParameter (rule ω) t = cutParameter (rule ω') t + Δ ∧
      (S k₀ : ℝ) ≤ cutParameter (rule ω) t ∧ cutParameter (rule ω) t ≤ (S (k₁ + 1) : ℝ) := by
  have hlo' : (S' k₀ : ℝ) ≤ cutParameter (rule ω') t :=
    hsm'.le_iff_le.mp (by rw [clock_at_label hS' k₀, hcut']; exact ht0)
  have hhi' : cutParameter (rule ω') t ≤ (S' (k₁ + 1) : ℝ) :=
    hsm'.le_iff_le.mp (by rw [hcut', clock_at_label hS' (k₁ + 1)]; push_cast; exact ht1)
  have hΔ0 : (S' k₀ : ℝ) = (S k₀ : ℝ) - Δ := by
    have := hΔ k₀ le_rfl (by omega)
    have h2 : S' k₀ = S k₀ - Δ := by omega
    rw [h2]; push_cast; ring
  have hΔ1 : (S' (k₁ + 1) : ℝ) = (S (k₁ + 1) : ℝ) - Δ := by
    have := hΔ (k₁ + 1) (by omega) le_rfl
    have h2 : S' (k₁ + 1) = S (k₁ + 1) - Δ := by omega
    rw [h2]; push_cast; ring
  have hin0 : (S k₀ : ℝ) ≤ cutParameter (rule ω') t + Δ := by linarith
  have hin1 : cutParameter (rule ω') t + Δ ≤ (S (k₁ + 1) : ℝ) := by linarith
  have hq := clock_agree hS hS' h01 hagree Δ hΔ _ hin0 hin1
  rw [add_sub_cancel_right, hcut'] at hq
  have heq : cutParameter (rule ω) t = cutParameter (rule ω') t + Δ :=
    hsm.injective (by rw [hcut, hq])
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq] <;> assumption

/-- The record of a window of a concatenated rule depends only on the patches meeting the window. -/
theorem record_eq_main (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m))
    (a b : ℝ) (hab : a ≤ b) (ω ω' : Config)
    (hagree : ∀ k : ℤ, (k : ℝ) / m ≤ b → a ≤ ((k : ℝ) + 1) / m →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z))) :
    roadRecord (rule ω) a b hab = roadRecord (rule ω') a b hab := by
  obtain ⟨S, hS⟩ := hrule ω
  obtain ⟨S', hS'⟩ := hrule ω'
  replace hS : Spec m z γ rule ω S := hS
  replace hS' : Spec m z γ rule ω' S' := hS'
  obtain ⟨k₀, k₁, h01, W1, W2, W3⟩ := window hm a b hab
  have hag : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z)) :=
    fun k h1 h2 => hagree k (W3 k h1 h2).1 (W3 k h1 h2).2
  have hΔ := label_sub_eq hS hS' k₀ k₁ hag
  obtain ⟨hsm, hcl⟩ := concatRule_clock m hm z hz γ rule hrule ω
  obtain ⟨hsm', hcl'⟩ := concatRule_clock m hm z hz γ rule hrule ω'
  obtain ⟨hla, hla_lo, hla_hi⟩ := cut_shift hS hS' h01 hag (S k₀ - S' k₀) (hΔ) hsm hsm' a
    W1 (hab.trans W2) (hcl a).1 (hcl' a).1
  obtain ⟨hlb, hlb_lo, hlb_hi⟩ := cut_shift hS hS' h01 hag (S k₀ - S' k₀) (hΔ) hsm hsm' b
    (W1.trans hab) W2 (hcl b).1 (hcl' b).1
  have hr : sSup {u : ℝ | (rule ω).val.2 u ≤ b} = sSup {u : ℝ | (rule ω').val.2 u ≤ b} +
      (S k₀ - S' k₀ :
  ℤ) := by
    rw [(hcl b).2, (hcl' b).2]; exact hlb
  refine roadRecord_eq_of_shift (rule ω) (rule ω') a b hab (S k₀ - S' k₀) (S k₀) (S (k₁ + 1))
    hla hr hla_lo hla_hi ?_ ?_ (vertex_agree hS hS' h01 hag _ hΔ)
    (clock_agree hS hS' h01 hag _ hΔ)
  · rw [(hcl b).2]; exact hlb_lo
  · rw [(hcl b).2]; exact hlb_hi

end AhlbergHoffman.Strict.Improvement.ConcatRuleRecordEqAux

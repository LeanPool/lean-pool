/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGraph
public import Mathlib.Tactic

/-! Pointwise channel ordering for the finite Airy bridge observation graph. -/

@[expose] public section

open PathLaws.LastPassage.AiryBridgeGraph

namespace PathLaws.LastPassage

/-- A channel-perturbed bridge preserves strict rank order: adjacent upper B-block
chords are ordered either by an edge or by separated endpoint chords; the cut
is protected by clearance, and the lower A-block is already strictly ordered.
This is the pointwise good-clearance implication underlying Dauvergne–Virág,
Theorem 7.2 and (65). Equations (63) and (65) print opposite conventions for
the named event `R`; that complement discrepancy must be reconciled before an
event-level export. -/
theorem strictAnti_of_bridge_channels {n ℓ : ℕ} (r : Fin ℓ) (J : ℕ)
    (δ u : ℝ) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (x : Fin (n + 1) → Fin (ℓ + 1) → ℝ)
    (hx : ∀ s, StrictAnti (fun i => x i s))
    (B : Fin (n + 1) → ℝ)
    (hchannel : ∀ i : Fin (n + 1), i.val < J →
      |B i - ((1 - u) * x i r.castSucc + u * x i r.succ)| < δ / 2)
    (hconnected : ∀ i : Fin n, i.succ.val < J →
      adjacency δ x (i.castSucc, r) (i.succ, r) = true → B i.succ < B i.castSucc)
    (hcut : ∀ i : Fin n, i.succ.val = J →
      δ ≤ (1 - u) * x i.castSucc r.castSucc + u * x i.castSucc r.succ - B i.succ)
    (hlower : ∀ i : Fin n, J ≤ i.castSucc.val → B i.succ < B i.castSucc) :
    StrictAnti B := by
  -- Reduce strict anti-monotonicity to its adjacent successor inequalities.
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  have hxi0 := Fin.strictAnti_iff_succ_lt.mp (hx r.castSucc) i
  have hxi1 := Fin.strictAnti_iff_succ_lt.mp (hx r.succ) i
  by_cases hbelow : i.succ.val < J
  · -- In the upper B-block, an existing graph edge gives the adjacent order.
    by_cases hedge : adjacency δ x (i.castSucc, r) (i.succ, r) = true
    · exact hconnected i hbelow hedge
    · -- Without an edge, separated endpoint chords preserve order under interpolation.
      simp only [adjacency, decide_eq_true_eq, true_and] at hedge
      have hnotgap : ¬ (|x i.castSucc r.castSucc - x i.succ r.castSucc| ≤ δ ∨
          |x i.castSucc r.succ - x i.succ r.succ| ≤ δ) := by
        intro hg
        apply hedge
        exact Or.inl ⟨by simp, hg⟩
      have hgap0 : δ < x i.castSucc r.castSucc - x i.succ r.castSucc := by
        have habs : δ < |x i.castSucc r.castSucc - x i.succ r.castSucc| :=
          lt_of_not_ge (fun h => hnotgap (Or.inl h))
        rw [abs_of_pos (sub_pos.mpr hxi0)] at habs
        exact habs
      have hgap1 : δ < x i.castSucc r.succ - x i.succ r.succ := by
        have habs : δ < |x i.castSucc r.succ - x i.succ r.succ| :=
          lt_of_not_ge (fun h => hnotgap (Or.inr h))
        rw [abs_of_pos (sub_pos.mpr hxi1)] at habs
        exact habs
      have hweight : δ < (1 - u) * (x i.castSucc r.castSucc - x i.succ r.castSucc) +
          u * (x i.castSucc r.succ - x i.succ r.succ) := by
        -- The convex weights preserve the strict endpoint gap, including either endpoint weight.
        by_cases hu0 : u = 0
        · simp [hu0]
          exact hgap0
        · by_cases hu1 : u = 1
          · simp [hu1]
            simpa [hu1] using hgap1
          · have hposu : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            have hltu : u < 1 := lt_of_le_of_ne hu' hu1
            have hposv : 0 < 1 - u := sub_pos.mpr hltu
            have hp0 := mul_pos hposv (sub_pos.mpr hgap0)
            have hp1 := mul_pos hposu (sub_pos.mpr hgap1)
            nlinarith
      have hbelowNat : i.val + 1 < J := by simpa using hbelow
      have hcast : i.castSucc.val < J := by simp; omega
      have hci := hchannel i.castSucc hcast
      have hcs := hchannel i.succ hbelowNat
      -- The two errors total less than δ, leaving a positive ordered gap.
      have hresult : B i.castSucc - B i.succ > 0 := by
        rw [abs_lt] at hci hcs
        nlinarith [hweight]
      exact sub_pos.mp hresult
  · by_cases hcutrank : i.succ.val = J
    · -- At the upper/lower cut, clearance leaves a nonnegative half-margin after deviation.
      have hclear := hcut i hcutrank
      have hcutNat : i.val + 1 = J := by simpa using hcutrank
      have hcast : i.castSucc.val < J := by
        simp
        omega
      have hci := hchannel i.castSucc hcast
      rw [abs_lt] at hci
      have hmargin : 0 ≤ δ / 2 := div_nonneg hδ (by norm_num)
      nlinarith
    · -- In the lower A-block both endpoints lie in the mutually conditioned order.
      have hstart : J ≤ i.castSucc.val := by
        change J ≤ i.val
        have hbelowNat : ¬ i.val + 1 < J := by simpa using hbelow
        have hcutNat : i.val + 1 ≠ J := by simpa using hcutrank
        have hsucc : J < i.val + 1 := by omega
        omega
      exact hlower i hstart

end PathLaws.LastPassage

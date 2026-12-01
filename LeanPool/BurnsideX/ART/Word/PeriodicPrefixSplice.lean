/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodCuts
public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixes
public import LeanPool.BurnsideX.ART.Word.EqualLengthAlignedPeriods

/-! # A signed prefix splice is a padded actual periodic prefix -/

@[expose] public section

namespace ART

/-- Two prefixes which meet the same full period determine the same phase
at that meeting point. Replacing the second prefix by another prefix of
its actual ray is therefore a periodic walk. Padding by whole periods turns
the walk into an actual nonnegative prefix, with its exact length retained. -/
theorem exists_padded_periodic_prefix_of_common_middle
    {α : Type*}
    (a b X cap beta middle : List (α × Bool)) (K J H : ℕ)
    (ha : a ≠ []) (hlen : a.length = b.length)
    (hX : X ++ middle <+: (List.replicate K a).flatten)
    (hcap : cap ++ middle <+: (List.replicate J b).flatten)
    (hbeta : beta <+: (List.replicate H b).flatten)
    (hlong : a.length ≤ middle.length) :
    ∃ N L : ℕ, ∃ w : List (α × Bool),
      w <+: (List.replicate L a).flatten ∧
      FreeGroup.mk a ^ N * FreeGroup.mk X * (FreeGroup.mk cap)⁻¹ * FreeGroup.mk beta =
        FreeGroup.mk w ∧
      w.length + cap.length = N * a.length + X.length + beta.length := by
  classical
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha
  have hphase : a.rotate X.length = b.rotate cap.length :=
    eq_of_equal_length_periodic_prefixes (a.rotate X.length) (b.rotate cap.length)
      middle K J (prefix_rotated_period_after_cut a X middle K hX)
      (prefix_rotated_period_after_cut b cap middle J hcap)
      (by simpa only [List.length_rotate] using hlen)
      (by simpa only [List.length_rotate] using hlong)
  let N := cap.length
  have hpad : cap.length ≤ N * a.length := by
    simpa only [N, Nat.mul_one] using
      Nat.mul_le_mul_left cap.length (show 1 ≤ a.length by omega)
  let t := N * a.length + X.length - cap.length
  have hsum : t + cap.length = N * a.length + X.length := by
    dsimp only [t]
    omega
  let W := ((List.replicate (t + 1) a).flatten).take t
  have htbound : t ≤ (t + 1) * a.length := by
    have hmul := Nat.mul_le_mul_left (t + 1) (show 1 ≤ a.length by omega)
    simp only [Nat.mul_one] at hmul
    omega
  have hWlen : W.length = t := by
    simp only [W, List.length_take, PowerRemainder.length_flatten_replicate,
      min_eq_left htbound]
  have hW : W <+: (List.replicate (t + 1) a).flatten := List.take_prefix _ _
  have hrotate : a.rotate W.length = b := by
    rw [hWlen]
    apply List.rotate_injective cap.length
    dsimp only
    rw [List.rotate_rotate, hsum, Nat.mul_comm N a.length,
      ← List.rotate_rotate, List.rotate_length_mul]
    exact hphase
  have hcapPrefix : cap <+: (List.replicate J b).flatten :=
    (List.prefix_append cap middle).trans hcap
  obtain ⟨Kcap, hWcap⟩ := append_prefix_rotated_power_of_prefix_power a W cap
    ha (t + 1) J hW (by simpa only [hrotate] using hcapPrefix)
  obtain ⟨Kbeta, hWbeta⟩ := append_prefix_rotated_power_of_prefix_power a W beta
    ha (t + 1) H hW (by simpa only [hrotate] using hbeta)
  have hXPrefix : X <+: (List.replicate K a).flatten :=
    (List.prefix_append X middle).trans hX
  have hpadX : (List.replicate N a).flatten ++ X <+:
      (List.replicate (N + K) a).flatten := by
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr hXPrefix
  have hequalLen : (W ++ cap).length = ((List.replicate N a).flatten ++ X).length := by
    simp only [List.length_append, hWlen, PowerRemainder.length_flatten_replicate]
    exact hsum
  have hWcapSame : W ++ cap <+: (List.replicate (N + K) a).flatten :=
    prefix_replicate_of_prefix_length_le a (W ++ cap) Kcap (N + K) hWcap (by
      rw [hequalLen]
      simpa only [PowerRemainder.length_flatten_replicate] using hpadX.length_le)
  have hequal : W ++ cap = (List.replicate N a).flatten ++ X :=
    (List.prefix_of_prefix_length_le hWcapSame hpadX hequalLen.le).eq_of_length hequalLen
  refine ⟨N, Kbeta, W ++ beta, hWbeta, ?_, ?_⟩
  · rw [FreeGroup.pow_mk, FreeGroup.mul_mk, ← hequal]
    simp only [← FreeGroup.mul_mk, mul_assoc, mul_inv_cancel_left]
  · simp only [List.length_append, hWlen]
    omega

/-- Prefix-class injectivity on the actual periodic ray identifies the
signed length of two such splices. Both walks are padded to the SAME power
before injectivity is used; no injectivity of period rotations is assumed. -/
theorem periodic_splice_signed_length_eq_of_prefix_classes
    {α G : Type*} [Group G]
    (f : FreeGroup α →* G) (a : List (α × Bool)) (ha : a ≠ [])
    (hinjective : ∀ (u v : List (α × Bool)) (K J : ℕ),
      u <+: (List.replicate K a).flatten → v <+: (List.replicate J a).flatten →
      f (FreeGroup.mk u) = f (FreeGroup.mk v) → u = v)
    (b₁ X₁ cap₁ beta₁ middle₁ b₂ X₂ cap₂ beta₂ middle₂ : List (α × Bool))
    (K₁ J₁ H₁ K₂ J₂ H₂ : ℕ)
    (hlen₁ : a.length = b₁.length) (hlen₂ : a.length = b₂.length)
    (hX₁ : X₁ ++ middle₁ <+: (List.replicate K₁ a).flatten)
    (hcap₁ : cap₁ ++ middle₁ <+: (List.replicate J₁ b₁).flatten)
    (hbeta₁ : beta₁ <+: (List.replicate H₁ b₁).flatten)
    (hlong₁ : a.length ≤ middle₁.length)
    (hX₂ : X₂ ++ middle₂ <+: (List.replicate K₂ a).flatten)
    (hcap₂ : cap₂ ++ middle₂ <+: (List.replicate J₂ b₂).flatten)
    (hbeta₂ : beta₂ <+: (List.replicate H₂ b₂).flatten)
    (hlong₂ : a.length ≤ middle₂.length)
    (hclass : f (FreeGroup.mk X₁ * (FreeGroup.mk cap₁)⁻¹ * FreeGroup.mk beta₁) =
      f (FreeGroup.mk X₂ * (FreeGroup.mk cap₂)⁻¹ * FreeGroup.mk beta₂)) :
    X₁.length + beta₁.length + cap₂.length =
      X₂.length + beta₂.length + cap₁.length := by
  classical
  obtain ⟨N₁, L₁, w₁, hw₁, hgroup₁, hlength₁⟩ :=
    exists_padded_periodic_prefix_of_common_middle a b₁ X₁ cap₁ beta₁ middle₁
      K₁ J₁ H₁ ha hlen₁ hX₁ hcap₁ hbeta₁ hlong₁
  obtain ⟨N₂, L₂, w₂, hw₂, hgroup₂, hlength₂⟩ :=
    exists_padded_periodic_prefix_of_common_middle a b₂ X₂ cap₂ beta₂ middle₂
      K₂ J₂ H₂ ha hlen₂ hX₂ hcap₂ hbeta₂ hlong₂
  let g₁ := FreeGroup.mk X₁ * (FreeGroup.mk cap₁)⁻¹ * FreeGroup.mk beta₁
  let g₂ := FreeGroup.mk X₂ * (FreeGroup.mk cap₂)⁻¹ * FreeGroup.mk beta₂
  have hg₁ : FreeGroup.mk a ^ N₁ * g₁ = FreeGroup.mk w₁ := by
    simpa only [g₁, mul_assoc] using hgroup₁
  have hg₂ : FreeGroup.mk a ^ N₂ * g₂ = FreeGroup.mk w₂ := by
    simpa only [g₂, mul_assoc] using hgroup₂
  have hclass' : f g₁ = f g₂ := hclass
  let p₁ := (List.replicate N₂ a).flatten ++ w₁
  let p₂ := (List.replicate N₁ a).flatten ++ w₂
  have hp₁ : p₁ <+: (List.replicate (N₂ + L₁) a).flatten := by
    dsimp only [p₁]
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr hw₁
  have hp₂ : p₂ <+: (List.replicate (N₁ + L₂) a).flatten := by
    dsimp only [p₂]
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr hw₂
  have hf₁ : f (FreeGroup.mk p₁) = f (FreeGroup.mk a) ^ (N₂ + N₁) * f g₁ := by
    calc
      _ = f (FreeGroup.mk a ^ N₂ * FreeGroup.mk w₁) := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk]
      _ = f (FreeGroup.mk a ^ N₂ * (FreeGroup.mk a ^ N₁ * g₁)) := by rw [hg₁]
      _ = f (FreeGroup.mk a ^ (N₂ + N₁) * g₁) := by rw [pow_add, mul_assoc]
      _ = _ := by rw [map_mul, map_pow]
  have hf₂ : f (FreeGroup.mk p₂) = f (FreeGroup.mk a) ^ (N₁ + N₂) * f g₂ := by
    calc
      _ = f (FreeGroup.mk a ^ N₁ * FreeGroup.mk w₂) := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk]
      _ = f (FreeGroup.mk a ^ N₁ * (FreeGroup.mk a ^ N₂ * g₂)) := by rw [hg₂]
      _ = f (FreeGroup.mk a ^ (N₁ + N₂) * g₂) := by rw [pow_add, mul_assoc]
      _ = _ := by rw [map_mul, map_pow]
  have hwords : p₁ = p₂ := hinjective p₁ p₂ (N₂ + L₁) (N₁ + L₂) hp₁ hp₂ (by
    rw [hf₁, hf₂, Nat.add_comm N₂ N₁, hclass'])
  have hlength := congrArg List.length hwords
  simp only [p₁, p₂, List.length_append, PowerRemainder.length_flatten_replicate] at hlength
  omega

end ART

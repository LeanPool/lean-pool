/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleCovarianceAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleTrackingAux

/-!
# The deterministic core of the covariance of the output rule (`blockRule_covariance` helpers)

Source: Part V, Section 9.5. A parametrized walk `p` that visits the vertices of the walks `w m` (`m
∈ ℤ`, each of
positive length) in succession, with nominal clock `walkClock g n (E m) (E (m + 1)) (w m) / D` on
the piece `m`
(`RuleData`), and a second one `p'` of the same kind for the walks `w' m` and the levels `E' m`. If
the pieces of `p`
are the translates by `z` of those of `p'`, shifted by `K` blocks, and the levels differ by `i D`,
where
`toPlane z = (i D) (n A)`, then `p` is the translate of `p'` by `z` after a shift of the occurrence
labels, and its
nominal clock exceeds that of `p'` by `i`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- A parametrized walk that visits the walks `w m` of positive length in succession with the clock
of the walk
between the levels `E m`, `E (m + 1)`, divided by `D`. -/
def RuleData (g : RoadGeometry f) (n D : ℕ+) (E : ℤ → ℤ) (w : ℤ → AnyWalk) (p : ParametrizedWalk) :
Prop :=
  ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧ (∀ m, 1 ≤ (w m).length) ∧
    (∀ m, idx (m + 1) = idx m + ((w m).length : ℤ)) ∧
    (∀ (m : ℤ) (j : ℕ), j ≤ (w m).length → p.val.1 (idx m + (j : ℤ) + k) = (w m).2.2.getVert j) ∧
    (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((w m).length : ℝ) →
      p.val.2 (((idx m + k : ℤ) : ℝ) + y) = walkClock g n (E m : ℝ) (E (m + 1) : ℝ) (w m) y /
          (D : ℝ))

/-- The labels of the translated pieces: `idx (m + K) = idx K + idx' m`. -/
theorem idx_add {idx idx' : ℤ → ℤ} {w w' : ℤ → AnyWalk} {z : ℤ × ℤ} {K : ℤ}
    (h0' : idx' 0 = 0) (hidx : ∀ m, idx (m + 1) = idx m + ((w m).length : ℤ))
    (hidx' : ∀ m, idx' (m + 1) = idx' m + ((w' m).length : ℤ))
    (hw : ∀ m, w (m + K) = (w' m).translate z) (m : ℤ) : idx (m + K) = idx K + idx' m := by
  have hstep : ∀ m, idx (m + 1 + K) = idx (m + K) + ((w' m).length : ℤ) := fun m => by
    have h := hidx (m + K)
    rw [hw m, length_translate] at h
    rwa [show m + 1 + K = m + K + 1 by ring]
  induction m using Int.induction_on with
  | zero => simp [h0']
  | succ i ih => rw [hstep, hidx', ih]; ring
  | pred i ih =>
    have h1 := hstep (-(i : ℤ) - 1)
    have h2 := hidx' (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h1 h2
    linarith

/-- The vertices and the clock of two rules whose pieces are translates of each other. -/
theorem covariance_of_data {D : ℕ+} {z : ℤ × ℤ} {K i : ℤ}
    (hz : toPlane z = ((i * (D : ℤ) : ℤ) : ℝ) • ((n : ℝ) • directionA g))
    {E E' : ℤ → ℤ} {w w' : ℤ → AnyWalk} {p p' : ParametrizedWalk}
    (h : RuleData g n D E w p) (h' : RuleData g n D E' w' p')
    (hw : ∀ m, w (m + K) = (w' m).translate z) (hE : ∀ m, E (m + K) = E' m + i * (D : ℤ)) :
    ∃ k₀ : ℤ, (∀ j : ℤ, p.val.1 (j + k₀) = p'.val.1 j + z) ∧ ∀ t : ℝ, p.val.2 (t + k₀) =
        p'.val.2 t + i :=
    by
  obtain ⟨k, idx, h0, hlen, hidx, hvert, hclock⟩ := h
  obtain ⟨k', idx', h0', hlen', hidx', hvert', hclock'⟩ := h'
  have hiK := idx_add h0' hidx hidx' hw
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D.pos
  refine ⟨idx K + k - k', fun j => ?_, fun t => ?_⟩
  · obtain ⟨m, hm0, hm1⟩ := BlockRuleTrackingAux.exists_index_of_succ_le idx' (fun m => by
      have := hlen' m
      rw [hidx' m]
      omega) (j - k')
    have hjl : (j - k' - idx' m).toNat ≤ (w' m).length := by
      have := hidx' m
      omega
    have e1 : j + (idx K + k - k') = idx (m + K) + ((j - k' - idx' m).toNat : ℤ) + k := by
      rw [hiK m]
      have := Int.toNat_of_nonneg (show 0 ≤ j - k' - idx' m by omega)
      omega
    have e2 : j = idx' m + ((j - k' - idx' m).toNat : ℤ) + k' := by
      have := Int.toNat_of_nonneg (show 0 ≤ j - k' - idx' m by omega)
      omega
    rw [e1, hvert (m + K) _ (by rw [hw m, length_translate]; exact hjl), hw m, getVert_translate]
    conv_rhs => rw [e2]
    rw [hvert' m _ hjl]
  · have hfl : ((⌊t - k'⌋ : ℤ) : ℝ) ≤ t - k' := Int.floor_le _
    have hfl' : t - k' < ((⌊t - k'⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    obtain ⟨m, hm0, hm1⟩ := BlockRuleTrackingAux.exists_index_of_succ_le idx' (fun m => by
      have := hlen' m
      rw [hidx' m]
      omega) ⌊t - k'⌋
    have hm0' : (idx' m : ℝ) ≤ t - k' := le_trans (by exact_mod_cast hm0) hfl
    have hm1' : t - k' < (idx' (m + 1) : ℝ) := by
      have : ((⌊t - k'⌋ : ℤ) : ℝ) + 1 ≤ (idx' (m + 1) : ℝ) := by exact_mod_cast hm1
      linarith
    have hy0 : 0 ≤ t - k' - idx' m := sub_nonneg.2 hm0'
    have hy1 : t - k' - idx' m ≤ ((w' m).length : ℝ) := by
      have := hidx' m
      have h2 : (idx' (m + 1) : ℝ) = (idx' m : ℝ) + ((w' m).length : ℝ) := by exact_mod_cast this
      linarith
    have hy1' : t - k' - idx' m ≤ ((w (m + K)).length : ℝ) := by
      rw [hw m, length_translate]; exact hy1
    have e1 : t + ((idx K + k - k' : ℤ) : ℝ) = ((idx (m + K) + k : ℤ) : ℝ) + (t - k' - idx' m) := by
      rw [hiK m]; push_cast; ring
    have e2 : t = ((idx' m + k' : ℤ) : ℝ) + (t - k' - idx' m) := by push_cast; ring
    rw [e1, hclock (m + K) _ hy0 hy1']
    conv_rhs => rw [e2, hclock' m _ hy0 hy1]
    have hE1 : (E (m + K) : ℝ) = (E' m : ℝ) + ((i * (D : ℤ) : ℤ) : ℝ) := by
      rw [hE m, Int.cast_add]
    have hE2 : (E (m + K + 1) : ℝ) = (E' (m + 1) : ℝ) + ((i * (D : ℤ) : ℤ) : ℝ) := by
      rw [show m + K + 1 = m + 1 + K by ring, hE (m + 1), Int.cast_add]
    have hc : ((i * (D : ℤ) : ℤ) : ℝ) = (i : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hw m, hE1, hE2, walkClock_translate hz _ _ _ hy0, hc, add_div, mul_div_cancel_right₀ _
    hDpos.ne']

end AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux

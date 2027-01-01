/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatenatedWalkAux

/-!
# Deterministic helpers for `concatRule_exists`

Source: Part V, Section 3.3. For a family `W k : grid.Walk 0 z` of walks to `z ≠ 0` (the patches
read in the
configurations `ω ∘ edgeShift (k • z)`) and `m ≥ 1`, the patches translated by `k • z` concatenate
into a
parametrized walk with occurrence labels `S k` (`S 0 = 0`, `S (k + 1) = S k + length (W k)`) and
with the nominal
level `(k + (u - S k) / length (W k)) / m` at the occurrence coordinate `u ∈ [S k, S (k + 1)]`.

The occurrence labels, the vertex sequence and the piecewise clock are those of
`ConcatenatedWalkAux`; the
normalization shift it returns is `0` because the clock vanishes at `S 0 = 0` and is negative at
`-1`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleExistsAux

open AhlbergHoffman.Strict AhlbergHoffman.Strict.Roads

variable (m : ℕ) (z : ℤ × ℤ) (W : ℤ → grid.Walk 0 z)

/-- The nominal clock of patch `k` at the local occurrence coordinate `y`: an equal share of `[k /
m, (k + 1) / m]`
for each edge occurrence. -/
def theta (k : ℤ) (y : ℝ) : ℝ := ((k : ℝ) + y / ((W k).length : ℝ)) / m

/-- Patch `k` as a walk from `k • z` to `(k + 1) • z`. -/
def patch (k : ℤ) : grid.Walk (k • z) ((k + 1) • z) :=
  (Bridge.walkEquivOfIso (Bridge.shiftIso (k • z)) 0 z (W k)).copy
    (by simp [Bridge.shiftIso_apply]) (by simp [Bridge.shiftIso_apply, add_smul, add_comm])

theorem patch_length (k : ℤ) : (patch z W k).length = (W k).length := by
  simp [patch, Bridge.length_walkEquivOfIso]

theorem patch_getVert (k : ℤ) (j : ℕ) :
    (patch z W k).getVert j = k • z + (W k).getVert j := by
  simp only [patch, SimpleGraph.Walk.getVert_copy, Bridge.walkEquivOfIso_apply,
    SimpleGraph.Walk.getVert_map]
  exact add_comm _ _

theorem length_pos (hz : z ≠ 0) (k : ℤ) : 0 < (W k).length := by
  rcases Nat.eq_zero_or_pos (W k).length with h | h
  · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h).symm hz
  · exact h

/-- The positive lengths of the patches. -/
def lengths (hz : z ≠ 0) (k : ℤ) : ℕ+ := ⟨(W k).length, length_pos z W hz k⟩

variable {m} in
theorem theta_continuous (k : ℤ) : Continuous (theta m z W k) := by
  unfold theta
  fun_prop

theorem theta_monotone (k : ℤ) : Monotone (theta m z W k) := by
  intro a b hab
  have hL : (0 : ℝ) ≤ ((W k).length : ℝ) := Nat.cast_nonneg _
  unfold theta
  gcongr

theorem theta_join (hz : z ≠ 0) (k : ℤ) :
    theta m z W k ((W k).length : ℝ) = theta m z W (k + 1) 0 := by
  have hL : ((W k).length : ℝ) ≠ 0 := by exact_mod_cast (length_pos z W hz k).ne'
  simp only [theta, zero_div, add_zero, div_self hL, Int.cast_add, Int.cast_one]

theorem theta_lt (hm : 0 < m) (hz : z ≠ 0) (k : ℤ) :
    theta m z W k 0 < theta m z W k ((W k).length : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : ((W k).length : ℝ) ≠ 0 := by exact_mod_cast (length_pos z W hz k).ne'
  simp only [theta, zero_div, add_zero, div_self hL]
  exact div_lt_div_of_pos_right (by linarith) hmpos

theorem theta_zero_atTop (hm : 0 < m) : Tendsto (fun k : ℤ => theta m z W k 0) atTop atTop := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have : (fun k : ℤ => theta m z W k 0) = fun k : ℤ => (k : ℝ) / m := by
    funext k
    simp [theta]
  rw [this]
  exact tendsto_intCast_atTop_atTop.atTop_div_const hmpos

theorem theta_zero_atBot (hm : 0 < m) : Tendsto (fun k : ℤ => theta m z W k 0) atBot atBot := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have : (fun k : ℤ => theta m z W k 0) = fun k : ℤ => (k : ℝ) / m := by
    funext k
    simp [theta]
  rw [this]
  exact (tendsto_intCast_atBot_iff.2 tendsto_id).atBot_div_const hmpos

/-- The concatenated parametrized walk of the translated patches, with the labels `blockStart`. -/
theorem exists_walk (hm : 1 ≤ m) (hz : z ≠ 0) :
    ∃ p : ParametrizedWalk, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((W k).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (W k).length → p.val.1 (S k + j) = k • z + (W k).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        p.val.2 u = ((k : ℝ) + (u - S k) / ((W k).length : ℝ)) / m) := by
  classical
  have hm0 : 0 < m := hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  let l := lengths z W hz
  have hl (k : ℤ) : (l k : ℕ) = (patch z W k).length := (patch_length z W k).symm
  let θ := theta m z W
  have hLpos (k : ℤ) : (0 : ℝ) < ((W k).length : ℝ) := by exact_mod_cast length_pos z W hz k
  have hj (k : ℤ) : θ k (l k : ℝ) = θ (k + 1) 0 := theta_join m z W hz k
  have hc (k : ℤ) : ContinuousOn (θ k) (Icc (0 : ℝ) (l k : ℝ)) :=
    (theta_continuous z W k).continuousOn
  have hmo (k : ℤ) : MonotoneOn (θ k) (Icc (0 : ℝ) (l k : ℝ)) :=
    (theta_monotone m z W k).monotoneOn _
  have hp (k : ℤ) : θ k 0 < θ k (l k : ℝ) := theta_lt m z W hm0 hz k
  let F : C(ℝ, ℝ) := ⟨ConcatenatedWalkAux.clock l θ,
    ConcatenatedWalkAux.clock_continuous l θ hc hj⟩
  have hf : Monotone F := ConcatenatedWalkAux.clock_monotone l θ hmo hj hp
  have hlo (b : ℝ) : ∃ i : ℤ, F i < b := by
    obtain ⟨k, hk⟩ := ((theta_zero_atBot m z W hm0).eventually (eventually_le_atBot (b - 1))).exists
    refine ⟨blockStart l k, ?_⟩
    change ConcatenatedWalkAux.clock l θ (blockStart l k) < b
    rw [ConcatenatedWalkAux.clock_start l θ hj]
    linarith only [hk]
  have hhi (b : ℝ) : ∃ i : ℤ, b < F i := by
    obtain ⟨k, hk⟩ := ((theta_zero_atTop m z W hm0).eventually (eventually_ge_atTop (b + 1))).exists
    refine ⟨blockStart l k, ?_⟩
    change b < ConcatenatedWalkAux.clock l θ (blockStart l k)
    rw [ConcatenatedWalkAux.clock_start l θ hj]
    linarith only [hk]
  obtain ⟨p, k0, hv, ht⟩ := ConcatenatedWalkAux.normalize
    (ConcatenatedWalkAux.vertex (fun k : ℤ => k • z) (patch z W) l) F
    (ConcatenatedWalkAux.vertex_adj (fun k : ℤ => k • z) (patch z W) l hl) hf hlo hhi
  -- the clock vanishes at `0` and is negative at `-1`
  have hF0 : F 0 = 0 := by
    have h0 := ConcatenatedWalkAux.clock_start l θ hj 0
    rw [blockStart_zero, Int.cast_zero] at h0
    change ConcatenatedWalkAux.clock l θ 0 = 0
    rw [h0]
    simp [θ, theta]
  have hFneg : F (-1) < 0 := by
    have h0 := blockStart_add_one l (-1)
    rw [neg_add_cancel, blockStart_zero] at h0
    have hle : blockStart l (-1) ≤ -1 := blockStart_le_of_nonpos l (by omega)
    have hge : (-1 : ℤ) ≤ blockStart l (-1 + 1) := by rw [neg_add_cancel, blockStart_zero]; omega
    have hcl := ConcatenatedWalkAux.clock_on_interval l θ hj (-1) (-1 : ℝ)
      ⟨by exact_mod_cast hle, by exact_mod_cast hge⟩
    change ConcatenatedWalkAux.clock l θ (-1) < 0
    rw [hcl]
    have hL : (0 : ℝ) < (l (-1) : ℝ) := by exact_mod_cast (l (-1)).pos
    have hS : ((blockStart l (-1) : ℤ) : ℝ) = -((l (-1) : ℕ) : ℝ) := by
      have : blockStart l (-1) = -((l (-1) : ℕ) : ℤ) := by omega
      rw [this]
      push_cast
      rfl
    have hlt : (-1 - ((blockStart l (-1) : ℤ) : ℝ)) / ((W (-1)).length : ℝ) < 1 := by
      rw [div_lt_one (hLpos (-1)), hS]
      change -1 - -((l (-1) : ℕ) : ℝ) < ((l (-1) : ℕ) : ℝ)
      linarith
    change (((-1 : ℤ) : ℝ) + (-1 - ((blockStart l (-1) : ℤ) : ℝ)) / ((W (-1)).length : ℝ)) / m < 0
    apply div_neg_of_neg_of_pos _ hmpos
    push_cast
    linarith
  obtain ⟨-, -, -, -, -, hn1, hn0⟩ := p.property
  have h1 : F (-1 - (k0 : ℝ)) < 0 := by
    have := ht (-1 - (k0 : ℝ))
    rw [sub_add_cancel] at this
    rw [← this]
    exact hn1
  have h2 : 0 ≤ F (-(k0 : ℝ)) := by
    have := ht (-(k0 : ℝ))
    rw [neg_add_cancel] at this
    rw [← this]
    exact hn0
  have hk0 : k0 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : k0 ≤ -1)
      have h3 := hf (show (0 : ℝ) ≤ -1 - (k0 : ℝ) by linarith)
      rw [hF0] at h3
      linarith
    · have hk : (1 : ℝ) ≤ k0 := by exact_mod_cast hgt
      have h3 := hf (show -(k0 : ℝ) ≤ -1 by linarith)
      linarith
  subst hk0
  refine ⟨p, blockStart l, blockStart_zero l, fun k => blockStart_add_one l k, ?_, ?_⟩
  · intro k j hj'
    have hi : blockStart l k ≤ blockStart l k + (j : ℤ) ∧
        blockStart l k + (j : ℤ) ≤ blockStart l (k + 1) := by
      rw [blockStart_add_one]
      have : (j : ℤ) ≤ ((l k : ℕ) : ℤ) := by exact_mod_cast hj'
      omega
    have h := hv (blockStart l k + (j : ℤ))
    rw [add_zero] at h
    rw [h, ConcatenatedWalkAux.vertex_on_interval (fun k : ℤ => k • z) (patch z W) l hl k _ hi,
      add_sub_cancel_left, Int.toNat_natCast, patch_getVert]
  · intro k u hu1 hu2
    have h := ht u
    rw [Int.cast_zero, add_zero] at h
    rw [h]
    change ConcatenatedWalkAux.clock l θ u = _
    rw [ConcatenatedWalkAux.clock_on_interval l θ hj k u ⟨hu1, hu2⟩]
    rfl

end AhlbergHoffman.Strict.Improvement.ConcatRuleExistsAux

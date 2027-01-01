/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk

/-!
# Tracking of a concatenation of block walks

Source: Part V, Section 9.5. A parametrized walk that visits the vertices of the walks `W m` (`m ∈
ℤ`, each of
positive length) in succession, with nominal clock `θ m / D` on the piece `m`, tracks the nominal
line within `R / D`
at scale `D n` as soon as every `W m` tracks it within `R` at scale `n` with the clock `θ m`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleTrackingAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- A sequence of integers that increases by at least one at every step locates each integer `i` in
some interval
`[E m, E (m + 1))`. -/
theorem exists_index_of_succ_le (E : ℤ → ℤ) (hE : ∀ m, E m + 1 ≤ E (m + 1)) (i : ℤ) :
    ∃ m : ℤ, E m ≤ i ∧ i < E (m + 1) := by
  have hup : ∀ m : ℕ, E 0 + (m : ℤ) ≤ E (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hE (m : ℤ)
      push_cast
      linarith
  have hdown : ∀ m : ℕ, E (-(m : ℤ)) + (m : ℤ) ≤ E 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hE (-((m : ℤ) + 1))
      rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring] at h
      push_cast
      linarith
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, E z ≤ i → z ≤ b := by
    refine ⟨(i - E 0).toNat, fun z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    have hz0 : 0 ≤ z := by
      have := Int.self_le_toNat (i - E 0)
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    have h1 := hup k
    have := Int.self_le_toNat (i - E 0)
    omega
  have hne : ∃ z : ℤ, E z ≤ i := by
    refine ⟨-((E 0 - i).toNat : ℤ), ?_⟩
    have h1 := hdown (E 0 - i).toNat
    have := Int.self_le_toNat (E 0 - i)
    omega
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨m, hm, ?_⟩
  by_contra hcon
  push Not at hcon
  have := hmax (m + 1) hcon
  omega

/-- On a piece, the position of the concatenation is the position of the piece. -/
theorem walkPoint_eq_pos (p : ParametrizedWalk) (W : AnyWalk) (N : ℤ) (u : ℝ)
    (h0 : (N : ℝ) ≤ u) (h1 : u < (N : ℝ) + (W.length : ℝ))
    (hv : ∀ i : ℕ, i ≤ W.length → p.val.1 (N + (i : ℤ)) = W.2.2.getVert i) :
    walkPoint p u = W.pos (u - N) := by
  have hy0 : 0 ≤ u - (N : ℝ) := sub_nonneg.2 h0
  have hy1 : u - (N : ℝ) < (W.length : ℝ) := by linarith
  have hj : ⌊u - (N : ℝ)⌋₊ < W.length := (Nat.floor_lt hy0).2 hy1
  have hfl : ⌊u⌋ = N + (⌊u - (N : ℝ)⌋₊ : ℤ) := by
    rw [Int.natCast_floor_eq_floor hy0, Int.floor_sub_intCast]
    ring
  have hfc : ((⌊u⌋ : ℤ) : ℝ) = (N : ℝ) + (⌊u - (N : ℝ)⌋₊ : ℝ) := by
    rw [hfl]
    push_cast
    ring
  have e1 : p.val.1 ⌊u⌋ = W.2.2.getVert ⌊u - (N : ℝ)⌋₊ := by
    rw [hfl]
    exact hv _ hj.le
  have e2 : p.val.1 (⌊u⌋ + 1) = W.2.2.getVert (⌊u - (N : ℝ)⌋₊ + 1) := by
    rw [hfl, show N + ((⌊u - (N : ℝ)⌋₊ : ℕ) : ℤ) + 1 = N + ((⌊u - (N : ℝ)⌋₊ + 1 : ℕ) : ℤ) by
      push_cast
      ring]
    exact hv _ hj
  have e3 : u - ((⌊u⌋ : ℤ) : ℝ) = (u - N) - (⌊u - (N : ℝ)⌋₊ : ℝ) := by
    rw [hfc]
    ring
  simp only [walkPoint, AnyWalk.pos, e1, e2, e3]

/-- Tracking of a concatenation of tracking pieces (Part V, Section 9.5). -/
theorem tracking_of_blocks (g : RoadGeometry f) (n D : ℕ+) (p : ParametrizedWalk) (k : ℤ)
    (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (θ : ℤ → ℝ → ℝ) (R : ℝ)
    (hlen : ∀ m, 1 ≤ (W m).length)
    (hidx : ∀ m, idx (m + 1) = idx m + ((W m).length : ℤ))
    (hvert : ∀ (m : ℤ) (i : ℕ), i ≤ (W m).length → p.val.1 (idx m + (i : ℤ) + k) = (W m).2.2.getVert
    i)
    (hclock : ∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
      p.val.2 (((idx m + k : ℤ) : ℝ) + y) = θ m y / (D : ℝ))
    (htrack : ∀ (m : ℤ), ∀ y ∈ Icc (0 : ℝ) ((W m).length : ℝ),
      ‖g.frame ((1 / (n : ℝ)) • (W m).pos y - θ m y • Improvement.directionA g)‖ ≤ R) (u : ℝ) :
    ‖g.frame ((1 / ((D * n : ℕ+) : ℝ)) • walkPoint p u - p.val.2 u • Improvement.directionA g)‖ ≤
        R /
    (D : ℝ) := by
  obtain ⟨m, hm0, hm1⟩ := exists_index_of_succ_le (fun m => idx m + k)
    (fun m => by rw [hidx m]; have := hlen m; omega) ⌊u⌋
  have hNn : idx (m + 1) + k = (idx m + k) + ((W m).length : ℤ) := by rw [hidx m]; ring
  rw [hNn] at hm1
  have hu0 : ((idx m + k : ℤ) : ℝ) ≤ u := (Int.cast_le.2 hm0).trans (Int.floor_le u)
  have hu1 : u < ((idx m + k : ℤ) : ℝ) + ((W m).length : ℝ) := by
    have h' : (⌊u⌋ : ℝ) + 1 ≤ ((idx m + k : ℤ) : ℝ) + ((W m).length : ℝ) := by exact_mod_cast hm1
    linarith [Int.lt_floor_add_one u]
  have hpt := walkPoint_eq_pos p (W m) (idx m + k) u hu0 hu1 (fun i hi => by
    rw [show idx m + k + (i : ℤ) = idx m + (i : ℤ) + k by ring]
    exact hvert m i hi)
  have hclk : p.val.2 u = θ m (u - ((idx m + k : ℤ) : ℝ)) / (D : ℝ) := by
    have h := hclock m (u - ((idx m + k : ℤ) : ℝ)) (by linarith) (by linarith)
    rwa [add_sub_cancel] at h
  rw [hpt, hclk]
  have h := htrack m (u - ((idx m + k : ℤ) : ℝ)) ⟨by linarith, by linarith⟩
  have hDn : ((D * n : ℕ+) : ℝ) = (D : ℝ) * (n : ℝ) := by simp
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D.pos
  have heq : (1 / ((D * n : ℕ+) : ℝ)) • (W m).pos (u - ((idx m + k : ℤ) : ℝ)) -
      (θ m (u - ((idx m + k : ℤ) : ℝ)) / (D : ℝ)) • Improvement.directionA g =
      (1 / (D : ℝ)) • ((1 / (n : ℝ)) • (W m).pos (u - ((idx m + k : ℤ) : ℝ)) -
        θ m (u - ((idx m + k : ℤ) : ℝ)) • Improvement.directionA g) := by
    rw [hDn]
    module
  rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (D : ℝ) * _ ≤ 1 / (D : ℝ) * R := mul_le_mul_of_nonneg_left h (by positivity)
    _ = R / (D : ℝ) := by ring

end AhlbergHoffman.Strict.Improvement.BlockRuleTrackingAux

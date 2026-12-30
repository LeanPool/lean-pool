/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleLocalityAuxBasic

/-!
# The chunks of a rule of the shared description

Source: Part V, Section 9.5. The rule of the shared description visits, for every block `m`, first
the connector
and then the block walk `W m`, at the occurrence labels `idx m + i + k`, with the nominal clock `T m
/ D` on the
connector and `θ m y / D` on the block. Two rules of the description whose block data `W m, T m, θ
m` agree for the
blocks `m₁ ≤ m < m₂` (and `W (m₁ - 1)` for the first connector) agree, after the integer shift
`idx' m₁ + k' - (idx m₁ + k)`, on the vertices and the clock over the labels `[idx m₁ + k, idx m₂ +
k]`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux

open AhlbergHoffman.Strict

/-- The vertex, clock and label clauses of the shared description of a rule `p`, for one world. -/
def ChunkSpec (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (D : ℕ+) (p : ParametrizedWalk) (k : ℤ)
    (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) : Prop :=
  (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + ((W
    m).length : ℤ)) ∧
  (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
    p.val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i) ∧
  (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
    p.val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) + k) =
      (W m).2.2.getVert i) ∧
  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ) →
    p.val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
    p.val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k : ℤ) : ℝ) + y) =
      θ m y / (D : ℝ))

/-- A point of a chain of labels `T k₀ ≤ x ≤ T (k₁ + 1)` lies in some step `[T k, T (k + 1)]`, `k₀ ≤
k ≤ k₁`.
-/
theorem exists_step {α : Type*} [LinearOrder α] (T : ℤ → α) (k₀ k₁ : ℤ) (h01 : k₀ ≤ k₁) (x : α)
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

variable {conn : ∀ a b : ℤ × ℤ, grid.Walk a b} {D : ℕ+} {p p' : ParametrizedWalk} {k k' : ℤ}
  {idx idx' : ℤ → ℤ} {W W' : ℤ → AnyWalk} {T T' : ℤ → ℤ} {θ θ' : ℤ → ℝ → ℝ}

/-- The labels of two rules with the same blocks `m₁ ≤ m < m₂` differ by a constant on `[m₁, m₂]`.
-/
theorem idx_shift (hs : ChunkSpec conn D p k idx W T θ) (hs' : ChunkSpec conn D p' k' idx' W' T' θ')
    (m₁ m₂ : ℤ) (hW : ∀ m, m₁ - 1 ≤ m → m < m₂ → W' m = W m) :
    ∀ m : ℤ, m₁ ≤ m → m ≤ m₂ → idx' m + k' = idx m + k + (idx' m₁ + k' - (idx m₁ + k)) := by
  intro m hm
  induction m, hm using Int.leInduction with
  | base => intro _; omega
  | succ n hn ih =>
    intro hn1
    have h1 := ih (by omega)
    have e1 := hs.1 n
    have e2 := hs'.1 n
    rw [hW (n - 1) (by omega) (by omega), hW n (by omega) (by omega)] at e2
    omega

/-- The vertices and the clock of the two rules agree after the shift inside one block chunk. -/
theorem chunk_agree_step (hs : ChunkSpec conn D p k idx W T θ) (hs' : ChunkSpec conn D p' k' idx'
  W' T' θ')
    (m s : ℤ) (hW1 : W' (m - 1) = W (m - 1)) (hW0 : W' m = W m) (hT : T' m = T m) (hθ : θ' m = θ m)
    (hsh : idx' m + k' = idx m + k + s) :
    (∀ i : ℤ, idx m + k ≤ i → i ≤ idx (m + 1) + k → p'.val.1 (i + s) = p.val.1 i) ∧
    (∀ u : ℝ, ((idx m + k : ℤ) : ℝ) ≤ u → u ≤ ((idx (m + 1) + k : ℤ) : ℝ) → p'.val.2 (u + s) =
      p.val.2 u) := by
  obtain ⟨hidx, hv1, hv2, hc1, hc2⟩ := hs
  obtain ⟨hidx', hv1', hv2', hc1', hc2'⟩ := hs'
  have hidxm := hidx m
  constructor
  · intro i hi1 hi2
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i = idx m + (j : ℤ) + k := ⟨(i - (idx m + k)).toNat, by omega⟩
    subst hj
    by_cases hjN : j ≤ (conn (W (m - 1)).finish (W m).start).length
    · have e1 := hv1 m j hjN
      have e2 := hv1' m j (by rw [hW1, hW0]; exact hjN)
      rw [hW1, hW0] at e2
      rw [show idx m + (j : ℤ) + k + s = idx' m + (j : ℤ) + k' by omega, e2, e1]
    · push Not at hjN
      obtain ⟨j', hj'⟩ : ∃ j' : ℕ, j = (conn (W (m - 1)).finish (W m).start).length + j' :=
        ⟨j - (conn (W (m - 1)).finish (W m).start).length, by omega⟩
      have hj'le : j' ≤ (W m).length := by omega
      have e1 := hv2 m j' hj'le
      have e2 := hv2' m j' (by rw [hW0]; exact hj'le)
      rw [hW1, hW0] at e2
      have ea : idx m + (j : ℤ) + k =
          idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (j' : ℤ) + k := by
        rw [hj']; push_cast; ring
      have eb : idx m + (j : ℤ) + k + s =
          idx' m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (j' : ℤ) + k' := by
        rw [hj']; push_cast; omega
      rw [eb, e2, ea, e1]
  · intro u hu1 hu2
    push_cast at hu1 hu2
    by_cases hyN : u - ((idx m + k : ℤ) : ℝ) ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ)
    · have e1 := hc1 m (u - ((idx m + k : ℤ) : ℝ)) (by push_cast; linarith) hyN
      have e2 := hc1' m (u - ((idx m + k : ℤ) : ℝ)) (by push_cast; linarith)
        (by rw [hW1, hW0]; exact hyN)
      rw [hT] at e2
      rw [add_sub_cancel] at e1
      rw [e1, ← e2]
      congr 1
      have : ((idx' m + k' : ℤ) : ℝ) = ((idx m + k + s : ℤ) : ℝ) := by rw [hsh]
      push_cast at this ⊢
      linarith
    · push Not at hyN
      set N : ℕ := (conn (W (m - 1)).finish (W m).start).length with hN
      have hylen : u - ((idx m + N + k : ℤ) : ℝ) ≤ ((W m).length : ℝ) := by
        have : ((idx (m + 1) : ℤ) : ℝ) = (idx m : ℝ) + (N : ℝ) + ((W m).length : ℝ) := by
          rw [hidxm]; push_cast; ring
        push_cast at hu2 ⊢
        linarith
      have e1 := hc2 m (u - ((idx m + N + k : ℤ) : ℝ)) (by push_cast at hyN ⊢; linarith) hylen
      have e2 := hc2' m (u - ((idx m + N + k : ℤ) : ℝ)) (by push_cast at hyN ⊢; linarith)
        (by rw [hW0]; exact hylen)
      rw [hW1, hW0, hθ] at e2
      rw [add_sub_cancel] at e1
      rw [e1, ← e2]
      congr 1
      have : ((idx' m + k' : ℤ) : ℝ) = ((idx m + k + s : ℤ) : ℝ) := by rw [hsh]
      push_cast at this ⊢
      linarith

/-- Two rules of the shared description with the same blocks `m₁ ≤ m < m₂` agree, up to an integer
relabeling, on
the labels `[idx m₁ + k, idx m₂ + k]`. -/
theorem chunk_agree (hs : ChunkSpec conn D p k idx W T θ) (hs' : ChunkSpec conn D p' k' idx' W' T'
θ')
    (m₁ m₂ : ℤ) (h12 : m₁ < m₂)
    (hW : ∀ m, m₁ - 1 ≤ m → m < m₂ → W' m = W m)
    (hT : ∀ m, m₁ ≤ m → m < m₂ → T' m = T m)
    (hθ : ∀ m, m₁ ≤ m → m < m₂ → θ' m = θ m) :
    ∃ s : ℤ, (∀ i : ℤ, idx m₁ + k ≤ i → i ≤ idx m₂ + k → p'.val.1 (i + s) = p.val.1 i) ∧
      (∀ u : ℝ, ((idx m₁ + k : ℤ) : ℝ) ≤ u → u ≤ ((idx m₂ + k : ℤ) : ℝ) → p'.val.2 (u + s) =
          p.val.2 u)
      := by
  have hsh := idx_shift hs hs' m₁ m₂ hW
  have hstep : ∀ m, m₁ ≤ m → m < m₂ →
      (∀ i : ℤ, idx m + k ≤ i → i ≤ idx (m + 1) + k →
        p'.val.1 (i + (idx' m₁ + k' - (idx m₁ + k))) = p.val.1 i) ∧
      (∀ u : ℝ, ((idx m + k : ℤ) : ℝ) ≤ u → u ≤ ((idx (m + 1) + k : ℤ) : ℝ) →
        p'.val.2 (u + ((idx' m₁ + k' - (idx m₁ + k) : ℤ) : ℝ)) = p.val.2 u) := by
    intro m hm1 hm2
    exact chunk_agree_step hs hs' m _ (hW (m - 1) (by omega) (by omega)) (hW m (by omega) hm2) (hT m
    hm1 hm2)
      (hθ m hm1 hm2) (hsh m hm1 hm2.le)
  refine ⟨idx' m₁ + k' - (idx m₁ + k), ?_, ?_⟩
  · intro i hi1 hi2
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
      exists_step (fun m : ℤ => idx m + k) m₁ (m₂ - 1) (by omega) i hi1 (by simpa using hi2)
    exact (hstep m hm1 (by omega)).1 i hm3 hm4
  · intro u hu1 hu2
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
      exists_step (fun m : ℤ => ((idx m + k : ℤ) : ℝ)) m₁ (m₂ - 1) (by omega) u hu1 (by simpa using
      hu2)
    exact (hstep m hm1 (by omega)).2 u hm3 hm4

end AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux

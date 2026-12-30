/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.SimpleWalkBridgePathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkInterpolatedCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkMeshData
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-! # Independent interpolated walk bridge limits -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Every simple-walk prefix has the parity of its time, by
`AvoidingWalk.position_succ` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkPosition_mod_two (m : ℕ) (e : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    walkPosition e k % 2 = (k : ℤ) % 2 := by
  -- Each signed step changes parity in the same way as incrementing time.
  induction k with
  | zero => simp [walkPosition]
  | succ k ih =>
    rw [PathLaws.AvoidingWalk.position_succ m e k (by omega)]
    have h := ih (by omega)
    cases e ⟨k, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_one] <;> omega

/-- The prescribed common parity removes the parity test from the endpoint
carrier in `AvoidingWalk.avoidingWalkCarrier` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem avoidingWalkCarrier_full_mesh_iff {n m : ℕ}
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2)
    (e : Fin n → Fin (m + 1) → Bool) :
    e ∈ PathLaws.AvoidingWalk.avoidingWalkCarrier Set.univ b l r p ↔
      (∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)) ∧
      (∀ i j (t : Fin (m + 2)), j.val = i.val + 1 →
        l j + walkPosition (e j) t.val < l i + walkPosition (e i) t.val) ∧
      (∀ i (t : Fin (m + 2)), b t < l i + walkPosition (e i) t.val) := by
  -- Prefix parity is independent of the individual word.
  have hpar (i : Fin n) (t : Fin (m + 2)) :
      (l i + walkPosition (e i) t.val) % 2 = p t % 2 := by
    have h := walkPosition_mod_two (m + 1) (e i) t.val (by omega)
    calc
      (l i + walkPosition (e i) t.val) % 2 =
          (l i + (t.val : ℤ)) % 2 := by omega
      _ = p t % 2 := hp i t
  -- On the full mesh the set-membership guards are automatic.
  simp only [PathLaws.AvoidingWalk.avoidingWalkCarrier, Set.mem_ofPred_eq,
    Set.mem_univ, forall_const]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hpar, h.2⟩⟩

/-- The rounded initial sites have the literal common mesh parity required by
`avoidingWalkCarrier_full_mesh_iff`, using `bridgeCellSite_parity`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem endpointSite_initial_mesh_parity (T : ℝ) (m n : ℕ) (x : Fin n → ℝ)
    (i : Fin n) (t : Fin (m + 2)) :
    (PathLaws.AvoidingWalk.endpointSite T m 0 (x i) + (t.val : ℤ)) % 2 =
      (t.val : ℤ) % 2 := by
  -- The initial site is even, so adding it does not alter the mesh parity.
  have h := PathLaws.AvoidingWalk.bridgeCellSite_parity 0
    (Real.sqrt (T / (m + 1))) (x i)
  change Even (PathLaws.AvoidingWalk.endpointSite T m 0 (x i) - 0) at h
  obtain ⟨k, hk⟩ := h
  omega

/-- On a mesh cell the actual walk interpolant is the convex interpolation of
its two endpoint values, by `RandomWalk.walkInterpolant_cell` and
`AvoidingWalk.position_succ` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_cell_convex
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (t : Set.Icc (0 : ℝ) T)
    (k : ℕ) (hk : k < m) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ht : (t : ℝ) / (T / m) = (k : ℝ) + θ) :
    walkInterpolant T hT m hm x e t =
      (1 - θ) * walkInterpolant T hT m hm x e
        (walkMeshTime T hT m hm k (by omega)) +
      θ * walkInterpolant T hT m hm x e
        (walkMeshTime T hT m hm (k + 1) (by omega)) := by
  -- The increment recurrence identifies the right endpoint of the cell.
  rw [walkInterpolant_cell T hT m hm x e t k hk θ hθ₀ hθ₁ ht,
    walkInterpolant_mesh, walkInterpolant_mesh,
    PathLaws.AvoidingWalk.position_succ m e k hk]
  push_cast
  ring

-- The accepted closed-cell cover includes the initial and terminal times.
private theorem select_walk_cell (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (t : Set.Icc (0 : ℝ) T) :
    ∃ (k : ℕ) (_ : k < m) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      (t : ℝ) / (T / m) = (k : ℝ) + θ := by
  have hc : t ∈ ⋃ r, LastPassage.AiryBridgeCellGluing.cell T m r := by
    rw [LastPassage.AiryBridgeCellGluing.cell_cover T m hm]
    trivial
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hc
  have hh : 0 < T / (m : ℝ) := div_pos hT (by exact_mod_cast hm)
  have hb : (r.val : ℝ) * (T / m) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (r.val + 1 : ℕ) * (T / m) := by
    simpa [LastPassage.AiryBridgeCellGluing.cell,
      LastPassage.AiryBridgeGraph.meshTime, mul_div_assoc] using hr
  refine ⟨r.val, r.isLt, (t : ℝ) / (T / m) - r.val, ?_, ?_, ?_⟩
  · have := (le_div_iff₀ hh).2 hb.1
    linarith
  · have := (div_le_iff₀ hh).2 hb.2
    push_cast at this
    linarith
  · ring

-- A single strict affine comparison applies to both row and wall values.
private theorem strict_affine_comparison {a b c d θ : ℝ}
    (hab : a < b) (hcd : c < d) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) * a + θ * c < (1 - θ) * b + θ * d := by
  simpa [AffineMap.lineMap_apply_module, smul_eq_mul] using
    (lineMap_strict_mono_endpoints hab hcd hθ₀ hθ₁)

/-- Strict order at both endpoints of a cell gives strict order throughout
that cell, by `walkInterpolant_cell_convex` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem walkInterpolant_cell_strict_order
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x y : ℝ) (e f : Fin m → Bool) (t : Set.Icc (0 : ℝ) T)
    (k : ℕ) (hk : k < m) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ht : (t : ℝ) / (T / m) = (k : ℝ) + θ)
    (hleft : walkInterpolant T hT m hm x e
      (walkMeshTime T hT m hm k (by omega)) <
      walkInterpolant T hT m hm y f (walkMeshTime T hT m hm k (by omega)))
    (hright : walkInterpolant T hT m hm x e
      (walkMeshTime T hT m hm (k + 1) (by omega)) <
      walkInterpolant T hT m hm y f (walkMeshTime T hT m hm (k + 1) (by omega))) :
    walkInterpolant T hT m hm x e t < walkInterpolant T hT m hm y f t := by
  -- Both differences are positive and the nonnegative weights sum to one.
  rw [walkInterpolant_cell_convex T hT m hm x e t k hk θ hθ₀ hθ₁ ht,
    walkInterpolant_cell_convex T hT m hm y f t k hk θ hθ₀ hθ₁ ht]
  exact strict_affine_comparison hleft hright hθ₀ hθ₁

/-- Strict order of two walk interpolants at every mesh point is equivalent
to strict order at every time, by `walkInterpolant_cell_strict_order`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_mesh_strict_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x y : ℝ) (e f : Fin m → Bool) :
    (∀ k (hk : k ≤ m), walkInterpolant T hT m hm x e
      (walkMeshTime T hT m hm k hk) < walkInterpolant T hT m hm y f
      (walkMeshTime T hT m hm k hk)) ↔
    (∀ t, walkInterpolant T hT m hm x e t < walkInterpolant T hT m hm y f t) := by
  constructor
  · intro h t
    -- Select one closed mesh cell, including at the terminal point.
    obtain ⟨k, hk, θ, hθ₀, hθ₁, ht⟩ := select_walk_cell T hT m hm t
    exact walkInterpolant_cell_strict_order T hT m hm x y e f t k hk θ hθ₀ hθ₁ ht
      (h k (by omega)) (h (k + 1) (by omega))
  · -- Mesh times are points of the physical interval, including both endpoints.
    intro h k hk
    exact h (walkMeshTime T hT m hm k hk)

/-- A wall affine on every walk mesh cell lies strictly below a walk at all
times exactly when it does so at the mesh points. This is the wall analogue
of `walkInterpolant_mesh_strict_order_iff` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem wall_mesh_strict_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (wall : C(Set.Icc (0 : ℝ) T, ℝ)) (x : ℝ) (e : Fin m → Bool)
    (hwall : ∀ (t : Set.Icc (0 : ℝ) T) (k : ℕ) (hk : k < m)
      (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (t : ℝ) / (T / m) = (k : ℝ) + θ →
      wall t = (1 - θ) * wall (walkMeshTime T hT m hm k (by omega)) +
        θ * wall (walkMeshTime T hT m hm (k + 1) (by omega))) :
    (∀ k (hk : k ≤ m), wall (walkMeshTime T hT m hm k hk) <
      walkInterpolant T hT m hm x e (walkMeshTime T hT m hm k hk)) ↔
    (∀ t, wall t < walkInterpolant T hT m hm x e t) := by
  constructor
  · intro h t
    -- Use the same closed-cell selection as for two walk rows.
    obtain ⟨k, hk, θ, hθ₀, hθ₁, ht⟩ := select_walk_cell T hT m hm t
    have hl := h k (by omega)
    have hr := h (k + 1) (by omega)
    -- The wall and walk have the same convex weights on the cell.
    rw [hwall t k hk θ hθ₀ hθ₁ ht,
      walkInterpolant_cell_convex T hT m hm x e t k hk θ hθ₀ hθ₁ ht]
    exact strict_affine_comparison hl hr hθ₀ hθ₁
  · -- Every mesh point belongs to the closed physical interval.
    intro h k hk
    exact h (walkMeshTime T hT m hm k hk)

/-- Affineness on each physical mesh cell supplies the convex wall formula
used in `wall_mesh_strict_order_iff` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem affine_wall_mesh_strict_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (wall : C(Set.Icc (0 : ℝ) T, ℝ)) (x : ℝ) (e : Fin m → Bool)
    (haffine : ∀ k, k < m → ∃ a b : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
      (k : ℝ) * (T / m) ≤ t → (t : ℝ) ≤ (k + 1 : ℕ) * (T / m) →
      wall t = a * (t : ℝ) + b) :
    (∀ k (hk : k ≤ m), wall (walkMeshTime T hT m hm k hk) <
      walkInterpolant T hT m hm x e (walkMeshTime T hT m hm k hk)) ↔
    (∀ t, wall t < walkInterpolant T hT m hm x e t) := by
  apply wall_mesh_strict_order_iff T hT m hm wall x e
  intro t k hk θ hθ₀ hθ₁ ht
  obtain ⟨a, b, hab⟩ := haffine k hk
  have hh : 0 < T / (m : ℝ) := div_pos hT (by exact_mod_cast hm)
  have htime : (t : ℝ) = ((k : ℝ) + θ) * (T / m) :=
    (div_eq_iff hh.ne').mp ht
  have hlo : (k : ℝ) * (T / m) ≤ t := by rw [htime]; nlinarith
  have hhi : (t : ℝ) ≤ (k + 1 : ℕ) * (T / m) := by
    rw [htime, Nat.cast_add, Nat.cast_one]; nlinarith
  -- Apply the affine formula at the point and at the two cell endpoints.
  have hleft := hab (walkMeshTime T hT m hm k (by omega)) (by rfl) (by
    change (k : ℝ) * (T / m) ≤ (k + 1 : ℕ) * (T / m)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ k + 1 by omega)) hh.le)
  have hright := hab (walkMeshTime T hT m hm (k + 1) (by omega)) (by
    change (k : ℝ) * (T / m) ≤ (k + 1 : ℕ) * (T / m)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ k + 1 by omega)) hh.le) (by rfl)
  rw [hab t hlo hhi, hleft, hright]
  change a * (t : ℝ) + b = (1 - θ) * (a * ((k : ℝ) * (T / m)) + b) +
    θ * (a * ((k + 1 : ℕ) * (T / m)) + b)
  rw [htime, Nat.cast_add, Nat.cast_one]
  ring

/-- An affine physical wall piece is recovered at every point of its cell by
`concatenate_physical_restrict` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem affine_wall_concatenate_cell
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (f : ∀ r : Fin m, C(Set.Icc
      (LastPassage.AiryBridgeGraph.meshTime T m r.castSucc)
      (LastPassage.AiryBridgeGraph.meshTime T m r.succ), ℝ))
    (hf : LastPassage.AiryBridgeCellGluing.AdjacentMatching T m
      (LastPassage.AiryBridgeCellGluing.physicalCells T hT m hm f))
    (r : Fin m) (a b : ℝ)
    (ha : ∀ x, f r x = a * (x : ℝ) + b)
    (x : Set.Icc (LastPassage.AiryBridgeGraph.meshTime T m r.castSucc)
      (LastPassage.AiryBridgeGraph.meshTime T m r.succ)) :
    LastPassage.AiryBridgeCellGluing.concatenate T hT m hm
      ⟨LastPassage.AiryBridgeCellGluing.physicalCells T hT m hm f, hf⟩
      ((LastPassage.AiryBridgeCellGluing.cellHomeomorph T hT m hm r).symm x).val =
        a * (x : ℝ) + b := by
  -- Evaluate the exact restriction on the physical cell, then use its affine formula.
  have h := congrArg (fun g => g x)
    (LastPassage.AiryBridgeCellGluing.concatenate_physical_restrict T hT m hm f hf r)
  exact h.trans (ha x)

/-- A concatenation of affine physical cells satisfies the mesh-to-continuum
wall comparison, by `concatenate_physical_restrict` and
`affine_wall_mesh_strict_order_iff` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem concatenate_affine_wall_mesh_strict_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (f : ∀ r : Fin m, C(Set.Icc
      (LastPassage.AiryBridgeGraph.meshTime T m r.castSucc)
      (LastPassage.AiryBridgeGraph.meshTime T m r.succ), ℝ))
    (hf : LastPassage.AiryBridgeCellGluing.AdjacentMatching T m
      (LastPassage.AiryBridgeCellGluing.physicalCells T hT m hm f))
    (haffine : ∀ r, ∃ a b : ℝ, ∀ x, f r x = a * (x : ℝ) + b)
    (x : ℝ) (e : Fin m → Bool) :
    (∀ k (hk : k ≤ m),
      LastPassage.AiryBridgeCellGluing.concatenate T hT m hm
        ⟨LastPassage.AiryBridgeCellGluing.physicalCells T hT m hm f, hf⟩
        (walkMeshTime T hT m hm k hk) <
      walkInterpolant T hT m hm x e (walkMeshTime T hT m hm k hk)) ↔
    (∀ t, LastPassage.AiryBridgeCellGluing.concatenate T hT m hm
      ⟨LastPassage.AiryBridgeCellGluing.physicalCells T hT m hm f, hf⟩ t <
      walkInterpolant T hT m hm x e t) := by
  apply affine_wall_mesh_strict_order_iff T hT m hm _ x e
  intro k hk
  let r : Fin m := ⟨k, hk⟩
  obtain ⟨a, b, hab⟩ := haffine r
  refine ⟨a, b, ?_⟩
  intro t hlo hhi
  -- The two grid definitions describe the same physical cell.
  have ht : (t : ℝ) ∈ Set.Icc
      (LastPassage.AiryBridgeGraph.meshTime T m r.castSucc)
      (LastPassage.AiryBridgeGraph.meshTime T m r.succ) := by
    simpa [LastPassage.AiryBridgeGraph.meshTime, r, mul_div_assoc] using And.intro hlo hhi
  -- Restricting the concatenation recovers the chosen affine piece.
  exact affine_wall_concatenate_cell T hT m hm f hf r a b hab ⟨t, ht⟩

/-- The actual rounded barrier has the mesh-to-path strict comparison, by
`concatenate_affine_wall_mesh_strict_order_iff` and `barrierPhysicalCells`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierInterpolant_mesh_strict_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (f : ℝ → ℝ)
    (x : ℝ) (e : Fin (m + 1) → Bool) :
    (∀ k (hk : k ≤ m + 1),
      PathLaws.AvoidingWalk.barrierInterpolant T hT m f
        (walkMeshTime T hT (m + 1) (by omega) k hk) <
      walkInterpolant T hT (m + 1) (by omega) x e
        (walkMeshTime T hT (m + 1) (by omega) k hk)) ↔
    (∀ t, PathLaws.AvoidingWalk.barrierInterpolant T hT m f t <
      walkInterpolant T hT (m + 1) (by omega) x e t) := by
  -- The rounded barrier is the concatenation of its physical affine pieces.
  apply concatenate_affine_wall_mesh_strict_order_iff T hT (m + 1) (by omega)
    (PathLaws.AvoidingWalk.barrierPhysicalCells T m f)
    (PathLaws.AvoidingWalk.barrierPhysicalCells_matching T hT m f)
  intro r
  -- Expand the interpolation weights into an affine function of physical time.
  let d : ℝ := T / (m + 1)
  let a : ℝ := (PathLaws.AvoidingWalk.barrierSite T m (r.val + 1) f : ℝ) *
    Real.sqrt d
  let b : ℝ := (PathLaws.AvoidingWalk.barrierSite T m r.val f : ℝ) * Real.sqrt d
  let c : ℝ := PathLaws.LastPassage.AiryBridgeGraph.meshTime T (m + 1) r.castSucc
  refine ⟨(a - b) / d, b - c * ((a - b) / d), ?_⟩
  intro t
  change (1 - ((t : ℝ) - c) / d) * b + ((t : ℝ) - c) / d * a = _
  ring

/-- The rounded wall interpolant takes the scaled integer barrier value at
every mesh point, by `barrierInterpolant_cell` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem barrierInterpolant_mesh_value
    (T : ℝ) (hT : 0 < T) (m : ℕ) (f : ℝ → ℝ)
    (k : ℕ) (hk : k ≤ m + 1) :
    PathLaws.AvoidingWalk.barrierInterpolant T hT m f
      (walkMeshTime T hT (m + 1) (by omega) k hk) =
      (PathLaws.AvoidingWalk.barrierSite T m k f : ℝ) * Real.sqrt (T / (m + 1)) := by
  have hd : 0 < T / (m + 1 : ℝ) := by positivity
  by_cases hkm : k < m + 1
  · -- At a nonterminal node use the left endpoint of its physical cell.
    let r : Fin (m + 1) := ⟨k, hkm⟩
    have ht : walkMeshTime T hT (m + 1) (by omega) k hk ∈
        LastPassage.AiryBridgeCellGluing.cell T (m + 1) r := by
      simp only [LastPassage.AiryBridgeCellGluing.cell, Set.mem_ofPred_eq,
        LastPassage.AiryBridgeGraph.meshTime, walkMeshTime, r]
      push_cast
      constructor
      · ring_nf; exact le_rfl
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hd.le
    have h := PathLaws.AvoidingWalk.barrierInterpolant_cell T hT m f r _ ht
    simpa [LastPassage.AiryBridgeGraph.meshTime, walkMeshTime, r, mul_div_assoc] using h
  · -- The terminal node is the right endpoint of the last cell.
    have hk' : k = m + 1 := by omega
    subst k
    let r : Fin (m + 1) := ⟨m, by omega⟩
    have ht : walkMeshTime T hT (m + 1) (by omega) (m + 1) hk ∈
        LastPassage.AiryBridgeCellGluing.cell T (m + 1) r := by
      simp only [LastPassage.AiryBridgeCellGluing.cell, Set.mem_ofPred_eq,
        LastPassage.AiryBridgeGraph.meshTime, walkMeshTime, r]
      push_cast
      constructor
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ m + 1 by omega)) hd.le
      · ring_nf; exact le_rfl
    have h := PathLaws.AvoidingWalk.barrierInterpolant_cell T hT m f r _ ht
    have hdiff : ((m + 1 : ℕ) : ℝ) * (T / (m + 1)) -
        (m : ℝ) * T / (m + 1) = T / (m + 1) := by push_cast; ring
    simp only [LastPassage.AiryBridgeGraph.meshTime, walkMeshTime, r, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one] at h
    push_cast at hdiff
    rw [hdiff, div_self hd.ne'] at h
    simpa [walkMeshTime] using h

/-- Reversing the rows converts adjacent decreasing walk order into the
increasing order, using `Fin.strictAnti_iff_succ_lt` and `Fin.rev_lt_rev`
(Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem adjacent_order_iff_reversed_strictMono (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∀ i : Fin n, v i.succ < v i.castSucc) ↔
      StrictMono (fun i : Fin (n + 1) => v i.rev) := by
  -- Adjacent inequalities characterize strict antitonicity on a finite interval.
  rw [← Fin.strictAnti_iff_succ_lt]
  constructor
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)
  · intro h i j hij
    simpa using h (Fin.rev_lt_rev.mpr hij)

/-- Conditioning on the preimage of a measurable path event commutes with
measurable transport, by `ProbabilityTheory.cond_apply'` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f)
    (E : Set β) (hE : MeasurableSet E) :
    Measure.map f (cond μ (f ⁻¹' E)) = cond (Measure.map f μ) E := by
  -- Evaluate both conditioned laws on an arbitrary measurable set.
  ext A hA
  rw [Measure.map_apply hf hA, cond_apply' (hf hA), cond_apply' hA,
    Measure.map_apply hf hE, Measure.map_apply hf (hE.inter hA)]
  rfl

/-- Independent interpolated walk bridges converge jointly after the exact affine
unit-time change, by `tendsto_walkBridgeInterpolantLaw` and
`ProbabilityMeasure.continuous_pi` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_independent_walkBridgeInterpolantLaw_unit
    (n : ℕ) (T : ℝ) (hT : 0 < T) (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (z : Fin n → ℕ → ℤ) (x : Fin n → ℕ → ℝ) (x₀ z₀ : Fin n → ℝ)
    (hfeasible : ∀ i k, (walkBridgeCarrier (m k) (z i k)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hx : ∀ i, Tendsto (x i) atTop (𝓝 (x₀ i)))
    (hz : ∀ i, Tendsto (fun k => (z i k : ℝ) * Real.sqrt (T / (m k : ℝ)))
      atTop (𝓝 (z₀ i))) :
    Tendsto (fun k => ProbabilityMeasure.pi (fun i : Fin n =>
      ProbabilityMeasure.map (⟨walkBridgeInterpolantLaw T hT (m k) (hm k) (x i k) (z i k),
        walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m k) (hm k)
          (x i k) (z i k) (hfeasible i k)⟩ :
          ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
            (BrownianBridgeGibbs.bridgeTimeChange hT))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin n =>
        ProbabilityMeasure.map (brownianBridgeLaw hT (x₀ i) (x₀ i + z₀ i) standardWienerPathLaw :
          ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
            (BrownianBridgeGibbs.bridgeTimeChange hT)))) := by
  -- Apply the single-row limit, followed by the continuous affine time change.
  apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_walkBridgeInterpolantLaw T hT m hm (z i) (x i) (x₀ i) (z₀ i)
      (hfeasible i) hm_tendsto (hx i) (hz i))
    (BrownianBridgeGibbs.continuous_bridgeTimeChange hT)

/-- At a mesh point, strict order of the scaled interpolants is exactly strict
order of the integer walk heights, by `walkInterpolant_mesh`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_mesh_integer_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (a b : ℤ)
    (e f : Fin (m + 1) → Bool) (k : ℕ) (hk : k ≤ m + 1) :
    walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e
        (walkMeshTime T hT (m + 1) (by omega) k hk) <
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (b : ℝ)) f
        (walkMeshTime T hT (m + 1) (by omega) k hk) ↔
    a + walkPosition e k < b + walkPosition f k := by
  -- Expand both mesh values and cancel the strictly positive spatial scale.
  rw [walkInterpolant_mesh, walkInterpolant_mesh]
  simp only [Nat.cast_add, Nat.cast_one]
  have hs : 0 < Real.sqrt (T / (m + 1 : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [← mul_add, ← mul_add, mul_lt_mul_iff_right₀ hs]
  exact_mod_cast (Iff.rfl : (a + walkPosition e k < b + walkPosition f k) ↔ _)

/-- The rounded wall is below a walk at a mesh point exactly when the
integer barrier is below its height, by `barrierInterpolant_mesh_value` and
`walkInterpolant_mesh` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierInterpolant_mesh_integer_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (wall : ℝ → ℝ) (a : ℤ)
    (e : Fin (m + 1) → Bool) (k : ℕ) (hk : k ≤ m + 1) :
    PathLaws.AvoidingWalk.barrierInterpolant T hT m wall
        (walkMeshTime T hT (m + 1) (by omega) k hk) <
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e
        (walkMeshTime T hT (m + 1) (by omega) k hk) ↔
    PathLaws.AvoidingWalk.barrierSite T m k wall < a + walkPosition e k := by
  -- Both values use the same positive diffusive spatial scale.
  rw [barrierInterpolant_mesh_value, walkInterpolant_mesh]
  simp only [Nat.cast_add, Nat.cast_one]
  have hs : 0 < Real.sqrt (T / (m + 1 : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [mul_comm (PathLaws.AvoidingWalk.barrierSite T m k wall : ℝ),
    ← mul_add, mul_lt_mul_iff_right₀ hs]
  exact_mod_cast (Iff.rfl : PathLaws.AvoidingWalk.barrierSite T m k wall <
    a + walkPosition e k ↔ _)

/-- The integer barrier test at every mesh point is equivalent to the
continuous wall test, by `barrierInterpolant_mesh_strict_order_iff` and
`barrierInterpolant_mesh_integer_order_iff` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem barrierInterpolant_integer_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (wall : ℝ → ℝ) (a : ℤ)
    (e : Fin (m + 1) → Bool) :
    (∀ k (_ : k ≤ m + 1),
      PathLaws.AvoidingWalk.barrierSite T m k wall < a + walkPosition e k) ↔
    (∀ t, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall t <
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e t) := by
  -- Replace each mesh test, then use affine interpolation on each cell.
  rw [← barrierInterpolant_mesh_strict_order_iff]
  exact forall_congr' fun k => forall_congr' fun hk =>
    (barrierInterpolant_mesh_integer_order_iff T hT m wall a e k hk).symm

/-- Integer row order at every mesh point is equivalent to order of the
interpolated rows at every time, by `walkInterpolant_mesh_strict_order_iff`
and `walkInterpolant_mesh_integer_order_iff` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem walkInterpolant_integer_order_iff
    (T : ℝ) (hT : 0 < T) (m : ℕ) (a b : ℤ)
    (e f : Fin (m + 1) → Bool) :
    (∀ k (_ : k ≤ m + 1), a + walkPosition e k < b + walkPosition f k) ↔
    (∀ t, walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e t <
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (b : ℝ)) f t) := by
  -- Cellwise linear interpolation preserves strict endpoint order.
  rw [← walkInterpolant_mesh_strict_order_iff]
  exact forall_congr' fun k => forall_congr' fun hk =>
    (walkInterpolant_mesh_integer_order_iff T hT m a b e f k hk).symm

/-- On the endpoint carrier, the preimage of the reversed-row path event is
the full-mesh avoidance carrier, by `avoidingWalkCarrier_full_mesh_iff`,
`adjacent_order_iff_reversed_strictMono`, and the integer interpolation
comparisons (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem avoidingWalkCarrier_eq_endpoint_inter_path_preimage
    (T : ℝ) (hT : 0 < T) (n m : ℕ) (wall : ℝ → ℝ)
    (l r : Fin (n + 1) → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2) :
    PathLaws.AvoidingWalk.avoidingWalkCarrier Set.univ
        (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p =
      {e : Fin (n + 1) → Fin (m + 1) → Bool |
        (∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)) ∧
        (∀ (i : Fin (n + 1)) t, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall t <
          walkInterpolant T hT (m + 1) (by omega)
            (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev) t) ∧
        (∀ t, StrictMono (fun i : Fin (n + 1) =>
          walkInterpolant T hT (m + 1) (by omega)
            (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev) t))} := by
  ext e
  -- Remove the parity test using the prescribed common mesh parity.
  rw [avoidingWalkCarrier_full_mesh_iff _ _ _ _ hp]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hend, hrow, hwall⟩
    -- Transfer the mesh inequalities to paths and reverse the row order.
    refine ⟨hend, ?_, ?_⟩
    · intro i
      apply (barrierInterpolant_integer_order_iff T hT m wall (l i.rev) (e i.rev)).mp
      intro k hk
      exact hwall i.rev ⟨k, by omega⟩
    · intro t
      apply (adjacent_order_iff_reversed_strictMono n (fun i =>
        walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l i : ℝ)) (e i) t)).mp
      intro i
      apply (walkInterpolant_integer_order_iff T hT m (l i.succ) (l i.castSucc)
        (e i.succ) (e i.castSucc)).mp ?_ t
      intro k hk
      exact hrow i.castSucc i.succ ⟨k, by omega⟩ rfl
  · rintro ⟨hend, hwall, hrow⟩
    -- Recover each discrete inequality from its all-times counterpart.
    refine ⟨hend, ?_, ?_⟩
    · intro i j t hij
      let q : Fin n := ⟨i.val, by omega⟩
      have hqi : q.castSucc = i := Fin.ext rfl
      have hqj : q.succ = j := Fin.ext (by simp [q]; omega)
      rw [← hqi, ← hqj]
      have hpath : ∀ u, walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l q.succ : ℝ)) (e q.succ) u <
        walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l q.castSucc : ℝ)) (e q.castSucc) u := by
        intro u
        exact (adjacent_order_iff_reversed_strictMono n (fun i =>
          walkInterpolant T hT (m + 1) (by omega)
            (Real.sqrt (T / (m + 1)) * (l i : ℝ)) (e i) u)).mpr (hrow u) q
      exact (walkInterpolant_integer_order_iff T hT m (l q.succ) (l q.castSucc)
        (e q.succ) (e q.castSucc)).mpr hpath t.val (by omega)
    · intro i t
      have hpath := hwall i.rev
      simp only [Fin.rev_rev] at hpath
      exact (barrierInterpolant_integer_order_iff T hT m wall (l i) (e i)).mpr
        hpath t.val (by omega)

end PathLaws.DL

end

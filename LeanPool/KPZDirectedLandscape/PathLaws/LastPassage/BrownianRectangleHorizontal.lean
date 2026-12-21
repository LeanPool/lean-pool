/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeAux
public import Mathlib.Data.Fin.Rev

/-! # Brownian rectangle horizontal -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The rectangle interval in the horizontal branch of eq:BDPstatcoupling. -/
def horizontalInterval (T : ℝ) (hT : 0 ≤ T) : TimeInterval := ⟨(0, T), hT⟩

/-- Time and row reversal, with the rate-one horizontal boundary
(eq:BDPstatcoupling). -/
noncomputable def horizontalProfiles {n : ℕ} (B : StationaryOCY.Environment n)
    (k : Fin (n + 1)) : RowProfiles (n - k.val) := fun i =>
  if i.val = 0 then
    ⟨fun s => s + B (Fin.last n) (-s) - B (Fin.last n) 0, by fun_prop⟩
  else
    ⟨fun s => B ⟨n - i.val, by omega⟩ 0 - B ⟨n - i.val, by omega⟩ (-s),
      by fun_prop⟩

/-- Reverse the weak KH tuple inside the rectangle (eq:BDPstatcoupling). -/
def horizontalTuple {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (γ : StationaryOCY.closedSimplex m)
    (hγ : StationaryOCY.jump γ.val (Fin.last m) ≤ T) :
    jumpSimplex m (horizontalInterval T hT) := by
  refine ⟨fun i => T - γ.val i.rev, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i
    have hi := (StationaryOCY.jump_bounds γ.property i.rev.succ).2
    rw [StationaryOCY.jump_succ] at hi
    change 0 ≤ T - γ.val i.rev
    linarith
  · intro i
    have hi := (StationaryOCY.jump_bounds γ.property i.rev.succ).1
    rw [StationaryOCY.jump_succ] at hi
    change T - γ.val i.rev ≤ T
    linarith
  · intro i j hij
    have hi := γ.property (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr hij))
    simp only [StationaryOCY.jump_succ] at hi
    exact sub_le_sub_left hi T

/-- The endpoint extension of the reversed tuple records all KH jumps,
including the inserted zero (eq:BDPstatcoupling). -/
theorem horizontalTuple_endpoints {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (γ : StationaryOCY.closedSimplex m)
    (hγ : StationaryOCY.jump γ.val (Fin.last m) ≤ T) (i : Fin (m + 1)) :
    Simplex.withEndpoints m 0 T (horizontalTuple T hT γ hγ).val i.succ =
      T - StationaryOCY.jump γ.val i.rev := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Simplex.withEndpoints, StationaryOCY.jump_zero]
  · simp [Simplex.withEndpoints, horizontalTuple, Fin.rev_castSucc,
      StationaryOCY.jump_succ]

/-- Reverse a finite rectangle tuple back into the closed KH simplex
(eq:BDPstatcoupling). -/
def horizontalTupleInverse {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : jumpSimplex m (horizontalInterval T hT)) : StationaryOCY.closedSimplex m := by
  refine ⟨fun j => T - u.val j.rev, ?_⟩
  cases m with
  | zero => intro i j hij; exact le_of_eq (congrArg _ (show i = j from Fin.ext (by omega)))
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero, StationaryOCY.jump_zero, StationaryOCY.jump_succ]
      exact sub_nonneg.mpr (u.property.1.2 _)
    · rw [show i.succ.castSucc = i.castSucc.succ from rfl]
      simp only [StationaryOCY.jump_succ]
      apply sub_le_sub_left
      exact u.property.2 (Fin.rev_le_rev.mpr (Fin.castSucc_le_succ i))

/-- The inverse tuple stays inside the rectangle, also when there are no jumps
(eq:BDPstatcoupling). -/
theorem horizontalTupleInverse_bound {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : jumpSimplex m (horizontalInterval T hT)) :
    StationaryOCY.jump (horizontalTupleInverse T hT u).val (Fin.last m) ≤ T := by
  cases m with
  | zero => simpa only [Fin.last_zero, StationaryOCY.jump_zero] using hT
  | succ m =>
    rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl,
      StationaryOCY.jump_succ]
    exact sub_le_self _ (u.property.1.1 _)

/-- Both directions of weak tuple reversal agree on the nose
(eq:BDPstatcoupling). -/
theorem horizontalTuple_inverse {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : jumpSimplex m (horizontalInterval T hT)) :
    horizontalTuple T hT (horizontalTupleInverse T hT u)
      (horizontalTupleInverse_bound T hT u) = u := by
  apply Subtype.ext
  funext i
  simp [horizontalTuple, horizontalTupleInverse]

/-- Reversing a restricted KH tuple twice returns that tuple
(eq:BDPstatcoupling). -/
theorem horizontalTuple_inverse_left {m : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (γ : StationaryOCY.closedSimplex m)
    (hγ : StationaryOCY.jump γ.val (Fin.last m) ≤ T) :
    horizontalTupleInverse T hT (horizontalTuple T hT γ hγ) = γ := by
  apply Subtype.ext
  funext i
  simp [horizontalTupleInverse, horizontalTuple]

/-- Splitting row zero and reversing the bulk sum identifies the finite length
with the actual KH energy in eq:BDPstatcoupling. -/
theorem horizontal_pathLength {n : ℕ} (B : StationaryOCY.Environment n)
    (k : Fin (n + 1)) (T : ℝ) (hT : 0 ≤ T)
    (γ : StationaryOCY.closedSimplex (n - k.val))
    (hγ : StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T) :
    pathLength (horizontalProfiles B k) (horizontalInterval T hT)
      (horizontalTuple T hT γ hγ) =
      T + StationaryOCY.lastPassageEnergy B (-T) k γ - B (Fin.last n) 0 := by
  -- The first row ends at the horizontal exit time T minus the last KH jump.
  have hzero : (horizontalProfiles B k) 0 =
      ⟨fun s => s + B (Fin.last n) (-s) - B (Fin.last n) 0, by fun_prop⟩ := by
    simp [horizontalProfiles]
  have hbulk (j : Fin (n - k.val)) :
      (horizontalProfiles B k) j.succ =
      ⟨fun s => B ⟨n - (j.val + 1), by omega⟩ 0 -
        B ⟨n - (j.val + 1), by omega⟩ (-s), by fun_prop⟩ := by
    simp [horizontalProfiles]
  unfold pathLength
  rw [Fin.sum_univ_succ]
  -- Each bulk increment reverses its two endpoints.
  have hterm (j : Fin (n - k.val)) :
      (horizontalProfiles B k) j.succ
          (Simplex.withEndpoints (n - k.val) 0 T
            (horizontalTuple T hT γ hγ).val j.succ.succ) -
        (horizontalProfiles B k) j.succ
          (Simplex.withEndpoints (n - k.val) 0 T
            (horizontalTuple T hT γ hγ).val j.succ.castSucc) =
      B ⟨k.val + j.rev.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.rev.succ) -
        B ⟨k.val + j.rev.val, by omega⟩
          (-T + StationaryOCY.jump γ.val j.rev.castSucc) := by
    rw [hbulk, show j.succ.castSucc = j.castSucc.succ from rfl,
      horizontalTuple_endpoints, horizontalTuple_endpoints]
    simp only [ContinuousMap.coe_mk, Fin.rev_succ, Fin.rev_castSucc]
    have hind : (⟨n - (j.val + 1), by omega⟩ : Fin (n + 1)) =
        ⟨k.val + j.rev.val, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [hind]
    have ht (a : ℝ) : -(T - a) = -T + a := by ring
    simp only [ht]
    ring
  -- Reverse the finite bulk summation to obtain the summands of KH H.
  change _ + (∑ j : Fin (n - k.val), _) = _
  rw [show (horizontalInterval T hT).val.1 = 0 from rfl,
    show (horizontalInterval T hT).val.2 = T from rfl]
  simp_rw [hterm]
  rw [show (∑ j : Fin (n - k.val),
      (B ⟨k.val + j.rev.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.rev.succ) -
        B ⟨k.val + j.rev.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.rev.castSucc))) =
      ∑ j : Fin (n - k.val),
        (B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.succ) -
          B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.castSucc)) from
    Equiv.sum_comp Fin.revPerm (fun j : Fin (n - k.val) =>
      B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.succ) -
        B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.castSucc))]
  change (horizontalProfiles B k) 0
      (Simplex.withEndpoints (n - k.val) 0 T (horizontalTuple T hT γ hγ).val (0 : Fin (n - k.val +
        1)).succ) -
      (horizontalProfiles B k) 0 0 + _ = _
  rw [horizontalTuple_endpoints]
  simp only [Fin.rev_zero, hzero, ContinuousMap.coe_mk, neg_zero]
  unfold StationaryOCY.lastPassageEnergy StationaryOCY.H
  have ht (a : ℝ) : -(T - a) = -T + a := by ring
  rw [ht]
  ring

/-- The restricted KH stationary energy values are exactly the finite horizontal
length values of eq:BDPstatcoupling. -/
theorem horizontal_energy_image {n : ℕ} (B : StationaryOCY.Environment n)
    (k : Fin (n + 1)) (T : ℝ) (hT : 0 ≤ T) :
    (fun γ : StationaryOCY.closedSimplex (n - k.val) =>
      T + StationaryOCY.lastPassageEnergy B (-T) k γ - B (Fin.last n) 0) ''
      {γ | StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T} =
    Set.range (pathLength (horizontalProfiles B k) (horizontalInterval T hT)) := by
  ext z
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨horizontalTuple T hT γ hγ, horizontal_pathLength B k T hT γ hγ⟩
  · rintro ⟨u, rfl⟩
    refine ⟨horizontalTupleInverse T hT u, horizontalTupleInverse_bound T hT u, ?_⟩
    dsimp only
    rw [← horizontal_pathLength B k T hT _ (horizontalTupleInverse_bound T hT u),
      horizontalTuple_inverse]

/-- The literal horizontal stationary supremum is the sealed finite last-passage
value, on the actual KH model (eq:BDPstatcoupling, horizontal branch). -/
theorem horizontal_sSup {n : ℕ} (M : StationaryOCY.LastPassageModel n)
    (k : Fin (n + 1)) (T : ℝ) (hT : 0 ≤ T) :
    sSup ((fun γ : StationaryOCY.closedSimplex (n - k.val) =>
      T + StationaryOCY.lastPassageEnergy M.val (-T) k γ - M.val (Fin.last n) 0) ''
      {γ | StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T}) =
      lastPassage (horizontalProfiles M.val k) (horizontalInterval T hT) := by
  rw [horizontal_energy_image]
  rfl

end PathLaws.DL

end

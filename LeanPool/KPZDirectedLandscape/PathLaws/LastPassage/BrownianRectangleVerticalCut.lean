/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleHorizontal

/-! # Brownian rectangle vertical cut -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The closed time-zero cut on KH row `q`; ties may lie in several cuts
(eq:BDPstatcoupling, vertical branch). -/
def verticalCut {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ) :
    Set (StationaryOCY.closedSimplex (n - k.val)) :=
  {γ | StationaryOCY.jump γ.val ⟨q.val - k.val, by omega⟩ ≤ T ∧
    T ≤ StationaryOCY.jump γ.val ⟨q.val - k.val + 1, by omega⟩}

/-- Restrict the horizontal profiles at offset `n-q`. For a vertical cut
`q<n`, these are exactly the finite bulk rows (eq:BDPstatcoupling). -/
noncomputable def verticalProfiles {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) : RowProfiles (q.val - k.val) :=
  fun i => horizontalProfiles B k ⟨n - q.val + i.val, by omega⟩

/-- Restricting a KH tuple also restricts its inserted jumps
(eq:BDPstatcoupling, vertical cut). -/
theorem vertical_jump_restrict {m r : ℕ} (hr : r ≤ m)
    (γ : StationaryOCY.JumpTimes m) (i : Fin (r + 1)) :
    StationaryOCY.jump (fun j : Fin r => γ ⟨j.val, by omega⟩) i =
      StationaryOCY.jump γ ⟨i.val, by omega⟩ := by
  simp only [StationaryOCY.jump]

/-- Nonnegative ordered coordinates give a closed KH tuple, including the
empty tuple (eq:BDPstatcoupling, closed-cut convention). -/
theorem vertical_mem_closedSimplex {m : ℕ} (γ : StationaryOCY.JumpTimes m)
    (h0 : ∀ j, 0 ≤ γ j) (hm : Monotone γ) : γ ∈ StationaryOCY.closedSimplex m := by
  cases m with
  | zero => intro i j _; exact le_of_eq (congrArg _ (show i = j from Fin.ext (by omega)))
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.castSucc_zero, StationaryOCY.jump_zero, StationaryOCY.jump_succ]
        using h0 0
    · simpa only [show i.succ.castSucc = i.castSucc.succ from rfl,
        StationaryOCY.jump_succ] using hm (Fin.castSucc_le_succ i)

/-- The first `q-k` KH coordinates before the fixed-row cut
(eq:BDPstatcoupling, vertical branch). -/
def verticalFirstTuple {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (γ : StationaryOCY.closedSimplex (n - k.val)) :
    StationaryOCY.closedSimplex (q.val - k.val) := by
  refine ⟨fun j => γ.val ⟨j.val, by omega⟩, ?_⟩
  intro i j hij
  rw [vertical_jump_restrict (by omega), vertical_jump_restrict (by omega)]
  exact γ.property (show (⟨i.val, by omega⟩ : Fin (n - k.val + 1)) ≤
    ⟨j.val, by omega⟩ from hij)

private theorem first_jump {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (γ : StationaryOCY.closedSimplex (n - k.val)) (i : Fin (q.val - k.val + 1)) :
    StationaryOCY.jump (verticalFirstTuple k q hkq γ).val i =
      StationaryOCY.jump γ.val ⟨i.val, by omega⟩ :=
  vertical_jump_restrict (by omega) γ.val i

/-- The first KH segment stays below the cut, including the empty segment
(eq:BDPstatcoupling, vertical branch). -/
theorem verticalFirstTuple_bound {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ)
    (γ : StationaryOCY.closedSimplex (n - k.val)) (hγ : γ ∈ verticalCut k q hkq hqn T) :
    StationaryOCY.jump (verticalFirstTuple k q hkq γ).val
      (Fin.last (q.val - k.val)) ≤ T := by
  rw [first_jump]
  exact hγ.1

/-- The remaining KH segment, translated so its inserted initial jump is zero
(eq:BDPstatcoupling, vertical branch). -/
def verticalTailTuple {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ)
    (γ : StationaryOCY.closedSimplex (n - k.val)) (hγ : γ ∈ verticalCut k q hkq hqn T) :
    StationaryOCY.closedSimplex (n - q.val) := by
  refine ⟨fun j => γ.val ⟨q.val - k.val + j.val, by omega⟩ - T, ?_⟩
  apply vertical_mem_closedSimplex
  · intro j
    apply sub_nonneg.mpr
    exact hγ.2.trans (γ.property (show
      (⟨q.val - k.val + 1, by omega⟩ : Fin (n - k.val + 1)) ≤
        ⟨q.val - k.val + j.val + 1, by omega⟩ from by simp only [Fin.le_def]; omega))
  · intro i j hij
    apply sub_le_sub_right
    have hh := γ.property (Fin.succ_le_succ_iff.mpr
      (show (⟨q.val - k.val + i.val, by omega⟩ : Fin (n - k.val)) ≤
        ⟨q.val - k.val + j.val, by omega⟩ from by simp only [Fin.le_def] at *; omega))
    simpa only [StationaryOCY.jump_succ] using hh

private theorem tail_jump_succ {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ)
    (γ : StationaryOCY.closedSimplex (n - k.val)) (hγ : γ ∈ verticalCut k q hkq hqn T)
    (j : Fin (n - q.val)) :
    StationaryOCY.jump (verticalTailTuple k q hkq hqn T γ hγ).val j.succ =
      StationaryOCY.jump γ.val ⟨q.val - k.val + j.val + 1, by omega⟩ - T := by
  rw [StationaryOCY.jump_succ]
  rfl

/-- Glue the reversed bounded tuple to an arbitrary stationary prefix. The
weak inequalities retain simultaneous jumps (eq:BDPstatcoupling). -/
def verticalGlueTuple {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (T : ℝ) (hT : 0 ≤ T)
    (δ : StationaryOCY.closedSimplex (n - q.val))
    (u : jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
    StationaryOCY.closedSimplex (n - k.val) := by
  let α := horizontalTupleInverse T hT u
  let f : StationaryOCY.JumpTimes (n - k.val) := fun j =>
    if h : j.val < q.val - k.val then α.val ⟨j.val, h⟩
    else T + δ.val ⟨j.val - (q.val - k.val), by omega⟩
  refine ⟨f, ?_⟩
  apply vertical_mem_closedSimplex
  · intro j
    dsimp only [f]
    split
    · simpa only [StationaryOCY.jump_succ] using
        (StationaryOCY.jump_bounds α.property (Fin.succ ⟨j.val, by omega⟩)).1
    · exact add_nonneg hT (by simpa only [StationaryOCY.jump_succ] using
        (StationaryOCY.jump_bounds δ.property (Fin.succ ⟨j.val - (q.val - k.val), by omega⟩)).1)
  · intro i j hij
    dsimp only [f]
    split_ifs with hi hj hj
    · have hh := α.property (Fin.succ_le_succ_iff.mpr
        (show (⟨i.val, hi⟩ : Fin (q.val - k.val)) ≤ ⟨j.val, hj⟩ from hij))
      simpa only [StationaryOCY.jump_succ] using hh
    · have ha := (StationaryOCY.jump_bounds α.property (Fin.succ ⟨i.val, hi⟩)).2.trans
        (horizontalTupleInverse_bound T hT u)
      have hd := (StationaryOCY.jump_bounds δ.property
        (Fin.succ ⟨j.val - (q.val - k.val), by omega⟩)).1
      simp only [StationaryOCY.jump_succ] at ha hd
      exact ha.trans (le_add_of_nonneg_right hd)
    · simp only [Fin.le_def] at hij; omega
    · have hh := δ.property (Fin.succ_le_succ_iff.mpr
        (show (⟨i.val - (q.val - k.val), by omega⟩ : Fin (n - q.val)) ≤
          ⟨j.val - (q.val - k.val), by omega⟩ from by simp only [Fin.le_def] at *; omega))
      exact add_le_add le_rfl (by simpa only [StationaryOCY.jump_succ] using hh)

/-- Every restricted row is a finite bulk row, including its row zero;
the drifted boundary lies outside this restriction (eq:BDPstatcoupling). -/
theorem verticalProfiles_apply {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (i : Fin (q.val - k.val + 1)) (s : ℝ) :
    verticalProfiles B k q hkq i s =
      B ⟨q.val - i.val, by omega⟩ 0 - B ⟨q.val - i.val, by omega⟩ (-s) := by
  unfold verticalProfiles horizontalProfiles
  rw [ite_eq_right (show n - q.val + i.val ≠ 0 by omega)]
  have hi : (⟨n - (n - q.val + i.val), by omega⟩ : Fin (n + 1)) =
      ⟨q.val - i.val, by omega⟩ := Fin.ext (by
        change n - (n - q.val + i.val) = q.val - i.val
        omega)
  simp only [ContinuousMap.coe_mk, hi]

private theorem finite_pathLength {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (T : ℝ) (hT : 0 ≤ T) (α : StationaryOCY.closedSimplex (q.val - k.val))
    (hα : StationaryOCY.jump α.val (Fin.last (q.val - k.val)) ≤ T) :
    pathLength (verticalProfiles B k q hkq) (horizontalInterval T hT)
      (horizontalTuple T hT α hα) =
      B q 0 - B q (-T + StationaryOCY.jump α.val (Fin.last (q.val - k.val))) +
        ∑ j : Fin (q.val - k.val),
          (B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump α.val j.succ) -
            B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump α.val j.castSucc)) := by
  -- The finite row zero ends at T minus the cut's last jump.
  unfold pathLength
  rw [Fin.sum_univ_succ]
  change _ + (∑ j : Fin (q.val - k.val), _) = _
  have ht (a : ℝ) : -(T - a) = -T + a := by ring
  have hz : (⟨q.val - (0 : Fin (q.val - k.val + 1)).val, by omega⟩ : Fin (n + 1)) = q :=
    Fin.ext (by simp only [Fin.val_zero, Nat.sub_zero])
  rw [show (horizontalInterval T hT).val.1 = 0 from rfl,
    show (horizontalInterval T hT).val.2 = T from rfl]
  change (verticalProfiles B k q hkq) 0
      (Simplex.withEndpoints (q.val - k.val) 0 T (horizontalTuple T hT α hα).val
        (0 : Fin (q.val - k.val + 1)).succ) -
    (verticalProfiles B k q hkq) 0 0 + _ = _
  rw [horizontalTuple_endpoints, verticalProfiles_apply B k q hkq hqn,
    verticalProfiles_apply B k q hkq hqn, hz]
  simp only [Fin.rev_zero, ht, neg_zero, sub_self, sub_zero]
  -- Reverse each bulk increment and then its finite summation order.
  congr 1
  have hterm (j : Fin (q.val - k.val)) :
      (verticalProfiles B k q hkq) j.succ
          (Simplex.withEndpoints (q.val - k.val) 0 T (horizontalTuple T hT α hα).val
            j.succ.succ) -
        (verticalProfiles B k q hkq) j.succ
          (Simplex.withEndpoints (q.val - k.val) 0 T (horizontalTuple T hT α hα).val
            j.succ.castSucc) =
      B ⟨k.val + j.rev.val, by omega⟩ (-T + StationaryOCY.jump α.val j.rev.succ) -
        B ⟨k.val + j.rev.val, by omega⟩ (-T + StationaryOCY.jump α.val j.rev.castSucc) := by
    rw [show j.succ.castSucc = j.castSucc.succ from rfl,
      horizontalTuple_endpoints, horizontalTuple_endpoints,
      verticalProfiles_apply B k q hkq hqn, verticalProfiles_apply B k q hkq hqn]
    simp only [Fin.rev_succ, Fin.rev_castSucc, ht]
    have hi : (⟨q.val - j.succ.val, by omega⟩ : Fin (n + 1)) =
        ⟨k.val + j.rev.val, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    rw [hi]
    ring
  simp_rw [hterm]
  exact Equiv.sum_comp Fin.revPerm (fun j : Fin (q.val - k.val) =>
    B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump α.val j.succ) -
      B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump α.val j.castSucc))

private theorem tail_jump_nonzero {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ)
    (γ : StationaryOCY.closedSimplex (n - k.val)) (hγ : γ ∈ verticalCut k q hkq hqn T)
    (j : Fin (n - q.val + 1)) (hj : j.val ≠ 0) :
    StationaryOCY.jump (verticalTailTuple k q hkq hqn T γ hγ).val j =
      StationaryOCY.jump γ.val ⟨q.val - k.val + j.val, by omega⟩ - T := by
  simp only [StationaryOCY.jump, dite_eq_right hj,
    dite_eq_right (show q.val - k.val + j.val ≠ 0 by omega)]
  change γ.val ⟨q.val - k.val + (j.val - 1), _⟩ - T =
    γ.val ⟨q.val - k.val + j.val - 1, _⟩ - T
  exact congrArg (fun i : Fin (n - k.val) => γ.val i - T) (Fin.ext (by
    change q.val - k.val + (j.val - 1) = q.val - k.val + j.val - 1
    omega))

private theorem sum_split {m r p : ℕ} (hm : r + p = m) (f : Fin m → ℝ) :
    (∑ j, f j) = (∑ j : Fin r, f ⟨j.val, by omega⟩) +
      ∑ j : Fin p, f ⟨r + j.val, by omega⟩ := by
  subst m
  exact Fin.sum_univ_add f

/-- Cutting a KH tuple at time zero splits its normalized energy into a
stationary prefix and a finite bulk length (eq:BDPstatcoupling, vertical term). -/
theorem vertical_cut_energy {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (T : ℝ) (hT : 0 ≤ T) (γ : StationaryOCY.closedSimplex (n - k.val))
    (hγ : γ ∈ verticalCut k q hkq hqn T) :
    T + StationaryOCY.lastPassageEnergy B (-T) k γ - B (Fin.last n) 0 =
      StationaryOCY.lastPassageEnergy B 0 q (verticalTailTuple k q hkq hqn T γ hγ) -
        B (Fin.last n) 0 +
      pathLength (verticalProfiles B k q hkq) (horizontalInterval T hT)
        (horizontalTuple T hT (verticalFirstTuple k q hkq γ)
          (verticalFirstTuple_bound k q hkq hqn T γ hγ)) := by
  let δ := verticalTailTuple k q hkq hqn T γ hγ
  let seam := B q 0 - B q (-T + StationaryOCY.jump γ.val ⟨q.val - k.val, by omega⟩)
  -- The first segment reverses to exactly the finite bulk length.
  rw [finite_pathLength B k q hkq hqn]
  simp_rw [first_jump]
  -- The terminal jump is T plus the terminal jump of the stationary prefix.
  have hlast : StationaryOCY.jump δ.val (Fin.last (n - q.val)) =
      StationaryOCY.jump γ.val (Fin.last (n - k.val)) - T := by
    rw [tail_jump_nonzero k q hkq hqn T γ hγ _ (by simp only [Fin.val_last]; omega)]
    congr 2
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  -- At row q the environmental increments telescope at original time zero.
  have hterm (j : Fin (n - q.val)) :
      B ⟨k.val + (q.val - k.val + j.val), by omega⟩
          (-T + StationaryOCY.jump γ.val ⟨q.val - k.val + j.val + 1, by omega⟩) -
        B ⟨k.val + (q.val - k.val + j.val), by omega⟩
          (-T + StationaryOCY.jump γ.val ⟨q.val - k.val + j.val, by omega⟩) =
      (B ⟨q.val + j.val, by omega⟩ (StationaryOCY.jump δ.val j.succ) -
        B ⟨q.val + j.val, by omega⟩ (StationaryOCY.jump δ.val j.castSucc)) +
        if j.val = 0 then seam else 0 := by
    have hi : (⟨k.val + (q.val - k.val + j.val), by omega⟩ : Fin (n + 1)) =
        ⟨q.val + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, tail_jump_succ]
    by_cases hj : j.val = 0
    · have hjump : j.castSucc = 0 := Fin.ext hj
      have hrow : (⟨q.val + j.val, by omega⟩ : Fin (n + 1)) = q := Fin.ext (by dsimp; omega)
      rw [hjump, StationaryOCY.jump_zero, hrow, ite_eq_left hj]
      dsimp only [seam]
      have hind : (⟨q.val - k.val + j.val, by omega⟩ : Fin (n - k.val + 1)) =
          ⟨q.val - k.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hind]
      have ht (a : ℝ) : a - T = -T + a := by ring
      rw [ht]
      ring
    · rw [tail_jump_nonzero k q hkq hqn T γ hγ j.castSucc hj, ite_eq_right hj]
      have ht (a : ℝ) : a - T = -T + a := by ring
      simp only [ht, add_zero, Fin.val_castSucc]
  have hseam : (∑ j : Fin (n - q.val), if j.val = 0 then seam else 0) = seam := by
    let z : Fin (n - q.val) := ⟨0, by omega⟩
    have hz (j : Fin (n - q.val)) : (j.val = 0) ↔ j = z := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Split the original KH bulk sum into its first r and remaining p terms.
  let bulk (j : Fin (n - k.val)) :=
    B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.succ) -
      B ⟨k.val + j.val, by omega⟩ (-T + StationaryOCY.jump γ.val j.castSucc)
  have hsplit := sum_split (show (q.val - k.val) + (n - q.val) = n - k.val by omega) bulk
  have htail : (∑ j : Fin (n - q.val), bulk ⟨q.val - k.val + j.val, by omega⟩) =
      ∑ j : Fin (n - q.val),
        ((B ⟨q.val + j.val, by omega⟩ (StationaryOCY.jump δ.val j.succ) -
          B ⟨q.val + j.val, by omega⟩ (StationaryOCY.jump δ.val j.castSucc)) +
          if j.val = 0 then seam else 0) :=
    Finset.sum_congr rfl (fun j _ => hterm j)
  unfold StationaryOCY.lastPassageEnergy StationaryOCY.H
  change T + (B (Fin.last n) (-T + StationaryOCY.jump γ.val (Fin.last (n - k.val))) +
    (∑ j, bulk j) - StationaryOCY.jump γ.val (Fin.last (n - k.val))) - B (Fin.last n) 0 = _
  rw [hsplit, htail, Finset.sum_add_distrib, hseam]
  rw [hlast]
  simp only [zero_add]
  have ht (a : ℝ) : -T + a = a - T := by ring
  rw [ht]
  have hfirst : (∑ j : Fin (q.val - k.val), bulk ⟨j.val, by omega⟩) =
      ∑ j : Fin (q.val - k.val),
        (B ⟨k.val + j.val, by omega⟩
            (-T + StationaryOCY.jump γ.val ⟨j.succ.val, by omega⟩) -
          B ⟨k.val + j.val, by omega⟩
            (-T + StationaryOCY.jump γ.val ⟨j.castSucc.val, by omega⟩)) := rfl
  rw [hfirst]
  dsimp only [seam, δ]
  simp only [Fin.val_last]
  ring

private theorem glue_first {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (T : ℝ) (hT : 0 ≤ T) (δ : StationaryOCY.closedSimplex (n - q.val))
    (u : jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
    verticalFirstTuple k q hkq (verticalGlueTuple k q hkq T hT δ u) =
      horizontalTupleInverse T hT u := by
  apply Subtype.ext
  funext i
  dsimp only [verticalFirstTuple, verticalGlueTuple]
  exact dite_eq_left i.isLt

/-- Every stationary prefix and bounded finite tuple glue into the closed row
cut, also at endpoints and ties (eq:BDPstatcoupling, vertical branch). -/
theorem verticalGlueTuple_mem {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ) (hT : 0 ≤ T)
    (δ : StationaryOCY.closedSimplex (n - q.val))
    (u : jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
    verticalGlueTuple k q hkq T hT δ u ∈ verticalCut k q hkq hqn T := by
  constructor
  · have hh := first_jump k q hkq (verticalGlueTuple k q hkq T hT δ u)
      (Fin.last (q.val - k.val))
    rw [glue_first] at hh
    exact (le_of_eq hh.symm).trans (horizontalTupleInverse_bound T hT u)
  · change T ≤ StationaryOCY.jump (verticalGlueTuple k q hkq T hT δ u).val
      (⟨q.val - k.val, by omega⟩ : Fin (n - k.val)).succ
    rw [StationaryOCY.jump_succ]
    dsimp only [verticalGlueTuple]
    rw [dite_eq_right (show ¬ q.val - k.val < q.val - k.val by omega)]
    exact le_add_of_nonneg_right (by simpa only [StationaryOCY.jump_succ, Nat.sub_self] using
      (StationaryOCY.jump_bounds δ.property (Fin.succ ⟨0, by omega⟩)).1)

private theorem glue_tail {n : ℕ} (k q : Fin (n + 1)) (hkq : k ≤ q)
    (hqn : q < Fin.last n) (T : ℝ) (hT : 0 ≤ T)
    (δ : StationaryOCY.closedSimplex (n - q.val))
    (u : jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
    verticalTailTuple k q hkq hqn T (verticalGlueTuple k q hkq T hT δ u)
      (verticalGlueTuple_mem k q hkq hqn T hT δ u) = δ := by
  apply Subtype.ext
  funext j
  dsimp only [verticalTailTuple, verticalGlueTuple]
  rw [dite_eq_right (show ¬ q.val - k.val + j.val < q.val - k.val by omega)]
  simp only [Nat.add_sub_cancel_left, add_sub_cancel_left]

/-- Gluing realizes the sum of any stationary prefix energy and finite bulk
length with exactly the KH normalization (eq:BDPstatcoupling, vertical term). -/
theorem vertical_glue_energy {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (T : ℝ) (hT : 0 ≤ T) (δ : StationaryOCY.closedSimplex (n - q.val))
    (u : jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
    T + StationaryOCY.lastPassageEnergy B (-T) k (verticalGlueTuple k q hkq T hT δ u) -
        B (Fin.last n) 0 =
      StationaryOCY.lastPassageEnergy B 0 q δ - B (Fin.last n) 0 +
        pathLength (verticalProfiles B k q hkq) (horizontalInterval T hT) u := by
  rw [vertical_cut_energy B k q hkq hqn T hT _
    (verticalGlueTuple_mem k q hkq hqn T hT δ u)]
  simp only [glue_tail, glue_first, horizontalTuple_inverse]

/-- The energy image over the closed fixed-row cut is exactly the range of
all glued prefix energies and finite lengths (eq:BDPstatcoupling, vertical term). -/
theorem vertical_energy_image {n : ℕ} (B : StationaryOCY.Environment n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (T : ℝ) (hT : 0 ≤ T) :
    (fun γ : StationaryOCY.closedSimplex (n - k.val) =>
      T + StationaryOCY.lastPassageEnergy B (-T) k γ - B (Fin.last n) 0) ''
      verticalCut k q hkq hqn T =
    Set.range (fun z : StationaryOCY.closedSimplex (n - q.val) ×
        jumpSimplex (q.val - k.val) (horizontalInterval T hT) =>
      StationaryOCY.lastPassageEnergy B 0 q z.1 - B (Fin.last n) 0 +
        pathLength (verticalProfiles B k q hkq) (horizontalInterval T hT) z.2) := by
  ext z
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(verticalTailTuple k q hkq hqn T γ hγ,
      horizontalTuple T hT (verticalFirstTuple k q hkq γ)
        (verticalFirstTuple_bound k q hkq hqn T γ hγ)), ?_⟩
    exact (vertical_cut_energy B k q hkq hqn T hT γ hγ).symm
  · rintro ⟨⟨δ, u⟩, rfl⟩
    exact ⟨verticalGlueTuple k q hkq T hT δ u, verticalGlueTuple_mem k q hkq hqn T hT δ u,
      vertical_glue_energy B k q hkq hqn T hT δ u⟩

/-- The literal supremum on a closed fixed-row cut is the stationary value at
that row plus the finite bulk last-passage value, with the original boundary
normalization (eq:BDPstatcoupling, vertical term). -/
theorem vertical_sSup {n : ℕ} (M : StationaryOCY.LastPassageModel n)
    (k q : Fin (n + 1)) (hkq : k ≤ q) (hqn : q < Fin.last n)
    (T : ℝ) (hT : 0 ≤ T) :
    sSup ((fun γ : StationaryOCY.closedSimplex (n - k.val) =>
      T + StationaryOCY.lastPassageEnergy M.val (-T) k γ - M.val (Fin.last n) 0) ''
      verticalCut k q hkq hqn T) =
      StationaryOCY.L M 0 q - M.val (Fin.last n) 0 +
        lastPassage (verticalProfiles M.val k q hkq) (horizontalInterval T hT) := by
  rw [vertical_energy_image M.val k q hkq hqn T hT]
  let f := fun z : StationaryOCY.closedSimplex (n - q.val) ×
      jumpSimplex (q.val - k.val) (horizontalInterval T hT) =>
    StationaryOCY.lastPassageEnergy M.val 0 q z.1 - M.val (Fin.last n) 0 +
      pathLength (verticalProfiles M.val k q hkq) (horizontalInterval T hT) z.2
  let δ₀ : StationaryOCY.closedSimplex (n - q.val) :=
    ⟨fun _ => 0, vertical_mem_closedSimplex _ (fun _ => le_rfl) (fun _ _ _ => le_rfl)⟩
  -- Only the finite suffix needs a maximizer; every stationary energy is bounded
  -- by the literal stationary supremum supplied by the model's domain.
  obtain ⟨u, hu, hmax⟩ := lastPassage_attained_ordinary
    (verticalProfiles M.val k q hkq) (horizontalInterval T hT)
  have hprefix (δ : StationaryOCY.closedSimplex (n - q.val)) :
      StationaryOCY.lastPassageEnergy M.val 0 q δ ≤ StationaryOCY.L M 0 q :=
    le_csSup (M.property 0 q) (Set.mem_range_self δ)
  have hupper (z : StationaryOCY.closedSimplex (n - q.val) ×
      jumpSimplex (q.val - k.val) (horizontalInterval T hT)) :
      f z ≤ StationaryOCY.L M 0 q - M.val (Fin.last n) 0 +
        lastPassage (verticalProfiles M.val k q hkq) (horizontalInterval T hT) := by
    have hp := hprefix z.1
    have hs := (hmax z.2).trans_eq hu
    dsimp only [f]
    linarith only [hp, hs]
  have hne : (Set.range f).Nonempty := ⟨f (δ₀, u), Set.mem_range_self (δ₀, u)⟩
  have hb : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨z, rfl⟩; exact hupper z⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨z, rfl⟩; exact hupper z)
  · -- Glue the maximizing suffix to every prefix, then bound the prefix supremum.
    have hL : StationaryOCY.L M 0 q ≤ sSup (Set.range f) + M.val (Fin.last n) 0 -
        lastPassage (verticalProfiles M.val k q hkq) (horizontalInterval T hT) := by
      apply csSup_le ⟨_, Set.mem_range_self δ₀⟩
      rintro _ ⟨δ, rfl⟩
      have hh := le_csSup hb (Set.mem_range_self (δ, u))
      change StationaryOCY.lastPassageEnergy M.val 0 q δ - M.val (Fin.last n) 0 +
        pathLength (verticalProfiles M.val k q hkq) (horizontalInterval T hT) u ≤
          sSup (Set.range f) at hh
      rw [hu] at hh
      linarith only [hh]
    change _ ≤ sSup (Set.range f)
    linarith only [hL]

end PathLaws.DL

end

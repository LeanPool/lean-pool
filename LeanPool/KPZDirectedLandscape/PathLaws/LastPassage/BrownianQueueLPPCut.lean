/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleBurkeProjections
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LppHorizontal

/-! The one-jump stationary last-passage formula, Biane–Bougerol–O'Connell §5.4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The one-jump energy in `eq:BLPP-value`, with the first input row negated. -/
theorem one_jump_energy (M : StationaryOCY.LastPassageModel 1) (t : ℝ)
    (γ : StationaryOCY.closedSimplex 1) :
    StationaryOCY.lastPassageEnergy M.val t 0 γ =
      -M.val 0 t + t - (-M.val 0 (t + γ.val 0) - M.val 1 (t + γ.val 0) +
        (t + γ.val 0)) := by
  -- Expand the unique jump and its single energy increment.
  simp only [StationaryOCY.lastPassageEnergy, StationaryOCY.H, Fin.val_zero,
    Nat.sub_zero, Fin.sum_univ_one, StationaryOCY.jump,
    Fin.val_succ, Fin.val_zero, Fin.val_castSucc, ↓reduceDIte, Nat.reduceSub,
    Fin.last, Fin.isValue, add_zero]
  norm_num at *
  ring

/-- The unique jump lies in the future half-line, as in `eq:BLPP-value`. -/
theorem one_jump_nonneg (γ : StationaryOCY.closedSimplex 1) : 0 ≤ γ.val 0 := by
  have h := γ.property (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [StationaryOCY.jump] at h ⊢
  simpa only [StationaryOCY.jump, Fin.val_zero, ↓reduceDIte, Fin.isValue,
    Nat.reduceSub] using h

/-- The one-jump last-passage value is the future infimum formula of
Biane–Bougerol–O'Connell §5.4 and `eq:BLPP-value`. -/
theorem one_jump_lpp (M : StationaryOCY.LastPassageModel 1) (t : ℝ) :
    StationaryOCY.L M t 0 = -M.val 0 t + t -
      sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici t) := by
  let X : ℝ → ℝ := fun u => -M.val 0 u - M.val 1 u + u
  let A : ℝ := -M.val 0 t + t
  let S : Set ℝ := X '' Ici t
  have henergy (γ : StationaryOCY.closedSimplex 1) :
      StationaryOCY.lastPassageEnergy M.val t 0 γ = A - X (t + γ.val 0) :=
    one_jump_energy M t γ
  -- Every nonnegative waiting time gives an admissible one-jump simplex.
  have hjump (u : ℝ) (hu : t ≤ u) : ∃ γ : StationaryOCY.closedSimplex 1,
      t + γ.val 0 = u := by
    refine ⟨⟨fun _ => u - t, ?_⟩, by simp⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [StationaryOCY.jump] at *
    all_goals linarith
  -- The model domain bounds energies, and therefore bounds X below.
  have hb : BddAbove (range (StationaryOCY.lastPassageEnergy M.val t 0)) := M.property t 0
  obtain ⟨b, hb⟩ := hb
  have hlower : BddBelow S := by
    refine ⟨A - b, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨γ, hγ⟩ := hjump u hu
    have h := hb ⟨γ, rfl⟩
    rw [henergy, hγ] at h
    linarith
  have hne : S.Nonempty := ⟨X t, t, le_rfl, rfl⟩
  -- Compare the supremum and infimum through the common parametrization.
  apply le_antisymm
  · obtain ⟨γ₀, _⟩ := hjump t le_rfl
    change sSup (range (StationaryOCY.lastPassageEnergy M.val t 0)) ≤ _
    refine csSup_le (show (range (StationaryOCY.lastPassageEnergy M.val t 0)).Nonempty from ⟨_, γ₀,
      rfl⟩) ?_
    rintro _ ⟨γ, rfl⟩
    rw [henergy]
    have h := csInf_le hlower (show X (t + γ.val 0) ∈ S from
      ⟨t + γ.val 0, by simpa using add_le_add_left (one_jump_nonneg γ) t, rfl⟩)
    linarith
  · have hbound : ∀ u ∈ Ici t, A - StationaryOCY.L M t 0 ≤ X u := by
      intro u hu
      obtain ⟨γ, hγ⟩ := hjump u hu
      have h := le_csSup (M.property t 0) ⟨γ, rfl⟩
      change StationaryOCY.lastPassageEnergy M.val t 0 γ ≤ StationaryOCY.L M t 0 at h
      rw [henergy, hγ] at h
      linarith
    have h := le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu)
    linarith

/-- The negative vertical increment is the future workload in §5.4,
using `eq:BLPP-value` at the terminal level. -/
theorem one_jump_vertical (M : StationaryOCY.LastPassageModel 1) (t : ℝ) :
    -StationaryOCY.lppVertical M t 0 =
      (-M.val 0 t - M.val 1 t + t) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici t) := by
  -- The terminal level is the second input row.
  have hterminal : StationaryOCY.L M t 1 = M.val 1 t :=
    StationaryOCY.lpp_terminal_level M t
  change -(StationaryOCY.L M t 1 - StationaryOCY.L M t 0) = _
  rw [hterminal, one_jump_lpp]
  ring

/-- At a constant cut, the level-zero process is Brownian and independent
of the negative vertical increment, which has rate-one exponential law;
this is the one-level specialization of `cor:BLPP-Burke`. -/
theorem one_jump_cut (P : Measure (StationaryOCY.LastPassageModel 1))
    [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel 1 => M.val i) P)
    (c : ℝ) :
    let x : StationaryOCY.DownRightPath (1 : ℕ+) := ⟨fun _ => c, fun _ _ _ => le_rfl⟩
    StationaryOCY.is_standard_brownian_on (StationaryOCY.horizontalInterval x 0)
      (fun s M => StationaryOCY.horizontalAlong (fun k u => StationaryOCY.L M u k) x 0 s) P ∧
    IndepFun (fun M => StationaryOCY.lppHorizontal M x 0)
      (fun M => -StationaryOCY.lppVertical M c 0) P ∧
    HasLaw (fun M => -StationaryOCY.lppVertical M c 0) (expMeasure 1) P := by
  let x : StationaryOCY.DownRightPath (1 : ℕ+) := ⟨fun _ => c, fun _ _ _ => le_rfl⟩
  have h := @StationaryOCY.blpp_burke (1 : ℕ+) P hP hB hind x
  refine ⟨h.2.1 0, ?_, h.2.2.1 0⟩
  -- Distinct horizontal and vertical outputs are independent; negate the latter.
  have hi := h.1.indepFun (show (Sum.inl 0 : Fin 2 ⊕ Fin 1) ≠ Sum.inr 0 by simp)
  change IndepFun (fun M => StationaryOCY.lppHorizontal M x 0)
    (fun M => StationaryOCY.lppVertical M c 0) P at hi
  exact hi.comp measurable_id measurable_neg

/-- At every real cut the future level-zero increments are standard Brownian
and independent of the rate-one exponential future workload, as in §5.4,
by `cor:BLPP-Burke` and `eq:BLPP-value`. -/
theorem one_jump_queue_cut (P : Measure (StationaryOCY.LastPassageModel 1))
    [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel 1 => M.val i) P)
    (c : ℝ) :
    let x : StationaryOCY.DownRightPath (1 : ℕ+) := ⟨fun _ => c, fun _ _ _ => le_rfl⟩
    StationaryOCY.is_standard_brownian_on (StationaryOCY.horizontalInterval x 0)
      (fun s M => StationaryOCY.L M (c + (s.val : ℝ)) 0 - StationaryOCY.L M c 0) P ∧
    IndepFun (fun M => fun s : StationaryOCY.horizontalInterval x 0 =>
      StationaryOCY.L M (c + (s.val : ℝ)) 0 - StationaryOCY.L M c 0)
      (fun M => (-M.val 0 c - M.val 1 c + c) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) P ∧
    HasLaw (fun M => (-M.val 0 c - M.val 1 c + c) -
      sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) (expMeasure 1) P := by
  -- Replace the workload by the negative vertical output pointwise.
  have h := @one_jump_cut P hP hB hind c
  simp_rw [← one_jump_vertical] at *
  exact h

/-- The value is the second input plus the queue workload (§5.4 and
`eq:BLPP-value`). -/
theorem one_jump_lpp_eq_queue (M : StationaryOCY.LastPassageModel 1) (t : ℝ) :
    StationaryOCY.L M t 0 = M.val 1 t +
      ((-M.val 0 t - M.val 1 t + t) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici t)) := by
  -- Substitute the future infimum formula and collect the row terms.
  rw [one_jump_lpp]
  ring

end PathLaws.DL

end

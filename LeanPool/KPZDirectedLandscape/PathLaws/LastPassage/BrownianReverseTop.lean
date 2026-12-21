/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteWrongExit
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.IsStandardBrownianOnUnivIff
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux

/-! The stationary reverse top process in Brownian tail route, Step 4,
from `eq:BDPstatcoupling` and KH `cor:BLPP-Burke`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The centered reverse top increment on one fixed dilated KH rectangle is
a negative horizontal increment at level zero (`eq:BDPstatcoupling`, Brownian
tail route, Step 4). The identity includes both endpoints and duration zero. -/
theorem coupledRectangleValue_reverse_top_eq (n : ℕ+) (T : ℝ≥0)
    (r : ℝ) (hr : 0 < r) (M : StationaryOCY.LastPassageModel n.val)
    (u : ℝ≥0) (hu : u ≤ T) :
    let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
    let A := c * T
    coupledRectangleValue n r r hr T
        (fun i => boundaryIncrement i M,
          fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)) -
      coupledRectangleValue n r r hr (T - u)
        (fun i => boundaryIncrement i M,
          fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)) -
      r * (u : ℝ) =
        -(StationaryOCY.L M (-(A : ℝ) + (c : ℝ) * (u : ℝ)) 0 -
          StationaryOCY.L M (-(A : ℝ)) 0) / r := by
  let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
  let A := c * T
  -- Apply the same pointwise rectangle readout at the two physical times.
  have hvalue (t : ℝ≥0) :
      coupledRectangleValue n r r hr t
        (fun i => boundaryIncrement i M,
          fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)) =
        ((c * t : ℝ≥0) + StationaryOCY.L M (-((c * t : ℝ≥0) : ℝ)) 0 -
          M.val (Fin.last n.val) 0) / r := by
    change rateRectangleValue n r t (rectangleInputDilation n r hr
      (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i)) = _
    rw [rateRectangleValue_dilate, rateOneRectangleValue_eq]
  -- Nonnegative subtraction agrees with real subtraction throughout [0,T].
  have htime : -((c * (T - u) : ℝ≥0) : ℝ) =
      -(A : ℝ) + (c : ℝ) * (u : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_sub hu, A]
    ring
  change _ = -(StationaryOCY.L M (-(A : ℝ) + (c : ℝ) * (u : ℝ)) 0 -
    StationaryOCY.L M (-(A : ℝ)) 0) / r
  rw [hvalue T, hvalue (T - u), htime]
  -- The two terminal-row constants cancel, and c/r = r.
  dsimp only [A, c]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk, NNReal.coe_sub hu]
  field_simp [hr.ne']
  ring

/-- The negative scaled KH horizontal process at the constant cut `-A` is
standard Brownian on the full half-line (KH `cor:BLPP-Burke`, Brownian tail
route, Step 4). No reversal outside the physical rectangle is required. -/
theorem isBrownianReal_reverse_top (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
    let A := c * T
    IsBrownianReal (fun u M =>
      -(StationaryOCY.L M (-(A : ℝ) + (c : ℝ) * (u : ℝ)) 0 -
        StationaryOCY.L M (-(A : ℝ)) 0) / r) P := by
  let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
  let A := c * T
  let x : StationaryOCY.DownRightPath n :=
    ⟨fun _ => -(A : ℝ), fun _ _ _ => le_rfl⟩
  -- Level zero has the full horizontal interval and starts at the fixed cut.
  have hhorizontal := (StationaryOCY.blpp_burke n P hB hind x).2.1 0
  change StationaryOCY.is_standard_brownian_on Set.univ
    (fun s M => StationaryOCY.L M (-(A : ℝ) + (s.val : ℝ)) 0 -
      StationaryOCY.L M (-(A : ℝ)) 0) P at hhorizontal
  have hW : IsBrownianReal (fun s M =>
      StationaryOCY.L M (-(A : ℝ) + (s : ℝ)) 0 -
        StationaryOCY.L M (-(A : ℝ)) 0) P :=
    (StationaryOCY.is_standard_brownian_on_univ_iff _ P).mp hhorizontal
  -- Parabolic Brownian scaling has amplitude 1/r because sqrt(c) = r.
  have hc : c ≠ 0 := ne_of_gt (pow_pos hr 2)
  have hsqrt : Real.sqrt (c : ℝ) = r := by
    dsimp only [c]
    rw [NNReal.coe_pow, NNReal.coe_mk, Real.sqrt_sq hr.le]
  have hscaled := (hW.smul hc).neg
  convert hscaled using 1
  funext u M
  simp only [Pi.neg_apply, hsqrt, NNReal.coe_mul]
  rw [div_eq_mul_inv, neg_mul, mul_comm]
  rfl

/-- On the original KH sample space there is a measurable continuous Brownian
path equal simultaneously to every centered reverse top increment in the
fixed rectangle (`eq:BDPstatcoupling`, KH `cor:BLPP-Burke`, Brownian tail
route, Step 4). The vertical inputs here are the unscaled boundary increments. -/
theorem exists_reverse_top_brownian_path (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    ∃ D : StationaryOCY.LastPassageModel n.val → C(ℝ≥0, ℝ),
      AEMeasurable D P ∧ IsBrownianReal (fun u M => D M u) P ∧
        (∀ᵐ M ∂P, ∀ u : ℝ≥0, u ≤ T →
          coupledRectangleValue n r r hr T
              (fun i => boundaryIncrement i M,
                fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)) -
            coupledRectangleValue n r r hr (T - u)
              (fun i => boundaryIncrement i M,
                fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)) -
            r * (u : ℝ) = D M u) := by
  classical
  let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
  let A := c * T
  let X : ℝ≥0 → StationaryOCY.LastPassageModel n.val → ℝ := fun u M =>
    -(StationaryOCY.L M (-(A : ℝ) + (c : ℝ) * (u : ℝ)) 0 -
      StationaryOCY.L M (-(A : ℝ)) 0) / r
  have hX : IsBrownianReal X P := isBrownianReal_reverse_top n T r hr P hB hind
  -- Realize the process on its single full-measure continuity set.
  let D : StationaryOCY.LastPassageModel n.val → C(ℝ≥0, ℝ) := fun M =>
    if h : Continuous (fun u => X u M) then ⟨fun u => X u M, h⟩ else 0
  have heq : ∀ᵐ M ∂P, ∀ u, X u M = D M u := by
    filter_upwards [hX.cont] with M hM
    intro u
    simp only [D, dite_eq_left hM, ContinuousMap.coe_mk]
  -- Coordinate congruence preserves all finite-dimensional Brownian laws.
  have hD : IsBrownianReal (fun u M => D M u) P :=
    ⟨hX.toIsPreBrownianReal.congr (fun u => heq.mono fun M hM => hM u),
      Filter.Eventually.of_forall fun M => (D M).continuous⟩
  refine ⟨D, brownian_continuousPath_aemeasurable P D hD, hD, ?_⟩
  -- The deterministic identity and path equality hold for every u on this set.
  filter_upwards [heq] with M hM
  intro u hu
  exact (coupledRectangleValue_reverse_top_eq n T r hr M u hu).trans (hM u)

end PathLaws.DL

end

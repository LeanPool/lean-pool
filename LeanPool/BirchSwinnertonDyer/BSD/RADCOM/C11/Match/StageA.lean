/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Lane
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Match.TraceTest

/-! # Stage A data and valid sequences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Filter
open scoped RealInnerProductSpace Topology

/-- Stage A data: a permutation object with raw data, a linear map from twin vectors to columns and
a word grid. -/
structure StageA (C : Sheet) [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] where
  /-- The number of rows, indexing `Fin r` in the permutation object and columns. -/
  r : ℕ
  /-- The natural number `n` recorded as part of the stage A data. -/
  n : ℕ
  /-- The label type of the permutation object and the word grid. -/
  Λ : Type
  [fintype : Fintype Λ]
  [decEq : DecidableEq Λ]
  /-- The permutation object over `Λ` on `Fin r`. -/
  P : PermObj C Λ (Fin r)
  /-- The raw data on the total object, indexed by `Fin r × Bool`. -/
  raw : Raw P.X.total (Fin r × Bool)
  /-- The linear map from twin vectors to quaternionic columns. -/
  T : Twin r →ₗ[ℝ] QCol (Fin r × Bool)
  /-- The word grid on the total object, with one extra site beyond `Fin r × Bool`. -/
  grid : WordGrid P.X.total ((Fin r × Bool) ⊕ Unit) Λ

attribute [instance] StageA.fintype StageA.decEq

namespace StageA

variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

/-- The total object of the stage. -/
abbrev W := A.P.X.total

/-- The centered lane data with weights the ranks of the lane parts and the stage permutations. -/
def lane : LaneData A.Λ A.r where
  w l := (A.P.X.part l).rk
  π := A.P.π
  centered := true

/-- The primary Hermitian-valued degree of the raw data. -/
abbrev h : Deg A.W.Lat (HMat (Fin A.r × Bool)) :=
  A.raw.letter.single

/-- The pairing of the trace test form with the value of the degree at the flag `F`. -/
def tr (F : A.W.Flag) : ℝ :=
  ⟪traceTest A.T, A.h.fd F⟫

variable [C.Rectangle]

/-- Validity of stage A data: valid lanes and raw data, good width, regularity, lane degrees and
small Euler error. -/
structure Valid (β : Beta) (K γ ε : ℝ) : Prop where
  lane : A.lane.Valid
  n : 0 < A.n
  raw : A.raw.Valid β
  width : A.P.GoodWidth K γ A.n
  reg : A.h.FinReg A.P.F
  lane_reg (l) : A.raw.letter.row.Reg (A.P.X.inc l).im
  lane_deg (l z) :
    (A.raw.letter.row.deg (A.P.X.inc l).im).quad (A.T z) = A.lane.w l * A.lane.c z l
  euler (z u) :
    |A.raw.e (A.T z).cov (A.T u).cov - A.lane.model β z u| ≤ ε * A.lane.errorScale z u
  upper (F) : A.h.FinReg F → A.tr F ≤ ε * OAI.NumberTheory.HeckeWeil.AR.size F
  lower : -(ε * Real.sqrt A.n) ≤ A.tr A.P.F
  grid : A.grid.Valid
  integral : A.grid.Integral A.raw.words
  grid_lane (l) : (A.grid.letter.lane {l}).arr = A.P.X.inc l ⊚ A.P.X.pr l
  zone (f t) : (A.grid.letter.zone f).arr.map (A.P.F.atCut t) ≤ A.P.F.atCut t
  shift (a t) : (A.grid.letter.σ a).arr.map (A.P.F.atCut t) ≤ A.P.F.atCut t

/-- Stages with size tending to infinity, valid with fixed constants and errors tending to zero. -/
structure ValidSeq (β : Beta) (l : Filter ℕ) (A : ℕ → StageA C) : Prop where
  large : Tendsto (fun i => (A i).n) l atTop
  valid : ∃ (K γ : ℝ) (ε : ℕ → ℝ), 1 ≤ K ∧ 0 < γ ∧
    Tendsto ε l (𝓝 0) ∧ ∀ i, 0 ≤ ε i ∧ (A i).Valid β K γ (ε i)

theorem ValidSeq.mono {β : Beta} {l l' : Filter ℕ} {A : ℕ → StageA C}
    (h : ValidSeq β l A) (hl : l' ≤ l) : ValidSeq β l' A where
  large := h.large.mono_left hl
  valid := by
    obtain ⟨K, γ, ε, hK, hγ, hε, hv⟩ := h.valid
    exact ⟨K, γ, ε, hK, hγ, hε.mono_left hl, hv⟩

end StageA
end OAI.NumberTheory.BSD.RADCOM.C11

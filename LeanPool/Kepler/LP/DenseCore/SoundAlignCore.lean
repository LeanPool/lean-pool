/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.DenseCore.SoundCache

/-!
# Sound Align Core

Kepler/LP/DenseCore/SoundAlignCore.lean

  Direct `mSatRX` -> `PNTree8.StepBound` alignment (post-M3b bypass of
  `Tables/LitRowsP3..P7`, `Model/Families`, `Model/SemKit`, `Farkas/TermBound`,
  and `SoundAlignA..F`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.DenseCore.AlignCore

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point (lpConst1)
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal)
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound

/-! ## §1 Precision dispatch & direct `mSatRX` / `PNTree8.StepBound` bridge -/

/-- Sign and precision-dependent magnitudes of a row's right-hand side. -/
inductive RhsMode where
  | zero : RhsMode
  | pos  : Nat → Nat → Nat → Nat → Nat → RhsMode
  | neg  : Nat → Nat → Nat → Nat → Nat → RhsMode

/-- Signed right-hand side at the selected precision. -/
@[inline] noncomputable def RhsMode.intRhs (p : Nat) : RhsMode → Int
  | .zero => 0
  | .pos v3 v4 v5 v6 v7 => (selP p v3 v4 v5 v6 v7 : Int)
  | .neg v3 v4 v5 v6 v7 => -(selP p v3 v4 v5 v6 v7 : Int)

/-- Add a positive row right-hand side to the positive accumulator. -/
@[inline] noncomputable def RhsMode.nextGp (p mult gp : Nat) : RhsMode → Nat
  | .pos v3 v4 v5 v6 v7 => Nat.add gp (Nat.mul mult (selP p v3 v4 v5 v6 v7))
  | _ => gp

/-- Add the magnitude of a negative row right-hand side to the negative accumulator. -/
@[inline] noncomputable def RhsMode.nextGn (p mult gn : Nat) : RhsMode → Nat
  | .neg v3 v4 v5 v6 v7 => Nat.add gn (Nat.mul mult (selP p v3 v4 v5 v6 v7))
  | _ => gn

theorem rhsMode_diff (p mult gp gn : Nat) (rm : RhsMode) :
    ((rm.nextGp p mult gp : ℝ) - (rm.nextGn p mult gn : ℝ)) - ((gp : ℝ) - (gn : ℝ)) =
      (mult : ℝ) * (rm.intRhs p : ℝ) := by
  cases rm with
  | zero => simp [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs]
  | pos _ _ _ _ _ =>
    simp only [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs,
      nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
    ring
  | neg _ _ _ _ _ =>
    simp only [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs,
      nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring

/-- Apply the recorded sign to an unsigned coefficient. -/
@[inline] def signedInt (isPos : Bool) (c : Nat) : Int :=
  if isPos then (c : Int) else -(c : Int)

/-- Variable, coefficient sign, and five precision choices for one row term. -/
structure AlignTermSpec (V : Type) where
  /-- Variable selected by this term. -/
  var : V
  /-- True for a nonnegative coefficient. -/
  isPos : Bool
  /-- Unsigned coefficient at decimal precision 3. -/
  c3 : Nat
  /-- Unsigned coefficient at decimal precision 4. -/
  c4 : Nat
  /-- Unsigned coefficient at decimal precision 5. -/
  c5 : Nat
  /-- Unsigned coefficient at decimal precision 6. -/
  c6 : Nat
  /-- Unsigned coefficient at decimal precision 7. -/
  c7 : Nat

/-- Accumulate the signed integer coefficients of a row into the dense tree. -/
noncomputable def applySpec {V : Type} (idOf : V → Nat) (p mult : Nat) (t : PNTree8) :
    List (AlignTermSpec V) → PNTree8
  | [] => t
  | a :: rest =>
    let d := Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7)
    let t1 := if a.isPos then PNTree8.addP (idOf a.var) d t
              else PNTree8.addN (idOf a.var) d t
    applySpec idOf p mult t1 rest

/-- Evaluate the scaled signed terms against a real variable assignment. -/
noncomputable def specSum {V : Type} (P : LpVarX → ℝ) (varOf : V → LpVarX) (p mult : Nat) :
    List (AlignTermSpec V) → ℝ
  | [] => 0
  | a :: rest =>
    let term : ℝ := ((Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : Nat) : ℝ) * P (varOf a.var)
    (if a.isPos then term else -term) + specSum P varOf p mult rest

theorem stepBoundAcc_applySpec
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ}
    {V : Type} (idOf : V → Nat) (varOf : V → LpVarX)
    (p mult : Nat) (t0 : PNTree8) (spec : List (AlignTermSpec V))
    (hids : ∀ a ∈ spec, idOf a.var < nVars ∧ val (idOf a.var) = P (varOf a.var)) :
    ∀ {t_in : PNTree8} {acc : ℝ} {gp gn gp' gn' : Nat},
      PNTree8.StepBoundAcc nVars val t0 t_in (specSum P varOf p mult spec + acc) p gp gn gp' gn' →
      PNTree8.StepBoundAcc nVars val t0 (applySpec idOf p mult t_in spec) acc p gp gn gp' gn' := by
  induction spec with
  | nil =>
    intro t_in acc gp gn gp' gn' hcont
    simpa only [applySpec, specSum, zero_add] using hcont
  | cons a rest ih =>
    intro t_in acc gp gn gp' gn' hcont
    have ha := hids a (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, idOf b.var < nVars ∧ val (idOf b.var) = P (varOf b.var) :=
      fun b hb => hids b (List.mem_cons_of_mem _ hb)
    dsimp only [applySpec]
    cases hpos : a.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih hrest
      refine PNTree8.peel_addN ha.1 ?_
      rw [ha.2]
      simpa only [specSum, hpos, Bool.false_eq_true, ↓reduceIte, add_assoc] using hcont
    · simp only [↓reduceIte]
      apply ih hrest
      refine PNTree8.peel_addP ha.1 ?_
      rw [ha.2]
      simpa only [specSum, hpos, ↓reduceIte, add_assoc] using hcont

private theorem specSum_le_rhs_of_forall2 {V : Type} (P : LpVarX → ℝ) (hP : NonnegX P)
    (varOf : V → LpVarX) (p mult : Nat)
    (spec : List (AlignTermSpec V)) (lc : List (LpVarX × ℝ))
    (hlc : List.Forall₂ (fun a t =>
      varOf a.var = t.1 ∧
      (signedInt a.isPos (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : ℝ) ≤ (10 : ℝ) ^ p * t.2)
      spec lc) :
    (10 : ℝ) ^ p * specSum P varOf p mult spec ≤
      (mult : ℝ) * (10 : ℝ) ^ (2 * p) * lsumR (lc.map (fun t => t.2 * P t.1)) := by
  induction hlc with
  | nil => simp [specSum, lsumR]
  | @cons a t rest rest' ha _ ih =>
    simp only [specSum, List.map_cons, lsumR, mul_add]
    have hstep : (10 : ℝ) ^ p *
        (if a.isPos then ((Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : Nat) : ℝ) * P (varOf
          a.var)
         else -(((Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : Nat) : ℝ) * P (varOf a.var)))
        ≤ (mult : ℝ) * (10 : ℝ) ^ (2 * p) * (t.2 * P t.1) := by
      have hnonneg : (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * P t.1 := by
        have := hP t.1; positivity
      have hmul := mul_le_mul_of_nonneg_left ha.2 hnonneg
      have hp2 : (10 : ℝ) ^ (2 * p) = (10 : ℝ) ^ p * (10 : ℝ) ^ p := by
        rw [two_mul, pow_add]
      cases hpos : a.isPos <;>
        simp only [signedInt, hpos, Bool.false_eq_true, ↓reduceIte, nat_mul_eq, Nat.cast_mul,
          Int.cast_neg, Int.cast_natCast] at hmul ⊢ <;>
        rw [ha.1, hp2] <;> linarith
    linarith

/-- Verify variable alignment and outward coefficient and right-hand-side bounds. -/
def RowAlignOk {V : Type} (varOf : GraphData → Nat → V → LpVarX)
    (fam : FamX) (spec : List (AlignTermSpec V)) (rm : RhsMode) : Prop :=
  ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
    let m := modelOfReal g fam i
    List.Forall₂ (fun a t =>
      varOf g i a.var = t.1 ∧
      (signedInt a.isPos (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : ℝ) ≤ (10 : ℝ) ^ p * t.2)
      spec m.lc ∧
    (10 : ℝ) ^ (2 * p) * m.rhs ≤ (rm.intRhs p : ℝ)

theorem stepBound_applySpec_of_mSatRX
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ} (hP : NonnegX P)
    {V : Type} (idOf : V → Nat) (varOf : GraphData → Nat → V → LpVarX)
    {g : GraphData} {i : Nat} {fam : FamX}
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (mult : Nat) (t : PNTree8) (gp gn : Nat)
    {spec : List (AlignTermSpec V)} {rm : RhsMode}
    (hids : ∀ a ∈ spec, idOf a.var < nVars ∧ val (idOf a.var) = P (varOf g i a.var))
    (hok : RowAlignOk varOf fam spec rm)
    (hsat : mSatRX P (modelOfReal g fam i)) :
    PNTree8.StepBound nVars val t (applySpec idOf p mult t spec)
      p gp gn (rm.nextGp p mult gp) (rm.nextGn p mult gn) := by
  obtain ⟨hlc, hrhs⟩ := hok p hp.1 hp.2 g i
  refine PNTree8.stepBound_start ?_
  refine stepBoundAcc_applySpec idOf (varOf g i) p mult t spec hids ?_
  refine PNTree8.stepBound_finish ?_
  rw [add_zero, rhsMode_diff]
  have h1 := specSum_le_rhs_of_forall2 P hP (varOf g i) p mult spec _ hlc
  have h2 : (mult : ℝ) * (10 : ℝ) ^ (2 * p) * lsumR ((modelOfReal g fam i).lc.map (fun t => t.2 * P
    t.1))
      ≤ (mult : ℝ) * (10 : ℝ) ^ (2 * p) * (modelOfReal g fam i).rhs :=
    mul_le_mul_of_nonneg_left hsat (by positivity)
  have h3 : (mult : ℝ) * (10 : ℝ) ^ (2 * p) * (modelOfReal g fam i).rhs ≤ (mult : ℝ) * (rm.intRhs p
    : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg mult)
    linarith
  linarith

/-! ## §2 Variable tables & cache-table alignment wrappers -/

/-- Variables addressable from an indexed dart in a triangular face. -/
inductive Dk3Var where
  | y1 | y2 | y3 | y4 | y5 | y6 | y4prv
  | az1 | az2 | az3 | rh1 | rh2 | rh3
  | sol | tau
  | oppNextY2 | oppNextY6 | oppNextAz
  | yapexY5 | yapexY6

/-- Look up a cached variable index for the triangular dart. -/
@[inline] def dk3Id (d3 : DenseD3Info) : Dk3Var → Nat
  | .y1 => d3.y1Id | .y2 => d3.y2Id | .y3 => d3.y3Id
  | .y4 => d3.y4Id | .y5 => d3.y5Id | .y6 => d3.y6Id | .y4prv => d3.y6Id
  | .az1 => d3.az1Id | .az2 => d3.az2Id | .az3 => d3.az3Id
  | .rh1 => d3.rh1Id | .rh2 => d3.rh2Id | .rh3 => d3.rh3Id
  | .sol => d3.solId | .tau => d3.tauId
  | .oppNextY2 => d3.oppNextY2Id | .oppNextY6 => d3.oppNextY6Id | .oppNextAz => d3.oppNextAzId
  | .yapexY5 => d3.yapexY5Id | .yapexY6 => d3.yapexY6Id

/-- Interpret a triangular dart variable in the geometric LP model. -/
@[inline] def dk3Var (g : GraphData) (i : Nat) : Dk3Var → LpVarX
  | .y1 => .inl (.y1 (dk g 3 i)) | .y2 => .inl (.y2 (dk g 3 i)) | .y3 => .inl (.y3 (dk g 3 i))
  | .y4 => .inl (.y4 (dk g 3 i)) | .y5 => .inl (.y5 (dk g 3 i)) | .y6 => .inl (.y6 (dk g 3 i))
  | .y4prv => .inl (.y4 (g.prevDart (dk g 3 i)))
  | .az1 => .inl (.azim (dk g 3 i)) | .az2 => .azim2 (dk g 3 i) | .az3 => .azim3 (dk g 3 i)
  | .rh1 => .inl (.rhazim (dk g 3 i)) | .rh2 => .rhazim2 (dk g 3 i) | .rh3 => .rhazim3 (dk g 3 i)
  | .sol => .inl (.sol (g.faceOf (dk g 3 i))) | .tau => .inl (.tau (g.faceOf (dk g 3 i)))
  | .oppNextY2 => .inl (.y2 (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .oppNextY6 => .inl (.y6 (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .oppNextAz => .inl (.azim (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .yapexY5 => .inl (.y5 (g.prevDart (GraphData.oppDart (g.nextDart (dk g 3 i)))))
  | .yapexY6 => .inl (.y6 (g.prevDart (GraphData.oppDart (g.nextDart (dk g 3 i)))))

theorem dk3Var_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD3) (v : Dk3Var) :
    let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
    dk3Id d3 v < dgc.nVars ∧ denseVal st dgc (dk3Id d3 v) = st.ctx.P (dk3Var st.ctx.gdata i v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y4_lt,
    h_y5_lt, h_y6_lt, h_az1_lt, h_az2_lt, h_az3_lt, h_rh1_lt, h_rh2_lt, h_rh3_lt, h_sol_lt,
    h_tau_lt, h_onY2_lt, h_onY6_lt, h_onAz_lt, h_yaY5_lt, h_yaY6_lt, h_y1, h_y2, h_y3, h_y4, h_y5,
    h_y6, h_y4prv, h_az1, h_az2, h_az3, h_rh1, h_rh2, h_rh3, h_sol, h_tau, h_onY2, h_onY6, h_onAz,
    h_yaY5, h_yaY6, _, _⟩ := hcv.dk3_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dk3 {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {grd : Bool} {spec : List (AlignTermSpec Dk3Var)} {rm : RhsMode}
    (hok : RowAlignOk dk3Var fam spec rm)
    (hstep : (if Nat.blt i dgc.nD3 then
        let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
        if grd then some (applySpec (dk3Id d3) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult
          gn)
        else none else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD3
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (dk3Id _) dk3Var p hp mult t gp gn
        (fun a _ => dk3Var_spec hcv hi a.var) hok (hreal hi hgrd)
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-- Variables addressable from an indexed dart in a quadrilateral face. -/
inductive Dk4Var where
  | y1 | y2 | y3 | y5 | y6 | y5Prev | y6Prev | y5Next | y6Next | az | tau

/-- Look up a cached variable index for the quadrilateral dart. -/
@[inline] def dk4Id (d4 : DenseD4Info) : Dk4Var → Nat
  | .y1 => d4.y1Id | .y2 => d4.y2Id | .y3 => d4.y3Id | .y5 => d4.y5Id | .y6 => d4.y6Id
  | .y5Prev => d4.y5PrevId | .y6Prev => d4.y6PrevId | .y5Next => d4.y5NextId | .y6Next =>
    d4.y6NextId
  | .az => d4.azId | .tau => d4.tauId

/-- Interpret a quadrilateral dart variable in the geometric LP model. -/
@[inline] def dk4Var (g : GraphData) (i : Nat) : Dk4Var → LpVarX
  | .y1 => .inl (.y1 (dk g 4 i)) | .y2 => .inl (.y2 (dk g 4 i)) | .y3 => .inl (.y3 (dk g 4 i))
  | .y5 => .inl (.y5 (dk g 4 i)) | .y6 => .inl (.y6 (dk g 4 i))
  | .y5Prev => .inl (.y5 (g.prevDart (dk g 4 i))) | .y6Prev => .inl (.y6 (g.prevDart (dk g 4 i)))
  | .y5Next => .inl (.y5 (g.nextDart (dk g 4 i))) | .y6Next => .inl (.y6 (g.nextDart (dk g 4 i)))
  | .az => .inl (.azim (dk g 4 i)) | .tau => .inl (.tau (g.faceOf (dk g 4 i)))

theorem dk4Var_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD4) (v : Dk4Var) :
    let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
    dk4Id d4 v < dgc.nVars ∧ denseVal st dgc (dk4Id d4 v) = st.ctx.P (dk4Var st.ctx.gdata i v) := by
  obtain ⟨_, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y5_lt, h_y6_lt, h_y5p_lt, h_y6p_lt, h_y5n_lt,
    h_y6n_lt, h_az_lt, h_tau_lt, h_y1, h_y2, h_y3, h_y5, h_y6, h_y5p, h_y6p, h_y5n, h_y6n, h_az,
    h_tau, _, _, _, _, _, _⟩ := hcv.dk4_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dk4 {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {grd : Bool} {spec : List (AlignTermSpec Dk4Var)} {rm : RhsMode}
    (hok : RowAlignOk dk4Var fam spec rm)
    (hstep : (if Nat.blt i dgc.nD4 then
        let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
        if grd then some (applySpec (dk4Id d4) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult
          gn)
        else none else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD4
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (dk4Id _) dk4Var p hp mult t gp gn
        (fun a _ => dk4Var_spec hcv hi a.var) hok (hreal hi hgrd)
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-- Length and angle variables addressable from a dart. -/
inductive DartVar where | y1 | y2 | y3 | y5 | y6 | az | rh

/-- Look up a cached variable index for the dart. -/
@[inline] def dartId (di : DenseDartInfo) : DartVar → Nat
  | .y1 => di.y1Id | .y2 => di.y2Id | .y3 => di.y3Id | .y5 => di.y5Id | .y6 => di.y6Id
  | .az => di.azId | .rh => di.rhId

/-- Interpret a dart variable in the geometric LP model. -/
@[inline] def dartVar (g : GraphData) (i : Nat) : DartVar → LpVarX
  | .y1 => .inl (.y1 (dr g i)) | .y2 => .inl (.y2 (dr g i)) | .y3 => .inl (.y3 (dr g i))
  | .y5 => .inl (.y5 (dr g i)) | .y6 => .inl (.y6 (dr g i))
  | .az => .inl (.azim (dr g i)) | .rh => .inl (.rhazim (dr g i))

theorem dartVar_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD) (v : DartVar) :
    let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
    dartId di v < dgc.nVars ∧ denseVal st dgc (dartId di v) = st.ctx.P (dartVar st.ctx.gdata i v) :=
      by
  obtain ⟨_, _, _, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y5_lt, h_y6_lt, h_az_lt, h_rh_lt, h_y1, h_y2,
    h_y3, h_y5, h_y6, h_az, h_rh, _, _, _, _⟩ := hcv.dartInfo_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dart {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {grd : Bool} {spec : List (AlignTermSpec DartVar)} {rm : RhsMode}
    (hok : RowAlignOk dartVar fam spec rm)
    (hstep : (if Nat.blt i dgc.nD then
        let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
        if grd then some (applySpec (dartId di) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult
          gn)
        else none else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (dartId _) dartVar p hp mult t gp gn
        (fun a _ => dartVar_spec hcv hi a.var) hok (hreal hi hgrd)
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_dart_unguarded {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {spec : List (AlignTermSpec DartVar)} {rm : RhsMode}
    (hok : RowAlignOk dartVar fam spec rm)
    (hstep : (if Nat.blt i dgc.nD then
        let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
        some (applySpec (dartId di) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD), mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' :=
  align_dart hcv p hp i mult t gp gn t' gp' gn' (grd := true) hok
    (by simpa only [↓reduceIte] using hstep) (fun hi _ => hreal hi)

/-- Radial length, scale, and weight variables addressable from a node. -/
inductive NodeVar where | yn | ln | rho
/-- Look up a cached variable index for the node. -/
@[inline] def nodeId (ni : DenseNodeInfo) : NodeVar → Nat
  | .yn => ni.ynId
  | .ln => ni.lnId
  | .rho => ni.rhoId
/-- Interpret a node variable in the geometric LP model. -/
@[inline] def nodeVar (g : GraphData) (i : Nat) : NodeVar → LpVarX
  | .yn => .inl (.yn (el g i)) | .ln => .inl (.ln (el g i)) | .rho => .inl (.rho (el g i))

theorem nodeVar_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nE) (v : NodeVar) :
    let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
    nodeId ni v < dgc.nVars ∧ denseVal st dgc (nodeId ni v) = st.ctx.P (nodeVar st.ctx.gdata i v) :=
      by
  obtain ⟨_, h_yn_lt, h_ln_lt, h_rho_lt, h_yn, h_ln, h_rho, _, _, _, _⟩ := hcv.nodeInfo_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_node {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {spec : List (AlignTermSpec NodeVar)} {rm : RhsMode}
    (hok : RowAlignOk nodeVar fam spec rm)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        some (applySpec (nodeId ni) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl⟩ := hstep
    exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (nodeId _) nodeVar p hp mult t gp gn
      (fun a _ => nodeVar_spec hcv hi a.var) hok (hreal hi)
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-- Variables addressable from an indexed dart in a pentagonal face. -/
inductive Dk5Var where | tau
/-- Look up a cached variable index for the pentagonal dart. -/
@[inline] def dk5Id (d5 : DenseD5Info) : Dk5Var → Nat | .tau => d5.tauId
/-- Interpret a pentagonal dart variable in the geometric LP model. -/
@[inline] def dk5Var (g : GraphData) (i : Nat) : Dk5Var → LpVarX | .tau => .inl (.tau (g.faceOf (dk
  g 5 i)))

theorem align_dk5_tau {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {grd : Bool} {spec : List (AlignTermSpec Dk5Var)} {rm : RhsMode}
    (hok : RowAlignOk dk5Var fam spec rm)
    (hstep : (if Nat.blt i dgc.nD5 then
        let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
        if grd then some (applySpec (dk5Id d5) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult
          gn)
        else none else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD5), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD5
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, h_tau, _⟩ := hcv.dk5_spec i hi
      exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (dk5Id _) dk5Var p hp mult t gp gn
        (fun a _ => by cases a.var; exact ⟨h_tau_lt, h_tau⟩) hok (hreal hi hgrd)
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-- Variables addressable from an indexed dart in a hexagonal face. -/
inductive Dk6Var where | tau
/-- Look up a cached variable index for the hexagonal dart. -/
@[inline] def dk6Id (d6 : DenseD6Info) : Dk6Var → Nat | .tau => d6.tauId
/-- Interpret a hexagonal dart variable in the geometric LP model. -/
@[inline] def dk6Var (g : GraphData) (i : Nat) : Dk6Var → LpVarX | .tau => .inl (.tau (g.faceOf (dk
  g 6 i)))

theorem align_dk6_tau {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    {fam : FamX} {grd : Bool} {spec : List (AlignTermSpec Dk6Var)} {rm : RhsMode}
    (hok : RowAlignOk dk6Var fam spec rm)
    (hstep : (if Nat.blt i dgc.nD6 then
        let d6 := dgc.dk6Tree.getD 3 i defaultD6Info
        if grd then some (applySpec (dk6Id d6) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult
          gn)
        else none else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD6), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD6
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, h_tau⟩ := hcv.dk6_spec i hi
      exact stepBound_applySpec_of_mSatRX st.ctx.nonnegP (dk6Id _) dk6Var p hp mult t gp gn
        (fun a _ => by cases a.var; exact ⟨h_tau_lt, h_tau⟩) hok (hreal hi hgrd)
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-! ## §3 Direct list-sum alignment (`azim_sum*`, `rhazim_sum*`, `sol_sum3_neg`, `tau_sum3..6_neg`)
-/

private theorem lsumR_map_eq_sum {α : Type} (l : List α) (f : α → ℝ) :
    lsumR (l.map f) = (l.map f).sum := by
  induction l with | nil => rfl | cons x xs ih => simp [lsumR, ih]

private theorem list_map_neg_sum {α : Type} (l : List α) (f : α → ℝ) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem align_azim_sum {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let next := addPList ni.azimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t
        some (next, Nat.add gp (Nat.mul mult (selP p 6283186 628318531 62831853072
          6283185307180 628318530717959)), gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .azim_sum) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, _, _, _, _, h_az_lt, _, h_az_sum, _⟩ := hcv.nodeInfo_spec i hi
    have hs := hreal hi; simp only [mSatRX, modelOfReal, List.map_map, Function.comp_def, one_mul,
      lsumR_map_eq_sum] at hs
    refine PNTree8.stepBound_start (PNTree8.peel_addPList h_az_lt ?_)
    rw [h_az_sum]; refine PNTree8.stepBound_finish ?_
    have hrhs : (10 : ℝ) ^ p * (selP p 1000 10000 100000 1000000 10000000 : ℝ) * (2 * Real.pi)
        ≤ (selP p 6283186 628318531 62831853072 6283185307180 628318530717959 : ℝ) := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      have hpi := pi_bounds_d20.2; unfold piHiQ at hpi; norm_num at hpi
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * ((10 : ℝ) ^ p * (selP p
      1000 10000 100000 1000000 10000000 : ℝ)) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg mult)
    rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_azim_sum_neg {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let next := addNList ni.azimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t
        some (next, gp, Nat.add gn (Nat.mul mult (selP p 6283185 628318530 62831853071
          6283185307179 628318530717958)))
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .azim_sum_neg)
      i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, _, _, _, _, h_az_lt, _, h_az_sum, _⟩ := hcv.nodeInfo_spec i hi
    have hs := hreal hi; simp only [mSatRX, modelOfReal, List.map_map, Function.comp_def,
      neg_one_mul, lsumR_map_eq_sum, list_map_neg_sum] at hs
    refine PNTree8.stepBound_start (PNTree8.peel_addNList h_az_lt ?_)
    rw [h_az_sum]; refine PNTree8.stepBound_finish ?_
    have hrhs : (selP p 6283185 628318530 62831853071 6283185307179 628318530717958 : ℝ)
        ≤ (10 : ℝ) ^ p * (selP p 1000 10000 100000 1000000 10000000 : ℝ) * (2 * Real.pi) := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      have hpi := pi_bounds_d20.1; unfold piLoQ at hpi; norm_num at hpi
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * ((10 : ℝ) ^ p * (selP p
      1000 10000 100000 1000000 10000000 : ℝ)) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg mult)
    rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_rhazim_sum {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let t1 := PNTree8.addN ni.rhoId (Nat.mul mult (selP p 6284 62832 628319 6283186 62831854)) t
        let next :=
          addPList ni.rhazimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t1
        some (next, gp, gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .rhazim_sum) i))
      :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, h_rho_lt, _, _, h_rho, _, h_rh_lt, _, h_rh_sum⟩ := hcv.nodeInfo_spec i hi
    have hs := hreal hi; simp only [mSatRX, modelOfReal, List.map_cons, lsumR, List.map_map,
      Function.comp_def, one_mul, lsumR_map_eq_sum] at hs
    refine PNTree8.stepBound_start (PNTree8.peel_addPList h_rh_lt ?_)
    rw [h_rh_sum]; refine PNTree8.peel_addN h_rho_lt ?_
    rw [h_rho]; refine PNTree8.stepBound_finish ?_
    have hc1 : (10 : ℝ) ^ p * (2 * Real.pi) ≤ (selP p 6284 62832 628319 6283186 62831854 : ℝ) := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      have hpi := pi_bounds_d20.2; unfold piHiQ at hpi; norm_num at hpi
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)
    have hc2 : (selP p 1000 10000 100000 1000000 10000000 : ℝ) = (10 : ℝ) ^ p := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num)
    simp only [nat_mul_eq, Nat.cast_mul, hc2]
    have hrhoNonnegative := st.ctx.nonnegP (.inl (.rho (el st.ctx.gdata i)))
    have hproduct :
        (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * st.ctx.P (.inl (.rho (el st.ctx.gdata i))) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hc1 hproduct
    have h2 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * (10 : ℝ) ^ p
      by positivity)
    rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_rhazim_sum_neg {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let t1 := PNTree8.addP ni.rhoId (Nat.mul mult (selP p 6283 62831 628318 6283185 62831853)) t
        let next :=
          addNList ni.rhazimIds (Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)) t1
        some (next, gp, gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .rhazim_sum_neg)
      i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, h_rho_lt, _, _, h_rho, _, h_rh_lt, _, h_rh_sum⟩ := hcv.nodeInfo_spec i hi
    have hs := hreal hi; simp only [mSatRX, modelOfReal, List.map_cons, lsumR, List.map_map,
      Function.comp_def, neg_one_mul, lsumR_map_eq_sum, list_map_neg_sum] at hs
    refine PNTree8.stepBound_start (PNTree8.peel_addNList h_rh_lt ?_)
    rw [h_rh_sum]; refine PNTree8.peel_addP h_rho_lt ?_
    rw [h_rho]; refine PNTree8.stepBound_finish ?_
    have hc1 : (selP p 6283 62831 628318 6283185 62831853 : ℝ) ≤ (10 : ℝ) ^ p * (2 * Real.pi) := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      have hpi := pi_bounds_d20.1; unfold piLoQ at hpi; norm_num at hpi
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)
    have hc2 : (selP p 1000 10000 100000 1000000 10000000 : ℝ) = (10 : ℝ) ^ p := by
      have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num)
    simp only [nat_mul_eq, Nat.cast_mul, hc2]
    have hrhoNonnegative := st.ctx.nonnegP (.inl (.rho (el st.ctx.gdata i)))
    have hproduct :
        (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * st.ctx.P (.inl (.rho (el st.ctx.gdata i))) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hc1 hproduct
    have h2 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * (10 : ℝ) ^ p
      by positivity)
    rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_sol_sum3_neg {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : (if Nat.blt i dgc.nF then
        let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
        if Nat.beq fi.flen 3 then
          let coefficient := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)
          let t1 := PNTree8.addP fi.solId coefficient t
          let next := addNList fi.azimIds coefficient t1
          some (next, gp, Nat.add gn (Nat.mul mult (selP p 3141592 314159265 31415926535
            3141592653589 314159265358979)))
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF), Nat.beq (dgc.faceInfoTree.getD 2 i defaultFaceInfo).flen 3 = true
      → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .sol_sum3_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nF
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    set fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
    by_cases hgrd : Nat.beq fi.flen 3 = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, h_sol_lt, _, h_sol, _, h_az_lt, _, h_az_sum, _⟩ := hcv.faceInfo_spec i hi
      have hs := hreal hi hgrd; simp only [mSatRX, modelOfReal, List.map_cons, lsumR, List.map_map,
        Function.comp_def, one_mul, neg_one_mul, lsumR_map_eq_sum, list_map_neg_sum] at hs
      refine PNTree8.stepBound_start (PNTree8.peel_addNList h_az_lt ?_)
      rw [h_az_sum]; refine PNTree8.peel_addP h_sol_lt ?_
      rw [h_sol]; refine PNTree8.stepBound_finish ?_
      have hc : (selP p 1000 10000 100000 1000000 10000000 : ℝ) = (10 : ℝ) ^ p := by
        have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num)
      have hrhs : (selP p 3141592 314159265 31415926535 3141592653589 314159265358979 : ℝ) ≤ (10 :
        ℝ) ^ p * (10 : ℝ) ^ p * Real.pi := by
        have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        have hpi := pi_bounds_d20.1; unfold piLoQ at hpi; norm_num at hpi
        rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hc]
      have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * (10 : ℝ) ^
        p by positivity)
      have h2 := mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg mult)
      rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_tau_sum_neg {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (fam : Fam) (k : Nat) (v3 v4 v5 v6 v7 : Nat)
    (hstep : (if Nat.blt i dgc.nF then
        let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
        if Nat.beq fi.flen k then
          let coefficient := Nat.mul mult (selP p 1000 10000 100000 1000000 10000000)
          let t1 := PNTree8.addP fi.tauId coefficient t
          let next := addNList fi.rhazimIds coefficient t1
          some (next, gp, Nat.add gn (Nat.mul mult (selP p v3 v4 v5 v6 v7)))
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF), Nat.beq (dgc.faceInfoTree.getD 2 i defaultFaceInfo).flen k = true
      → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl fam) i))
    (hmod : ∀ g i, modelOfReal g (.inl fam) i =
      { lc := (.inl (.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (.inl (.rhazim d), (-1 : ℝ)))
        rhs := -((k - 2 : Nat) * (Real.pi + sol0)) })
    (hrhs : ∀ p, 3 ≤ p → p ≤ 7 → (selP p v3 v4 v5 v6 v7 : ℝ) ≤ (10 : ℝ) ^ p * (10 : ℝ) ^ p * ((k - 2
      : Nat) * (Real.pi + sol0))) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nF
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    set fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
    by_cases hgrd : Nat.beq fi.flen k = true
    · rw [ite_eq_left hgrd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, _, h_tau, _, h_rh_lt, _, h_rh_sum⟩ := hcv.faceInfo_spec i hi
      have hs := hreal hi hgrd; rw [hmod] at hs
      simp only [mSatRX, List.map_cons, lsumR, List.map_map, Function.comp_def, one_mul,
        neg_one_mul, lsumR_map_eq_sum, list_map_neg_sum] at hs
      refine PNTree8.stepBound_start (PNTree8.peel_addNList h_rh_lt ?_)
      rw [h_rh_sum]; refine PNTree8.peel_addP h_tau_lt ?_
      rw [h_tau]; refine PNTree8.stepBound_finish ?_
      have hc : (selP p 1000 10000 100000 1000000 10000000 : ℝ) = (10 : ℝ) ^ p := by
        have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num)
      have hrb := hrhs p hp.1 hp.2
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hc]
      have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (mult : ℝ) * (10 : ℝ) ^ p * (10 : ℝ) ^
        p by positivity)
      have h2 := mul_le_mul_of_nonneg_left hrb (Nat.cast_nonneg mult)
      rw [add_zero]; ring_nf at h1 h2 ⊢; linarith
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-! ## §4 Compact tactics & 88 scalar `RowAlignOk` proofs -/

/-- Check a rational row's coefficient bounds at each supported precision. -/
macro "prove_rat_row_ok" : tactic => `(tactic| (
  intro p h3 h7 g i
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp5 with hp | hp | hp | hp | hp <;> subst hp <;>
    simp [modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, inv052M, lndefM,
      selP, signedInt, RhsMode.intRhs, dk3Var, dk4Var, dartVar, nodeVar, dk5Var, dk6Var] <;>
    norm_num))

/-- Check a row involving square root of eight using its certified rational bounds. -/
macro "prove_s8_row_ok" : tactic => `(tactic| (
  intro p h3 h7 g i
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  obtain ⟨h1, h2⟩ := sqrt8_bounds_d18; unfold s8LoQ at h1; unfold s8HiQ at h2; norm_num at h1 h2
  rcases hp5 with hp | hp | hp | hp | hp <;> subst hp <;>
    simp [modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      selP, signedInt, RhsMode.intRhs, dk3Var, dk4Var, dartVar, nodeVar, dk5Var, dk6Var] <;>
    (try norm_num) <;> (try linarith)))

theorem tau_sum3_neg_rhs : ∀ p, 3 ≤ p → p ≤ 7 →
    (selP p 3692878 369287825 36928782520 3692878252022 369287825202232 : ℝ) ≤ (10 : ℝ) ^ p * (10 :
      ℝ) ^ p * ((3 - 2 : Nat) * (Real.pi + sol0)) := by
  intro p h3 h7; have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hpi := pi_bounds_d20.1
  have hs0 := sol0_bounds_d18.1
  unfold piLoQ at hpi
  unfold sol0LoQ at hs0
  norm_num at hpi hs0
  rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)

theorem tau_sum4_neg_rhs : ∀ p, 3 ≤ p → p ≤ 7 →
    (selP p 7385756 738575650 73857565040 7385756504044 738575650404464 : ℝ) ≤ (10 : ℝ) ^ p * (10 :
      ℝ) ^ p * ((4 - 2 : Nat) * (Real.pi + sol0)) := by
  intro p h3 h7; have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hpi := pi_bounds_d20.1
  have hs0 := sol0_bounds_d18.1
  unfold piLoQ at hpi
  unfold sol0LoQ at hs0
  norm_num at hpi hs0
  rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)

theorem tau_sum5_neg_rhs : ∀ p, 3 ≤ p → p ≤ 7 →
    (selP p 11078634 1107863475 110786347560 11078634756066 1107863475606697 : ℝ) ≤ (10 : ℝ) ^ p *
      (10 : ℝ) ^ p * ((5 - 2 : Nat) * (Real.pi + sol0)) := by
  intro p h3 h7; have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hpi := pi_bounds_d20.1
  have hs0 := sol0_bounds_d18.1
  unfold piLoQ at hpi
  unfold sol0LoQ at hs0
  norm_num at hpi hs0
  rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)

theorem tau_sum6_neg_rhs : ∀ p, 3 ≤ p → p ≤ 7 →
    (selP p 14771513 1477151300 147715130080 14771513008089 1477151300808929 : ℝ) ≤ (10 : ℝ) ^ p *
      (10 : ℝ) ^ p * ((6 - 2 : Nat) * (Real.pi + sol0)) := by
  intro p h3 h7; have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hpi := pi_bounds_d20.1
  have hs0 := sol0_bounds_d18.1
  unfold piLoQ at hpi
  unfold sol0LoQ at hs0
  norm_num at hpi hs0
  rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP]; norm_num; linarith)

theorem rowOk_RHA : RowAlignOk dartVar (FamX.inl Fam.RHA) [ ⟨.az, true, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.rh, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] .zero := by
  prove_rat_row_ok
theorem rowOk_RHB : RowAlignOk dartVar (FamX.inl Fam.RHB) [ ⟨.rh, true, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.az, false, 1176, 11755, 117548, 1175480, 11754797⟩ ] .zero := by
  intro p h3 h7 g i; dsimp only [modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf]
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have h := lpConst1_bounds_d18.2; unfold spiHiQ at h; norm_num at h
  refine ⟨List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP, signedInt]; norm_num)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [selP, signedInt]; norm_num; linarith)
  · simp [RhsMode.intRhs]
theorem rowOk_RHBHI : RowAlignOk dartVar (FamX.RHBHI) [ ⟨.az, true, 1060, 10607, 106074, 1060742,
  10607429⟩, ⟨.rh, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] .zero := by
  intro p h3 h7 g i; dsimp only [modelOfReal]
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have h := lpRho218_bounds_d18.1; unfold r218LoQ at h; norm_num at h
  refine ⟨List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [selP, signedInt]; norm_num; linarith)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP, signedInt]; norm_num)
  · simp [RhsMode.intRhs]
theorem rowOk_RHBLO : RowAlignOk dartVar (FamX.RHBLO) [ ⟨.rh, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.az, false, 1061, 10608, 106075, 1060743, 10607430⟩ ] .zero := by
  intro p h3 h7 g i; dsimp only [modelOfReal]
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have h := lpRho218_bounds_d18.2; unfold r218HiQ at h; norm_num at h
  refine ⟨List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP, signedInt]; norm_num)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [selP, signedInt]; norm_num; linarith)
  · simp [RhsMode.intRhs]
theorem rowOk_crossdiag : RowAlignOk dk3Var (FamX.crossdiag) [ ⟨.az1, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.oppNextAz, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 400,
  4000, 40000, 400000, 4000000⟩, ⟨.oppNextY2, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y3,
  false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y5, false, 497, 4969, 49688, 496880, 4968800⟩,
  ⟨.oppNextY6, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y4prv, true, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 2249612 224961287 22496128752 2249612875253 224961287525380) := by
  prove_s8_row_ok
theorem rowOk_ineq0 : RowAlignOk dk3Var (FamX.ineq0) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 702, 7020, 70191, 701906, 7019060⟩, ⟨.y3, true, 136, 1365, 13651, 136514,
  1365140⟩, ⟨.y2, false, 210, 2093, 20924, 209239, 2092390⟩, ⟨.y4, false, 494, 4934, 49338, 493373,
  4933730⟩, ⟨.y6, true, 537, 5373, 53738, 537385, 5373850⟩, ⟨.y5, true, 18, 187, 1876, 18767,
  187672⟩ ] (.neg 2817756 281775613 28177561300 2817756130000 281775613000000) := by
  prove_rat_row_ok
theorem rowOk_ineq1 : RowAlignOk dk3Var (FamX.ineq1) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 251, 2506, 25051, 250506, 2505060⟩, ⟨.y3, true, 145, 1451, 14511, 145114,
  1451140⟩, ⟨.y2, false, 55, 550, 5494, 54938, 549376⟩, ⟨.y4, false, 39, 385, 3845, 38445, 384445⟩,
  ⟨.y6, true, 527, 5275, 52750, 527500, 5275000⟩, ⟨.y5, true, 118, 1188, 11881, 118819, 1188190⟩ ]
  (.neg 106467 10646719 1064671950 106467195000 10646719500000) := by prove_rat_row_ok
theorem rowOk_ineq10 : RowAlignOk dk3Var (FamX.ineq10) [ ⟨.az2, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 436, 4366, 43664, 436647, 4366470⟩, ⟨.y3, true, 32, 322, 3225, 32258,
  322580⟩, ⟨.y2, false, 290, 2897, 28963, 289629, 2896290⟩, ⟨.y4, true, 397, 3970, 39705, 397053,
  3970530⟩, ⟨.y6, false, 22, 211, 2103, 21029, 210289⟩, ⟨.y5, false, 684, 6834, 68335, 683341,
  6833410⟩ ] (.pos 1053007 105300697 10530069700 1053006970000 105300697000000) := by
  prove_rat_row_ok
theorem rowOk_ineq100 : RowAlignOk dk3Var (FamX.ineq100) [ ⟨.az1, true, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y2, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y3, true, 221, 2213, 22130,
  221300, 2213000⟩, ⟨.y5, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y6, true, 221, 2213, 22130,
  221300, 2213000⟩, ⟨.y4, false, 913, 9130, 91300, 913000, 9130000⟩, ⟨.y1, false, 728, 7280, 72800,
  728000, 7280000⟩ ] (.neg 356960 35696000 3569600000 356960000000 35696000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq101 : RowAlignOk dk3Var (FamX.ineq101) [ ⟨.az1, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y2, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y3, false, 414, 4140,
  41400, 414000, 4140000⟩, ⟨.y5, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y6, false, 414, 4140,
  41400, 414000, 4140000⟩, ⟨.y4, true, 763, 7630, 76300, 763000, 7630000⟩, ⟨.y1, true, 315, 3150,
  31500, 315000, 3150000⟩ ] (.neg 2388240 238824000 23882400000 2388240000000 238824000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq102 : RowAlignOk dk3Var (FamX.ineq102) [ ⟨.tau, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y5, true, 265, 2650, 26500, 265000, 2650000⟩, ⟨.y6, true, 265, 2650, 26500,
  265000, 2650000⟩, ⟨.y4, true, 60, 600, 6000, 60000, 600000⟩, ⟨.y1, true, 160, 1600, 16000, 160000,
  1600000⟩, ⟨.y2, true, 115, 1150, 11500, 115000, 1150000⟩, ⟨.y3, true, 115, 1150, 11500, 115000,
  1150000⟩ ] (.pos 1891200 189120000 18912000000 1891200000000 189120000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq103 : RowAlignOk dk3Var (FamX.ineq103) [ ⟨.tau, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 103000 10300000 1030000000 103000000000 10300000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq104 : RowAlignOk dk4Var (FamX.ineq104) [ ⟨.az, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y2, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y3, false, 578, 5780,
  57800, 578000, 5780000⟩, ⟨.y5, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y6, false, 578, 5780,
  57800, 578000, 5780000⟩, ⟨.y1, true, 540, 5400, 54000, 540000, 5400000⟩ ] (.neg 5634000 563400000
  56340000000 5634000000000 563400000000000) := by prove_rat_row_ok
theorem rowOk_ineq105 : RowAlignOk dartVar (FamX.ineq105) [ ⟨.az, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y2, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y3, false, 458, 4580,
  45800, 458000, 4580000⟩, ⟨.y5, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y6, false, 458, 4580,
  45800, 458000, 4580000⟩, ⟨.y1, true, 342, 3420, 34200, 342000, 3420000⟩ ] (.neg 4890000 489000000
  48900000000 4890000000000 489000000000000) := by prove_rat_row_ok
theorem rowOk_ineq106 : RowAlignOk dartVar (FamX.inl Fam.ineq106) [ ⟨.az, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.y1, true, 315, 3150, 31500, 315000, 3150000⟩, ⟨.y2, false, 402,
  4020, 40200, 402000, 4020000⟩, ⟨.y3, false, 402, 4020, 40200, 402000, 4020000⟩, ⟨.y5, false, 402,
  4020, 40200, 402000, 4020000⟩, ⟨.y6, false, 402, 4020, 40200, 402000, 4020000⟩ ] (.neg 4215000
  421500000 42150000000 4215000000000 421500000000000) := by prove_rat_row_ok
theorem rowOk_ineq107 : RowAlignOk dk3Var (FamX.inl Fam.ineq107) [ ⟨.rh1, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.y1, true, 600, 6000, 60000, 600000, 6000000⟩, ⟨.y4, true, 685, 6850,
  68500, 685000, 6850000⟩, ⟨.y2, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y3, false, 364, 3639,
  36390, 363900, 3639000⟩, ⟨.y5, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y6, false, 364, 3639,
  36390, 363900, 3639000⟩ ] (.neg 1572000 157200000 15720000000 1572000000000 157200000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq108 : RowAlignOk dk3Var (FamX.inl Fam.ineq108) [ ⟨.az1, true, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y1, false, 500, 5000, 50000, 500000, 5000000⟩, ⟨.y4, false, 773, 7730,
  77300, 773000, 7730000⟩, ⟨.y2, true, 152, 1520, 15200, 152000, 1520000⟩, ⟨.y3, true, 152, 1520,
  15200, 152000, 1520000⟩, ⟨.y5, true, 152, 1520, 15200, 152000, 1520000⟩, ⟨.y6, true, 152, 1520,
  15200, 152000, 1520000⟩ ] (.neg 99000 9900000 990000000 99000000000 9900000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq109 : RowAlignOk dk3Var (FamX.inl Fam.ineq109) [ ⟨.az1, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.y1, true, 235, 2350, 23500, 235000, 2350000⟩, ⟨.y4, true, 685, 6850,
  68500, 685000, 6850000⟩, ⟨.y2, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y3, false, 364, 3639,
  36390, 363900, 3639000⟩, ⟨.y5, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y6, false, 364, 3639,
  36390, 363900, 3639000⟩ ] (.neg 2302000 230200000 23020000000 2302000000000 230200000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq11 : RowAlignOk dk3Var (FamX.ineq11) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y3, true, 121, 1214, 12149, 121497,
  1214970⟩, ⟨.y2, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y4, false, 12, 117, 1169, 11687,
  116869⟩, ⟨.y6, true, 598, 5982, 59823, 598233, 5982330⟩, ⟨.y5, true, 18, 187, 1876, 18767, 187672⟩
  ] (.neg 634959 63495970 6349597080 634959708000 63495970800000) := by prove_rat_row_ok
theorem rowOk_ineq111 : RowAlignOk dk3Var (FamX.inl Fam.ineq111) [ ⟨.sol, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.y1, false, 380, 3800, 38000, 380000, 3800000⟩, ⟨.y2, false, 380,
  3800, 38000, 380000, 3800000⟩, ⟨.y3, false, 380, 3800, 38000, 380000, 3800000⟩, ⟨.y4, true, 196,
  1960, 19600, 196000, 1960000⟩, ⟨.y5, true, 196, 1960, 19600, 196000, 1960000⟩, ⟨.y6, true, 196,
  1960, 19600, 196000, 1960000⟩ ] (.neg 1655250 165525000 16552500000 1655250000000 165525000000000)
  := by prove_rat_row_ok
theorem rowOk_ineq112 : RowAlignOk dk3Var (FamX.inl Fam.ineq112) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.y1, true, 180, 1800, 18000, 180000, 1800000⟩, ⟨.y2, true, 180, 1800,
  18000, 180000, 1800000⟩, ⟨.y3, true, 180, 1800, 18000, 180000, 1800000⟩, ⟨.y4, true, 125, 1250,
  12500, 125000, 1250000⟩, ⟨.y5, true, 125, 1250, 12500, 125000, 1250000⟩, ⟨.y6, true, 125, 1250,
  12500, 125000, 1250000⟩ ] (.pos 1831000 183100000 18310000000 1831000000000 183100000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq113 : RowAlignOk dk3Var (FamX.inl Fam.ineq113) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.az1, true, 507, 5070, 50700, 507000, 5070000⟩ ] (.pos 724000
  72400000 7240000000 724000000000 72400000000000) := by prove_rat_row_ok
theorem rowOk_ineq114 : RowAlignOk dk3Var (FamX.inl Fam.ineq114) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.az1, true, 259, 2590, 25900, 259000, 2590000⟩ ] (.pos 320000
  32000000 3200000000 320000000000 32000000000000) := by prove_rat_row_ok
theorem rowOk_ineq115 : RowAlignOk dk3Var (FamX.inl Fam.ineq115) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.az1, false, 626, 6260, 62600, 626000, 6260000⟩ ] (.neg 770000
  77000000 7700000000 770000000000 77000000000000) := by prove_rat_row_ok
theorem rowOk_ineq117 : RowAlignOk dk3Var (FamX.ineq117) [ ⟨.az1, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 852000 85200000 8520000000 852000000000 85200000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq118 : RowAlignOk dk4Var (FamX.ineq118) [ ⟨.tau, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 467000 46700000 4670000000 467000000000 46700000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq119 : RowAlignOk dk4Var (FamX.inl Fam.ineq119) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.az, true, 453, 4530, 45300, 453000, 4530000⟩ ] (.pos 777000 77700000
  7770000000 777000000000 77700000000000) := by prove_rat_row_ok
theorem rowOk_ineq120 : RowAlignOk dk4Var (FamX.inl Fam.ineq120) [ ⟨.tau, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.az, false, 758, 7573, 75730, 757300, 7573000⟩ ] (.neg 1433000
  143300000 14330000000 1433000000000 143300000000000) := by prove_rat_row_ok
theorem rowOk_ineq13 : RowAlignOk dk3Var (FamX.ineq13) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 297, 2968, 29678, 296776, 2967760⟩, ⟨.y3, true, 208, 2089, 20893, 208935,
  2089350⟩, ⟨.y2, false, 197, 1964, 19632, 196313, 1963130⟩, ⟨.y4, false, 361, 3606, 36058, 360575,
  3605750⟩, ⟨.y6, true, 652, 6528, 65286, 652861, 6528610⟩, ⟨.y5, false, 219, 2181, 21807, 218063,
  2180630⟩ ] (.neg 1673635 167363575 16736357500 1673635750000 167363575000000) := by
  prove_rat_row_ok
theorem rowOk_ineq15 : RowAlignOk dk3Var (FamX.ineq15) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 265, 2641, 26410, 264094, 2640940⟩, ⟨.y3, true, 149, 1493, 14930, 149308,
  1493080⟩, ⟨.y2, false, 313, 3127, 31269, 312683, 3126830⟩, ⟨.y4, false, 283, 2828, 28280, 282792,
  2827920⟩, ⟨.y6, true, 581, 5815, 58155, 581552, 5815520⟩, ⟨.y5, true, 143, 1436, 14366, 143669,
  1436690⟩ ] (.neg 1107975 110797558 11079755800 1107975580000 110797558000000) := by
  prove_rat_row_ok
theorem rowOk_ineq16 : RowAlignOk dk3Var (FamX.ineq16) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 159, 1591, 15914, 159149, 1591490⟩, ⟨.y3, false, 199, 1985, 19850, 198496,
  1984960⟩, ⟨.y2, false, 200, 1994, 19931, 199306, 1993060⟩, ⟨.y4, true, 590, 5900, 59008, 590083,
  5900830⟩, ⟨.y6, false, 89, 889, 8882, 88812, 888111⟩, ⟨.y5, false, 89, 882, 8819, 88185, 881846⟩ ]
  (.neg 820230 82023052 8202305250 820230525000 82023052500000) := by prove_rat_row_ok
theorem rowOk_ineq17 : RowAlignOk dk3Var (FamX.ineq17) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 638, 6374, 63740, 637397, 6373970⟩, ⟨.y3, true, 120, 1200, 12000, 120003,
  1200030⟩, ⟨.y2, false, 101, 1009, 10082, 100814, 1008140⟩, ⟨.y4, false, 303, 3030, 30296, 302956,
  3029560⟩, ⟨.y6, true, 547, 5473, 54735, 547359, 5473590⟩, ⟨.y5, false, 158, 1578, 15775, 157745,
  1577450⟩ ] (.neg 2268305 226830560 22683056000 2268305600000 226830560000000) := by
  prove_rat_row_ok
theorem rowOk_ineq18 : RowAlignOk dk3Var (FamX.ineq18) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 269, 2689, 26884, 268837, 2688370⟩, ⟨.y3, true, 130, 1306, 13060, 130607,
  1306070⟩, ⟨.y2, false, 169, 1688, 16873, 168729, 1687290⟩, ⟨.y4, false, 84, 832, 8318, 83177,
  831764⟩, ⟨.y6, true, 580, 5801, 58015, 580152, 5801520⟩, ⟨.y5, true, 65, 656, 6566, 65661, 656612⟩
  ] (.neg 560744 56074414 5607441480 560744148000 56074414800000) := by prove_rat_row_ok
theorem rowOk_ineq21 : RowAlignOk dk3Var (FamX.ineq21) [ ⟨.az3, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 288, 2887, 28879, 288794, 2887940⟩, ⟨.y3, false, 293, 2929, 29283, 292829,
  2928290⟩, ⟨.y2, true, 36, 364, 3645, 36457, 364570⟩, ⟨.y4, true, 348, 3487, 34879, 348796,
  3487960⟩, ⟨.y6, false, 763, 7627, 76261, 762602, 7626020⟩, ⟨.y5, false, 113, 1127, 11268, 112679,
  1126790⟩ ] (.pos 279808 27980792 2798079200 279807920000 27980792000000) := by prove_rat_row_ok
theorem rowOk_ineq22 : RowAlignOk dk3Var (FamX.ineq22) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 402, 4016, 40155, 401543, 4015430⟩, ⟨.y3, true, 207, 2075, 20755, 207551,
  2075510⟩, ⟨.y2, false, 30, 295, 2943, 29423, 294227⟩, ⟨.y4, false, 495, 4950, 49496, 494954,
  4949540⟩, ⟨.y6, true, 605, 6054, 60545, 605453, 6054530⟩, ⟨.y5, false, 157, 1564, 15639, 156385,
  1563850⟩ ] (.neg 1856295 185629538 18562953800 1856295380000 185629538000000) := by
  prove_rat_row_ok
theorem rowOk_ineq23 : RowAlignOk dk3Var (FamX.ineq23) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 405, 4042, 40414, 404131, 4041310⟩, ⟨.y3, true, 212, 2121, 21211, 212119,
  2121190⟩, ⟨.y2, false, 41, 403, 4029, 40283, 402827⟩, ⟨.y4, false, 300, 2991, 29905, 299046,
  2990460⟩, ⟨.y6, true, 643, 6432, 64327, 643273, 6432730⟩, ⟨.y5, false, 267, 2662, 26612, 266118,
  2661180⟩ ] (.neg 1578020 157802006 15780200600 1578020060000 157802006000000) := by
  prove_rat_row_ok
theorem rowOk_ineq25 : RowAlignOk dk3Var (FamX.ineq25) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 298, 2979, 29783, 297823, 2978230⟩, ⟨.y3, true, 215, 2153, 21532, 215328,
  2153280⟩, ⟨.y2, false, 80, 793, 7925, 79244, 792439⟩, ⟨.y4, false, 423, 4227, 42268, 422674,
  4226740⟩, ⟨.y6, true, 647, 6474, 64741, 647416, 6474160⟩, ⟨.y5, false, 208, 2076, 20757, 207561,
  2075610⟩ ] (.neg 1551400 155140058 15514005800 1551400580000 155140058000000) := by
  prove_rat_row_ok
theorem rowOk_ineq27 : RowAlignOk dk3Var (FamX.ineq27) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 373, 3723, 37227, 372262, 3722620⟩, ⟨.y3, true, 214, 2148, 21484, 214849,
  2148490⟩, ⟨.y2, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 294, 2936, 29351, 293508,
  2935080⟩, ⟨.y6, true, 656, 6561, 65617, 656172, 6561720⟩, ⟨.y5, false, 268, 2672, 26716, 267157,
  2671570⟩ ] (.neg 1703369 170336916 17033691600 1703369160000 170336916000000) := by
  prove_rat_row_ok
theorem rowOk_ineq3 : RowAlignOk dk3Var (FamX.ineq3) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 444, 4440, 44395, 443946, 4439460⟩, ⟨.y3, false, 245, 2448, 24472, 244711,
  2447110⟩, ⟨.y2, true, 205, 2055, 20559, 205592, 2055920⟩, ⟨.y4, false, 740, 7392, 73913, 739126,
  7391260⟩, ⟨.y6, false, 128, 1272, 12720, 127198, 1271980⟩, ⟨.y5, true, 615, 6158, 61582, 615820,
  6158200⟩ ] (.neg 2930239 293023956 29302395600 2930239560000 293023956000000) := by
  prove_rat_row_ok
theorem rowOk_ineq31 : RowAlignOk dk3Var (FamX.ineq31) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 637, 6365, 63650, 636500, 6365000⟩, ⟨.y3, true, 198, 1980, 19800, 198000,
  1980000⟩, ⟨.y2, false, 352, 3520, 35200, 352000, 3520000⟩, ⟨.y4, false, 416, 4160, 41600, 416000,
  4160000⟩, ⟨.y6, true, 660, 6600, 66000, 660000, 6600000⟩, ⟨.y5, false, 71, 710, 7100, 71000,
  710000⟩ ] (.neg 2534320 253432000 25343200000 2534320000000 253432000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq32 : RowAlignOk dk3Var (FamX.ineq32) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 702, 7020, 70191, 701906, 7019060⟩, ⟨.y2, true, 136, 1365, 13651, 136514,
  1365140⟩, ⟨.y3, false, 210, 2093, 20924, 209239, 2092390⟩, ⟨.y4, false, 494, 4934, 49338, 493373,
  4933730⟩, ⟨.y5, true, 537, 5373, 53738, 537385, 5373850⟩, ⟨.y6, true, 18, 187, 1876, 18767,
  187672⟩ ] (.neg 2817756 281775613 28177561300 2817756130000 281775613000000) := by
  prove_rat_row_ok
theorem rowOk_ineq33 : RowAlignOk dk3Var (FamX.ineq33) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 251, 2506, 25051, 250506, 2505060⟩, ⟨.y2, true, 145, 1451, 14511, 145114,
  1451140⟩, ⟨.y3, false, 55, 550, 5494, 54938, 549376⟩, ⟨.y4, false, 39, 385, 3845, 38445, 384445⟩,
  ⟨.y5, true, 527, 5275, 52750, 527500, 5275000⟩, ⟨.y6, true, 118, 1188, 11881, 118819, 1188190⟩ ]
  (.neg 106467 10646719 1064671950 106467195000 10646719500000) := by prove_rat_row_ok
theorem rowOk_ineq35 : RowAlignOk dk3Var (FamX.ineq35) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 444, 4440, 44395, 443946, 4439460⟩, ⟨.y2, false, 245, 2448, 24472, 244711,
  2447110⟩, ⟨.y3, true, 205, 2055, 20559, 205592, 2055920⟩, ⟨.y4, false, 740, 7392, 73913, 739126,
  7391260⟩, ⟨.y5, false, 128, 1272, 12720, 127198, 1271980⟩, ⟨.y6, true, 615, 6158, 61582, 615820,
  6158200⟩ ] (.neg 2930239 293023956 29302395600 2930239560000 293023956000000) := by
  prove_rat_row_ok
theorem rowOk_ineq38 : RowAlignOk dk3Var (FamX.ineq38) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 637, 6362, 63612, 636113, 6361130⟩, ⟨.y2, true, 140, 1407, 14075, 140759,
  1407590⟩, ⟨.y3, false, 78, 772, 7718, 77174, 771734⟩, ⟨.y4, false, 1291, 12907, 129068, 1290680,
  12906800⟩, ⟨.y5, true, 591, 5913, 59132, 591328, 5913280⟩, ⟨.y6, false, 53, 522, 5218, 52178,
  521775⟩ ] (.neg 4667968 466796820 46679682024 4667968202400 466796820240000) := by
  prove_rat_row_ok
theorem rowOk_ineq40 : RowAlignOk dk3Var (FamX.ineq40) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 223, 2222, 22218, 222178, 2221780⟩, ⟨.y2, true, 132, 1326, 13262, 132628,
  1326280⟩, ⟨.y3, false, 220, 2193, 21929, 219284, 2192840⟩, ⟨.y4, true, 5, 56, 563, 5634, 56342⟩,
  ⟨.y5, true, 590, 5909, 59096, 590960, 5909600⟩, ⟨.y6, false, 78, 772, 7716, 77158, 771574⟩ ] (.neg
  704359 70435958 7043595805 704359580500 70435958050000) := by prove_rat_row_ok
theorem rowOk_ineq42 : RowAlignOk dk3Var (FamX.ineq42) [ ⟨.az3, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 436, 4366, 43664, 436647, 4366470⟩, ⟨.y2, true, 32, 322, 3225, 32258,
  322580⟩, ⟨.y3, false, 290, 2897, 28963, 289629, 2896290⟩, ⟨.y4, true, 397, 3970, 39705, 397053,
  3970530⟩, ⟨.y5, false, 22, 211, 2103, 21029, 210289⟩, ⟨.y6, false, 684, 6834, 68335, 683341,
  6833410⟩ ] (.pos 1053007 105300697 10530069700 1053006970000 105300697000000) := by
  prove_rat_row_ok
theorem rowOk_ineq43 : RowAlignOk dk3Var (FamX.ineq43) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y2, true, 121, 1214, 12149, 121497,
  1214970⟩, ⟨.y3, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y4, false, 12, 117, 1169, 11687,
  116869⟩, ⟨.y5, true, 598, 5982, 59823, 598233, 5982330⟩, ⟨.y6, true, 18, 187, 1876, 18767, 187672⟩
  ] (.neg 634959 63495970 6349597080 634959708000 63495970800000) := by prove_rat_row_ok
theorem rowOk_ineq45 : RowAlignOk dk3Var (FamX.ineq45) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 297, 2968, 29678, 296776, 2967760⟩, ⟨.y2, true, 208, 2089, 20893, 208935,
  2089350⟩, ⟨.y3, false, 197, 1964, 19632, 196313, 1963130⟩, ⟨.y4, false, 361, 3606, 36058, 360575,
  3605750⟩, ⟨.y5, true, 652, 6528, 65286, 652861, 6528610⟩, ⟨.y6, false, 219, 2181, 21807, 218063,
  2180630⟩ ] (.neg 1673635 167363575 16736357500 1673635750000 167363575000000) := by
  prove_rat_row_ok
theorem rowOk_ineq47 : RowAlignOk dk3Var (FamX.ineq47) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 265, 2641, 26410, 264094, 2640940⟩, ⟨.y2, true, 149, 1493, 14930, 149308,
  1493080⟩, ⟨.y3, false, 313, 3127, 31269, 312683, 3126830⟩, ⟨.y4, false, 283, 2828, 28280, 282792,
  2827920⟩, ⟨.y5, true, 581, 5815, 58155, 581552, 5815520⟩, ⟨.y6, true, 143, 1436, 14366, 143669,
  1436690⟩ ] (.neg 1107975 110797558 11079755800 1107975580000 110797558000000) := by
  prove_rat_row_ok
theorem rowOk_ineq48 : RowAlignOk dk3Var (FamX.ineq48) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 159, 1591, 15914, 159149, 1591490⟩, ⟨.y2, false, 199, 1985, 19850, 198496,
  1984960⟩, ⟨.y3, false, 200, 1994, 19931, 199306, 1993060⟩, ⟨.y4, true, 590, 5900, 59008, 590083,
  5900830⟩, ⟨.y5, false, 89, 889, 8882, 88812, 888111⟩, ⟨.y6, false, 89, 882, 8819, 88185, 881846⟩ ]
  (.neg 820230 82023052 8202305250 820230525000 82023052500000) := by prove_rat_row_ok
theorem rowOk_ineq49 : RowAlignOk dk3Var (FamX.ineq49) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 638, 6374, 63740, 637397, 6373970⟩, ⟨.y2, true, 120, 1200, 12000, 120003,
  1200030⟩, ⟨.y3, false, 101, 1009, 10082, 100814, 1008140⟩, ⟨.y4, false, 303, 3030, 30296, 302956,
  3029560⟩, ⟨.y5, true, 547, 5473, 54735, 547359, 5473590⟩, ⟨.y6, false, 158, 1578, 15775, 157745,
  1577450⟩ ] (.neg 2268305 226830560 22683056000 2268305600000 226830560000000) := by
  prove_rat_row_ok
theorem rowOk_ineq50 : RowAlignOk dk3Var (FamX.ineq50) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 269, 2689, 26884, 268837, 2688370⟩, ⟨.y2, true, 130, 1306, 13060, 130607,
  1306070⟩, ⟨.y3, false, 169, 1688, 16873, 168729, 1687290⟩, ⟨.y4, false, 84, 832, 8318, 83177,
  831764⟩, ⟨.y5, true, 580, 5801, 58015, 580152, 5801520⟩, ⟨.y6, true, 65, 656, 6566, 65661, 656612⟩
  ] (.neg 560744 56074414 5607441480 560744148000 56074414800000) := by prove_rat_row_ok
theorem rowOk_ineq53 : RowAlignOk dk3Var (FamX.ineq53) [ ⟨.az2, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 288, 2887, 28879, 288794, 2887940⟩, ⟨.y2, false, 293, 2929, 29283, 292829,
  2928290⟩, ⟨.y3, true, 36, 364, 3645, 36457, 364570⟩, ⟨.y4, true, 348, 3487, 34879, 348796,
  3487960⟩, ⟨.y5, false, 763, 7627, 76261, 762602, 7626020⟩, ⟨.y6, false, 113, 1127, 11268, 112679,
  1126790⟩ ] (.pos 279808 27980792 2798079200 279807920000 27980792000000) := by prove_rat_row_ok
theorem rowOk_ineq54 : RowAlignOk dk3Var (FamX.ineq54) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 402, 4016, 40155, 401543, 4015430⟩, ⟨.y2, true, 207, 2075, 20755, 207551,
  2075510⟩, ⟨.y3, false, 30, 295, 2943, 29423, 294227⟩, ⟨.y4, false, 495, 4950, 49496, 494954,
  4949540⟩, ⟨.y5, true, 605, 6054, 60545, 605453, 6054530⟩, ⟨.y6, false, 157, 1564, 15639, 156385,
  1563850⟩ ] (.neg 1856295 185629538 18562953800 1856295380000 185629538000000) := by
  prove_rat_row_ok
theorem rowOk_ineq55 : RowAlignOk dk3Var (FamX.ineq55) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 405, 4042, 40414, 404131, 4041310⟩, ⟨.y2, true, 212, 2121, 21211, 212119,
  2121190⟩, ⟨.y3, false, 41, 403, 4029, 40283, 402827⟩, ⟨.y4, false, 300, 2991, 29905, 299046,
  2990460⟩, ⟨.y5, true, 643, 6432, 64327, 643273, 6432730⟩, ⟨.y6, false, 267, 2662, 26612, 266118,
  2661180⟩ ] (.neg 1578020 157802006 15780200600 1578020060000 157802006000000) := by
  prove_rat_row_ok
theorem rowOk_ineq57 : RowAlignOk dk3Var (FamX.ineq57) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 298, 2979, 29783, 297823, 2978230⟩, ⟨.y2, true, 215, 2153, 21532, 215328,
  2153280⟩, ⟨.y3, false, 80, 793, 7925, 79244, 792439⟩, ⟨.y4, false, 423, 4227, 42268, 422674,
  4226740⟩, ⟨.y5, true, 647, 6474, 64741, 647416, 6474160⟩, ⟨.y6, false, 208, 2076, 20757, 207561,
  2075610⟩ ] (.neg 1551400 155140058 15514005800 1551400580000 155140058000000) := by
  prove_rat_row_ok
theorem rowOk_ineq6 : RowAlignOk dk3Var (FamX.ineq6) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 637, 6362, 63612, 636113, 6361130⟩, ⟨.y3, true, 140, 1407, 14075, 140759,
  1407590⟩, ⟨.y2, false, 78, 772, 7718, 77174, 771734⟩, ⟨.y4, false, 1291, 12907, 129068, 1290680,
  12906800⟩, ⟨.y6, true, 591, 5913, 59132, 591328, 5913280⟩, ⟨.y5, false, 53, 522, 5218, 52178,
  521775⟩ ] (.neg 4667968 466796820 46679682024 4667968202400 466796820240000) := by
  prove_rat_row_ok
theorem rowOk_ineq61 : RowAlignOk dk3Var (FamX.ineq61) [ ⟨.az1, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 363, 3626, 36252, 362519, 3625190⟩, ⟨.y2, true, 298, 2986, 29869, 298691,
  2986910⟩, ⟨.y3, true, 287, 2870, 28706, 287065, 2870650⟩, ⟨.y4, false, 921, 9208, 92079, 920785,
  9207850⟩, ⟨.y5, true, 190, 1909, 19091, 190917, 1909170⟩, ⟨.y6, true, 219, 2191, 21913, 219132,
  2191320⟩ ] (.pos 606299 60629891 6062989100 606298910000 60629891000000) := by prove_rat_row_ok
theorem rowOk_ineq63 : RowAlignOk dk3Var (FamX.ineq63) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 373, 3723, 37227, 372262, 3722620⟩, ⟨.y2, true, 214, 2148, 21484, 214849,
  2148490⟩, ⟨.y3, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 294, 2936, 29351, 293508,
  2935080⟩, ⟨.y5, true, 656, 6561, 65617, 656172, 6561720⟩, ⟨.y6, false, 268, 2672, 26716, 267157,
  2671570⟩ ] (.neg 1703369 170336916 17033691600 1703369160000 170336916000000) := by
  prove_rat_row_ok
theorem rowOk_ineq68 : RowAlignOk dk3Var (FamX.ineq68) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 185, 1855, 18554, 185545, 1855450⟩, ⟨.y2, true, 193, 1931, 19313, 193139,
  1931390⟩, ⟨.y3, true, 193, 1931, 19313, 193139, 1931390⟩, ⟨.y4, true, 170, 1701, 17014, 170148,
  1701480⟩, ⟨.y5, true, 131, 1319, 13195, 131950, 1319500⟩, ⟨.y6, true, 131, 1319, 13195, 131950,
  1319500⟩ ] (.pos 2010641 201064010 20106401000 2010640100000 201064010000000) := by
  prove_rat_row_ok
theorem rowOk_ineq69 : RowAlignOk dk3Var (FamX.ineq69) [ ⟨.az1, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 357, 3563, 35622, 356217, 3562170⟩, ⟨.y2, true, 229, 2294, 22946, 229466,
  2294660⟩, ⟨.y3, true, 229, 2294, 22946, 229466, 2294660⟩, ⟨.y4, false, 950, 9491, 94907, 949067,
  9490670⟩, ⟨.y5, true, 172, 1727, 17272, 172726, 1727260⟩, ⟨.y6, true, 172, 1727, 17272, 172726,
  1727260⟩ ] (.pos 212071 21207094 2120709400 212070940000 21207094000000) := by prove_rat_row_ok
theorem rowOk_ineq73 : RowAlignOk dk4Var (FamX.ineq73) [ ⟨.az, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y3, false, 295, 2950, 29500, 295000,
  2950000⟩, ⟨.y2, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y6, false, 268, 2680, 26800, 268000,
  2680000⟩, ⟨.y5, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 4381978 438197820 43819782079
  4381978207935 438197820793591) := by prove_s8_row_ok
theorem rowOk_ineq74 : RowAlignOk dk4Var (FamX.ineq74) [ ⟨.az, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y2, false, 295, 2950, 29500, 295000,
  2950000⟩, ⟨.y3, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y5, false, 268, 2680, 26800, 268000,
  2680000⟩, ⟨.y6, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 4381978 438197820 43819782079
  4381978207935 438197820793591) := by prove_s8_row_ok
theorem rowOk_ineq75 : RowAlignOk dk3Var (FamX.ineq75) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y3, false, 295, 2950, 29500, 295000,
  2950000⟩, ⟨.y2, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y4, true, 745, 7450, 74500, 745000,
  7450000⟩, ⟨.y6, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y5, false, 385, 3850, 38500, 385000,
  3850000⟩ ] (.neg 2274800 227480000 22748000000 2274800000000 227480000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq76 : RowAlignOk dk3Var (FamX.ineq76) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y2, false, 295, 2950, 29500, 295000,
  2950000⟩, ⟨.y3, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y4, true, 745, 7450, 74500, 745000,
  7450000⟩, ⟨.y5, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y6, false, 385, 3850, 38500, 385000,
  3850000⟩ ] (.neg 2274800 227480000 22748000000 2274800000000 227480000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq79 : RowAlignOk dk3Var (FamX.ineq79) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 163, 1631, 16310, 163100, 1631000⟩, ⟨.y2, true, 163, 1631, 16310, 163100,
  1631000⟩, ⟨.y3, true, 163, 1631, 16310, 163100, 1631000⟩, ⟨.y4, true, 212, 2127, 21270, 212700,
  2127000⟩, ⟨.y5, true, 212, 2127, 21270, 212700, 2127000⟩, ⟨.y6, true, 212, 2127, 21270, 212700,
  2127000⟩ ] (.pos 2255600 225560000 22556000000 2255600000000 225560000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq8 : RowAlignOk dk3Var (FamX.ineq8) [ ⟨.az3, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 223, 2222, 22218, 222178, 2221780⟩, ⟨.y3, true, 132, 1326, 13262, 132628,
  1326280⟩, ⟨.y2, false, 220, 2193, 21929, 219284, 2192840⟩, ⟨.y4, true, 5, 56, 563, 5634, 56342⟩,
  ⟨.y6, true, 590, 5909, 59096, 590960, 5909600⟩, ⟨.y5, false, 78, 772, 7716, 77158, 771574⟩ ] (.neg
  704359 70435958 7043595805 704359580500 70435958050000) := by prove_rat_row_ok
theorem rowOk_ineq80 : RowAlignOk dk3Var (FamX.ineq80) [ ⟨.az1, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 261, 2610, 26100, 261000, 2610000⟩, ⟨.y2, true, 203, 2030, 20300, 203000,
  2030000⟩, ⟨.y3, true, 203, 2030, 20300, 203000, 2030000⟩, ⟨.y4, false, 772, 7720, 77200, 772000,
  7720000⟩, ⟨.y5, true, 191, 1910, 19100, 191000, 1910000⟩, ⟨.y6, true, 191, 1910, 19100, 191000,
  1910000⟩ ] (.pos 742000 74200000 7420000000 742000000000 74200000000000) := by prove_rat_row_ok
theorem rowOk_ineq81 : RowAlignOk dk3Var (FamX.ineq81) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 235, 2357, 23570, 235700, 2357000⟩, ⟨.y2, false, 250, 2493, 24930, 249300,
  2493000⟩, ⟨.y3, false, 250, 2493, 24930, 249300, 2493000⟩, ⟨.y4, true, 682, 6820, 68200, 682000,
  6820000⟩, ⟨.y5, false, 304, 3035, 30350, 303500, 3035000⟩, ⟨.y6, false, 304, 3035, 30350, 303500,
  3035000⟩ ] (.neg 1605800 160580000 16058000000 1605800000000 160580000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq82 : RowAlignOk dk3Var (FamX.ineq82) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 400, 4000, 40000, 400000, 4000000⟩, ⟨.y2, false, 497, 4969, 49688, 496880,
  4968800⟩, ⟨.y3, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y5, false, 497, 4969, 49688, 496880,
  4968800⟩, ⟨.y6, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y4, true, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 2249612 224961287 22496128752 2249612875253 224961287525380) := by
  prove_s8_row_ok
theorem rowOk_ineq85 : RowAlignOk dk3Var (FamX.ineq85) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y5, true, 381, 3810, 38100, 381000, 3810000⟩, ⟨.y6, true, 381, 3810, 38100, 381000,
  3810000⟩, ⟨.y4, false, 73, 729, 7288, 72875, 728750⟩, ⟨.y1, true, 141, 1413, 14132, 141320,
  1413200⟩, ⟨.y2, true, 70, 706, 7066, 70660, 706600⟩, ⟨.y3, true, 70, 706, 7066, 70660, 706600⟩ ]
  (.pos 1763159 176315838 17631583733 1763158373285 176315837328413) := by prove_s8_row_ok
theorem rowOk_ineq86 : RowAlignOk dk3Var (FamX.ineq86) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y5, true, 53, 530, 5300, 53000, 530000⟩, ⟨.y6, true, 53, 530, 5300, 53000, 530000⟩,
  ⟨.y4, false, 73, 729, 7288, 72875, 728750⟩ ] (.neg 122121 12212162 1221216267 122121626715
  12212162671587) := by prove_s8_row_ok
theorem rowOk_ineq95 : RowAlignOk dk3Var (FamX.ineq95) [ ⟨.az1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 100, 1000, 10000, 100000, 1000000⟩, ⟨.y2, false, 424, 4240, 42400, 424000,
  4240000⟩, ⟨.y3, false, 424, 4240, 42400, 424000, 4240000⟩, ⟨.y4, true, 594, 5940, 59400, 594000,
  5940000⟩, ⟨.y5, false, 124, 1240, 12400, 124000, 1240000⟩, ⟨.y6, false, 124, 1240, 12400, 124000,
  1240000⟩ ] (.neg 2003460 200346000 20034600000 2003460000000 200346000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq96 : RowAlignOk dk3Var (FamX.ineq96) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩ ] (.neg 275900 27590000 2759000000 275900000000 27590000000000) := by prove_rat_row_ok
theorem rowOk_ineq98 : RowAlignOk dk3Var (FamX.ineq98) [ ⟨.rh1, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, true, 866, 8660, 86600, 866000, 8660000⟩, ⟨.y2, false, 381, 3805, 38050, 380500,
  3805000⟩, ⟨.y3, false, 381, 3805, 38050, 380500, 3805000⟩, ⟨.y4, true, 841, 8410, 84100, 841000,
  8410000⟩, ⟨.y5, false, 501, 5010, 50100, 501000, 5010000⟩, ⟨.y6, false, 501, 5010, 50100, 501000,
  5010000⟩ ] (.neg 1303680 130368000 13036800000 1303680000000 130368000000000) := by
  prove_rat_row_ok
theorem rowOk_ineq99 : RowAlignOk dk3Var (FamX.ineq99) [ ⟨.az2, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y1, false, 637, 6365, 63650, 636500, 6365000⟩, ⟨.y2, true, 198, 1980, 19800, 198000,
  1980000⟩, ⟨.y3, false, 352, 3520, 35200, 352000, 3520000⟩, ⟨.y4, false, 416, 4160, 41600, 416000,
  4160000⟩, ⟨.y5, true, 660, 6600, 66000, 660000, 6600000⟩, ⟨.y6, false, 71, 710, 7100, 71000,
  710000⟩ ] (.neg 2534320 253432000 25343200000 2534320000000 253432000000000) := by
  prove_rat_row_ok
theorem rowOk_ln_def : RowAlignOk nodeVar (FamX.inl Fam.ln_def) [ ⟨.ln, true, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.yn, true, 1923, 19230, 192307, 1923076, 19230769⟩ ] (.pos 4846154 484615385
  48461538462 4846153846154 484615384615385) := by prove_rat_row_ok
theorem rowOk_ln_def_neg : RowAlignOk nodeVar (FamX.inl Fam.ln_def_neg) [ ⟨.ln, false, 1000, 10000,
  100000, 1000000, 10000000⟩, ⟨.yn, false, 1924, 19231, 192308, 1923077, 19230770⟩ ] (.neg 4846153
  484615384 48461538461 4846153846153 484615384615384) := by prove_rat_row_ok
theorem rowOk_perimZ : RowAlignOk dk4Var (FamX.perimZ) [ ⟨.y5Prev, false, 1000, 10000, 100000,
  1000000, 10000000⟩, ⟨.y6Prev, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5Next, false,
  1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6Next, false, 1000, 10000, 100000, 1000000, 10000000⟩
  ] (.neg 8472000 847200000 84720000000 8472000000000 847200000000000) := by prove_rat_row_ok
theorem rowOk_rho_def : RowAlignOk nodeVar (FamX.inl Fam.rho_def) [ ⟨.rho, true, 1000, 10000,
    100000, 1000000, 10000000⟩, ⟨.ln, true, 175, 1754, 17547, 175479, 1754796⟩ ] (.pos 1175480
    117547966 11754796561 1175479656092 117547965609183) := by
  intro p h3 h7 g i; dsimp only [modelOfReal]
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  obtain ⟨h1, h2⟩ := lpConst1_bounds_d18
  unfold spiLoQ at h1
  unfold spiHiQ at h2
  norm_num at h1 h2
  refine ⟨List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP, signedInt]; norm_num)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [selP, signedInt]; norm_num; linarith)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [RhsMode.intRhs, selP]; norm_num; linarith)
theorem rowOk_rho_def_neg : RowAlignOk nodeVar (FamX.rho_def_neg) [ ⟨.rho, false, 1000, 10000,
    100000, 1000000, 10000000⟩, ⟨.ln, false, 176, 1755, 17548, 175480, 1754797⟩ ] (.neg 1175479
    117547965 11754796560 1175479656091 117547965609182) := by
  intro p h3 h7 g i; dsimp only [modelOfReal]
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  obtain ⟨h1, h2⟩ := lpConst1_bounds_d18
  unfold spiLoQ at h1
  unfold spiHiQ at h2
  norm_num at h1 h2
  refine ⟨List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;> (simp only [selP, signedInt]; norm_num)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [selP, signedInt]; norm_num; linarith)
  · rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [RhsMode.intRhs, selP]; norm_num; linarith)
theorem rowOk_tau4 : RowAlignOk dk4Var (FamX.inl Fam.tau4) [ ⟨.tau, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 206000 20600000 2060000000 206000000000 20600000000000) := by
  prove_rat_row_ok
theorem rowOk_tau5 : RowAlignOk dk5Var (FamX.inl Fam.tau5) [ ⟨.tau, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 481900 48190000 4819000000 481900000000 48190000000000) := by
  prove_rat_row_ok
theorem rowOk_tau5h : RowAlignOk dk5Var (FamX.tau5h) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩ ] (.neg 616000 61600000 6160000000 616000000000 61600000000000) := by prove_rat_row_ok
theorem rowOk_tau6 : RowAlignOk dk6Var (FamX.tau6) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩ ] (.neg 712000 71200000 7120000000 712000000000 71200000000000) := by prove_rat_row_ok
theorem rowOk_tauB4h : RowAlignOk dk4Var (FamX.tauB4h) [ ⟨.tau, false, 1000, 10000, 100000, 1000000,
  10000000⟩ ] (.neg 477000 47700000 4770000000 477000000000 47700000000000) := by prove_rat_row_ok
theorem rowOk_yy1 : RowAlignOk dk3Var (FamX.yy1) [ ⟨.y4, false, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y5, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6, false, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.neg 6250000 625000000 62500000000 6250000000000 625000000000000) := by
  prove_rat_row_ok
theorem rowOk_yy2 : RowAlignOk dk3Var (FamX.yy2) [ ⟨.y4, true, 1000, 10000, 100000, 1000000,
  10000000⟩, ⟨.y5, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6, true, 1000, 10000, 100000,
  1000000, 10000000⟩ ] (.pos 6250000 625000000 62500000000 6250000000000 625000000000000) := by
  prove_rat_row_ok

end Kepler.Text.LP.DenseCore.AlignCore

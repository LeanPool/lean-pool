/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-!
# LPRecipe G5Bridge

LPRecipeG5Bridge — Consolidated core LP graph, variable, family, model-row,
  real-semantics, and split-tree schema definitions (post-M3b bypass of
  Tables/LitRowsP3..P7, Model/Families, Model/SemKit, Farkas/TermBound,
  LPSchema, and TreeCoverBridge).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP

/--
An instance of an indifferent race = HOL `constraint_type = string * int list * int64 list`
Flyspeck references: `Int`.
The multiplier already contains 10<unk>precision scaling, `precision` at the terminal level.
-/
structure LpIneqInst where
  /--
Inconsistent family names (e. g. `"y1_def"` / `"azim_sum"` / `"ineq107"`; HOL `get_ineqs`)
-/
  family : String
  /--
Subscript for the example of this community (HOL `select_all` selection)
-/
  indices : List Int
  /--
Int64 Accurate Integer Multiplication (HOL `transform_le_ineq` coefficient)
-/
  coeffs : List Int

/--
Precision p <unk> 3.7 (HOL `precision_constant = 10^precision`; measured distribution)
scout §1.2:easy_1 {3:493, 4:488, 5:17, 6:2}!hard_2 {3:1, 4:15, 5:1}).
If a full scan is found in the field p, it is the schema amendment event (freezing wave decision)
and does not self-construct.
-/
inductive LpPrecision where
  | p3 | p4 | p5 | p6 | p7

namespace LpPrecision
end LpPrecision

/--
Terminal case = HOL `terminal_case` Direct translation.
-/
structure LpTerminalCase where
  /--
Precision p (3.7)
-/
  precision : LpPrecision
  /--
Whether this terminal LP is not feasible (tru <unk>Farkas feed, C1b channel + infeas segment)
-/
  infeasible : Bool
  /-- Main bounds (group example list) -/
  constraints : List LpIneqInst
  /--
Target variable (HOL `target_variables`)
-/
  targetVariables : List LpIneqInst
  /--
Variable Bound (HOL `variable_bounds`)
-/
  variableBounds : List LpIneqInst

/--
Split type = HOL `verify_lp_case` 's ten-string-freeze type
(prove_flyspeck_lp.hl :880-902:tri/quad/pent/hex/edge/218/236/mid/high/
Add_big; `218` / `236` is legally named after `s`.
-/
inductive LpSplitType where
  | tri | quad | pent | hex | edge | s218 | s236 | mid | high | addBig

namespace LpSplitType

end LpSplitType

/--
Flyspeck references: `split_case`.
-/
structure LpSplitNode where
  /--
Sprit type
-/
  splitType : LpSplitType
  /--
spit face (top/ edge id; HOL `split_face : int list`)
-/
  splitFace : List Int

/--
Certificate Tree = HOL `lp_certificate_case` Direct translation: terminal leaf, or spit node +
Subcase list. Non-empty is the generation of side discipline (none of the HOL/this type is
mandatory, identical to Marshall);
Fill the batch generator to assert that the spit sublist is not empty.
-/
inductive LpCaseTree where
  /-- Terminal leaves -/
  | terminal : LpTerminalCase → LpCaseTree
  /--
sprit node + subcase list (HOL `Lp_split of split_case * list`)
-/
  | split : LpSplitNode → List LpCaseTree → LpCaseTree

namespace LpCaseTree

end LpCaseTree

end Kepler.Text.LP

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 W1 — graph data layer (HOL `list_hypermap` direct translation) -/

/-- Graph data of the LP: the hypermap encoded as its list of face cycles
(same datum as the `.dat` `hypermap_string`, token 0 dropped). -/
structure GraphData where
  /-- face cycles (node labels) -/
  faces : List (List Nat)
  deriving DecidableEq, Repr

namespace GraphData

/-- HOL `rot 1` (left rotation of a face cycle). -/
def rot1 : List Nat → List Nat
  | [] => []
  | x :: t => t ++ [x]

/-- HOL `list_pairs f = zip f (rot 1 f)`: the dart cycle of a face. -/
def listPairs (f : List Nat) : List (Nat × Nat) := f.zip (rot1 f)

/-- HOL `list_of_faces`: per-face dart cycles (face order). -/
def pairLists (g : GraphData) : List (List (Nat × Nat)) := g.faces.map listPairs

/-- HOL `list_of_darts` (face-concatenation order, no dedup). -/
def darts (g : GraphData) : List (Nat × Nat) := (pairLists g).flatten

/-- HOL `list_of_dartsk`: size-k faces' dart cycles (face order, no dedup). -/
def dartsK (g : GraphData) (k : Nat) : List (Nat × Nat) :=
  ((g.faces.zip (pairLists g)).filterMap (fun p =>
    if p.1.length == k then some p.2 else none)).flatten

/-- HOL `undup (flatten L)` = **keep-last** occurrence order (list_conversions2
`undup (h :: t) = if MEM h t then undup t else h :: undup t`).  This is the
index semantics of the node families (lp-r1-scale-w1 U-1). -/
def elements (g : GraphData) : List Nat :=
  let rec go : List Nat → List Nat
    | [] => []
    | x :: t => if x ∈ t then go t else x :: go t
  go g.faces.flatten

/-- HOL `list_of_nodes`: node dart tables (HOL `filter (FST = x) darts`). -/
def nodeDarts (g : GraphData) (x : Nat) : List (Nat × Nat) :=
  (darts g).filter (fun d => d.1 == x)

/-- Face index of a dart (first face whose dart cycle contains it). -/
def faceOf (g : GraphData) (d : Nat × Nat) : Nat :=
  ((pairLists g).findIdx? (fun f => f.contains d)).getD 0

/-- Position of a dart inside its face cycle. -/
def posInFace (g : GraphData) (d : Nat × Nat) : Nat :=
  ((pairLists g).getD (faceOf g d) []).idxOf d

/-- Next dart in the face cycle (HOL `face_map`). -/
def nextDart (g : GraphData) (d : Nat × Nat) : Nat × Nat :=
  let f := (pairLists g).getD (faceOf g d) []
  f.getD ((posInFace g d + 1) % f.length) d

/-- Previous dart in the face cycle (HOL `inverse face_map`). -/
def prevDart (g : GraphData) (d : Nat × Nat) : Nat × Nat :=
  let f := (pairLists g).getD (faceOf g d) []
  f.getD ((posInFace g d + f.length - 1) % f.length) d

/-- Opposite dart (HOL `edge_map`, reverse pair). -/
def oppDart (d : Nat × Nat) : Nat × Nat := (d.2, d.1)

end GraphData

/-! ## §2 LP variables and rational sums -/

/-- LP variables of the terminal LP (HOL `lp_ineqs_defs`/`head.mod`/`body.mod`
variable inventory for the families of this lane). -/
inductive LpVar where
  | azim (d : Nat × Nat)
  | rhazim (d : Nat × Nat)
  | rho (x : Nat)
  | tau (f : Nat)
  | ln (x : Nat)
  | yn (x : Nat)
  | ye (d : Nat × Nat)
  | sol (f : Nat)
  | y1 (d : Nat × Nat)
  | y2 (d : Nat × Nat)
  | y3 (d : Nat × Nat)
  | y4 (d : Nat × Nat)
  | y5 (d : Nat × Nat)
  | y6 (d : Nat × Nat)
  deriving DecidableEq, Repr

namespace LpVar
/-- Dummy variable for `List.getD` defaults. -/
def dummy : LpVar := .azim (0, 0)
end LpVar

/-! ## §3 Model rows, emitted rows, and the outward-rounding bridge -/

/-- A model row at precision `p`: the LP model's exact rational linear form in
`≤` normal form (`Σ aᵢ·xᵢ ≤ b`), before integerization. -/
structure ModelRow where
  /-- rational coefficients on LP variables -/
  lc : List (LpVar × ℚ)
  /-- rational right-hand side -/
  rhs : ℚ


/-! ## §4 Model constants (GLPK model parameters as exact rationals) -/

/-- GLPK model `param pi := 3.1415926535897932` (exact decimal rational).
The certificate data is generated with this rational model of pi; the W2
layer (kernel-constants lane) proves its outward roundings agree with the
true `Real.pi` ones at the terminal precisions. -/
def piM : ℚ := 3.1415926535897932

/-- GLPK model `param sol0 := 0.5512855984325308`. -/
def sol0M : ℚ := 0.5512855984325308

/-- `sol0 / pi` as the model computes it (exact division of the rationals). -/
def spiM : ℚ := sol0M / piM

/-- GLPK model `param tgt := 1.541`. -/
def tgtM : ℚ := 1.541

/-- `1 / 0.52` (ln_def coefficient). -/
def inv052M : ℚ := 1 / 0.52

/-- `2.52 / 0.52` (ln_def constant). -/
def lndefM : ℚ := 2.52 / 0.52

open GraphData

/-! ## §5 Family inventory -/

/-- The LP inequality families of this lane: sample_00's 17 families plus the
25 y-subsystem / body families newly pinned by lp-r1-scale-w1, plus the rest
of the emitter's validated set (for the G5 extrapolation table). -/
inductive Fam where
  | azim_sum | azim_sum_neg | rhazim_sum | rhazim_sum_neg
  | tau_sum3 | tau_sum3_neg | tau_sum4 | tau_sum4_neg
  | tau_sum5 | tau_sum5_neg | tau_sum6 | tau_sum6_neg
  | sol_sum3 | sol_sum3_neg | sol_sum4 | sol_sum4_neg
  | sol_sum5 | sol_sum5_neg | sol_sum6 | sol_sum6_neg
  | rho_def | ln_def | ln_def_neg
  | tau4 | tau5
  | ineq106 | ineq107 | ineq108 | ineq109 | ineq110 | ineq111
  | ineq112 | ineq113 | ineq114 | ineq115 | ineq119 | ineq120
  | ln_hi | ln_lo | azim_hi | azim_lo | rhazim_hi | rhazim_lo
  | rho_hi | rho_lo | tau_hi | tau_lo | yn_lo | yn_hi | ye_lo | ye_hi
  | y1_def | y1_def_neg | y2_def | y2_def_neg | y3_def | y3_def_neg
  | y4_def | y4_def_neg | y5_def | y5_def_neg | y6_def | y6_def_neg
  | y1_lo | y1_hi | y2_lo | y2_hi | y3_lo | y3_hi
  | y4_lo | y4_hi | y5_lo | y5_hi | y6_lo | y6_hi
  | RHA | RHB | edge_sym | edge_sym_neg
  deriving DecidableEq, Repr

/-- Instance index helpers (defaults are irrelevant for in-range indices;
concrete terminals only use in-range indices, `decide`-checked). -/
def el (g : GraphData) (i : Nat) : Nat := g.elements.getD i 0
/-- Face dart cycle at face index `i`. -/
def pk (g : GraphData) (i : Nat) : List (Nat × Nat) := g.pairLists.getD i []
/-- `k`-dart list entry `i`. -/
def dk (g : GraphData) (k i : Nat) : Nat × Nat := (g.dartsK k).getD i (0, 0)
/-- Dart list entry `i`. -/
def dr (g : GraphData) (i : Nat) : Nat × Nat := g.darts.getD i (0, 0)


/-- The model row of a family instance: the exact rational linear form as the
LP model writes it (`head.mod`/`body.mod`), in `≤` normal form.  Terms are
ordered as a short literal prefix followed by at most one variable-length
dart/node list, so that `lsum` reduces definitionally to the semantic sum. -/
def modelOf (g : GraphData) : Fam → Nat → ModelRow
  | .azim_sum, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVar.azim d, 1)), rhs := 2 * piM }
  | .azim_sum_neg, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVar.azim d, -1)), rhs := -(2 * piM) }
  | .rhazim_sum, i =>
      { lc := (LpVar.rho (el g i), -(2 * piM)) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVar.rhazim d, 1)), rhs := 0 }
  | .rhazim_sum_neg, i =>
      { lc := (LpVar.rho (el g i), 2 * piM) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVar.rhazim d, -1)), rhs := 0 }
  | .tau_sum3, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 1 * (piM + sol0M) }
  | .tau_sum3_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(1 * (piM + sol0M)) }
  | .tau_sum4, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 2 * (piM + sol0M) }
  | .tau_sum4_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(2 * (piM + sol0M)) }
  | .tau_sum5, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 3 * (piM + sol0M) }
  | .tau_sum5_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(3 * (piM + sol0M)) }
  | .tau_sum6, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 4 * (piM + sol0M) }
  | .tau_sum6_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(4 * (piM + sol0M)) }
  | .sol_sum3, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 1 * piM }
  | .sol_sum3_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(1 * piM) }
  | .sol_sum4, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 2 * piM }
  | .sol_sum4_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(2 * piM) }
  | .sol_sum5, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 3 * piM }
  | .sol_sum5_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(3 * piM) }
  | .sol_sum6, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 4 * piM }
  | .sol_sum6_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(4 * piM) }
  | .rho_def, i =>
      { lc := [(LpVar.rho (el g i), 1), (LpVar.ln (el g i), spiM)],
        rhs := 1 + spiM }
  | .ln_def, i =>
      { lc := [(LpVar.ln (el g i), 1), (LpVar.yn (el g i), inv052M)],
        rhs := lndefM }
  | .ln_def_neg, i =>
      { lc := [(LpVar.ln (el g i), -1), (LpVar.yn (el g i), -inv052M)],
        rhs := -lndefM }
  | .tau4, i => { lc := [(LpVar.tau (g.faceOf (dk g 4 i)), -1)], rhs := -0.206 }
  | .tau5, i => { lc := [(LpVar.tau (g.faceOf (dk g 5 i)), -1)], rhs := -0.4819 }
  | .ineq106, i =>
      let d := dr g i
      { lc := [(LpVar.azim d, -1), (LpVar.y1 d, 0.315), (LpVar.y2 d, -0.402),
               (LpVar.y3 d, -0.402), (LpVar.y5 d, -0.402), (LpVar.y6 d, -0.402)],
        rhs := -4.215 }
  | .ineq107, i =>
      let d := dk g 3 i
      { lc := [(LpVar.rhazim d, -1), (LpVar.y1 d, 0.6), (LpVar.y4 d, 0.685),
               (LpVar.y2 d, -0.3639), (LpVar.y3 d, -0.3639), (LpVar.y5 d, -0.3639),
               (LpVar.y6 d, -0.3639)],
        rhs := -1.572 }
  | .ineq108, i =>
      let d := dk g 3 i
      { lc := [(LpVar.azim d, 1), (LpVar.y1 d, -0.5), (LpVar.y4 d, -0.773),
               (LpVar.y2 d, 0.152), (LpVar.y3 d, 0.152), (LpVar.y5 d, 0.152),
               (LpVar.y6 d, 0.152)],
        rhs := -0.099 }
  | .ineq109, i =>
      let d := dk g 3 i
      { lc := [(LpVar.azim d, -1), (LpVar.y1 d, 0.235), (LpVar.y4 d, 0.685),
               (LpVar.y2 d, -0.3639), (LpVar.y3 d, -0.3639), (LpVar.y5 d, -0.3639),
               (LpVar.y6 d, -0.3639)],
        rhs := -2.302 }
  | .ineq110, i =>
      let d := dk g 3 i
      { lc := [(LpVar.sol (g.faceOf d), 1), (LpVar.y1 d, 0.151), (LpVar.y2 d, 0.151),
               (LpVar.y3 d, 0.151), (LpVar.y4 d, -0.3232), (LpVar.y5 d, -0.3232),
               (LpVar.y6 d, -0.3232)],
        rhs := -0.4819 }
  | .ineq111, i =>
      let d := dk g 3 i
      { lc := [(LpVar.sol (g.faceOf d), -1), (LpVar.y1 d, -0.38), (LpVar.y2 d, -0.38),
               (LpVar.y3 d, -0.38), (LpVar.y4 d, 0.196), (LpVar.y5 d, 0.196),
               (LpVar.y6 d, 0.196)],
        rhs := -1.65525 }
  | .ineq112, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.y1 d, 0.18), (LpVar.y2 d, 0.18),
               (LpVar.y3 d, 0.18), (LpVar.y4 d, 0.125), (LpVar.y5 d, 0.125),
               (LpVar.y6 d, 0.125)],
        rhs := 1.831 }
  | .ineq113, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.507)], rhs := 0.724 }
  | .ineq114, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.259)], rhs := 0.32 }
  | .ineq115, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, -0.626)], rhs := -0.77 }
  | .ineq119, i =>
      let d := dk g 4 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.453)], rhs := 0.777 }
  | .ineq120, i =>
      let d := dk g 4 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, -0.7573)], rhs := -1.433 }
  | .ln_hi, i => { lc := [(LpVar.ln (el g i), 1)], rhs := 1 }
  | .ln_lo, i => { lc := [(LpVar.ln (el g i), -1)], rhs := 0 }
  | .azim_hi, i => { lc := [(LpVar.azim (dr g i), 1)], rhs := piM }
  | .azim_lo, i => { lc := [(LpVar.azim (dr g i), -1)], rhs := 0 }
  | .rhazim_hi, i => { lc := [(LpVar.rhazim (dr g i), 1)], rhs := piM + sol0M }
  | .rhazim_lo, i => { lc := [(LpVar.rhazim (dr g i), -1)], rhs := 0 }
  | .rho_hi, i => { lc := [(LpVar.rho (el g i), 1)], rhs := 1 + spiM }
  | .rho_lo, i => { lc := [(LpVar.rho (el g i), -1)], rhs := -1 }
  | .tau_hi, i => { lc := [(LpVar.tau i, 1)], rhs := tgtM }
  | .tau_lo, i => { lc := [(LpVar.tau i, -1)], rhs := 0 }
  | .yn_lo, i => { lc := [(LpVar.yn (el g i), -1)], rhs := -2 }
  | .yn_hi, i => { lc := [(LpVar.yn (el g i), 1)], rhs := 2.52 }
  | .ye_lo, i => { lc := [(LpVar.ye (dr g i), -1)], rhs := -2 }
  | .ye_hi, i => { lc := [(LpVar.ye (dr g i), 1)], rhs := 3 }
  | .y1_def, i =>
      { lc := [(LpVar.y1 (dr g i), 1), (LpVar.yn (dr g i).1, -1)], rhs := 0 }
  | .y1_def_neg, i =>
      { lc := [(LpVar.y1 (dr g i), -1), (LpVar.yn (dr g i).1, 1)], rhs := 0 }
  | .y2_def, i =>
      { lc := [(LpVar.y2 (dr g i), 1), (LpVar.yn (dr g i).2, -1)], rhs := 0 }
  | .y2_def_neg, i =>
      { lc := [(LpVar.y2 (dr g i), -1), (LpVar.yn (dr g i).2, 1)], rhs := 0 }
  | .y3_def, i =>
      { lc := [(LpVar.y3 (dr g i), 1), (LpVar.yn (g.prevDart (dr g i)).1, -1)], rhs := 0 }
  | .y3_def_neg, i =>
      { lc := [(LpVar.y3 (dr g i), -1), (LpVar.yn (g.prevDart (dr g i)).1, 1)], rhs := 0 }
  | .y4_def, i =>
      { lc := [(LpVar.y4 (dr g i), 1), (LpVar.ye (g.nextDart (dr g i)), -1)], rhs := 0 }
  | .y4_def_neg, i =>
      { lc := [(LpVar.y4 (dr g i), -1), (LpVar.ye (g.nextDart (dr g i)), 1)], rhs := 0 }
  | .y5_def, i =>
      { lc := [(LpVar.y5 (dr g i), 1), (LpVar.ye (g.prevDart (dr g i)), -1)], rhs := 0 }
  | .y5_def_neg, i =>
      { lc := [(LpVar.y5 (dr g i), -1), (LpVar.ye (g.prevDart (dr g i)), 1)], rhs := 0 }
  | .y6_def, i =>
      { lc := [(LpVar.y6 (dr g i), 1), (LpVar.ye (dr g i), -1)], rhs := 0 }
  | .y6_def_neg, i =>
      { lc := [(LpVar.y6 (dr g i), -1), (LpVar.ye (dr g i), 1)], rhs := 0 }
  | .y1_lo, i => { lc := [(LpVar.y1 (dr g i), -1)], rhs := -2 }
  | .y1_hi, i => { lc := [(LpVar.y1 (dr g i), 1)], rhs := 2.52 }
  | .y2_lo, i => { lc := [(LpVar.y2 (dr g i), -1)], rhs := -2 }
  | .y2_hi, i => { lc := [(LpVar.y2 (dr g i), 1)], rhs := 2.52 }
  | .y3_lo, i => { lc := [(LpVar.y3 (dr g i), -1)], rhs := -2 }
  | .y3_hi, i => { lc := [(LpVar.y3 (dr g i), 1)], rhs := 2.52 }
  | .y4_lo, i => { lc := [(LpVar.y4 (dr g i), -1)], rhs := -2 }
  | .y4_hi, i => { lc := [(LpVar.y4 (dr g i), 1)], rhs := 3 }
  | .y5_lo, i => { lc := [(LpVar.y5 (dr g i), -1)], rhs := -2 }
  | .y5_hi, i => { lc := [(LpVar.y5 (dr g i), 1)], rhs := 3 }
  | .y6_lo, i => { lc := [(LpVar.y6 (dr g i), -1)], rhs := -2 }
  | .y6_hi, i => { lc := [(LpVar.y6 (dr g i), 1)], rhs := 3 }
  | .RHA, i =>
      { lc := [(LpVar.azim (dr g i), 1), (LpVar.rhazim (dr g i), -1)], rhs := 0 }
  | .RHB, i =>
      { lc := [(LpVar.rhazim (dr g i), 1), (LpVar.azim (dr g i), -(1 + spiM))], rhs := 0 }
  | .edge_sym, i =>
      { lc := [(LpVar.ye (dr g i), 1), (LpVar.ye (oppDart (dr g i)), -1)], rhs := 0 }
  | .edge_sym_neg, i =>
      { lc := [(LpVar.ye (dr g i), -1), (LpVar.ye (oppDart (dr g i)), 1)], rhs := 0 }


/-! ## §6 Extended variables, families, real model rows, and index universes -/

/-- LP variables of a `.dat` terminal: the 15 landed quantities plus the six
`.dat`-only ones (all indexed by dart pairs, as in the archived column keys). -/
inductive LpVarX where
  | inl (v : LpVar)
  | azim2 (d : Nat × Nat)
  | azim3 (d : Nat × Nat)
  | rhazim2 (d : Nat × Nat)
  | rhazim3 (d : Nat × Nat)
  | y8 (d : Nat × Nat)
  | y9 (d : Nat × Nat)
  deriving DecidableEq, Repr

namespace LpVarX

/-- Dummy variable for `List.getD` defaults. -/
def dummy : LpVarX := .inl LpVar.dummy

end LpVarX

/-- A model row over the extended quantities (`Σ aᵢ·xᵢ ≤ b`, rational). -/
structure ModelRowX where
  /-- rational coefficients -/
  lc : List (LpVarX × ℚ)
  /-- rational right-hand side -/
  rhs : ℚ
  deriving DecidableEq, Repr


/-- Embed a landed model row into the extended space. -/
def liftModel (m : ModelRow) : ModelRowX :=
  { lc := m.lc.map (fun t => (LpVarX.inl t.1, t.2)), rhs := m.rhs }


/-! ## §1 The two model constants not yet in the landed bridge -/

/-- `rho218` of the `RHBLO`/`RHBHI` rows (full 55-digit value, so the
emitted rows reproduce the archived `.dat` at every precision). -/
noncomputable def r218M : ℚ := 1.06074295787793831902358077338067825405957590518706953

/-- `sqrt 8` of the `yy12`/`yy15`/`yapex_sup_flat`/`crossdiag` rows. -/
noncomputable def s8M : ℚ := 2.828427124746190097603377448419396157139343750753896146

/-! ## §2 The extended family inventory -/

/-- The landed `Fam` (`inl`), the `lnsum` main row (`main`), and the 146
family names occurring only in the archived `.dat` certificates. -/
inductive FamX where
  | inl (f : Fam)
  | main
  | RHBHI
  | RHBLO
  | crossdiag
  | perimZ
  | rho_def_neg
  | sol_hi
  | sol_lo
  | tau5h
  | tau6
  | tauB4h
  | y8_hi
  | y9_hi
  | yy1
  | yy10
  | yy2
  | ineq0
  | ineq1
  | ineq3
  | ineq6
  | ineq8
  | ineq10
  | ineq11
  | ineq13
  | ineq15
  | ineq16
  | ineq17
  | ineq18
  | ineq21
  | ineq22
  | ineq23
  | ineq25
  | ineq27
  | ineq31
  | ineq32
  | ineq33
  | ineq35
  | ineq38
  | ineq40
  | ineq42
  | ineq43
  | ineq45
  | ineq47
  | ineq48
  | ineq49
  | ineq50
  | ineq53
  | ineq54
  | ineq55
  | ineq57
  | ineq61
  | ineq63
  | ineq68
  | ineq69
  | ineq73
  | ineq74
  | ineq75
  | ineq76
  | ineq79
  | ineq80
  | ineq81
  | ineq82
  | ineq85
  | ineq86
  | ineq95
  | ineq96
  | ineq98
  | ineq99
  | ineq100
  | ineq101
  | ineq102
  | ineq103
  | ineq104
  | ineq105
  | ineq117
  | ineq118
  deriving DecidableEq, Repr


/-! ## §5 The exact rational `≤` normal form -/

/-- The model row of each family as the emitter writes it (`Σ cᵢ·xᵢ ≤ b`);
`_neg` families carry the negated row (independent rounding). -/
noncomputable def modelOfX (g : GraphData) : FamX → Nat → ModelRowX
  | .inl f, i => liftModel (modelOf g f i)
  | .main, _ =>
      { lc := (g.elements).map (fun x => (LpVarX.inl (LpVar.ln x), -1)), rhs := -12 }
  | .RHBHI, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dr g i)), (1 * r218M)),
          (LpVarX.inl (LpVar.rhazim (dr g i)), (-1))]
        rhs := (0 : ℚ) }
  | .RHBLO, i =>
      { lc := [
          (LpVarX.inl (LpVar.rhazim (dr g i)), 1),
          (LpVarX.inl (LpVar.azim (dr g i)), ((-1) * r218M))]
        rhs := (0 : ℚ) }
  | .crossdiag, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.azim (g.nextDart (oppDart (dk g 3 i)))), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (2/5)),
          (LpVarX.inl (LpVar.y2 (g.nextDart (oppDart (dk g 3 i)))), (-6211/12500)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y6 (g.nextDart (oppDart (dk g 3 i)))), (-6211/12500)),
          (LpVarX.inl (LpVar.y4 (g.prevDart (dk g 3 i))), 1)]
        rhs := ((-126951/25000) + (1 * s8M)) }
  | .perimZ, i =>
      { lc := [
          (LpVarX.inl (LpVar.y5 (g.prevDart (dk g 4 i))), (-1)),
          (LpVarX.inl (LpVar.y6 (g.prevDart (dk g 4 i))), (-1)),
          (LpVarX.inl (LpVar.y5 (g.nextDart (dk g 4 i))), (-1)),
          (LpVarX.inl (LpVar.y6 (g.nextDart (dk g 4 i))), (-1))]
        rhs := (-1059/125) }
  | .rho_def_neg, i =>
      { lc := [
          (LpVarX.inl (LpVar.rho (el g i)), (-1)),
          (LpVarX.inl (LpVar.ln (el g i)), ((-1) * spiM))]
        rhs := ((-1) + ((-1) * spiM)) }
  | .sol_hi, i => { lc := [(LpVarX.inl (LpVar.sol i), 1)], rhs := (4 * piM) }
  | .sol_lo, i => { lc := [(LpVarX.inl (LpVar.sol i), (-1))], rhs := (0 : ℚ) }
  | .tau5h, i => { lc := [(LpVarX.inl (LpVar.tau (g.faceOf (dk g 5 i))), (-1))], rhs := (-77/125) }
  | .tau6, i => { lc := [(LpVarX.inl (LpVar.tau (g.faceOf (dk g 6 i))), (-1))], rhs := (-89/125) }
  | .tauB4h, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 4 i))), (-1))]
        rhs := (-477/1000) }
  | .y8_hi, i => { lc := [(LpVarX.y8 (dr g i), 1)], rhs := (63/25) }
  | .y9_hi, i => { lc := [(LpVarX.y9 (dr g i), 1)], rhs := (63/25) }
  | .yy1, i =>
      { lc := [
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-1))]
        rhs := (-25/4) }
  | .yy10, i => { lc := [(LpVarX.inl (LpVar.ye (dr g i)), 1)], rhs := (63/25) }
  | .yy2, i =>
      { lc := [
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), 1)]
        rhs := (25/4) }
  | .ineq0, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-350953/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (68257/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-209239/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-493373/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (107477/200000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (23459/1250000))]
        rhs := (-281775613/100000000) }
  | .ineq1, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-125253/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (72557/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-4292/78125)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-76889/2000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (211/400)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (118819/1000000))]
        rhs := (-21293439/200000000) }
  | .ineq3, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-221973/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-244711/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (25699/125000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-369563/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-63599/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (30791/50000))]
        rhs := (-73255989/25000000) }
  | .ineq6, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-636113/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (140759/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-385867/5000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-32267/25000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (18479/31250)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-20871/400000))]
        rhs := (-5834960253/1250000000) }
  | .ineq8, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-111089/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (33157/250000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-54821/250000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (563427/100000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (7387/12500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-385787/5000000))]
        rhs := (-1408719161/2000000000) }
  | .ineq10, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (436647/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (16129/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-289629/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (397053/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-210289/10000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-683341/1000000))]
        rhs := (105300697/100000000) }
  | .ineq11, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-128247/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (121497/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-128247/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-116869/10000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (598233/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (23459/1250000))]
        rhs := (-158739927/250000000) }
  | .ineq13, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-37097/125000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (41787/200000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-196313/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-14423/40000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (652861/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-218063/1000000))]
        rhs := (-6694543/4000000) }
  | .ineq15, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-132047/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (37327/250000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-312683/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-35349/125000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (36347/62500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (143669/1000000))]
        rhs := (-55398779/50000000) }
  | .ineq16, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (159149/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-6203/31250)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-99653/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (590083/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-888111/10000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-440923/5000000))]
        rhs := (-32809221/40000000) }
  | .ineq17, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-637397/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (120003/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-50407/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-75739/250000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (547359/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-31549/200000))]
        rhs := (-1417691/625000) }
  | .ineq18, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-268837/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (130607/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-168729/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-207941/2500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (72519/125000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (164153/2500000))]
        rhs := (-140186037/250000000) }
  | .ineq21, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (144397/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-292829/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (36457/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (87199/250000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-381301/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-112679/1000000))]
        rhs := (3497599/12500000) }
  | .ineq22, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-401543/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (207551/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-294227/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-247477/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (605453/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-31277/200000))]
        rhs := (-92814769/50000000) }
  | .ineq23, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-404131/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (212119/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-402827/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-149523/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (643273/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-133059/500000))]
        rhs := (-78901003/50000000) }
  | .ineq25, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-297823/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (6729/31250)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-792439/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-211337/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (80927/125000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-207561/1000000))]
        rhs := (-77570029/50000000) }
  | .ineq27, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-186131/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (214849/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-6551/40000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-73377/250000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (164043/250000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-267157/1000000))]
        rhs := (-42584229/25000000) }
  | .ineq31, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-1273/2000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (99/500)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-44/125)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-52/125)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (33/50)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-71/1000))]
        rhs := (-31679/12500) }
  | .ineq32, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-350953/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (68257/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-209239/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-493373/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (107477/200000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (23459/1250000))]
        rhs := (-281775613/100000000) }
  | .ineq33, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-125253/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (72557/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-4292/78125)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-76889/2000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (211/400)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (118819/1000000))]
        rhs := (-21293439/200000000) }
  | .ineq35, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-221973/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-244711/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (25699/125000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-369563/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-63599/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (30791/50000))]
        rhs := (-73255989/25000000) }
  | .ineq38, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-636113/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (140759/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-385867/5000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-32267/25000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (18479/31250)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-20871/400000))]
        rhs := (-5834960253/1250000000) }
  | .ineq40, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-111089/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (33157/250000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-54821/250000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (563427/100000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (7387/12500)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-385787/5000000))]
        rhs := (-1408719161/2000000000) }
  | .ineq42, i =>
      { lc := [
          (LpVarX.azim3 (dk g 3 i), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (436647/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (16129/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-289629/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (397053/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-210289/10000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-683341/1000000))]
        rhs := (105300697/100000000) }
  | .ineq43, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-128247/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (121497/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-128247/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-116869/10000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (598233/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (23459/1250000))]
        rhs := (-158739927/250000000) }
  | .ineq45, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-37097/125000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (41787/200000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-196313/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-14423/40000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (652861/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-218063/1000000))]
        rhs := (-6694543/4000000) }
  | .ineq47, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-132047/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (37327/250000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-312683/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-35349/125000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (36347/62500)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (143669/1000000))]
        rhs := (-55398779/50000000) }
  | .ineq48, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (159149/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-6203/31250)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-99653/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (590083/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-888111/10000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-440923/5000000))]
        rhs := (-32809221/40000000) }
  | .ineq49, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-637397/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (120003/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-50407/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-75739/250000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (547359/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-31549/200000))]
        rhs := (-1417691/625000) }
  | .ineq50, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-268837/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (130607/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-168729/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-207941/2500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (72519/125000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (164153/2500000))]
        rhs := (-140186037/250000000) }
  | .ineq53, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (144397/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-292829/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (36457/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (87199/250000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-381301/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-112679/1000000))]
        rhs := (3497599/12500000) }
  | .ineq54, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-401543/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (207551/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-294227/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-247477/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (605453/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-31277/200000))]
        rhs := (-92814769/50000000) }
  | .ineq55, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-404131/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (212119/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-402827/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-149523/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (643273/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-133059/500000))]
        rhs := (-78901003/50000000) }
  | .ineq57, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-297823/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (6729/31250)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-792439/10000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-211337/500000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (80927/125000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-207561/1000000))]
        rhs := (-77570029/50000000) }
  | .ineq61, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-362519/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (298691/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (57413/200000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-184157/200000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (190917/1000000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (54783/250000))]
        rhs := (60629891/100000000) }
  | .ineq63, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-186131/500000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (214849/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-6551/40000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-73377/250000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (164043/250000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-267157/1000000))]
        rhs := (-42584229/25000000) }
  | .ineq68, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (37109/200000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (193139/1000000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (193139/1000000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (42537/250000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (2639/20000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (2639/20000))]
        rhs := (20106401/10000000) }
  | .ineq69, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-356217/1000000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (114733/500000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (114733/500000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-949067/1000000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (86363/500000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (86363/500000))]
        rhs := (10603547/50000000) }
  | .ineq73, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 4 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 4 i)), (133/500)),
          (LpVarX.inl (LpVar.y3 (dk g 4 i)), (-59/200)),
          (LpVarX.inl (LpVar.y2 (dk g 4 i)), (-57/100)),
          (LpVarX.inl (LpVar.y6 (dk g 4 i)), (-67/250)),
          (LpVarX.inl (LpVar.y5 (dk g 4 i)), (-77/200))]
        rhs := ((-5687/2500) + ((-149/200) * s8M)) }
  | .ineq74, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 4 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 4 i)), (133/500)),
          (LpVarX.inl (LpVar.y2 (dk g 4 i)), (-59/200)),
          (LpVarX.inl (LpVar.y3 (dk g 4 i)), (-57/100)),
          (LpVarX.inl (LpVar.y5 (dk g 4 i)), (-67/250)),
          (LpVarX.inl (LpVar.y6 (dk g 4 i)), (-77/200))]
        rhs := ((-5687/2500) + ((-149/200) * s8M)) }
  | .ineq75, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (133/500)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-59/200)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-57/100)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (149/200)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-67/250)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-77/200))]
        rhs := (-5687/2500) }
  | .ineq76, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (133/500)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-59/200)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-57/100)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (149/200)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-67/250)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-77/200))]
        rhs := (-5687/2500) }
  | .ineq79, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (1631/10000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (1631/10000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (1631/10000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (2127/10000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (2127/10000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (2127/10000))]
        rhs := (5639/2500) }
  | .ineq80, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-261/1000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (203/1000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (203/1000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-193/250)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (191/1000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (191/1000))]
        rhs := (371/500) }
  | .ineq81, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (2357/10000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-2493/10000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-2493/10000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (341/500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-607/2000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-607/2000))]
        rhs := (-8029/5000) }
  | .ineq82, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (2/5)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-6211/12500)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), 1)]
        rhs := ((-126951/25000) + (1 * s8M)) }
  | .ineq85, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (381/1000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (381/1000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-583/8000)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (3533/25000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (3533/50000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (3533/50000))]
        rhs := ((6154/3125) + ((-583/8000) * s8M)) }
  | .ineq86, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (53/1000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (53/1000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-583/8000))]
        rhs := ((21/250) + ((-583/8000) * s8M)) }
  | .ineq95, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (1/10)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-53/125)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-53/125)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (297/500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-31/250)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-31/250))]
        rhs := (-100173/50000) }
  | .ineq96, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1))]
        rhs := (-2759/10000) }
  | .ineq98, i =>
      { lc := [
          (LpVarX.inl (LpVar.rhazim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (433/500)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-761/2000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-761/2000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (841/1000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-501/1000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-501/1000))]
        rhs := (-4074/3125) }
  | .ineq99, i =>
      { lc := [
          (LpVarX.azim2 (dk g 3 i), (-1)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-1273/2000)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (99/500)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-44/125)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-52/125)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (33/50)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-71/1000))]
        rhs := (-31679/12500) }
  | .ineq100, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), 1),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (2213/10000)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (2213/10000)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (2213/10000)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (2213/10000)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (-913/1000)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (-91/125))]
        rhs := (-2231/6250) }
  | .ineq101, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 3 i)), (-1)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (-207/500)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (-207/500)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (-207/500)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (-207/500)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (763/1000)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (63/200))]
        rhs := (-29853/12500) }
  | .ineq102, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1)),
          (LpVarX.inl (LpVar.y5 (dk g 3 i)), (53/200)),
          (LpVarX.inl (LpVar.y6 (dk g 3 i)), (53/200)),
          (LpVarX.inl (LpVar.y4 (dk g 3 i)), (3/50)),
          (LpVarX.inl (LpVar.y1 (dk g 3 i)), (4/25)),
          (LpVarX.inl (LpVar.y2 (dk g 3 i)), (23/200)),
          (LpVarX.inl (LpVar.y3 (dk g 3 i)), (23/200))]
        rhs := (1182/625) }
  | .ineq103, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 3 i))), (-1))]
        rhs := (-103/1000) }
  | .ineq104, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dk g 4 i)), (-1)),
          (LpVarX.inl (LpVar.y2 (dk g 4 i)), (-289/500)),
          (LpVarX.inl (LpVar.y3 (dk g 4 i)), (-289/500)),
          (LpVarX.inl (LpVar.y5 (dk g 4 i)), (-289/500)),
          (LpVarX.inl (LpVar.y6 (dk g 4 i)), (-289/500)),
          (LpVarX.inl (LpVar.y1 (dk g 4 i)), (27/50))]
        rhs := (-2817/500) }
  | .ineq105, i =>
      { lc := [
          (LpVarX.inl (LpVar.azim (dr g i)), (-1)),
          (LpVarX.inl (LpVar.y2 (dr g i)), (-229/500)),
          (LpVarX.inl (LpVar.y3 (dr g i)), (-229/500)),
          (LpVarX.inl (LpVar.y5 (dr g i)), (-229/500)),
          (LpVarX.inl (LpVar.y6 (dr g i)), (-229/500)),
          (LpVarX.inl (LpVar.y1 (dr g i)), (171/500))]
        rhs := (-489/100) }
  | .ineq117, i => { lc := [(LpVarX.inl (LpVar.azim (dk g 3 i)), (-1))], rhs := (-213/250) }
  | .ineq118, i =>
      { lc := [
          (LpVarX.inl (LpVar.tau (g.faceOf (dk g 4 i))), (-1))]
        rhs := (-467/1000) }


/-! ## §1 Real sums and satisfactions -/

/-- Left sum of a real list (mirror of `lsum`). -/
noncomputable def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-- `lsumR` in `Finset.range` form (mirror of `lsum_eq_sum_range`). -/
theorem lsumR_eq_sum_range (l : List ℝ) :
    lsumR l = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp [lsumR]
  | cons x t ih =>
    rw [lsumR, ih, List.length_cons, Finset.sum_range_succ']
    rw [List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    ring

/-- Pointwise list-sum inequality over `ℝ` (mirror of `lsum_map_le_map`). -/
theorem lsumR_map_le_map {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : lsumR (l.map f) ≤ lsumR (l.map g) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- `lsumR` of a mapped list at a pointwise-equal function. -/
theorem lsumR_map_congr {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a = g a) : lsumR (l.map f) = lsumR (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Model row over the extended quantities at a real point. -/
structure ModelRowXR where
  /-- real coefficients -/
  lc : List (LpVarX × ℝ)
  /-- real right-hand side -/
  rhs : ℝ

/-- The canonical cast of a landed (ℚ) model row to `ℝ`. -/
noncomputable def castModelXR (m : ModelRowX) : ModelRowXR :=
  { lc := m.lc.map (fun t => (t.1, ((t.2 : ℚ) : ℝ))), rhs := ((m.rhs : ℚ) : ℝ) }

/-- The per-instance model row over `ℝ`: the cast of the landed
`modelOfX` (whose 147-family dispatch is untouched). -/
noncomputable def modelOfXR (g : GraphData) (f : FamX) (i : Nat) : ModelRowXR :=
  castModelXR (modelOfX g f i)

/-- Model-row satisfaction over `ℝ` (mirror of `mSatX`). -/
def mSatRX (P : LpVarX → ℝ) (m : ModelRowXR) : Prop :=
  lsumR (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs


/-! ## §1 The X point type and instance index sets -/

/-- The real point of the X bridge (all 20 quantities; WO-3 consumes it). -/
abbrev LpPointX := LpVarX → ℝ

/-- Nonnegativity on the X point (mirror of `LPCoverBridge.Nonneg`). -/
def NonnegX (P : LpPointX) : Prop := ∀ v, 0 ≤ P v

/-- Node family instance set (`nodeIdx`, mirror of
`LPCoverBridge.lean:94`; HOL `list_of_elements` keep-last order). -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- Face family instance set (mirror of `LPCoverBridge.lean:97`). -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- `k`-edge face family instance set (mirror of `LPCoverBridge.lean:100`;
`tau_sumk`/`sol_sumk` only on `k`-edge faces). -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- Dart family instance set (mirror of `LPCoverBridge.lean:104`). -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- `k`-dart face family instance set (mirror of `LPCoverBridge.lean:108`). -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-! ## §2 The landed 79-family rule, transcribed explicitly -/

/-- The instance universe of the landed 79 `Fam` families: the exact rule of
`Kepler.Text.LP.Cover.famIndices` (`Kepler/Text/LP/LPCoverBridge.lean:112-125`),
transcribed with all 79 names listed (no catch-all, so any inventory drift is
a compile error rather than a silent empty set). -/
def famIdxInl (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | .ineq106 | .azim_hi | .azim_lo | .rhazim_hi | .rhazim_lo
  | .ye_lo | .ye_hi
  | .y1_def | .y1_def_neg | .y2_def | .y2_def_neg | .y3_def | .y3_def_neg
  | .y4_def | .y4_def_neg | .y5_def | .y5_def_neg | .y6_def | .y6_def_neg
  | .y1_lo | .y1_hi | .y2_lo | .y2_hi | .y3_lo | .y3_hi
  | .y4_lo | .y4_hi | .y5_lo | .y5_hi | .y6_lo | .y6_hi
  | .RHA | .RHB | .edge_sym | .edge_sym_neg => dartIdx g

/-! ## §3 The full `FamX` instance universe -/

/-- **The instance universe of every `FamX` family** (148 constructor
classes; 226 expanded values).  Rules are the `semOfX` index use points
(`LpSemFamX.lean:214-362`), with the `inl` arm deferred to the landed
79-family rule.  `main` has the empty universe (the `lnsum` row is the root
path condition `MainSatX`, not a model row). -/
def famIndicesX (g : GraphData) : FamX → List Nat
  | .inl f => famIdxInl g f
  | .main => []
  -- nodeIdx (6)
  | .rho_def_neg => nodeIdx g
  -- faceIdx (2)
  | .sol_hi | .sol_lo => faceIdx g
  -- dartIdx (20)
  | .RHBHI | .RHBLO
  | .y8_hi | .y9_hi | .yy10
  | .ineq105 => dartIdx g
  -- dartKIdx 4 (6)
  | .perimZ | .tauB4h | .ineq73 | .ineq74 | .ineq104 | .ineq118 => dartKIdx g 4
  -- dartKIdx 5 (1)
  | .tau5h => dartKIdx g 5
  -- dartKIdx 6 (1)
  | .tau6 => dartKIdx g 6
  -- dartKIdx 3 (110)
  | .crossdiag
  | .yy1 | .yy2
  | .ineq0 | .ineq1 | .ineq3 | .ineq6
  | .ineq8 | .ineq10 | .ineq11 | .ineq13
  | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq21
  | .ineq22 | .ineq23 | .ineq25 | .ineq27
  | .ineq31 | .ineq32 | .ineq33 | .ineq35
  | .ineq38 | .ineq40 | .ineq42
  | .ineq43 | .ineq45 | .ineq47 | .ineq48 | .ineq49
  | .ineq50 | .ineq53 | .ineq54 | .ineq55
  | .ineq57 | .ineq61 | .ineq63
  | .ineq68 | .ineq69
  | .ineq75 | .ineq76 | .ineq79 | .ineq80 | .ineq81
  | .ineq82 | .ineq85 | .ineq86
  | .ineq95 | .ineq96 | .ineq98 | .ineq99 | .ineq100 | .ineq101
  | .ineq102 | .ineq103
  | .ineq117 => dartKIdx g 3

/-- The `inl` arm is the landed 79-family rule. -/
theorem famIndicesX_inl (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = famIdxInl g f := rfl

/-! ## §4 The global model predicate and its terminal bridge -/

/-- Sum of `ln` over the elements (mirror of `LPCoverBridge.LnSum`). -/
noncomputable def LnSumX (g : GraphData) (P : LpPointX) : ℝ :=
  lsumR (g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))

/-- The `lnsum` main row at a real point (mirror of `LPCoverBridge.MainSat`;
the tree root path condition, not a model row). -/
def MainSatX (g : GraphData) (P : LpPointX) : Prop := 12 ≤ LnSumX g P

/-- **Global model satisfaction over the X family space**: every family
instance in its legal universe satisfies its model row.  The `main` arm is
vacuous (`famIndicesX g .main = []`), so this is exactly the 225 non-`main`
expanded families — the 79 landed `Fam` values (deferred to the landed rule)
plus all 146 `.dat`-only families. -/
def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f, mSatRX P (modelOfXR g f i)

/-! ## §5 The 79-family projection (WO-3 interface) -/

/-- Real satisfaction of a landed (rational) `ModelRow` at a real point on
the landed 14 quantities.  This is definitionally the landed
`LPCoverBridge.mSatR` (same body, same `lsumR` recursion), so WO-3 can use
it as the `ModelSat` row without importing `LPCoverBridge` here. -/
def mSatRXModel (P : LpVar → ℝ) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => ((t.2 : ℚ) : ℝ) * P t.1)) ≤ ((m.rhs : ℚ) : ℝ)

/-- Real satisfaction of the lifted model row is the projected real
satisfaction of the landed row (cast bridge for `ModelSatX.inl`). -/
theorem mSatRX_castModelXR_liftModel (P : LpPointX) (m : ModelRow) :
    mSatRX P (castModelXR (liftModel m)) ↔
      mSatRXModel (fun v => P (LpVarX.inl v)) m := by
  unfold mSatRX mSatRXModel castModelXR liftModel
  simp only [List.map_map, Function.comp_def]

/-- **The 79-family projection of `ModelSatX`**: at any landed-family
instance in the legal universe, the projected real point satisfies the
landed rational model row `modelOf` (in the `mSatRXModel` form, definitionally
`LPCoverBridge.mSatR`).  WO-3 uses `famIndicesX g (.inl f) = famIdxInl g f =
Cover.famIndices g f` to assemble `LPCoverBridge.ModelSat` from `ModelSatX`. -/
theorem ModelSatX.inl {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (f : Fam) (i : Nat) (hi : i ∈ famIdxInl g f) :
    mSatRXModel (fun v => P (LpVarX.inl v)) (modelOf g f i) := by
  have h2 : mSatRX P (castModelXR (liftModel (modelOf g f i))) :=
    h (.inl f) i (by simpa only [famIndicesX_inl] using hi)
  exact (mSatRX_castModelXR_liftModel P (modelOf g f i)).mp h2


end Kepler.Text.LP.G5

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Interface Prime31 for the selected C109 scope. -/

@[expose] public section

noncomputable section

namespace C109VenuePrime31

open Matrix
open scoped BigOperators

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Undirected adjacency from the endpoints of any edge in the full network. -/
def adjacent (src dst : E → Fin (n + 1)) (i j : Fin (n + 1)) : Prop :=
  i ≠ j ∧ ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

/-- Every state has a path to the sensor at index zero. -/
def connectedToSensor (src dst : E → Fin (n + 1)) : Prop :=
  ∀ i, Relation.ReflTransGen (adjacent src dst) i 0

/-- Embed the four controlled vertices into the full network, including the sensor. -/
def vertex (w : Fin 3 → Fin n) : Fin 4 → Fin (n + 1) :=
  ![0,(w 0).succ,(w 1).succ,(w 2).succ]

/-- The five controlled channels have source orientation 01, 02, 12, 13, 23. -/
def tail : Fin 5 → Fin 4 := ![0,0,1,1,2]
/-- Heads of the controlled channels 01, 02, 12, 13, and 23 in that order. -/
def head : Fin 5 → Fin 4 := ![1,2,2,3,3]

/-- Positive finite rates, fixed positive gain, connectivity to the sensor,
and the prescribed controlled channels. Exterior dimension and labels are arbitrary. -/
structure Model (n : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Tail of each full-network edge. -/
  src : E → Fin (n + 1)
  /-- Head of each full-network edge. -/
  dst : E → Fin (n + 1)
  /-- Forward transition rate on each edge. -/
  f : E → ℝ
  /-- Reverse transition rate on each edge. -/
  r : E → ℝ
  /-- Common gain multiplying the sensor readout. -/
  θ : ℝ
  /-- Full-network edge index of each of the five controlled channels. -/
  cell : Fin 5 → E
  /-- Full-network indices of the three nonsensor controlled vertices before shifting. -/
  w : Fin 3 → Fin n
  fpos : ∀ e, 0 < f e
  rpos : ∀ e, 0 < r e
  θpos : 0 < θ
  connected : connectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ e, src (cell e) = vertex w (tail e)
  heads : ∀ e, dst (cell e) = vertex w (head e)

/-- Oriented vertex-by-edge incidence matrix of the full network. -/
def incidence (src dst : E → Fin (n + 1)) : Matrix (Fin (n + 1)) E ℝ :=
  fun i e => (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

/-- Edge-by-vertex rate matrix in the source generator convention. -/
def rates (src dst : E → Fin (n + 1)) (f r : E → ℝ) : Matrix E (Fin (n + 1)) ℝ :=
  fun e i => -f e * (if i = src e then 1 else 0) + r e * (if i = dst e then 1 else 0)

/-- Negative column generator. -/
def generator (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  incidence src dst * rates src dst f r

/-- Replace the sensor row with ones to impose probability normalization. -/
def normalized (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  L.updateRow 0 (fun _ => 1)

/-- Gain-scaled sensor probability after symmetric increments on selected edges. -/
def readout (m : Model n E) (c : E → ℝ) : ℝ :=
  let L := generator m.src m.dst (fun e => (1+c e)*m.f e) (fun e => (1+c e)*m.r e)
  m.θ * ((normalized L)⁻¹ *ᵥ Pi.single 0 1) 0

/-- The same symmetric increment is applied to both directions of each selected channel. -/
def control (cell : Fin 5 → E) (F : Finset (Fin 5)) (d : ℝ) : E → ℝ :=
  fun e => if e ∈ F.image cell then d else 0

/-- Normalized response restricted to the five controlled channels. -/
def responseA (m : Model n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  let U := incidence m.src m.dst
  let V := rates m.src m.dst m.f m.r
  (V * (normalized (U * V))⁻¹ * U.updateRow 0 (fun _ => 0)).submatrix m.cell m.cell

/-- Killed response restricted to the five controlled channels. -/
def responseB (m : Model n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  let U := incidence m.src m.dst
  let V := rates m.src m.dst m.f m.r
  (V.submatrix id Fin.succ * ((U * V).submatrix Fin.succ Fin.succ)⁻¹ *
    U.submatrix Fin.succ id).submatrix m.cell m.cell

/-- Encode a controlled support as a five-bit natural number. -/
def supportCode (F : Finset (Fin 5)) : ℕ := ∑ i ∈ F, 2 ^ i.val

/-- Literal readings at increment one for singleton and pair supports. -/
def rawLevel1 (code : ℕ) : ℝ :=
  if code = 1 then (15529/46002 : ℝ) else
  if code = 2 then (19493/58807 : ℝ) else
  if code = 4 then (8453/25446 : ℝ) else
  if code = 8 then (18703/56082 : ℝ) else
  if code = 16 then (20073/59753 : ℝ) else
  if code = 3 then (12346/36925 : ℝ) else
  if code = 5 then (22969/68076 : ℝ) else
  if code = 9 then (25345/75378 : ℝ) else
  if code = 17 then (5463/16118 : ℝ) else
  if code = 6 then (28757/87583 : ℝ) else
  if code = 10 then (32171/97039 : ℝ) else
  if code = 18 then (34521/103447 : ℝ) else
  if code = 12 then (1059/3199 : ℝ) else
  if code = 20 then (5801/17342 : ℝ) else
  if code = 24 then (16100/47951 : ℝ) else 0

/-- Literal readings at increment two for singleton and pair supports. -/
def rawLevel2 (code : ℕ) : ℝ :=
  if code = 1 then (9860/29031 : ℝ) else
  if code = 2 then (3456/10459 : ℝ) else
  if code = 4 then (11237/33921 : ℝ) else
  if code = 8 then (13034/39111 : ℝ) else
  if code = 16 then (7202/21391 : ℝ) else
  if code = 3 then (607/1814 : ℝ) else
  if code = 5 then (19172/56229 : ℝ) else
  if code = 9 then (22127/65643 : ℝ) else
  if code = 17 then (24697/72396 : ℝ) else
  if code = 6 then (13392/41219 : ℝ) else
  if code = 10 then (6363/19232 : ℝ) else
  if code = 18 then (7029/21061 : ℝ) else
  if code = 12 then (23010/69947 : ℝ) else
  if code = 20 then (4450/13291 : ℝ) else
  if code = 24 then (10431/30980 : ℝ) else 0

/-- Exactly the 31 raw readings: the baseline and fifteen supports at each
of the two increments 1 and 2 (multipliers 2 and 3). -/
def compatiblePRIME31 (m : Model n E) : Prop :=
  readout m 0 = (5669/16971 : ℝ) ∧
  (∀ F : Finset (Fin 5), F.card = 1 ∨ F.card = 2 →
    readout m (control m.cell F 1) = rawLevel1 (supportCode F)) ∧
  (∀ F : Finset (Fin 5), F.card = 1 ∨ F.card = 2 →
    readout m (control m.cell F 2) = rawLevel2 (supportCode F))

/-- The exact returned pair in the source's 23 orientation. -/
def literalA23 : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(2010/5657 : ℝ), (9077/33942 : ℝ), (-2983/33942 : ℝ), (-306/5657 : ℝ), (1147/33942 : ℝ)],
    ![(3647/5657 : ℝ), (24865/33942 : ℝ), (2983/33942 : ℝ), (306/5657 : ℝ), (-1147/33942 : ℝ)],
    ![(-1704/5657 : ℝ), (1121/5657 : ℝ), (2825/5657 : ℝ), (1661/5657 : ℝ), (-1164/5657 : ℝ)],
    ![(-1943/5657 : ℝ), (2351/33942 : ℝ), (14009/33942 : ℝ), (3690/5657 : ℝ), (8131/33942 : ℝ)],
    ![(1943/5657 : ℝ), (-2351/33942 : ℝ), (-14009/33942 : ℝ), (1967/5657 : ℝ), (25811/33942 : ℝ)]]

/-- The exact killed response in the source 23 orientation. -/
def literalB23 : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(4191/11338 : ℝ), (3183/11338 : ℝ), (-504/5669 : ℝ), (-609/11338 : ℝ), (399/11338 : ℝ)],
    ![(7147/11338 : ℝ), (8155/11338 : ℝ), (504/5669 : ℝ), (609/11338 : ℝ), (-399/11338 : ℝ)],
    ![(-1047/5669 : ℝ), (1737/5669 : ℝ), (2784/5669 : ℝ), (1682/5669 : ℝ), (-1102/5669 : ℝ)],
    ![(-5053/11338 : ℝ), (-291/11338 : ℝ), (2381/5669 : ℝ), (7365/11338 : ℝ), (2603/11338 : ℝ)],
    ![(5053/11338 : ℝ), (291/11338 : ℝ), (-2381/5669 : ℝ), (3973/11338 : ℝ), (8735/11338 : ℝ)]]

end C109VenuePrime31

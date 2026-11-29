/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Period.Defs

/-!
# Case F, scalar part: definitions and the window data

The scalar objects of the all-forward exclusion, in the dimensionless variables of the
global-minimum window `(p, b, a, c, d)`: `U = 4/a²`, `z = b/a`, `w = c/a`, `P = p/a`, `D = d/a`,
`S = 1 + z`, `T = 1 + w`, `K = 1 + U`, `Z = z² + U`, `W = w² + U`.

## Main API

* `ffG a b` (the edge function, `8J = ∑ G(a_i, a_{i+1})`), `ffG2 U x y = G(ax, ay)/a²`
  (`ff_G_mul`), `ffFac x y z = (x + y)(y + z)/(y² + 4)` (the factor of an arc).
* `ffLogGap r = (r - r⁻¹)/2 - log r` and the exterior floor
  `ffFloor x r = 1 + x² r - x r log r/(r - 1)`.
* Physical row data of the stationarity rows: `ffCph` (four times a cost derivative), `ffMn`,
  `ffMm`, `ffMal`.
* Dimensionless row data: `ffQ`, `ffA`, `ffB`, `ffAlpha`, `ffN`, `ffM`, `ffHd`
  (`h = (P + z)(1 + z)/(z² + U)`), the Casimir `ffCas`.
* Centered data (the left row about the floor value `3/4`): `ffPhi`, `ffE0`, `ffR`, `ffL`, the
  residuals `ffResS` (`𝓔_Σ`), `ffResV` (`𝓔_v`), and the neighbour residual `ffResN`.
* `ffWin`: the physical window data that the period supplies; `ffDim`: its dimensionless form,
  with the reflection `ffDim.swap`.
-/

@[expose] public section

namespace SmoothedOctagon

/-! ### Edge function and factors -/

/-- The edge function
`G(a, b) = 3ab - 4 - (a² + b²) log(a + b) + (a² log(a² + 4) + b² log(b² + 4))/2`; the cost of an
all-forward period is `C = (√12/8) ∑ G(a_i, a_{i+1})`. -/
noncomputable def ffG (a b : ℝ) : ℝ :=
  3 * a * b - 4 - (a ^ 2 + b ^ 2) * Real.log (a + b) +
    (a ^ 2 * Real.log (a ^ 2 + 4) + b ^ 2 * Real.log (b ^ 2 + 4)) / 2

/-- The dimensionless edge function `G(ax, ay)/a²` with `U = 4/a²` (`g_U(x) = ffG2 U 1 x`). -/
noncomputable def ffG2 (U x y : ℝ) : ℝ :=
  3 * x * y - U - (x ^ 2 + y ^ 2) * Real.log (x + y) +
    (x ^ 2 * Real.log (x ^ 2 + U) + y ^ 2 * Real.log (y ^ 2 + U)) / 2

/-- The factor `q = (x + y)(y + z)/(y² + 4)` of an arc with active margin `y` between arcs with
active margins `x` and `z` (all switches forward). -/
noncomputable def ffFac (x y z : ℝ) : ℝ := (x + y) * (y + z) / (y ^ 2 + 4)

/-- `f(r) = (r - r⁻¹)/2 - log r`. -/
noncomputable def ffLogGap (r : ℝ) : ℝ := (r - r⁻¹) / 2 - Real.log r

/-- The exterior floor `F_x(r) = 1 + x² r - x r log r/(r - 1)`, used for `r > 1`. -/
noncomputable def ffFloor (x r : ℝ) : ℝ := 1 + x ^ 2 * r - x * r * Real.log r / (r - 1)

/-! ### Physical row data -/

/-- Four times the cost derivative at an active margin `y` with neighbours `x`, `z`:
`A = Cph b a c`, `B = Cph p b a`, `C = Cph a c d`. -/
noncomputable def ffCph (x y z : ℝ) : ℝ :=
  x + y + z - y ^ 2 * (1 / (x + y) + 1 / (y + z)) + y ^ 3 / (y ^ 2 + 4) -
    y * Real.log (ffFac x y z)

/-- The coefficient `M₁₁ = s²(4 - ab)(h - 1)/(a K_b)` of the left row, with `s = a + b`. -/
noncomputable def ffMn (a b h : ℝ) : ℝ := (a + b) ^ 2 * (4 - a * b) * (h - 1) / (a * (b ^ 2 + 4))

/-- The coefficient `M₁₂ = K²{a(q - 1) + (h - 1)(sq - a)}/(a s K_b)` of the left row. -/
noncomputable def ffMm (a b q h : ℝ) : ℝ :=
  (a ^ 2 + 4) ^ 2 * (a * (q - 1) + (h - 1) * ((a + b) * q - a)) / (a * (a + b) * (b ^ 2 + 4))

/-- The coefficient `K(hs - b)/(a K_b)` of `A` in the left row `R_L`. -/
noncomputable def ffMal (a b h : ℝ) : ℝ := (a ^ 2 + 4) * (h * (a + b) - b) / (a * (b ^ 2 + 4))

/-! ### Dimensionless row data -/

/-- `q = ST/K`. -/
noncomputable def ffQ (U z w : ℝ) : ℝ := (1 + z) * (1 + w) / (1 + U)

/-- The exterior factor `h = (P + z)(1 + z)/(z² + U)`. -/
noncomputable def ffHd (U z P : ℝ) : ℝ := (P + z) * (1 + z) / (z ^ 2 + U)

/-- `A = 1 + z + w - 1/S - 1/T + 1/K - log q`. -/
noncomputable def ffA (U z w : ℝ) : ℝ :=
  1 + z + w - 1 / (1 + z) - 1 / (1 + w) + 1 / (1 + U) - Real.log (ffQ U z w)

/-- `B = Zh/S + 1 - z²S/(Zh) - z²/S + z³/Z - z log h`. -/
noncomputable def ffB (U z h : ℝ) : ℝ :=
  (z ^ 2 + U) * h / (1 + z) + 1 - z ^ 2 * (1 + z) / ((z ^ 2 + U) * h) - z ^ 2 / (1 + z) +
    z ^ 3 / (z ^ 2 + U) - z * Real.log h

/-- `α = K(hS - z)/Z`. -/
noncomputable def ffAlpha (U z h : ℝ) : ℝ := (1 + U) * (h * (1 + z) - z) / (z ^ 2 + U)

/-- `n = S²(U - z)(h - 1)/Z`. -/
noncomputable def ffN (U z h : ℝ) : ℝ := (1 + z) ^ 2 * (U - z) * (h - 1) / (z ^ 2 + U)

/-- `m = (K²/(SZ)){q - 1 + (h - 1)(qS - 1)}`. -/
noncomputable def ffM (U z w h : ℝ) : ℝ :=
  (1 + U) ^ 2 / ((1 + z) * (z ^ 2 + U)) *
    (ffQ U z w - 1 + (h - 1) * (ffQ U z w * (1 + z) - 1))

/-- The Casimir `γ² = K²(4uv - E²)/(16U²)`. -/
noncomputable def ffCas (U u v E : ℝ) : ℝ := (1 + U) ^ 2 * (4 * u * v - E ^ 2) / (16 * U ^ 2)

/-! ### Centered data -/

/-- `Φ = f(S/2) + f(T/2) + f(4/K)`. -/
noncomputable def ffPhi (U z w : ℝ) : ℝ :=
  ffLogGap ((1 + z) / 2) + ffLogGap ((1 + w) / 2) +
    ffLogGap (4
  / (1 + U))

/-- `e₀ = 1 - K/8 + 1/K`. -/
noncomputable def ffE0 (U : ℝ) : ℝ := 1 - (1 + U) / 8 + 1 / (1 + U)

/-- The centered residual `r` of the left row, with `d = 3 - U`, `x = z - 1`, `H = h - 1`. -/
noncomputable def ffR (U z w h : ℝ) : ℝ :=
  ((3 - U) * (z - 1) * ((3 - U) + 2 * (z - 1)) +
      (h - 1) * ((3 - U) ^ 2 * ((z - 1) ^ 2 + 4 * (z - 1) + 2) + 8 * (3 - U) * (z - 1) * z +
        2 * (z - 1) ^ 2 * (8 + 4 * (z - 1) - (z - 1) ^ 2))) / (8 * (1 + z) * (z ^ 2 + U)) +
    (h - 1) ^ 2 * z * ((3 - U) + 4 * (z - 1) + (z - 1) ^ 2) / (2 * h * (z ^ 2 + U)) +
    (1 + U) * (1 + (1 + z) * (h - 1)) / (z ^ 2 + U) * ffPhi U z w - z * ffLogGap h

/-- The centered floor `L(z, h) = x(x + 2zH)/(4S²) + (zh/S) f(h)/H`; `F_{z/S}(h) = 3/4 + L(z, h)`.
-/
noncomputable def ffL (z h : ℝ) : ℝ :=
  (z - 1) * ((z - 1) + 2 * z * (h - 1)) / (4 * (1 + z) ^ 2) +
    z * h / (1 + z) * (ffLogGap h / (h - 1))

/-- The sum residual `𝓔_Σ = r - n/32 - (m - n) L(w, I)`, `I = T²/W`. -/
noncomputable def ffResS (U z w h : ℝ) : ℝ :=
  ffR U z w h - ffN U z h / 32 -
    (ffM U z w h - ffN U z h) * ffL w ((1 + w) ^ 2 / (w ^ 2 + U))

/-- The larger-norm residual `𝓔_v = r - n L(z, h) - m/64`. -/
noncomputable def ffResV (U z w h : ℝ) : ℝ :=
  ffR U z w h - ffN U z h * ffL z h - ffM U z w h / 64

/-- The neighbour residual `𝓔 = αA - B - n F_{z/S}(h) - m F_{w/T}(T²/W)`. -/
noncomputable def ffResN (U z w h : ℝ) : ℝ :=
  ffAlpha U z h * ffA U z w - ffB U z h - ffN U z h * ffFloor (z / (1 + z)) h -
    ffM U z w h * ffFloor (w / (1 + w)) ((1 + w) ^ 2 / (w ^ 2 + U))

/-! ### The window data -/

/-- **The physical window data** of a global minimum `a` of an all-forward competitive normal period
with `N ≥ 7`: the five consecutive active margins `(p, b, a, c, d)`, the normal multiplier's
coordinates `(u, v, E)` in the central prefix frame (`u = 8 d_{-1}`, `v = 8 d_0`, `E = 16 e_0`), the
three stationarity rows, the two exterior floors, the seven-entry cost bound (with `n = N - 7`
further copies of `G(a, a)`) and the Casimir cap `γ² ≤ 9193/50000` from the spectral cost
  comparison. -/
structure ffWin where
  /-- The minimum active margin at the centre of the forward window. -/
  a : ℝ
  /-- The active margin two arcs before the central arc. -/
  p : ℝ
  /-- The active margin immediately before the central arc. -/
  b : ℝ
  /-- The active margin immediately after the central arc. -/
  c : ℝ
  /-- The active margin two arcs after the central arc. -/
  d : ℝ
  /-- The incoming multiplier norm, scaled by eight. -/
  u : ℝ
  /-- The outgoing multiplier norm, scaled by eight. -/
  v : ℝ
  /-- The central multiplier pairing, scaled by sixteen. -/
  E : ℝ
  a_pos : 0 < a
  a_le_p : a ≤ p
  a_le_b : a ≤ b
  a_le_c : a ≤ c
  a_le_d : a ≤ d
  pb_lt : p * b < 4
  ab_lt : a * b < 4
  ac_lt : a * c < 4
  cd_lt : c * d < 4
  one_lt_h : 1 < ffFac p b a
  one_lt_q : 1 < ffFac b a c
  one_lt_k : 1 < ffFac a c d
  row0 : (a + b) * u + (a + c) * v - a * E = ffCph b a c
  rowL : ffMn a b (ffFac p b a) * u + ffMm a b (ffFac b a c) (ffFac p b a) * v =
    ffMal a b (ffFac p b a) * ffCph b a c - ffCph p b a
  rowR : ffMm a c (ffFac b a c) (ffFac a c d) * u + ffMn a c (ffFac a c d) * v =
    ffMal a c (ffFac a c d) * ffCph b a c - ffCph a c d
  floorL : ffFloor (b / (a + b)) (ffFac p b a) ≤ u
  floorR : ffFloor (c / (a + c)) (ffFac a c d) ≤ v
  cost : ∃ n : ℕ, √3 / 4 * (ffG a p + ffG p b + ffG b a + ffG a c + ffG c d + ffG d a +
    (n + 1) * ffG a a) ≤ octagonCost
  cap : (a ^ 2 + 4) ^ 2 * (4 * u * v - E ^ 2) / 256 ≤ 9193 / 50000

/-- **The dimensionless window data**: `U = 4/a²`, `z = b/a`, `w = c/a`, `P = p/a`,
`D = d/a`, with `h = ffHd U z P`, `k = ffHd U w D`, `q = ffQ U z w`. -/
structure ffDim where
  /-- The active margin at the centre, before normalization. -/
  a : ℝ
  /-- The reciprocal scale `4 / a²`. -/
  U : ℝ
  /-- The ratio `b / a` for the neighbouring arc on the left. -/
  z : ℝ
  /-- The ratio `c / a` for the neighbouring arc on the right. -/
  w : ℝ
  /-- The ratio `p / a` for the outer arc on the left. -/
  P : ℝ
  /-- The ratio `d / a` for the outer arc on the right. -/
  D : ℝ
  /-- The scaled incoming multiplier norm, which is invariant under normalization. -/
  u : ℝ
  /-- The scaled outgoing multiplier norm, which is invariant under normalization. -/
  v : ℝ
  /-- The scaled central multiplier pairing. -/
  E : ℝ
  a_pos : 0 < a
  U_eq : U = 4 / a ^ 2
  one_le_z : 1 ≤ z
  one_le_w : 1 ≤ w
  one_le_P : 1 ≤ P
  one_le_D : 1 ≤ D
  Pz_lt : P * z < U
  z_lt : z < U
  w_lt : w < U
  wD_lt : w * D < U
  one_lt_h : 1 < ffHd U z P
  one_lt_q : 1 < ffQ U z w
  one_lt_k : 1 < ffHd U w D
  row0 : (1 + z) * u + (1 + w) * v - E = ffA U z w
  rowL : ffN U z (ffHd U z P) * u + ffM U z w (ffHd U z P) * v =
    ffAlpha U z (ffHd U z P) * ffA U z w - ffB U z (ffHd U z P)
  rowR : ffM U w z (ffHd U w D) * u + ffN U w (ffHd U w D) * v =
    ffAlpha U w (ffHd U w D) * ffA U z w - ffB U w (ffHd U w D)
  floorL : ffFloor (z / (1 + z)) (ffHd U z P) ≤ u
  floorR : ffFloor (w / (1 + w)) (ffHd U w D) ≤ v
  cost : ∃ n : ℕ, √3 / 4 * (ffG a (a * P) + ffG (a * P) (a * z) + ffG (a * z) a +
    ffG a (a * w) + ffG (a * w) (a * D) + ffG (a * D) a + (n + 1) * ffG a a) ≤ octagonCost
  cap : ffCas U u v E ≤ 9193 / 50000

namespace ffDim

variable (W : ffDim)

theorem ff_q_comm (U z w : ℝ) : ffQ U z w = ffQ U w z := by unfold ffQ; ring

theorem ff_A_comm (U z w : ℝ) : ffA U z w = ffA U w z := by
  unfold ffA; rw [ff_q_comm]; ring

theorem ff_G_comm (x y : ℝ) : ffG x y = ffG y x := by unfold ffG; rw [add_comm x y]; ring

/-- The reflection `(z, P, u) ↔ (w, D, v)` of the window (an algebraic symmetry of the equations of
the same lift). -/
def swap : ffDim where
  a := W.a
  U := W.U
  z := W.w
  w := W.z
  P := W.D
  D := W.P
  u := W.v
  v := W.u
  E := W.E
  a_pos := W.a_pos
  U_eq := W.U_eq
  one_le_z := W.one_le_w
  one_le_w := W.one_le_z
  one_le_P := W.one_le_D
  one_le_D := W.one_le_P
  Pz_lt := by rw [mul_comm]; exact W.wD_lt
  z_lt := W.w_lt
  w_lt := W.z_lt
  wD_lt := by rw [mul_comm]; exact W.Pz_lt
  one_lt_h := W.one_lt_k
  one_lt_q := by rw [ff_q_comm]; exact W.one_lt_q
  one_lt_k := W.one_lt_h
  row0 := by rw [ff_A_comm]; linear_combination W.row0
  rowL := by rw [ff_A_comm]; linear_combination W.rowR
  rowR := by rw [ff_A_comm]; linear_combination W.rowL
  floorL := W.floorR
  floorR := W.floorL
  cost := by
    obtain ⟨n, hn⟩ := W.cost
    refine ⟨n, le_trans (le_of_eq ?_) hn⟩
    rw [ff_G_comm (W.a * W.D) (W.a * W.w), ff_G_comm (W.a * W.w) W.a,
      ff_G_comm (W.a * W.P) (W.a * W.z), ff_G_comm (W.a * W.z) W.a,
      ff_G_comm W.a (W.a * W.D), ff_G_comm W.a (W.a * W.P)]
    ring
  cap := by
    have h : ffCas W.U W.v W.u W.E = ffCas W.U W.u W.v W.E := by unfold ffCas; ring
    rw [h]; exact W.cap

end ffDim

end SmoothedOctagon

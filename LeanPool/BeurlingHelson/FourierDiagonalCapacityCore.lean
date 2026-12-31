/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierConcreteTerminal
public import LeanPool.BeurlingHelson.FourierStandardizedJoint
public import LeanPool.BeurlingHelson.M8Exponent

/-! # Explicit parameters for the diagonal induction -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalCapacity
open FourierM8Exponent FourierConcreteGates FourierConcreteTerminal
open FourierSmoothSelfCharge FourierSmoothGate FourierListCompression FourierListTermination
open FourierMeasureGates FourierJointSelector

/-- The depth bound `⌊20 M⌋ + 1`. -/
def diagonalDepth (M : ℝ) : ℕ := ⌊20*M⌋₊+1
/-- The integer `4 * diagonalDepth M + 2`. -/
def diagonalQ0 (M : ℝ) : ℕ := 4*diagonalDepth M+2
/-- The product `(diagonalDepth M + 1) * diagonalQ0 M`. -/
def diagonalP (M : ℝ) : ℕ := (diagonalDepth M+1)*diagonalQ0 M
/-- The covariance parameter `c^2 / (2 M^2)`. -/
def diagonalLambda (M c : ℝ) : ℝ := c^2/(2*M^2)
/-- The clipping parameter `m8delta M / (10 * diagonalP M * (levelCap M + 1))`. -/
def diagonalClip (M : ℝ) : ℝ := m8delta M/(10*(diagonalP M:ℝ)*((levelCap M:ℝ)+1))

/-- The exponential price `16 M / lam * (M * log ((1+ε)/ε))` of a compression step. -/
def stdCompressPrice (M lam ε : ℝ) : ℝ := 16*M/lam*(M*Real.log ((1+ε)/ε))
/-- The compression fraction `exp (-stdCompressPrice M lam ε)`. -/
def stdCompressFrac (M lam ε : ℝ) : ℝ := Real.exp (-stdCompressPrice M lam ε)
/-- The compression capacity, the ceiling of `20 / stdCompressFrac M lam ε`. -/
def stdCompressCapacity (M lam ε : ℝ) : ℕ := ⌈20/stdCompressFrac M lam ε⌉₊

/-- The compression price plus `jointD M (8 T) * M`, the price of an append step. -/
def stdAppendPrice (M lam ε : ℝ) (T : ℕ) : ℝ :=
  stdCompressPrice M lam ε+jointD M (8*(T:ℝ))*M
/-- The append fraction `exp (-stdAppendPrice M lam ε T)`. -/
def stdAppendFrac (M lam ε : ℝ) (T : ℕ) : ℝ := Real.exp (-stdAppendPrice M lam ε T)
/-- The append capacity, the ceiling of `20 / stdAppendFrac M lam ε T`. -/
def stdAppendCapacity (M lam ε : ℝ) (T : ℕ) : ℕ := ⌈20/stdAppendFrac M lam ε T⌉₊

/-- The compression capacity at the diagonal parameters, used as the bound on rows per level. -/
def diagonalR (M c : ℝ) : ℕ := stdCompressCapacity M (diagonalLambda M c) (diagonalClip M)
/-- The number of levels `levelCap M` times the per-level capacity `diagonalR M c`. -/
def diagonalJ (M c : ℝ) : ℕ := levelCap M*diagonalR M c
/-- The concrete gate capacity at list length `diagonalJ` and subset size `diagonalQ0`. -/
def diagonalT (M c : ℝ) : ℕ := concreteCapacity M (diagonalJ M c) (diagonalQ0 M)
/-- The append capacity at the diagonal parameters and gate count `diagonalT`. -/
def diagonalN (M c : ℝ) : ℕ := stdAppendCapacity M (diagonalLambda M c) (diagonalClip M)
    (diagonalT M c)
/-- The quantity `(diagonalJ M c + 1) ^ (diagonalDepth M + 1)`. -/
def diagonalB (M c : ℝ) : ℝ := ((diagonalJ M c:ℝ)+1)^(diagonalDepth M+1)
/-- The growth factor `64 (diagonalN + 2)^2 * diagonalB^2 + diagonalB` of the depth recursion. -/
def diagonalA (M c : ℝ) : ℝ := 64*((diagonalN M c:ℝ)+2)^2*(diagonalB M c)^2+diagonalB M c

/-- The additive phase cost per depth, `2π + Cedge * diagonalQ0 M * M * (1 - log (smoothEps (m8delta
M))) + 1`. -/
def diagonalD (M Cedge : ℝ) : ℝ :=
    2*Real.pi+Cedge*(diagonalQ0 M:ℝ)*M*(1-Real.log (smoothEps (m8delta M)))+1

theorem stdCompressCapacity_size (M lam ε : ℝ) :
    20≤(stdCompressCapacity M lam ε:ℝ)*stdCompressFrac M lam ε :=
  (div_le_iff₀ (Real.exp_pos _)).mp (Nat.le_ceil _)

theorem stdAppendCapacity_size (M lam ε : ℝ) (T : ℕ) :
    20≤(stdAppendCapacity M lam ε T:ℝ)*stdAppendFrac M lam ε T :=
  (div_le_iff₀ (Real.exp_pos _)).mp (Nat.le_ceil _)

theorem stdCompressCapacity_pos (M lam ε : ℝ) : 0<stdCompressCapacity M lam ε := by
  have hp : 0<20/stdCompressFrac M lam ε:=div_pos (by norm_num) (Real.exp_pos _)
  exact_mod_cast hp.trans_le (Nat.le_ceil (20/stdCompressFrac M lam ε))

theorem stdAppendCapacity_pos (M lam ε : ℝ) (T : ℕ) : 0<stdAppendCapacity M lam ε T := by
  have hp : 0<20/stdAppendFrac M lam ε T:=div_pos (by norm_num) (Real.exp_pos _)
  exact_mod_cast hp.trans_le (Nat.le_ceil (20/stdAppendFrac M lam ε T))

end FourierDiagonalCapacity


end
end FourierBank

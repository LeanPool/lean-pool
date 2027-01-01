/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Record

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.KArray
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Vertical
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Spectrum
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Field

/-! # Cabinet lines and matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open Square NSA Growth
open scoped Igneous

namespace Cabinet

/-- A lobby over the number field `k`: a kit, a proof that `k` is totally complex, and a bound `K0`
with `1 ≤ K0 ≼ 1`. -/
structure Lobby (k : NF) where
  /-- The kit of the number field `k` carried by the lobby. -/
  kit : (k).kits
  complex : ★[k := k](NumberField.IsTotallyComplex k.K)
  /-- The bound `K0`, satisfying `1 ≤ K0` and `K0 ≼ 1` by `bound_K0`. -/
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1

/-- The ambient with field `k`, and the kit, complexity, `K0` and bound of the lobby `a`. -/
abbrev Lobby.ambient {k : NF} (a : Lobby k) : Ambient where
  k := k
  kit := a.kit
  complex := a.complex
  K0 := a.K0
  bound_K0 := a.bound_K0

section Instruments
variable (k : NF) (L Ω : Obj.{0}) [i : HFinite L]

open scoped Classical in
/-- The internal spectrum object on `k.K` indexed by `L` and `Ω`. -/
@[internal] def Rack : Obj.{0} :=
  ★(letI := i; letI := Fintype.ofFinite L; Spectral.Spectrum k.K L Ω)

variable {k L Ω}

open scoped Classical in
/-- The denominator of the spectrum rack `s` as an internal natural number. -/
@[internal] def den (s : Rack k L Ω) : ℕˢ := ★(letI := i; letI := Fintype.ofFinite L; s.den)

open scoped Classical in
/-- The matrix of the spectrum rack `s` at the function `f`. -/
@[internal] def matrix (s : Rack k L Ω) (f : Ω ⟶ᵢ k.K) : k.mat L L :=
    ★(letI := i; letI := Fintype.ofFinite L; s.mat f)

end Instruments

end Cabinet

/-- A station equipped with EC job, and choice of spectral presentation.
Users may produce these with station definitionally matching their own
(notably from Archive). -/
structure Cabinet extends Settings where
  /-- The elliptic curve environment `EC.Env` of the cabinet. -/
  E : EC.Env
  /-- The lobby over the field `Igneous.field E` attached to the cabinet's environment. -/
  toLobby : Cabinet.Lobby (Igneous.field E)
  fits : Fits toLobby.ambient toSettings
  /-- The dock for the data formed from `toLobby.ambient`, `toSettings` and `fits`. -/
  dock : Dock ⟨toLobby.ambient,toSettings,fits⟩
  /-- The object `Ω` in universe zero, required to be nonempty and `HFinite`. -/
  Ω : Obj.{0}
  [seats : HFinite Ω]
  [stock : Nonempty Ω]
  /-- The rack over the field of `E` with data `L` and index object `Ω`. -/
  rack : Cabinet.Rack (Igneous.field E) L Ω
  depth : u.Mod (Igneous.depthN E)
  space : G.Tiny (hlog (hcard Ω) / n)
  loss : G.Tiny (hlog (Cabinet.den rack) / n)

namespace Cabinet

attribute [instance] seats stock

variable (C : Cabinet)

/-- The station of the dock of the cabinet. -/
abbrev z : Station := C.dock.station

instance : Pages C.z.toPlates := C.z.pages
instance : PricePage C.z.toPlates := C.z.price_page
instance : C.G.Pocket := C.z.pocket
instance : C.z.C.Compact := C.z.compact
instance (g : Scale) [Fact (g < C.G)] : Arena.BoxCompact (C.z.C.views g) := C.z.box g

example : C.z.C.Compact := inferInstance

/-- The number field `Igneous.field C.E` of the cabinet. -/
abbrev k : NF := Igneous.field C.E
/-- The job `Igneous.job C.E` of the cabinet. -/
abbrev job := Igneous.job C.E

/-- Lines of the cabinet: internal maps from `C.Ω` to the field `C.k.K`. -/
@[internal] abbrev Line : Obj.{0} := C.Ω ⟶ᵢ C.k.K

/-- The matrix of the line `f`, given by the cabinet rack. -/
@[internal] abbrev mat (f : C.Line) : C.z.mat := matrix C.rack f

/-- The constant line with value `x`. -/
@[internal] def const (x : C.k.K) : C.Line := ★(fun _ => x)

/-- The line `f` is bright when it is nonzero at every index. -/
@[internal] def Bright (f : C.Line) : Prop := ∀ i, f i ≠ 0

section
variable {k : NF} {I : Obj.{0}}
/-- Scalar multiplication of internal `k.K`-valued functions on `I` by elements of `k.K`. -/
scoped instance : SMul k.K (I ⟶ᵢ k.K) := ⟨fun x y => ★(x • y)⟩
/-- Pointwise hypernatural powers of internal `k.K`-valued functions on `I`. -/
scoped instance : Pow (I ⟶ᵢ k.K) ℕˢ := ⟨fun x n => ★(x ^ n)⟩
end

attribute [local instance] Fintype.ofFinite

theorem mat_zero : C.mat 0 = 0 := by standardize; simp
theorem mat_one : C.mat 1 = 1 := by
  standardize
  classical
  rw [map_one]
theorem mat_add (x y : C.Line) : C.mat (x+y) = C.mat x + C.mat y := by standardize; simp
theorem mat_mul (x y : C.Line) : C.mat (x*y) = C.mat x * C.mat y := by standardize; simp

theorem mat_const (x : C.k.K) : C.mat (C.const x) = C.z.scalar x := by
  have : C.const x = x • (1 : C.Line) := by standardize; simp [Pi.smul_def]
  rw [this, Params.scalar, ← C.mat_one]
  standardize
  classical
  rw [map_smul]

variable {C}
theorem Bright.mul {x y : C.Line} (hx : C.Bright x) (hy : C.Bright y) :
    C.Bright (x*y) := by standardize with hx hy; exact fun _ => mul_ne_zero (hx _) (hy _)

theorem bright_one (C : Cabinet) : C.Bright 1 := by standardize; simp

theorem Bright.inv {x : C.Line} (hx : C.Bright x) : C.Bright x⁻¹ := by
  standardize with hx; exact fun _ => inv_ne_zero (hx _)

theorem Bright.inv_mul {x : C.Line} (hx : C.Bright x) : x⁻¹*x = 1 := by
  standardize with hx; funext i; exact inv_mul_cancel₀ (hx _)

theorem Bright.full {x : C.Line} (hx : C.Bright x) : C.z.Full (C.mat x) := by
  have e : C.mat x⁻¹ * C.mat x = 1 := by rw [← C.mat_mul,hx.inv_mul,C.mat_one]
  generalize C.mat x⁻¹ = A at e
  standardize with e
  intro v w h
  simpa only [Matrix.mulVec_mulVec,e,Matrix.one_mulVec] using congrArg A.mulVec h

end Cabinet
end OAI.NumberTheory.RankCircuits.MW

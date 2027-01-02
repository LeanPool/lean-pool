/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Simple
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Rescale

/-! # Normalized flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet}

/-- Cut on `X`. Uses **normalized length**. -/
@[ext] structure NC (X : C.Ob) where
  /-- The underlying cut, at most the full cut of `X`. -/
  val : C.Cut
  le : val ≤ X.full

variable {X : C.Ob}

namespace NC

theorem val_injective : Function.Injective (val : NC X → _) := fun _ _ => NC.ext

instance : LE (NC X) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (NC X) := ⟨fun a b => a.val < b.val⟩
instance : Max (NC X) := ⟨fun a b => ⟨_, sup_le a.le b.le⟩⟩
instance : Min (NC X) := ⟨fun a b => ⟨a.val ⊓ b.val, inf_le_left.trans a.le⟩⟩

instance : Lattice (NC X) :=
  val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (NC X) where
  top := ⟨X.full, le_rfl⟩
  le_top a := a.le
  bot := ⟨⊥, bot_le⟩
  bot_le a := (bot_le : (⊥ : C.Cut) ≤ a.val)

variable [C.Length]

instance : ValLat (NC X) where
  len a := Rescale.factor X.rk⁻¹ * len a.val
  len_mono _ _ h := mul_le_mul_of_nonneg_left (len_mono h) (Rescale.factor_pos _).le
  len_val a b := by
    change _ * len (a.val ⊓ b.val) + _ * len (a.val ⊔ b.val) =
      _ * len a.val + _ * len b.val
    rw [← mul_add, len_val, mul_add]

theorem len_factor (a : NC X) : len a = Rescale.factor X.rk⁻¹ * len a.val := rfl

/-- The equivalence of normalized cuts of `X` with the rescaled interval of cuts below `X.full`, by
rank inverse. -/
def rescaled (X : C.Ob) : NC X ≃ Rescale X.rk⁻¹ (Set.Iic X.full) where
  toFun a := ⟨⟨a.val, a.le⟩⟩
  invFun b := ⟨_, b.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [C.Complete]

instance : MetricSpace (NC X) :=
  MetricSpace.induced (rescaled X) (rescaled X).injective inferInstance

instance : CompleteSpace (NC X) :=
  let e : NC X ≃ᵤ Rescale X.rk⁻¹ (Set.Iic X.full) :=
    ⟨rescaled X, Isometry.uniformContinuous (fun _ _ => rfl),
      Isometry.uniformContinuous (fun _ _ => rfl)⟩
  e.completeSpace_iff.mpr inferInstance

instance : RankLat (NC X) :=
  RankLat.of _ (by rw [len_factor]; change _ * len (⊥ : C.Cut) = _; rw [Cut.len_bot, mul_zero])
    fun a b => by
      change Rescale.factor X.rk⁻¹ * d1 a.val b.val = _
      simp only [d1, gap, len_factor, mul_add, mul_sub]; rfl

end NC

/-- Construct a normalized cut by clipping to the ambient. -/
def Ob.nc (X : C.Ob) (U : C.Cut) : NC X := ⟨U ⊓ X.full, inf_le_right⟩

/-- A normalized flag, with the host packaged. -/
structure NFlag (C : Sheet) [C.Length] [C.Complete] where
  /-- The object on which the flag lives. -/
  host : C.Ob
  /-- The flag of normalized cuts on the host. -/
  val : F (NC host)

variable [C.Length] [C.Complete]

namespace NFlag

/-- Extract value at a potentially different host (dummy zero otherwise). -/
def valAt (x : C.NFlag) (X : C.Ob) : F (NC X) := by
  classical
  exact if h : x.host = X then h ▸ x.val else 0

/-- The cut of a normalized flag at score `t`. -/
def cut (x : C.NFlag) (t : ℝ) : C.Cut := (OAI.NumberTheory.HeckeWeil.AR.cut x.val t : NC x.host).val

instance : LE C.NFlag where
  le x y := x.host = y.host ∧ x.val ≤ y.valAt x.host

instance : Min C.NFlag := ⟨fun x y => ⟨_, x.val ⊓ y.valAt x.host⟩⟩
instance : Max C.NFlag := ⟨fun x y => ⟨_, x.val ⊔ y.valAt x.host⟩⟩

instance : Add C.NFlag := ⟨fun x y => ⟨_, cadd x.val (y.valAt x.host)⟩⟩
instance : SMul ℝ C.NFlag := ⟨fun t x => ⟨_, dil t x.val⟩⟩

open scoped unitInterval

/-- The chord of two flags `x`, `y` at parameter `t` in `[0, 1]`. -/
def mix (x y : C.NFlag) (t : I) : C.NFlag :=
  ⟨_, chord x.val (y.valAt x.host) t⟩

/-- The flag `x` shifted by `t`. -/
def shift (x : C.NFlag) (t : ℝ) : C.NFlag :=
  ⟨_, OAI.NumberTheory.HeckeWeil.AR.shift x.val t⟩

/-- The flag `x` clipped to the interval `[a, b]`. -/
def clip (x : C.NFlag) (a b : ℝ) : C.NFlag :=
  ⟨_, OAI.NumberTheory.HeckeWeil.AR.clip x.val a b⟩

/-- The flag `x` is simple. -/
def Simple (x : C.NFlag) : Prop := OAI.NumberTheory.ShaFiniteness.Simple x.val
/-- The flag `x` is supported in the interval `[a, b]`. -/
def InCap (x : C.NFlag) (a b : ℝ) : Prop := OAI.NumberTheory.HeckeWeil.AR.InCap a b x.val

/-- The mean of the flag, its length. -/
def mean (x : C.NFlag) : ℝ := len x.val
/-- The size of the underlying flag. -/
def size (x : C.NFlag) : ℝ := OAI.NumberTheory.HeckeWeil.AR.size x.val

/-- The `d₁` distance between two flags on the host of `x`. -/
def d₁ (x y : C.NFlag) : ℝ := d1 x.val (y.valAt x.host)
/-- The `d₂` distance between two flags on the host of `x`. -/
def d₂ (x y : C.NFlag) : ℝ := dist x.val (y.valAt x.host)
/-- The gap between two flags on the host of `x`. -/
def gap (x y : C.NFlag) : ℝ := OAI.NumberTheory.HeckeWeil.AR.gap x.val (y.valAt x.host)
/-- The pairing of two flags on the host of `x`. -/
def pair (x y : C.NFlag) : ℝ := OAI.NumberTheory.HeckeWeil.AR.pair x.val (y.valAt x.host)

/-- Law of scores of `y` minus scores of `x`. -/
def displ (x y : C.NFlag) : MeasureTheory.Measure ℝ :=
  OAI.NumberTheory.HeckeWeil.AR.displ x.val (y.valAt x.host)

/-- The call of `x` against `y` at `t`. -/
def call (x y : C.NFlag) (t : ℝ) : ℝ :=
  OAI.NumberTheory.HeckeWeil.AR.call x.val (y.valAt x.host) t

/-- The measure on `ℝ` of the displacement law of the flag `x`. -/
def law (x : C.NFlag) : MeasureTheory.Measure ℝ := OAI.NumberTheory.HeckeWeil.AR.displ 0 x.val

end NFlag

namespace Ob

/-- The anchor flag on `X` at score `t`. -/
def anchor (X : C.Ob) (t : ℝ) : C.NFlag := ⟨X, OAI.NumberTheory.HeckeWeil.AR.anchor t⟩

/-- The indicator flag on `X` of the cut `U`. -/
def indic (X : C.Ob) (U : C.Cut) : C.NFlag := ⟨X, OAI.NumberTheory.ShaFiniteness.indic (X.nc U)⟩

/-- A chosen flag on the normalized cuts of `X` whose cuts at each `t` are `g t`. -/
def buildNF (X : C.Ob) (g : ℝ → C.Cut) : F (NC X) :=
  @Classical.epsilon _ ⟨0⟩ fun z => ∀ t, (OAI.NumberTheory.HeckeWeil.AR.cut z t : NC X).val = g t

/-- The normalized flag on `X` with cuts `g t`. -/
def flag (X : C.Ob) (g : ℝ → C.Cut) : C.NFlag := ⟨X, X.buildNF g⟩

/-- The flag on `X` whose cut at `t` is the join over `i ∈ s` of the cuts of `x i`. -/
def joinF (X : C.Ob) {ι : Type*} (s : Finset ι) (x : ι → C.NFlag) : C.NFlag :=
  X.flag fun t => s.sup fun i => (x i).cut t

end Ob

/-- Push along an isomorphism. -/
def Arr.act (f : C.Arr) (x : C.NFlag) : C.NFlag :=
  f.tgt.flag fun t => f.map (x.cut t)

namespace NFlag

variable [C.Tensor] [C.Rectangle]

/-- The flag `x` extended on the right by the full cut of `Y`. -/
def rr (x : C.NFlag) (Y : C.Ob) : C.NFlag :=
  (x.host * Y).flag fun t => x.cut t * Y.full

/-- The flag `y` extended on the left by the full cut of `X`. -/
def ll (y : C.NFlag) (X : C.Ob) : C.NFlag :=
  (X * y.host).flag fun t => X.full * y.cut t

/-- External sum. -/
instance : Mul C.NFlag := ⟨fun x y => x.rr y.host + y.ll x.host⟩

omit [C.Rectangle] in
instance : One C.NFlag := ⟨(1 : C.Ob).anchor 0⟩

end NFlag
end OAI.NumberTheory.BSD.RADCOM.Sheet

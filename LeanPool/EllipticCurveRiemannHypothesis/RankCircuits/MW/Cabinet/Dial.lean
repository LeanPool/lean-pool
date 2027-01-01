/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Cabinet.Erode
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HGridArray
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Blue
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Flame
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Dials, tests and loops -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

open EC Tariff

section
variable (E : Env)

/-- Dials: the internal grid `HGrid (Igneous.masterN E)`. -/
abbrev Dial := HGrid (Igneous.masterN E)
/-- Cards: internal maps from dials to the field of the environment. -/
abbrev Card := Dial E ⟶ᵢ (Igneous.field E).K

/-- The internal object of spectral tests on the job of `E`. -/
@[internal] abbrev Test : Obj := ★[j := Igneous.job E](Spectral.Test j)

/-- The basic test of the job at the Boolean `b`. -/
@[internal] def standardTest (b : Hy Bool) : Test E :=
  ★[j := Igneous.job E](Spectral.basic j b)

variable {E}

/-- The proposition that the spectral test `t` is blue. -/
@[internal] def Blue (t : Test E) := ★(Spectral.Test.Blue t)
/-- The card read off from the test `t`. -/
@[internal] def key (t : Test E) : Card E := ★(Spectral.Test.read t)

theorem standard_blue (E : Env) (b : Hy Bool) : Blue (standardTest E b) := by
  standardize; exact Spectral.basic_blue _ _

end

variable (C : Cabinet)

/-- Loops: internal maps from `C.Ω` to dials. -/
abbrev Loop := C.Ω ⟶ᵢ Dial C.E

/-- The line `f ∘ x` obtained by drawing the card `f` along the loop `x`. -/
@[internal] def draw (x : C.Loop) (f : Card C.E) : C.Line := ★(f ∘ x)
/-- The line obtained by drawing the key of the test `t` along the loop `x`. -/
@[internal] def probe (x : C.Loop) (t : Test C.E) : C.Line := C.draw x (key t)

/-- The line probed along `x` by the standard test at the Boolean `b`. -/
@[internal] def basic (x : C.Loop) (b : Bool) : C.Line := C.probe x (standardTest _ (std b))

theorem bright_probe (x : C.Loop) (t : Test C.E) : C.Bright (C.probe x t) := by
  standardize; exact fun i => t.read_ne (x i)

/-- The tariff `(j.k ^ 100) • j.reserve` for the job `j`. -/
@[internal] def reserve : Tariff C.k := ★[j := C.job]((j.k ^ 100) • j.reserve)

theorem reserve_nn : 0 ≤ C.reserve := by
  standardize; exact nsmul_nonneg (Job.reserve_nonneg _) _

theorem reserve_tiny : C.G.Tiny (C.reserve.deg / C.n) := by
  have e : C.reserve.deg ≤ (Igneous.depthN C.E : ℝˢ)^100 * std (1 + 2*(C.E.C : ℝ)^2) := by
    standardize
    rw [← Divisor.degree_apply,map_nsmul,nsmul_eq_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Job.reserve_deg _) (by positivity)
  trop [deg_nn C.reserve_nn,C.depth]

theorem sign_probe (x : C.Loop) {t} (b : Blue t) : C.Sign C.reserve (C.probe x t) := by
  standardize with b
  intro i
  apply Job.reserve_cost
  rw [Nat.cast_pow]; exact (b _).clear

theorem quiet_probe (g : Scale) (x : C.Loop) {t} (b : Blue t) : C.Quiet g (C.probe x t) :=
  (C.sign_probe x b).quiet (by rw [posD_eq C.reserve_nn]; trop [C.reserve_tiny])

theorem price_probe (x : C.Loop) {t} (b : Blue t) :
    C.G.Tiny (C.z.price (C.mat (C.probe x t))) := by
  trop [(C.sign_probe x b).price C.reserve_nn, C.reserve_tiny]

theorem works_probe (x : C.Loop) {t} (b : Blue t) : C.Works (C.probe x t) :=
  ⟨C.quiet_probe _ x b, C.bright_probe x t⟩

theorem quiet_basic (g x b) : C.Quiet g (C.basic x b) := C.quiet_probe g x (standard_blue ..)
theorem works_basic (x b) : C.Works (C.basic x b) := C.works_probe x (standard_blue ..)

theorem probe_ver {s} (l : C.z.Live s) (x : C.Loop) {t} (b : Blue t) :
    (C.play s (C.probe x t)).hom = C.z.ver s (C.mat (C.probe x t)) := by
  rw [(C.works_probe x b).sound l,listen_ver l (C.works_probe x b).soft
      (by trop [C.price_probe x b])]

end OAI.NumberTheory.RankCircuits.MW.Cabinet

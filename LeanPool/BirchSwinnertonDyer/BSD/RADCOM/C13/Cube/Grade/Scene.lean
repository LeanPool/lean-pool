/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Cube.Grade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Bundled assumptions of Grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

/-- The bundled assumptions of the grading step: tower, coefficient systems, groups, mix data and
outputs. -/
structure Scene where
  /-- The tower of the scene. -/
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  /-- The bridge structure on the tower `T`. -/
  [bridge : T.Bridge]
  /-- The first coefficient system of the scene. -/
  W : Coh
  /-- The second coefficient system, the target of the strong map `i`. -/
  D : Coh
  /-- The coordinate structure on `W`. -/
  [cw : W.Coords]
  /-- The coordinate structure on `D`. -/
  [cd : D.Coords]
  [tw' : W.TorComplete]
  [td : D.TorComplete]
  [sw : W.Scaled]
  [sd : D.Scaled]
  /-- The good set of primes. -/
  Ps : GoodSet
  [rw' : W.RRegular Ps]
  [rd : D.RRegular Ps]
  /-- The quaternion group parameter of the scene. -/
  G : QGroup
  /-- The strong map from `W` to `D`. -/
  i : W.Strong D
  [ci : i.Coords]
  /-- The tests for the tower into `W.N`. -/
  Q : Tests T W.N
  /-- The rotation over the base of `W` evaluated at `Ps`. -/
  R : Rotation (W.evalBase Ps) G
  /-- The real constant `K` used in the axis conditions. -/
  K : ℝ
  /-- The number of components of the mixed system. -/
  n : ℕ
  /-- The mixed system from `T` to `D` with `n` components. -/
  M : Mix T D n
  [core : M.Core]
  [energy : M.Energy]
  /-- The chosen component index of the mix. -/
  j : Fin n
  /-- The output of the renewal step. -/
  o : Renew.Output W D Ps G T
  /-- The number of posts. -/
  d : ℕ
  /-- The phase data into `W`. -/
  v : PhaseV T W Ps G
  /-- The vertical system from `T` to `D`. -/
  V : Vertical T D
  /-- The tests for the tower into `D.N`. -/
  Q' : Tests T D.N
  /-- The phase data into `D`. -/
  s : PhaseV T D Ps G
  /-- The post chosen for each of the `d` indices. -/
  p : Fin d → Post n
  /-- The box of the scene. -/
  B : Box
  /-- The rational tail threshold for vertical widths. -/
  ta : ℚ
  /-- The rational tail threshold for horizontal widths. -/
  tw : ℚ
  /-- The first pen of the scene, valued in `D.C`. -/
  A : Pen T D.C
  /-- The second pen of the scene, valued in `D.C`. -/
  F : Pen T D.C
  /-- The arrow of `D.G` at each width. -/
  g : HMat ℕ → D.G.Arr
  axis : Axis i Q R K M j o (d := d) v V Q' s
  ok : PostsOK p j
  ta_pos : 0 < ta
  tw_pos : 0 < tw
  bh : 0 < B.h
  panel : Panel M (V.pen B B.mass) p ta tw A F
  relay : Relay s M o.J p B ta tw A g

attribute [scoped instance] Scene.laws Scene.levels Scene.bridge Scene.cw Scene.cd Scene.tw'
    Scene.td Scene.sw Scene.sd Scene.rw' Scene.rd Scene.ci Scene.core Scene.energy

namespace Scene

variable (s : Scene)

/-- The marks of the scene's posts. -/
abbrev m := marks s.p
/-- The reference pens of the posts. -/
abbrev H := refs s.M s.p
/-- The covariance of the reference frame. -/
abbrev Cov := (refFrame s.p).qinc.cov
/-- The source pen of the scene at the box and tails. -/
abbrev P := source s.s s.p s.B s.ta s.tw
/-- The seed cut at the posts and box. -/
abbrev cut := seedCut s.s s.p s.B
/-- The lifting data between the pens `A`, `H` and `F`. -/
abbrev lifts := Lift s.A s.H s.F
/-- The `From` data of the scene's output at the tails. -/
abbrev fromP := From s.p s.o.J s.ta s.tw s.g

/-- Profile uniformly a test. -/
structure Test (f : Profile s.G) : Prop where
  lsc : f.Lsc
  le : f ≤ s.B.profile
  old {a : HMat ℕ} : a.DP (Y s.d) → (s.v.phase a).Test f
  new {a : HMat ℕ} : a.DP (Y s.d) → (s.s.phase a).Test f

end Scene

open scoped Quaternion

/-- Where `f₀ < f₁`, the translation `z.s` lies within `ε` of `q`. -/
def Close {G : QGroup} (f₀ f₁ : Profile G) (ε : ℝ) (q : ℍ) : Prop :=
  0 ≤ ε ∧ ∀ z, f₀ z < f₁ z → ‖z.s - q‖ ≤ ε

/-- A finite monotone chain of profiles from 0 to the box profile, with a rational quaternion close
to each step. -/
structure Tiling (s : Scene) (ε : ℝ) where
  /-- The number of steps recorded for the tiling. -/
  n : ℕ
  /-- The monotone sequence of profiles. -/
  f : ℕ → Profile s.G
  /-- The rational quaternion close to each step. -/
  q : ℕ → Fin 4 → ℚ
  test (k) : s.Test (f k)
  mono : Monotone f
  initial : f 0 = 0
  final : f n = s.B.profile
  lower : ∀ k < n, s.B.nuLo ≤ ‖quat (q k)‖ ^ 2
  close (k) : Close (f k) (f (k+1)) ε (quat (q k))

/-- Theorem interface for the existence of tilings at every scale `ε`. -/
class TilingTheory : Prop where
  tiles (s : Scene) {ε : ℝ} : 0 < ε → Nonempty (Tiling s ε)

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

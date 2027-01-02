/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.PadicAbsoluteValue

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Tripods
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PF.Menu
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Config.Cost
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Defs

/-! # TPM flavors, decks, panels and boards -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

namespace OAI.NumberTheory.RankCircuits.Config.Flavor

/-- Snowflake puts l¹ costs in HW.T tariff formalism. -/
def snow : AbsoluteValue ℂ ℝ where
  toFun x := Real.sqrt ‖x‖
  map_mul' x y := by rw [norm_mul, Real.sqrt_mul (norm_nonneg _)]
  nonneg' _ := Real.sqrt_nonneg _
  eq_zero' x := by rw [Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero]
  add_le' x y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (norm_add_le x y).trans ?_⟩
    rw [add_sq, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

/-- Data family, bundled for nicer reduction of type-class instances. -/
structure Gear (K : Type) [Field K] where
  /-- The coefficient field bundled with this data family. -/
  L : Type
  [field : Field L]
  /-- The real-valued absolute value on the field `L`. -/
  av : AbsoluteValue L ℝ
  /-- Boolean flag attached to `av`, recording whether it is nonarchimedean. -/
  na : Bool
  /-- Real constant of the flavor, divided by `t` to give the price parameter. -/
  k : ℝ
  /-- Embedding of `K` into `L` for each element `σ` of `Arch K`. -/
  emb : Arch K → K →+* L
  /-- The tariff over `L` assigned to each positive integer `t`. -/
  tariff : ℕ+ → OAI.NumberTheory.HeckeWeil.T.Tariff L

attribute [instance] Gear.field

/-- The coefficient data of each flavor: field, absolute value, archimedean status, exponent,
embedding and tariff. -/
abbrev gear : Flavor K → Gear K
| .cold =>
  { L := ℂ
    av := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ
    na := true
    k := 0
    emb := id
    tariff := fun _ => OAI.NumberTheory.HeckeWeil.T.Tariff.cold ℂ }
| .fin v =>
  { L := Cp v.1
    av := cpAbsoluteValue v.1
    na := true
    k := 1
    emb := fun _ => v.2
    tariff := fun t => {
      abv := cpAbsoluteValue v.1
      arch := False
      ultra := fun _ => IsUltrametricDist.norm_add_le_max
      lam := 1 / (t : ℝ)
      pos := by positivity } }
| .arch σ =>
  { L := ℂ
    av := NormedField.toAbsoluteValue _
    na := false
    k := 1
    emb := fun _ => σ
    tariff := fun t => {
      abv := snow
      arch := True
      ultra := fun h => (h trivial).elim
      lam := 2 / (t : ℝ)
      pos := by positivity } }

variable (v : Flavor K)

/-- The coefficient field of the flavor. -/
abbrev L : Type := v.gear.L
/-- The absolute value of the flavor. -/
abbrev av : AbsoluteValue v.L ℝ := v.gear.av
/-- Whether the flavor is non-archimedean. -/
abbrev na : Bool := v.gear.na
/-- The real exponent `k` of the flavor. -/
abbrev k : ℝ := v.gear.k
/-- The embedding of `K` into the flavor's field, given an archimedean embedding. -/
abbrev emb : Arch K → K →+* v.L := v.gear.emb
/-- The tariff of the flavor at each level. -/
abbrev tariff : ℕ+ → OAI.NumberTheory.HeckeWeil.T.Tariff v.L := v.gear.tariff

/-- Log norm, max or ℓ¹. -/
def mass {X : Type} (T : X → v.L) : ℝ :=
  Real.log (if v.na then ⨆ x, v.av (T x) else ∑ᶠ x, v.av (T x))

end OAI.NumberTheory.RankCircuits.Config.Flavor

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits.Config (Flavor)

/-- A scene together with an apartment over `E` and tripods. -/
structure Deck (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The underlying scene. -/
  S : Scene
  /-- The distinguished apartment. -/
  a : S.Apt E
  /-- The tripods of the scene. -/
  tripods : Sharp.Tripods S

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

/-- Fixed cold reference price. -/
structure Primer (D : Deck E) (K : Type) [Field K] where
  /-- The chosen element of `Arch K` used as the reference. -/
  σ₀ : Arch K
  /-- The fixed cold reference price over `ℂ` on the deck sites. -/
  cold : QPrice D.S.Site (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
  hom {X : Type} [Finite X] (L : Layout D.S.Site X) (T) {r : ℝ} (hr : 0 < r) :
    cold.real (L.map (r • ·)) T = r * cold.real L T
  step {a b : D.S.Site} {d} (h : Scene.Step a b d) : cold.dist a b = d

/-- Cold quote on tensor over K. -/
def Primer.cost (P : Primer D K) {X : Type} [Finite X] (L : Layout D.S.Site X) (T : X → K) :
    ℝ := P.cold.real L (P.σ₀ ∘ T)

/-- One price (at given flavor and temperature). -/
structure Panel (P : Primer D K) (v : Flavor K) (t : ℕ+) where
  /-- The price on deck sites at flavor `v` and parameter `v.k / t`. -/
  price : QPrice D.S.Site v.av v.na (v.k / (t : ℝ))
  /-- The underlying price on the floor space, for the tariff `v.tariff t`. -/
  base : OAI.NumberTheory.HeckeWeil.T.Price (FloorSpace E) (v.tariff t)
  rest {X : Type} [Finite X] (L : Layout (FloorSpace E) X) (T) :
    price.real (L.map D.a.site) T = base.real L T
  inv {X : Type} [Finite X] (L : Layout (FloorSpace E) X) (T)
    (f : FloorSpace E → FloorSpace E) (hf : Isometry f) :
    base.real (L.map f) T = base.real L T
  shift {X : Type} [Finite X] (L : Layout D.S.Site X) (T) (r : ℝ) :
    price.real (L.map (Scene.shift r)) T = price.real L T
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout D.S.Site Y) (T)
    {a b : D.S.Site} {d} (h : Scene.Step a b d) :
    price.real ((Layout.atom b X).prod L) T ≤
      price.real ((Layout.atom a X).prod L) T + d * Real.log (Nat.card X)
  dist (x y : FloorSpace E) :
    price.dist (D.a.site x) (D.a.site y) = dist x y + (if v.na then 0 else 1 / (t : ℝ))
  dom {X : Type} [Finite X] (L : Layout D.S.Site X) (T : X → K) :
    price.real L (v.emb P.σ₀ ∘ T) ≤ P.cost L T + v.k / (t : ℝ) * v.mass (v.emb P.σ₀ ∘ T)
  cold (h : v = .cold) {X : Type} [Finite X] (L : Layout D.S.Site X) (T) :
    price.real L T = P.cold.real L ((show v.L = ℂ from congrArg Flavor.L h) ▸ T)

namespace Panel
variable {P : Primer D K} {v : Flavor K} {t : ℕ+} (p : Panel P v t)

/-- The state at level `t` with the price of `p`. -/
def state : PF.State D.S v.av v.na v.k where
  t := t.val
  pos := t.property
  price := p.price

/-- Quote on tensor over K. -/
def cost {X : Type} [Finite X] (L : Layout D.S.Site X) (T : X → K) : ℝ :=
  p.price.real L (v.emb P.σ₀ ∘ T)

end Panel

variable [NumberField K]

/-- Thermal prices, means and product formula. -/
structure Board (D : Deck E) (K : Type) [Field K] [NumberField K]
    extends Primer D K where
  /-- The mean over panels at flavor `v` and temperature `t`. -/
  μ (v : Flavor K) (t : ℕ+) : Mean (Panel toPrimer v t)
  bounded (v : Flavor K) (t : ℕ+)
    {X : Type} [Finite X] (L : Layout D.S.Site X) (T : X → v.L) :
    Mean.Bounded (fun p : Panel toPrimer v t => p.price.real L T)
  pf (t : ℕ+) (s : Finset (FinPlace K))
    {X : Type} [Finite X] (L : Layout D.S.Site X)
    (T : X → K) (hT : ∀ x, IsIntegral ℤ (T x)) :
    ∑ v ∈ s, (toPrimer.cost L T - (μ (.fin v) t).avg (fun p => p.cost L T)) ≤
      ∑ σ, ((μ (.arch σ) t).avg (fun p => p.cost L T) - toPrimer.cost L T)

variable (B : Board D K)

/-- The panels of the board's primer at flavor `v` and level `t`. -/
abbrev Board.Panel (v : Flavor K) (t : ℕ+) := TPM.Panel B.toPrimer v t

/-- A level together with a panel at that level. -/
abbrev Board.Packet (v : Flavor K) := Σ t, B.Panel v t

open Filter Topology

/-- Limiting sample. -/
structure Sample (u : Ultrafilter ℕ+) (v : Flavor K) where
  /-- The ultrafilter on packets of flavor `v` underlying the sample. -/
  f : Ultrafilter (B.Packet v)
  fst : f.map Sigma.fst = u
  nonnull (A : Set (B.Packet v)) (hA : A ∈ f) :
    0 < limUnder (u : Filter ℕ+) (fun t => (B.μ v t).avg (fun p =>
      A.indicator (fun _ => (1:ℝ)) ⟨t,p⟩))
  step {x y : D.S.Site} {d} (h : Scene.Step x y d) :
    ∀ᶠ i in f.toFilter, |i.2.price.dist x y - d| ≤ Real.sqrt (1 / (i.1 : ℝ))
  good : PF.Good (f.map fun i => i.2.state).toFilter

/-- The representative given by the filter of panel states of the sample. -/
def Sample.rep {B : Board D K} {u : Ultrafilter ℕ+} {v : Flavor K} (s : Sample B u v) :
    PF.Rep D.S v.av v.na v.k where
  u := s.f.map fun i => i.2.state
  good := s.good

/-- Disintegration of the limiting thermal means over samples. -/
structure Cloud (u : Ultrafilter ℕ+) where
  cofinal : u.toFilter ≤ atTop
  /-- The mean over limiting samples of flavor `v`. -/
  mean (v : Flavor K) : Mean (Sample B u v)
  disintegrate (v : Flavor K) (g : B.Packet v → ℝ)
    (hg : ∃ C : ℝ, ∀ᶠ t in u.toFilter, ∀ p, |g ⟨t,p⟩| ≤ C) :
    Tendsto (fun t => (B.μ v t).avg (fun p => g ⟨t,p⟩))
      u (𝓝 ((mean v).avg (fun s => limUnder s.f.toFilter g)))

/-- The means of representatives obtained from the cloud's sample means. -/
def Cloud.means {B : Board D K} {u : Ultrafilter ℕ+} (C : Cloud B u) : PF.Means D.S K where
  σ₀ := B.σ₀
  cold := (C.mean .cold).map Sample.rep
  hot v := (C.mean (.fin v)).map Sample.rep
  warm σ := (C.mean (.arch σ)).map Sample.rep

/-- A cloud whose means come from a price formula. -/
structure Table (u : Ultrafilter ℕ+) extends Cloud B u where
  pf : ∃ A : PF.Formula D.S K, A.toMeans = toCloud.means

/-- The price formula of the table, with the table's means. -/
def Table.formula {B : Board D K} {u : Ultrafilter ℕ+} (T : Table B u) : PF.Formula D.S K where
  toMeans := T.means
  fin := T.pf.choose_spec ▸ T.pf.choose.fin
  arch := T.pf.choose_spec ▸ T.pf.choose.arch
  pf := T.pf.choose_spec ▸ T.pf.choose.pf
  scale := T.pf.choose_spec ▸ T.pf.choose.scale

/-- Target for TPM, part I. -/
def BoardTheorem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∃ D : Deck E, ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
      Nonempty (Board D K)

/-- Target for TPM, part II. -/
def TableTheorem : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Deck E} {K : Type} [Field K] [NumberField K] (B : Board D K)
    (u : Ultrafilter ℕ+), u.toFilter ≤ atTop → Nonempty (Table B u)

/-- The conjunction of the board theorem and the table theorem. -/
def Theorem : Prop := BoardTheorem ∧ TableTheorem

end OAI.NumberTheory.BSD.RADCOM.TPM

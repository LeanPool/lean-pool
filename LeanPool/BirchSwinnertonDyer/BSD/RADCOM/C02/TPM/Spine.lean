/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Defs
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Hub

/-! # Statements of the main steps linking prices, list inequalities and skies -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

section Sites

/-- The zero of `WithLp 2 X` induced from the zero of `X`. -/
scoped instance (priority := 10) lpZero {X : Type} [Zero X] : Zero (WithLp 2 X) :=
  ⟨WithLp.toLp _ 0⟩

/-- The product `X × Y` equipped with the L² (`WithLp 2`) structure. -/
abbrev Duet (X Y : Type) := WithLp 2 (X × Y)

/-- Our final geometry: Euclidean base × seven tripods. -/
abbrev Grove (E : Type) :=
  Duet E (PiLp 2 fun _ : Fin 7 => OAI.NumberTheory.EllipticRank.Star.Tripod)

/-- Embeds `x : E` into `Grove E` as the pair `(x, 0)`. -/
abbrev Grove.base {E : Type} (x : E) : Grove E := WithLp.toLp _ (x,0)

/-- Applies `f` to the first coordinate of a `Grove E` point, keeping the second coordinate. -/
def Grove.over {E : Type} (f : E → E) (x : Grove E) : Grove E :=
  WithLp.toLp _ (f x.fst, x.snd)

/-- Pointed, conical, any pair in one chart. -/
def Charts (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S] : Prop :=
  ∀ x y : S,
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (f : E → S),
      Isometry f ∧ f 0 = 0 ∧ (∀ a : ℝ, 0 ≤ a → ∀ p, f (a • p) = a • f p) ∧
      x ∈ Set.range f ∧ y ∈ Set.range f

end Sites

variable {S : Type}

/-- Support-local surcharge for the list inequality. -/
def postage (r : S → ℝ) (s : Finset S) (τ : ℝ) :=
  (∑ x ∈ s, r x) + (s.card + 2) * τ

/-- Decomposition of a tensor, unused terms can be zero. -/
structure Split {X : Type} (T : X → K) where
  /-- The index type of the pieces in the decomposition. -/
  I : Type
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  /-- The family of tensor pieces whose sum is `T`. -/
  piece : I → X → K
  total : ∑ i, piece i = T

attribute [instance] Split.fintype Split.nonempty

/-- Offer for a list. Δ is change in price. -/
def Offer {X : Type} (T : X → K) (Δ : (X → K) → ℝ)
    (τ stamp : ℝ) (σ₀ : Arch K) (v : Flavor K) (cap : ℝ) : Prop :=
  ∃ h : Split T, ∀ i, h.piece i ≠ 0 →
    Δ (h.piece i) + τ * v.mass (v.emb σ₀ ∘ h.piece i) + stamp * Real.log (Nat.card h.I) < cap

/-- A finite set of flavors containing every archimedean flavor and not containing the cold flavor.
-/
def Team (s : Finset (Flavor K)) : Prop :=
  (∀ σ, .arch σ ∈ s) ∧ .cold ∉ s

/-- Offers at a team cannot all be low. -/
def Balance {X : Type} (T : X → K) (Δ : (X → K) → ℝ) (stamp : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ∀ (σ₀ : Arch K) (s : Finset (Flavor K)), Team s →
    ∀ cap : Flavor K → ℝ, (∀ v ∈ s, Offer T Δ τ (stamp τ) σ₀ v (cap v)) →
    0 ≤ ∑ v ∈ s, cap v

/-- The type `QPrice S (trivAV K) true 0`: quoted prices on `S` for the trivial datum `trivAV K`. -/
abbrev Ice (S K : Type) [Field K] :=
  QPrice S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K) true 0

/-- List inequality: `H` satisfies `Balance` with postage `postage r s` for every layout on a
nonempty `s` and nonzero integral tensor. -/
def Lists (r : S → ℝ) (H : Ice S K) : Prop :=
  ∀ {X : Type} [Finite X] (s : Finset S), s.Nonempty →
    ∀ L : Layout S X, L.supp ⊆ s →
    ∀ T, T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    Balance T (fun U => H.real L U - H.real L T) (postage r s)

/-- Exact cold price. -/
structure Frost (S : Type) [MetricSpace S] [SMul ℝ S] (K : Type) [Field K] where
  /-- The `Ice` structure on `S` whose distance agrees with the given one. -/
  ice : Ice S K
  exact_dist (x y : S) : ice.dist x y = dist x y
  hom {X : Type} [Finite X] (L : Layout S X) (T) {r : ℝ} (hr : 0 < r) :
    ice.real (L.map (r • ·)) T = r * ice.real L T

/-- Existence of a `Frost S K` whose underlying price satisfies `Lists` for the metric `dist 0`. -/
def Ready (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S] (K : Type) [Field K] : Prop :=
  ∃ H : Frost S K, Lists (dist 0) H.ice

/-- Candidate price at one flavor/temperature. -/
structure Quote (S : Type) [MetricSpace S] (v : Flavor K) (t : ℕ+) where
  /-- The candidate price on `S` at flavor `v` and temperature `t`. -/
  price : QPrice S v.av v.na (v.k / (t : ℝ))
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout S Y) (T) (x y : S) :
    price.real ((Layout.atom y X).prod L) T ≤
      price.real ((Layout.atom x X).prod L) T + dist x y * Real.log (Nat.card X)
  burst {X Y I : Type} [Finite X] [Finite Y] [Finite I] [Nonempty I]
    {L : Layout S X} {M : Layout S Y} (f : I → Y → X)
    (hf : ∀ i, M.Local L (f i)) (inj : Function.Injective (Function.uncurry f))
    {T U} (hU : U ≠ 0) (eq : ∀ i, T ∘ f i = U) :
    price.real M U + (if v.na then 0 else 1 / (t : ℝ)) * Real.log (Nat.card I) ≤
      price.real L T

section
variable [MetricSpace S] [SMul ℝ S]

/-- One flavor/temperature law. -/
structure Law (σ₀ : Arch K) (H : Frost S ℂ) (v : Flavor K) (t : ℕ+) where
  /-- The sample space of the law. -/
  Ω : Type 1
  /-- The mean on the sample space `Ω`. -/
  μ : Mean Ω
  /-- The candidate quote attached to each sample `ω`. -/
  q : Ω → Quote S v t
  dom (ω) {X : Type} [Finite X] (L : Layout S X) (T : X → K) :
    (q ω).price.real L (v.emb σ₀ ∘ T) ≤
      H.ice.real L (σ₀ ∘ T) + v.k / (t : ℝ) * v.mass (v.emb σ₀ ∘ T)

/-- The mean price of the law at embedded tensor `v.emb σ₀ ∘ T` minus the base price `H.ice` at `σ₀
∘ T`. -/
def Law.excess {σ₀ : Arch K} {H : Frost S ℂ} {v : Flavor K} {t : ℕ+}
    (l : Law σ₀ H v t)
    {X : Type} [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  l.μ.avg (fun ω => (l.q ω).price.real L (v.emb σ₀ ∘ T)) - H.ice.real L (σ₀ ∘ T)

end

/-- A base price over `ℂ` with a law of prices at every flavor and time, agreeing with it at cold
flavor and satisfying a product inequality. -/
structure Sky (S : Type) [MetricSpace S] [SMul ℝ S] (σ₀ : Arch K) where
  /-- The base cold price structure over `ℂ`. -/
  frost : Frost S ℂ
  /-- The law of prices at each flavor `v` and time `t`. -/
  law (v : Flavor K) (t : ℕ+) : Law σ₀ frost v t
  cold (t : ℕ+) (ω) {X : Type} [Finite X] (L : Layout S X) (T : X → ℂ) :
    ((law .cold t).q ω).price.real L T = frost.ice.real L T
  pf (t : ℕ+) {X : Type} [Finite X] (L : Layout S X) (T : X → K)
    (hT : ∀ x, IsIntegral ℤ (T x)) (s : Finset (Flavor K)) (hs : Team s) :
    0 ≤ ∑ v ∈ s, (law v t).excess L T

namespace Sky
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {σ₀ : Arch K}
    (A : Sky (Grove E) σ₀)

/-- Every price drawn from the sky's laws is invariant under isometries of the first coordinate of
`Grove E`. -/
def Symmetric : Prop :=
  ∀ (v : Flavor K) (t : ℕ+) (ω) {X : Type} [Finite X]
    (L : Layout (Grove E) X) (T)
    (f : E → E), Isometry f →
    ((A.law v t).q ω).price.real (L.map (Grove.over f)) T =
    ((A.law v t).q ω).price.real L T

/-- Widths of sampled prices on base points equal the Hecke–Weil width, plus `1 / t` at flavors with
`v.na` false. -/
def Tight : Prop :=
  ∀ (v : Flavor K) (t : ℕ+) (ω) (s : Finset E), s.Nonempty →
    (((A.law v t).q ω).price.pull Grove.base).width s =
      OAI.NumberTheory.HeckeWeil.T.width s + (if v.na then 0 else 1 / (t : ℝ))

end Sky

/-- The statement that `Ready E K` holds for every finite-dimensional real inner product space `E`
over totally complex number fields `K`. -/
def Seed : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Ready E K

/-- Induction step statement: readiness of `Duet S E` for all Euclidean `E` implies readiness of
`Duet S Tripod`. -/
def Grow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S], Charts S →
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Ready (Duet S E) K) →
    Ready (Duet S OAI.NumberTheory.EllipticRank.Star.Tripod) K

/-- The statement that a `Ready` space with `Charts` admits a `Sky` at every archimedean place. -/
def Warmup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S], Charts S →
    Ready S K → ∀ σ₀ : Arch K, Nonempty (Sky S σ₀)

/-- The statement that skies on every `Grove E` can be upgraded to isometry-symmetric skies. -/
def Symmetrize : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (σ₀ : Arch K),
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Nonempty (Sky (Grove E) σ₀)) →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∃ A : Sky (Grove E) σ₀, A.Symmetric

/-- The statement that a symmetric sky on `Grove E` can be upgraded to a symmetric and tight one. -/
def Parity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (σ₀ : Arch K)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∃ A : Sky (Grove E) σ₀, A.Symmetric) →
    ∃ A : Sky (Grove E) σ₀, A.Symmetric ∧ A.Tight

end OAI.NumberTheory.BSD.RADCOM.TPM

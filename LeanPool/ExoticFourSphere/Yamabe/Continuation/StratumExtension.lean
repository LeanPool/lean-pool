/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.TraceCharts
public import Mathlib.Topology.Metrizable.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.AlexanderSpanier
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Stabilization of a stratified space

The regular part of each stratum has a dimension and, when its virtual
dimension is nonnegative, an orientation. Adding parameters shifts the
dimensions and gives an inclusion into the enlarged space.
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.Continuation.StratumInduction
open Topology TopologicalSpace Cohomology.AlexanderSpanier Fredholm

/-- `k` bigger means deeper; `gr k` virtual dimension including path time,
before adding `n` parameters. -/
structure StratifiedSpace (gr : ℕ → ℤ) where
  /-- X of `StratifiedSpace`, of type `Type`. -/
  X : Type
  [topX : TopologicalSpace X]
  [met : MetrizableSpace X]
  [lc : LocallyCompactSpace X]
  /-- N of `StratifiedSpace`, of type `ℤ`. -/
  n : ℤ
  /-- Stratum index of `StratifiedSpace`, of type `X → ℕ`. -/
  stratumIndex : X → ℕ
  upper : ∀ k, IsOpen {x | stratumIndex x ≤ k}
  /-- Regular of `StratifiedSpace`, of type `X → Prop`. -/
  regular : X → Prop
  regular_open : ∀ k, IsOpen {x : {x // stratumIndex x = k} | regular x.val}
  /-- Dim of `StratifiedSpace`, of type `ℕ → ℤ`. -/
  dim : ℕ → ℤ
  dim_eq : ∀ k, dim k = gr k + n
  local_dimension : ∀ k, LocalDimension (dim k) {x : X // stratumIndex x = k ∧ regular x}
  /--
  Atlas in the form
  `∀ k, 0 ≤ gr k → TraceAtlas (dim k) {x : X // stratumIndex x = k ∧ regular x}`.
  -/
  atlas : ∀ k, 0 ≤ gr k → TraceAtlas (dim k) {x : X // stratumIndex x = k ∧ regular x}

attribute [instance] StratifiedSpace.topX StratifiedSpace.met StratifiedSpace.lc

variable {gr : ℕ → ℤ}

/-- Abbreviation for `{x : s.X // s.stratumIndex x = k ∧ s.regular x}`. -/
abbrev StratifiedSpace.regularStratum (s : StratifiedSpace gr) (k : ℕ) : Type :=
  {x : s.X // s.stratumIndex x = k ∧ s.regular x}

/-- Passing to an enlargement with more parameters.
Trace compatibility is local orientation as tangent then normal.
-/
structure Stabilization (s t : StratifiedSpace gr) where
  /-- I of `Stabilization`, of type `s.X → t.X`. -/
  i : s.X → t.X
  embedding : IsEmbedding i
  preserves_index : ∀ x, t.stratumIndex (i x) = s.stratumIndex x
  reg : ∀ x, s.regular x → t.regular (i x)
  /-- E of `Stabilization`, of type `Type`. -/
  E : Type
  [add : NormedAddCommGroup E]
  [mod : NormedSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  /-- O of `Stabilization`, of type `LinearOrientation E`. -/
  o : LinearOrientation E
  /-- F of `Stabilization`, of type `t.X → E`. -/
  f : t.X → E
  continuous : Continuous f
  image : Set.range i = {x | f x = 0}
  shift : t.n = s.n + Module.finrank ℝ E
  product : ∀ k (h : 0 ≤ gr k),
    TraceAtlas.ProductCharts (s.atlas k h) (t.atlas k h)
      (fun x => ⟨i x.val, (preserves_index _).trans x.property.1, reg _ x.property.2⟩)
      (fun y => f y.val) o

attribute [instance] Stabilization.add Stabilization.mod Stabilization.fd

/--
Inc defined by `⟨m.i x.val, (m.preserves_index _).trans x.property.1, m.reg _ x.property.2⟩`.
-/
def Stabilization.inc {s t : StratifiedSpace gr} (m : Stabilization s t) (k : ℕ)
    (x : s.regularStratum k) : t.regularStratum k :=
  ⟨m.i x.val, (m.preserves_index _).trans x.property.1, m.reg _ x.property.2⟩

end Yamabe.Continuation.StratumInduction
namespace Yamabe.Continuation.StratumInduction
open Topology TopologicalSpace Cohomology.AlexanderSpanier

/-- A system of states `ok`, closed under the two required moves. -/
structure InductionData where
  /-- Grading of `InductionData`, of type `ℕ → ℤ`. -/
  grading : ℕ → ℤ
  top : grading 0 = 1
  /-- Admissible of `InductionData`, of type `StratifiedSpace grading → Prop`. -/
  admissible : StratifiedSpace grading → Prop
  stabilize (s : StratifiedSpace grading) (hs : admissible s) (k : ℕ)
      (K : Set s.X) (hk : ∀ x ∈ K, s.stratumIndex x = k) (hc : IsCompact K) :
    ∃ (t : StratifiedSpace grading) (_ : admissible t) (m : Stabilization s t), ∀ x ∈ K,
      t.regular (m.i x)
  lift (s : StratifiedSpace grading) (hs : admissible s) (k : ℕ) (hk : k ≠ 0) (hg : 0 ≤ grading k) :
    ∃ (C : Type) (_ : TopologicalSpace C) (f : s.regularStratum k → C),
      MetrizableSpace C ∧ StronglyLocallyContractibleSpace C ∧
      (cochainComplex C).Vanishes (grading k) ∧ Continuous f ∧
      ∀ L : Set C, IsCompact L →
      ∃ (t : StratifiedSpace grading) (_ : admissible t) (m : Stabilization s t) (g : L →
        t.regularStratum k),
        Continuous g ∧ ∀ x : s.regularStratum k, ∀ h, g ⟨f x, h⟩ = m.inc k x

end Yamabe.Continuation.StratumInduction

end

end ExoticFourSphere

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HypergraphonCounting.LinearPatterns
public import LeanPool.HypergraphonCounting.WeakRegularity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open HypergraphLimits MeasureTheory unitInterval

public theorem problem_abs_homDensity_sub_le :
    ∀ {V : Type*} {k : ℕ} [Fintype V] (F : TauCeti.UniformHypergraph k V) (U W : Hypergraphon k),
      |Hypergraphon.homDensity F U - Hypergraphon.homDensity F W| ≤
        F.edges.card * cutNorm fun y => (U y : ℝ) - W y :=
  Hypergraphon.abs_homDensity_sub_le

public theorem problem_abs_homDensity_sub_le_symmCutNorm :
    ∀ {k : ℕ} {V : Type*} [Fintype V] (F : TauCeti.UniformHypergraph k V) (U W : Hypergraphon k),
      |Hypergraphon.homDensity F U - Hypergraphon.homDensity F W| ≤
        F.edges.card * (k ^ k * symmCutNorm fun y => (U y : ℝ) - W y) :=
  Hypergraphon.abs_homDensity_sub_le_symmCutNorm

public theorem problem_exists_counting_vertexCutNorm_iff :
    ∀ {V : Type*} {k : ℕ} [Fintype V] (F : TauCeti.UniformHypergraph k V),
      (∃ C : ℝ, ∀ U W : Hypergraphon k,
        |Hypergraphon.homDensity F U - Hypergraphon.homDensity F W| ≤
          C * vertexCutNorm fun x => (U x : ℝ) - W x) ↔ IsLinear F :=
  exists_counting_vertexCutNorm_iff

public theorem problem_exists_symmCutNorm_sub_step_le :
    ∀ {n : ℕ} {κ : Type*} [Finite κ] {m : ℕ} (W : Fin m → Hypergraphon (n + 1))
      {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) {ε : ℝ}, 0 < ε →
      ∃ (r : (LowerFace (Fin n) (n + 1) → I) → Fin ⌈(2 : ℝ) ^ ((n + 1) * m / ε ^ 2)⌉₊)
        (hr : IsSymmPartition r),
        ∀ i, symmCutNorm (fun x => (W i x : ℝ) - (W i).step (hc.prodMk hr) x) ≤ ε :=
  Hypergraphon.exists_symmCutNorm_sub_step_le

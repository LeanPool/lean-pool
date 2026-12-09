/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RiemannMappingTheorem.Hurwitz
public import LeanPool.RiemannMappingTheorem.Main
public import LeanPool.RiemannMappingTheorem.Montel
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_RMT :
    ∀ {U : Set ℂ},
      IsOpen U →
        IsConnected U →
          U ≠ Set.univ →
            hasPrimitives U →
              ∃ (f : ℂ → ℂ),
                DifferentiableOn ℂ f U ∧ Set.InjOn f U ∧ f '' U = Metric.ball 0 1 :=
  _root_.RMT

public theorem problem_main :
    ∀ {U : Set ℂ} [good_domain U], ∃ f ∈ 𝓘 U, f '' U = Metric.ball 0 1 :=
  _root_.main

public theorem problem_montel.{u_1} :
    ∀ {ι : Type u_1} {U : Set ℂ} {F : ι → 𝓒 U},
      IsOpen U →
        UniformlyBoundedOn F U →
          (∀ (i : ι), DifferentiableOn ℂ (F i) U) → TotallyBounded (Set.range F) :=
  _root_.montel

public theorem problem_hurwitz.{u_1} :
    ∀ {ι : Type u_1} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {p : Filter ι} {U : Set ℂ}
      [p.NeBot],
      IsOpen U →
        IsPreconnected U →
          (∀ᶠ (n : ι) in p, DifferentiableOn ℂ (F n) U) →
            (∀ (n : ι), ∀ z ∈ U, F n z ≠ 0) →
              TendstoLocallyUniformlyOn F f p U → z₀ ∈ U → f z₀ = 0 → ∀ z ∈ U, f z = 0 :=
  _root_.hurwitz

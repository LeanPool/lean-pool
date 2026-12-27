/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf
public import LeanPool.MandelbrotLocalConnectivity.Inputs
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.NeumannSeries.PrincipalSolution

/-! # Hybrid classes at boundary parameters: the interfaces

Plan and paper proofs: `notes-review/Lyubich99-plan.md`. The propositions of this file are the
steps of the proof, NOT accepted hypotheses. All of them are proved; the last was `Ly.uniqLine`
(MLC/LyC3.lean).
* results of the whole: `Lyu417B`, `TransverseB`, `ChartsAtB` (the old statements for `y ∈ ∂M`);
* steps: `P1`, `NoDef`, `Close`, `WeakLim`, `LinGlue`, `FirstOrder`, `Mating`, `UniqLine`,
  `BanachLim`, `Graphs`. -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace MLC.Ly
open MLC.HC NoWanderingDomains

/-! ### the results -/
/-- target: `Lyu417` at boundary parameters -/
def Lyu417B : Prop :=
  ∀ (y : M) (g : ℂ → ℂ) (V' V : Set ℂ),
    (y : ℂ) ∈ frontier M →
      QL g V' V →
        Nrm g →
          Cls y g V' →
            ∀ N : Set ℂ,
              IsOpen N →
                Kf g V' ⊆ N →
                  ∃ (U Q T : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ) (h₀ : Tan U),
                    Eqn y U Q T W Ψ ∧
                      h₀ ∈ W ∧
                        closure U ⊆ N ∩ V' ∧ Kf g V' ⊆ Q ∧ ∀ z ∈ closure U, fn h₀ z = g z

/-- target: `Transverse` at boundary parameters -/
def TransverseB (T : TuningData) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ (y : M) (E V : Set ℂ),
        (y : ℂ) ∈ frontier M →
          Adm (per T w i) (pt T w i y) E V →
            Cls y ((f (pt T w i y))^[per T w i]) E →
              A (per T w i) (pt T w i y) ≠ 0 →
                ∃ N₀ : Set ℂ,
                  IsOpen N₀ ∧
                    Kf (Ret (per T w i) (pt T w i y))
                          (pre (A (per T w i) (pt T w i y))⁻¹ E) ⊆
                        N₀ ∧
                      ∀ (U Q Tc : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ),
                        Eqn y U Q Tc W Ψ →
                          hR (per T w i) U (pt T w i y) ∈ W →
                            closure U ⊆ N₀ ∩ pre (A (per T w i) (pt T w i y))⁻¹ E →
                              deriv (fun c => Ψ (hR (per T w i) U c)) (pt T w i y) ≠ 0

/-- target: `ChartsAt` at boundary parameters -/
def ChartsAtB (T : TuningData) (Ω : List T.P → T.P → Set ℂ) : Prop :=
  ∀ y : M,
    (y : ℂ) ∈ frontier M →
      ∃ (a : ℕ) (n : Fin a → ℕ) (O : List T.P → T.P → Fin a → Set ℂ) (Ψ :
        List T.P → T.P → Fin a → ℂ → ℂ) (J : List T.P → T.P → ∀ j, Fin (n j) → ℂ → ℂ) (e :
        ∀ j, Fin (n j) → ℂ) (S R δ K : ℝ),
        0 < δ ∧ Charts T Ω y (n := fun j => Fin (n j)) O Ψ J e S R δ K

/-! ### P1: the consumer needs the boundary only -/
/-- `SizeInput.near` at boundary parameters -/
def NearB (T : TuningData) (Ω : List T.P → T.P → Set ℂ) : Prop :=
  ∀ y : M,
    (y : ℂ) ∈ frontier M →
      ∃ V ∈ 𝓝 y,
        ∀ w i,
          ¬T.satellite i →
            ∀ ω,
              Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) →
                ∀ y' ∈ V, ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = (T.comp (w ++ [i]) y' : M)

/-- wiring check: charts at boundary points are enough for `NearB` -/
theorem nearB {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {B : List T.P → T.P → ℂ → ℂ}
    {L : ℝ} (hB : SizeBase T Ω B L) (hC : ChartsAtB T Ω) : NearB T Ω := fun y hy =>
  by
  obtain ⟨a, n, O, Ψ, J, e, S, R, δ, K, hδ, H⟩ := hC y hy
  exact Charts.near hδ H hB.isOpen hB.copy_sub

/-! ### P2: no deformation on `K` over a boundary point -/

/-! ### P4: close maps of one class -/
/--
target: two maps of one class `x` (any `x`) near `h₀` are conjugate near the filled Julia set by a
principal solution with coefficient `O(‖h' - h‖)`; `N` and `R` do not depend on the maps
-/
def Close : Prop :=
  ∀ (y : M) (U Q : Set ℂ) (h₀ : Tan U),
    Slice y U Q h₀ →
      ∃ (N : Set ℂ) (R C d₀ : ℝ),
        IsOpen N ∧
          Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N ∧
            N ⊆ U ∧
              0 < d₀ ∧
                ∀ h ∈ ball h₀ d₀,
                  ∀ h' ∈ ball h₀ d₀,
                    ∀ x : M,
                      Cls x (fn h) (cs (fn h) U Q) →
                        Cls x (fn h') (cs (fn h') U Q) →
                          ∃ (b : BeltramiCoeff) (φ : ℂ → ℂ),
                            IsPrincipalSolution b φ ∧
                              (∀ z, ‖b.μ z‖ ≤ C * ‖h' - h‖) ∧
                                (∀ z, R < ‖z‖ → b.μ z = 0) ∧
                                  (∀ᵐ z,
                                      z ∈ N →
                                        b.μ (fn h z) * conj (deriv (fn h) z) =
                                          b.μ z * deriv (fn h) z) ∧
                                    (∀ z ∈ Kf (fn h) (cs (fn h) U Q), b.μ z = 0) ∧
                                      ∀ z ∈ N, φ z ∈ U ∧ φ (fn h z) = fn h' (φ z)

/-! ### P4a: two steps of P7 -/
/-- target: weak limits of invariant coefficients, with their Cauchy transforms -/
def WeakLim : Prop :=
  ∀ (g : ℂ → ℂ) (h ν : ℕ → ℂ → ℂ) (N : Set ℂ) (C R : ℝ),
    IsOpen N →
      (∀ n, DifferentiableOn ℂ (h n) N) →
        DifferentiableOn ℂ g N →
          TendstoLocallyUniformlyOn h g atTop N →
            (∀ᵐ z, z ∈ N → deriv g z ≠ 0) →
              (∀ n, Measurable (ν n)) →
                (∀ n z, ‖ν n z‖ ≤ C) →
                  (∀ n z, R < ‖z‖ → ν n z = 0) →
                    (∀ n,
                        ∀ᵐ z,
                          z ∈ N →
                            ν n (h n z) * conj (deriv (h n) z) = ν n z * deriv (h n) z) →
                      ∃ (φ : ℕ → ℕ) (ω : ℂ → ℂ),
                        StrictMono φ ∧
                          Measurable ω ∧
                            (∀ z, ‖ω z‖ ≤ C) ∧
                              (∀ z, R < ‖z‖ → ω z = 0) ∧
                                (∀ᵐ z,
                                    z ∈ N → ω (g z) * conj (deriv g z) = ω z * deriv g z) ∧
                                  TendstoLocallyUniformly
                                    (fun n => cauchyTransform (ν (φ n))) (cauchyTransform ω)
                                    atTop

/--
target: the gluing of vector fields. If `α` is holomorphic outside the filled Julia set, grows at
most linearly, and differs from the Cauchy transform of a bounded `ω`, `0` on the filled Julia
set, by a `g`-invariant field near the filled Julia set, then `α` is affine.
-/
def LinGlue : Prop :=
  ∀ (y : M) (g α ω : ℂ → ℂ) (V' V N : Set ℂ) (C R : ℝ),
    QL g V' V →
      Cls y g V' →
        IsOpen N →
          Kf g V' ⊆ N →
            N ⊆ V' →
              Measurable ω →
                (∀ z, ‖ω z‖ ≤ C) →
                  (∀ z, R < ‖z‖ → ω z = 0) →
                    (∀ z ∈ Kf g V', ω z = 0) →
                      DifferentiableOn ℂ α (Kf g V')ᶜ →
                        (∀ᶠ z in cocompact ℂ, ‖α z‖ ≤ C * ‖z‖) →
                          (∀ z ∈ N \ Kf g V',
                              cauchyTransform ω (g z) - α (g z) =
                                deriv g z * (cauchyTransform ω z - α z)) →
                            ∃ a b : ℂ, ∀ z ∉ Kf g V', α z = a * z + b

/-! ### P5: first order of the principal solution -/
/-- target: the principal solution to first order -/
def FirstOrder : Prop :=
  ∀ R : ℝ,
    0 < R →
      ∃ C κ : ℝ,
        0 < κ ∧
          ∀ (b : BeltramiCoeff) (φ : ℂ → ℂ) (k : ℝ),
            k ≤ κ →
              (∀ z, ‖b.μ z‖ ≤ k) →
                (∀ z, R < ‖z‖ → b.μ z = 0) →
                  IsPrincipalSolution b φ →
                    ∀ z, ‖φ z - z - cauchyTransform b.μ z‖ ≤ C * k ^ 2

/-! ### P6: mating with nearby parameters -/
/--
target: `g` has near it maps `G j` of any nearby classes `y j`, conformally conjugate to `g`
outside the filled Julia sets
-/
def Mating : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ) (y : ℕ → M),
    (y₀ : ℂ) ∈ frontier M →
      QL g V' V →
        Nrm g →
          Cls y₀ g V' →
            Tendsto y atTop (𝓝 y₀) →
              ∃ (U₀ U₁ : Set ℂ) (G I : ℕ → ℂ → ℂ),
                IsOpen U₀ ∧
                  IsOpen U₁ ∧
                    Kf g V' ⊆ U₁ ∧
                      U₁ ⊆ U₀ ∧
                        U₀ ⊆ V' ∧
                          TendstoUniformlyOn G g atTop U₀ ∧
                            TendstoLocallyUniformlyOn I id atTop (Kf g V')ᶜ ∧
                              ∀ᶠ j in atTop,
                                DifferentiableOn ℂ (G j) U₀ ∧
                                  Nrm (G j) ∧
                                    (∃ E P,
                                        QL (G j) E P ∧
                                          U₁ ⊆ E ∧
                                            E ⊆ U₀ ∧
                                              Cls (y j) (G j) E ∧
                                                I j '' (Kf g V')ᶜ = (Kf (G j) E)ᶜ) ∧
                                      DifferentiableOn ℂ (I j) (Kf g V')ᶜ ∧
                                        InjOn (I j) (Kf g V')ᶜ ∧
                                          (∃ a,
                                              Tendsto (fun z => I j z / z) (cocompact ℂ)
                                                (𝓝 a)) ∧
                                            ∀ z ∈ U₁ \ Kf g V',
                                              I j z ∈ U₀ ∧ I j (g z) = G j (I j z)

/-! ### P7: uniqueness on the vertical lines, for all nearby classes -/
/--
target: there is a direction `e` such that near `h₀` every line in this direction meets every
class at most once
-/
def UniqLine : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ),
    (y₀ : ℂ) ∈ frontier M →
      QL g V' V →
        Nrm g →
          Cls y₀ g V' →
            ∃ N₀ : Set ℂ,
              IsOpen N₀ ∧
                Kf g V' ⊆ N₀ ∧
                  ∀ (U Q : Set ℂ) (h₀ : Tan U),
                    U ⊆ N₀ ∩ V' →
                      EqOn (fn h₀) g U →
                        Slice y₀ U Q h₀ →
                          ∃ (e : Tan U) (ρ : ℝ),
                            0 < ρ ∧
                              ∀ h ∈ ball h₀ ρ,
                                ∀ l : ℂ,
                                  h + l • e ∈ ball h₀ ρ →
                                    ∀ x : M,
                                      Cls x (fn h) (cs (fn h) U Q) →
                                        Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) →
                                          l = 0

/-! ### P8: limits of analytic functions on a Banach ball -/

/-! ### P9: the graphs of the centers, and their limit -/
/--
target: near `h₀` the class `y₀` and the classes of some centers `y j → y₀` are graphs over one ball
-/
def Graphs : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ),
    (y₀ : ℂ) ∈ frontier M →
      QL g V' V →
        Nrm g →
          Cls y₀ g V' →
            ∃ N₀ : Set ℂ,
              IsOpen N₀ ∧
                Kf g V' ⊆ N₀ ∧
                  ∀ (U Q : Set ℂ) (h₀ : Tan U),
                    U ⊆ N₀ ∩ V' →
                      EqOn (fn h₀) g U →
                        Slice y₀ U Q h₀ →
                          ∃ (e : Tan U) (ρ r : ℝ) (y : ℕ → M) (n : ℕ → ℕ) (Λ :
                            ℕ → Tan U → ℂ) (Λ₀ : Tan U → ℂ),
                            0 < ρ ∧
                              0 < r ∧
                                Tendsto y atTop (𝓝 y₀) ∧
                                  (∀ j, 1 ≤ n j ∧ (f (y j))^[n j] 0 = 0) ∧
                                    (∀ j, AnalyticOnNhd ℂ (Λ j) (ball h₀ ρ)) ∧
                                      AnalyticOnNhd ℂ Λ₀ (ball h₀ ρ) ∧
                                        (∀ h ∈ ball h₀ ρ,
                                            Tendsto (fun j => Λ j h) atTop (𝓝 (Λ₀ h))) ∧
                                          (∀ j,
                                              ∀ h ∈ ball h₀ ρ,
                                                ‖Λ j h‖ < r ∧
                                                  ∀ l : ℂ,
                                                    ‖l‖ < r →
                                                      (Cls (y j) (fn (h + l • e))
                                                          (cs (fn (h + l • e)) U Q) ↔
                                                        l = Λ j h)) ∧
                                            (∀ h ∈ ball h₀ ρ,
                                              ‖Λ₀ h‖ < r ∧
                                                ∀ l : ℂ,
                                                  ‖l‖ < r →
                                                    (Cls y₀ (fn (h + l • e))
                                                        (cs (fn (h + l • e)) U Q) ↔
                                                      l = Λ₀ h))

end MLC.Ly

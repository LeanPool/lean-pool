/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PoolStoneAdapterProbe
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong convergence of the common-space cutoff resolvents at `i`. -/

public section

noncomputable section

open Filter Topology
open scoped LinearPMap

namespace AbPhLean.C143Pool

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator of norm at most one does not increase distances. -/
theorem contraction_dist_le (B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) (a b : H) :
    dist (B a) (B b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc
    ‖B (a - b)‖ ≤ ‖B‖ * ‖a - b‖ := B.le_opNorm _
    _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    _ = ‖a - b‖ := one_mul _

/-- Eventual pointwise agreement on a dense set gives strong convergence of contractions. -/
theorem tendsto_of_eventually_eq_on_dense {s : Set H} (hs : Dense s)
    (R : H →L[ℂ] H) (Rq : ℕ → H →L[ℂ] H) (hR : ‖R‖ ≤ 1)
    (hRq : ∀ q, ‖Rq q‖ ≤ 1) (heq : ∀ y ∈ s, ∀ᶠ q in atTop, Rq q y = R y) (x : H) :
    Tendsto (fun q => Rq q x) atTop (𝓝 (R x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨y, hys, hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (heq y hys)
  refine ⟨Q, fun q hq => ?_⟩
  calc
    dist (Rq q x) (R x) ≤ dist (Rq q x) (Rq q y) + dist (Rq q y) (R x) :=
      dist_triangle _ _ _
    _ = dist (Rq q x) (Rq q y) + dist (R y) (R x) := by rw [hQ q hq]
    _ ≤ dist x y + dist y x :=
      add_le_add (contraction_dist_le (Rq q) (hRq q) x y) (contraction_dist_le R hR y x)
    _ < ε := by rw [dist_comm y x]; linarith

variable [CompleteSpace H]

/-- The image under `A - i` of a graph-dense core is dense in the Hilbert space. -/
theorem dense_shifted_core {C : Type*} {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (core : C → A.domain)
    (hcore : ∀ ψ : A.domain, ∀ ε > 0, ∃ c,
      dist (ψ : H) (core c : H) + dist (A ψ) (A (core c)) < ε) :
    Dense (Set.range (fun c => A (core c) - Complex.I • (core c : H))) := by
  intro y
  let ψ : A.domain := ⟨resolventI A y, resolventI_mem_domain hA y⟩
  have hy : A ψ - Complex.I • (ψ : H) = y := resolventI_rightInverse hA y
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨c, hc⟩ := hcore ψ ε hε
  refine ⟨_, ⟨c, rfl⟩, ?_⟩
  rw [← hy, dist_eq_norm]
  have heq :
      (A ψ - Complex.I • (ψ : H)) - (A (core c) - Complex.I • (core c : H)) =
        (A ψ - A (core c)) - Complex.I • ((ψ : H) - (core c : H)) := by
    rw [smul_sub]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans_lt ?_
  simpa [norm_smul, dist_eq_norm, add_comm] using hc

/-- Eventual agreement of the cutoff Hamiltonians on the common graph core implies strong
convergence of their resolvents at `i`. -/
theorem tendsto_resolvent_of_core {C : Type*}
    {A : H →ₗ.[ℂ] H} {Aq : ℕ → H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hAq : ∀ q, IsSelfAdjoint (Aq q))
    (core : C → A.domain) (capCore : ∀ q, C → (Aq q).domain)
    (hcore : ∀ ψ : A.domain, ∀ ε > 0, ∃ c,
      dist (ψ : H) (core c : H) + dist (A ψ) (A (core c)) < ε)
    (hvec : ∀ q c, (capCore q c : H) = (core c : H))
    (hstage : ∀ c, ∀ᶠ q in atTop, Aq q (capCore q c) = A (core c))
    (x : H) : Tendsto (fun q => resolventI (Aq q) x) atTop (𝓝 (resolventI A x)) := by
  refine tendsto_of_eventually_eq_on_dense (dense_shifted_core hA core hcore)
    (resolventI A) (fun q => resolventI (Aq q))
    (resolventI_norm_le_one hA) (fun q => resolventI_norm_le_one (hAq q)) ?_ x
  rintro _ ⟨c, rfl⟩
  filter_upwards [hstage c] with q hq
  rw [resolventI_leftInverse hA, ← hq, ← hvec q c, resolventI_leftInverse (hAq q), hvec q c]

end AbPhLean.C143Pool

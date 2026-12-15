/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Poisson

/-!
# Information in complete
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter C185Mix C185Grade C185Square C185Multi C185Fine C185Collar
open scoped Topology
namespace C185Complete
private theorem reverse_tv {X : Type*} (p q : X → ℝ) : C185Poisson.tv p q=C185Poisson.tv q p := by
  unfold C185Poisson.tv;congr 1;apply tsum_congr;intro i;exact abs_sub_comm ..

/-- The distance in the *whole* binary experiment is approximated from below
by the distance in the explicit iid word product, with an arbitrarily small
upper error. No assumptions on per-cell rates or rare marks are needed. -/
theorem binary_distance {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ b c)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    ∀ ε : ℝ, 0<ε → ∃ q, ∃ _hq : 21≤q, ∀ᶠ N in atTop,
      let F := fun ρ => fullMass N ρ (s N)
      let W := fun ρ => word (copies N q) (cellMass (q-1) ρ (s N))
      C185Poisson.tv (W μ) (W ν) ≤ C185Poisson.tv (F μ) (F ν) ∧
      C185Poisson.tv (F μ) (F ν) < C185Poisson.tv (W μ) (W ν)+ε := by
  intro ε he
  obtain ⟨q,hq,h⟩ := two_way_complete_blocks H K M hs hp hB _ (half_pos he)
  refine ⟨q,hq,?_⟩
  filter_upwards [h] with N n
  intro F W
  have fwd := push_contract (@read N q hq) (F μ) (F ν)
  change C185Poisson.tv (push _ (fullMass _ _ _)) (push _ (fullMass _ _ _))≤_ at fwd
  rw [observed_product,observed_product] at fwd
  refine ⟨fwd,?_⟩
  let D := back (N:=N) hq μ (s N)
  have p : C185Poisson.tv (F μ) (runK (W μ) D)<ε/2 := n.1
  have u : C185Poisson.tv (F ν) (runK (W ν) D)<ε/2 := n.2
  rw [reverse_tv] at u
  have con : C185Poisson.tv (runK (W μ) D) (runK (W ν) D)≤C185Poisson.tv (W μ) (W ν) :=
    contraction (back_rows hq μ (s N)) (hasSum_fintype _).summable (hasSum_fintype _).summable
  linarith [finite_triangle (F μ) (runK (W μ) D) (F ν),
    finite_triangle (runK (W μ) D) (runK (W ν) D) (F ν)]
end C185Complete

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Exposure

/-!
# Poisson in complete
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter C185Mix C185Grade C185Square C185Multi C185Fine C185Collar
open scoped Topology NNReal
namespace C185Complete
/-- The ordinary labels and one-cell rates are explicit input here, unlike
the geometry and word-array approximation. The intensities scale with the
actual complete-fiber multiplicity, not a hand-chosen subpacking. -/
theorem complete_poisson (q : ℕ) (hq : 21 ≤ q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]
    {s : ℕ → ℝ} {B : ℝ≥0} (O : C185Fine.Cell (q - 1) → Prop) [DecidablePred O] {β γ : Rare O → ℝ≥0}
    (hp : ∀ N, 0 < s N) (hs : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ)))
    (hM : ∀ N, 0<mass O (cellMass (q-1) μ (s N)))
    (P : ∀ i : Rare O, Tendsto (fun N => cellMass (q-1) μ (s N) i/s N^4) atTop (𝓝 (β i : ℝ)))
    (Q : ∀ i : Rare O, Tendsto (fun N => cellMass (q-1) ν (s N) i/s N^4) atTop (𝓝 (γ i : ℝ)))
    (ord : ν=μ ∨ ∀ x : Ord O, OrdinaryOrder s (fun N => cellMass (q-1) μ (s N) x)
      (fun N => cellMass (q-1) ν (s N) x)) :
    Tendsto (fun N => C185Poisson.tv (counts O (copies N q) (cellMass (q-1) ν (s N)))
        (C185Poisson.pois (fun i => (B^2/q)*γ i))) atTop (𝓝 0) ∧
    Tendsto (fun N => C185Poisson.tv
        (runK (C185Poisson.pois (fun i => (B^2/q)*γ i)) (reverse O (copies N q) (cellMass (q-1)
          μ (s N))))
        (@readMass N q hq ν (s N))) atTop (𝓝 0) := by
  simp_rw [iid_words]
  apply ternary_block_comparison O hp hs (copies_grow q hq) _ (fun _ _ => measureReal_nonneg)
      (fun _ _ => measureReal_nonneg) (fun _ => cell_normalized ..) (fun _ => cell_normalized
        ..) hM P Q
  · exact ord.imp_left fun e => by rw [e]
  · simpa using critical_exposure q hq hs hB

/-- Composition inequality: any count experiment that recovers the actual
complete-word array can feed the same material-independent physical decoder. -/
theorem transfer_recovery {T : Type*} (q : ℕ) (hq : 21 ≤ q) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ) (s : ℝ)
    (p : T → ℝ) (K : T → Data N q → ℝ) (hK : Rows K) (hp : Summable p) :
    C185Poisson.tv (fullMass N ν s) (runK p (compK K (back hq μ s))) ≤
      @loss N q hq μ ν s + C185Poisson.tv (runK p K) (@readMass N q hq ν s) := by
  rw [compose_action hK hp,iid_words]
  have a := finite_triangle (fullMass N ν s)
      (runK (word (copies N q) (cellMass (q-1) ν s)) (back hq μ s)) (runK (runK p K) (back hq μ s))
  apply a.trans; apply add_le_add le_rfl
  apply (contraction (back_rows hq μ s) (hasSum_fintype _).summable (hasSum_fintype
    _).summable).trans_eq
  unfold C185Poisson.tv; congr 1;apply tsum_congr;intro i;exact abs_sub_comm ..
end C185Complete

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Reverse

/-!
# Limit in complete
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory C185Grade C185Mix C185Square C185Multi C185Fine
open scoped Topology
namespace C185Complete
private theorem same_match (μ : Measure ℝ) (c : ℝ) : RunsMatch μ μ c c := by
  intro _ _ _ _ _ _; rfl
theorem reference_consistent (q : ℕ) (hq : 21 ≤ q) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ} (H : C185Physical.LinearTail μ c r)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => @loss N q hq μ μ (s N)) atTop (𝓝 0) := by
  have f := reference_limit q hq H hs (hp.mono fun _ h => h.le) hB
  have t := terminal_vanishes q hq H H (same_match μ c) hs hp hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa only [zero_add] using f.add t)
  · intro N;exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · intro N; exact physical_reverse hq μ μ (s N)

theorem alternative_consistent {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ b c)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    ∃ A : ℝ, 0≤A ∧ ∀ q (hq : 21≤q) ε, 0<ε →
      ∀ᶠ N in atTop, @loss N q hq μ ν (s N) < A*B^2/q + ε := by
  obtain ⟨A,hA,ha⟩ := alternative_rail_limit H K M hs hp hB
  refine ⟨A,hA,?_⟩
  intro q hq ε he
  have v := terminal_vanishes q hq H K M hs hp hB
  filter_upwards [v.eventually_lt_const (half_pos he),ha q hq (ε/2) (half_pos he)] with N l u
  have w := @physical_reverse N q hq μ ν _ _ (s N)
  change redrawLoss _ _ μ ν (s N)<ε/2 at l
  linarith

/-- For each tolerance one fixed finite block width works for both hypotheses.
The forward map to these independent words is exact at each N, and the
same reference-based decoder is used under both hypotheses. -/
theorem two_way_complete_blocks {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ b c)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    ∀ ε : ℝ, 0<ε → ∃ q, ∃ hq : 21≤q,
      ∀ᶠ N in atTop, @loss N q hq μ μ (s N)<ε ∧ @loss N q hq μ ν (s N)<ε := by
  intro ε he
  obtain ⟨A,_,ha⟩ := alternative_consistent H K M hs hp hB
  obtain ⟨n,hn⟩ := exists_nat_gt (A*B^2/(ε/2))
  let q := n+21
  have hq : 21≤q := by dsimp [q];omega
  have less : A*B^2/q < ε/2 := by
    apply (div_lt_iff₀ (by exact_mod_cast (show 0<q by omega))).mpr
    have u : A*B^2/(ε/2)<(q:ℝ) := hn.trans_le (by exact_mod_cast (show n≤q by dsimp [q];omega))
    have w := (div_lt_iff₀ (half_pos he)).mp u
    linarith only [w,mul_comm (q:ℝ) (ε/2)]
  refine ⟨q,hq,?_⟩
  filter_upwards [(reference_consistent q hq H hs hp hB).eventually_lt_const he,
      ha q hq (ε/2) (half_pos he)] with N p z
  exact ⟨p,by linarith⟩
end C185Complete

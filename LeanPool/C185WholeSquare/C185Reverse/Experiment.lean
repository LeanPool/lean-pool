/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Reverse.Physical

/-! The original fixed-pair full experiment in both directions, and its
binary total-variation limit. Every reverse uses one common row matrix
on the actual observed ternary field. -/

@[expose] public section

noncomputable section
open C185Square C185Complete C185Multi C185General C185Fine C185Interior
open C185Refill C185Poisson C185CutScan C185Collar C185Mix Filter MeasureTheory
open scoped NNReal Topology
namespace C185Reverse

theorem scan_summable (P : Pair) (N : ℕ) (v : Bool) (s : ℝ) :
    Summable (scanLaw P N v s) :=
  (countable_atom_mass _ ((measurable_of_finite _).comp (field_measurable N s))).summable

theorem scan_forward_actual (P : Pair) (N : ℕ) (v : Bool) (s : ℝ) :
    fiberPush (collared P) (fullMass N (P v).μ s)=scanLaw P N v s :=
  fiber_push_law _ (field_measurable N s) (measurable_of_finite _)

/-- Two-way fixed-pair Le Cam equivalence in the epsilon/eventual
form: the literal observed overlapping collared count statistic is a
single forward channel, and one candidate-independent reverse channel
recovers the full raw laws from either the Poisson target or the actual
collared statistic. There is no common-rate or positive-rate premise. -/
theorem original_fixed_pair_experiment (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0} (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ))) :
    (∀ v : Bool, Tendsto (fun N=>tv (scanLaw P N v (s N)) (pois (shapeRate P B v))) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, ∃ K : (Labels P→ℕ) → C185Multi.Field N → ℝ,
      Rows K ∧ ∀ v : Bool,
        tv (fullMass N (P v).μ (s N)) (runK (pois (shapeRate P B v)) K)<ε ∧
        tv (fullMass N (P v).μ (s N)) (runK (scanLaw P N v (s N)) K)<ε) := by
  have forward (v : Bool) := observed_collared_poisson_limit P M v hs h0 hB
  refine ⟨forward,?_⟩
  intro ε he
  obtain ⟨q,hq,rev⟩ := common_raw_reverse P M h0 (Eventually.of_forall hs) hB (ε/2) (half_pos he)
  have close (v : Bool) := (forward v).eventually_lt_const (half_pos he)
  filter_upwards [rev,Filter.eventually_all.mpr close] with N r hN
  let K := rawKernel P M (N:=N) (q:=q) (show 21≤q by omega) B (s N)
  refine ⟨K,r.1,fun v => ⟨(r.2 v).trans (half_lt_self he),?_⟩⟩
  have ct := contraction r.1 (pois_hasSum (shapeRate P B v)).summable (scan_summable P N v (s N))
  rw [count_tv_symm (pois (shapeRate P B v))] at ct
  have t := finite_triangle (fullMass N (P v).μ (s N))
    (runK (pois (shapeRate P B v)) K) (runK (scanLaw P N v (s N)) K)
  change tv (runK (pois (shapeRate P B v)) K) (runK (scanLaw P N v (s N)) K) ≤ _ at ct
  have rr : tv (fullMass N (P v).μ (s N)) (runK (pois (shapeRate P B v)) K)<ε/2 := r.2 v
  linarith only [t,ct,rr,hN v]

/-- Binary total variation on the complete measured square tends to the
TV of the fixed independent-Poisson alphabet, not merely to a lower
bound from a selected statistic. -/
theorem whole_square_tv_limit (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0} (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ))) :
    Tendsto (fun N => tv (fullMass N (P true).μ (s N)) (fullMass N (P false).μ (s N)))
      atTop (𝓝 (tv (pois (shapeRate P B true)) (pois (shapeRate P B false)))) := by
  let D (N : ℕ) := tv (fullMass N (P true).μ (s N)) (fullMass N (P false).μ (s N))
  let U := pois (shapeRate P B true)
  let V := pois (shapeRate P B false)
  let d := tv U V
  have su : Summable U := (pois_hasSum _).summable
  have sv : Summable V := (pois_hasSum _).summable
  have E := original_fixed_pair_experiment P M hs h0 hB
  change Tendsto D atTop (𝓝 d)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let δ := (d-a)/3
    have hd : 0<δ := by dsimp [δ]; linarith
    filter_upwards [(E.1 true).eventually_lt_const hd,(E.1 false).eventually_lt_const hd] with N u v
    let aₙ := scanLaw P N true (s N)
    let bₙ := scanLaw P N false (s N)
    have sa : Summable aₙ := scan_summable P N true (s N)
    have sb : Summable bₙ := scan_summable P N false (s N)
    have f := fiber_push_contract (collared P) (hasSum_fintype (fullMass N (P true).μ (s
      N))).summable
      (hasSum_fintype (fullMass N (P false).μ (s N))).summable
    rw [scan_forward_actual,scan_forward_actual] at f
    change tv aₙ bₙ≤D N at f
    have x := count_tv_triangle su sa sv
    have y := count_tv_triangle sa sb sv
    rw [count_tv_symm U aₙ] at x
    change tv aₙ U<δ at u
    change tv bₙ V<δ at v
    change d ≤ tv aₙ U + tv aₙ V at x
    have e : δ=(d-a)/3 := rfl
    linarith only [f,x,y,u,v,e,ha]
  · intro a ha
    let δ := (a-d)/3
    have hd : 0<δ := by dsimp [δ]; linarith
    filter_upwards [E.2 δ hd] with N h
    obtain ⟨K,k,x⟩ := h
    let aₙ := fullMass N (P true).μ (s N)
    let bₙ := fullMass N (P false).μ (s N)
    let p := runK U K
    let q := runK V K
    have h₁ : tv aₙ p<δ := (x true).1
    have h₂ : tv bₙ q<δ := (x false).1
    have h₃ : tv p q≤d := contraction k su sv
    have t₁ := finite_triangle aₙ p bₙ
    have t₂ := finite_triangle p q bₙ
    rw [count_tv_symm q bₙ] at t₂
    change tv aₙ bₙ<a
    have e : δ=(a-d)/3 := rfl
    linarith only [h₁,h₂,h₃,t₁,t₂,e,ha]

end C185Reverse

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Reverse.Marked

/-! A single reference-based reverse to all measured ternary letters.
The common period is fixed before the physical sample size grows. -/

@[expose] public section

noncomputable section
open C185Square C185Complete C185Multi C185General C185Fine C185Interior
open C185Refill C185Poisson C185CutScan Filter MeasureTheory
open scoped NNReal Topology
namespace C185Reverse

theorem count_tv_symm {X : Type*} (a b : X → ℝ) : tv a b=tv b a := by
  unfold tv
  congr 1
  exact tsum_congr fun _=>abs_sub_comm ..

/-- Compose the mark refill with the reference redraw of the full ternary square. -/
def rawKernel (P : Pair) (M : submatch P) {N q : ℕ}
    (hq : 21 ≤ q) (B : ℝ≥0) (s : ℝ) :
    (Labels P→ℕ) → Field N → ℝ :=
  finish (markRow P M q B) (fullRedraw P hq true s)

/-- On event-independent rows, in the literal half-L1 TV convention, the
physical error splits into the B70 cut/count error and the two Poisson
refill and rate errors. The kernel itself does not contain v. -/
theorem single_period_reverse_bound (P : Pair) (M : submatch P) (N q : ℕ) (hq : 25 ≤ q)
    (B : ℝ≥0) (v : Bool) (s : ℝ)
    (hm : 0 < mass (ordinary P (m := q - 1)) (cellMass (q - 1) (P true).μ s)) :
    let hq' : 21≤q := by omega
    Rows (rawKernel P M (N:=N) hq' B s) ∧
    tv (fullMass N (P v).μ s)
      (runK (pois (shapeRate P B v)) (rawKernel P M (N:=N) hq' B s)) ≤
      @loss N q hq' (P true).μ (P v).μ s +
      tv (runK (pois (means P q B v)) (redraw P N q true s))
        (@readMass N q hq' (P v).μ s) +
      tv (pois (means P q B v)) (pois (hybrid P q B v)) +
      tv (pois (pooledRate P q B v)) (pois (shapeRate P B v)) := by
  intro hq'
  let K := rawKernel P M (N:=N) hq' B s
  let L := fullRedraw P (N:=N) hq' true s
  have h0 := reverse_rows (ordinary P (m:=q-1)) (copies N q) (cellMass (q-1) (P true).μ s)
    (fun _=>measureReal_nonneg) hm
  have hL : Rows L := compose_rows h0 (back_rows hq' (P true).μ s)
  have hr := mark_rows P M q hq B
  have hK : Rows K := finish_rows hr hL
  refine ⟨hK,?_⟩
  have exactPool : runK (pois (pooledRate P q B v)) K = runK (pois (hybrid P q B v)) L := by
    change runK _ (finish (markRow P M q B) L)=_
    have pn (n : Labels P→ℕ) : 0≤pois (pooledRate P q B v) n := measureReal_nonneg
    exact (finish_action hr hL pn (pois_hasSum (pooledRate P q B v)).summable).trans
      (congrArg (fun d=>runK d L) (mark_row_action P M q hq B v))
  have e1 := transfer_recovery q hq' (P true).μ (P v).μ N s (pois (means P q B v))
    (redraw P N q true s) h0 (pois_hasSum _).summable
  have e2 := contraction hL (pois_hasSum (means P q B v)).summable (pois_hasSum (hybrid P q B
    v)).summable
  have e3 := contraction hK (pois_hasSum (pooledRate P q B v)).summable (pois_hasSum (shapeRate
    P B v)).summable
  have t1 := finite_triangle (fullMass N (P v).μ s)
    (runK (pois (means P q B v)) L) (runK (pois (shapeRate P B v)) K)
  have t2 := finite_triangle (runK (pois (means P q B v)) L)
    (runK (pois (hybrid P q B v)) L) (runK (pois (shapeRate P B v)) K)
  rw [exactPool] at e3
  change tv (fullMass N (P v).μ s) (runK (pois (means P q B v)) L) ≤ _ at e1
  linarith only [e1,e2,e3,t1,t2]

/-- For every tolerance at large raw square size there is one normalized
decoder, the same for BOTH materials, from the fixed-alphabet Poisson
experiment into the actual full observed ternary square. -/
theorem common_raw_reverse (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0} (h0 : Tendsto s atTop (𝓝 0)) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ))) :
    ∀ ε : ℝ, 0<ε →
      ∃ q, ∃ hq : 25≤q, ∀ᶠ N in atTop,
        let K := rawKernel P M (N:=N) (q:=q) (show 21≤q by omega) B (s N)
        Rows K ∧ ∀ v : Bool,
          tv (fullMass N (P v).μ (s N)) (runK (pois (shapeRate P B v)) K)<ε := by
  intro ε he
  let δ := ε/6
  have hd : 0<δ := by dsimp [δ]; positivity
  have rm := C185General.run_match (by decide) (C185General.match_symm M)
  obtain ⟨A,hA,H⟩ := alternative_consistent (P true).tail (P false).tail rm h0 hs hB
  have small := (tendsto_const_div_atTop_nhds_zero_nat (A*(B:ℝ)^2)).eventually_lt_const hd
  have tails (v : Bool) : ∀ᶠ q in atTop,
      tv (pois (means P q B v)) (pois (hybrid P q B v))<δ ∧
      tv (pois (pooledRate P q B v)) (pois (shapeRate P B v))<δ :=
    ((boundary_refill_limit P M B v).eventually_lt_const hd).and
      ((pooled_poisson_tv_limit P B v).eventually_lt_const hd)
  obtain ⟨q,hq,ha,ht⟩ := ((eventually_ge_atTop 25).and (small.and (Filter.eventually_all.mpr
    tails))).exists
  have hq' : 21≤q := by omega
  have recess (v : Bool) : ∀ᶠ N in atTop, @loss N q hq' (P true).μ (P v).μ (s N) <
      A*(B:ℝ)^2/(q:ℝ)+δ := by
    cases v
    · exact H q hq' δ hd
    · apply (reference_consistent q hq' (P true).tail h0 hs hB).eventually_lt_const
      exact lt_of_lt_of_le hd (by
        have C : 0≤A*(B:ℝ)^2/(q:ℝ) := by positivity
        linarith)
  have f (v : Bool) := ((fixed_poisson P M q hq' v h0 hs hB).2).eventually_lt_const hd
  refine ⟨q,hq,?_⟩
  filter_upwards [complement_positive P M (m:=q-1) h0 hs,
    Filter.eventually_all.mpr recess, Filter.eventually_all.mpr f] with N hN r g
  have T (v : Bool) := single_period_reverse_bound P M N q hq B v (s N) hN
  refine ⟨(T true).1,fun v=>?_⟩
  apply (T v).2.trans_lt
  have D : δ=ε/6 := rfl
  linarith only [r v,g v,ha,(ht v).1,(ht v).2,he,D]

end C185Reverse

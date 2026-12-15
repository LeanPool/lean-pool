/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Critical
public import LeanPool.C185WholeSquare.C185CutScan.Law

/-! Actual overlap counts on the recorded ternary square, and the exact
join to the B70 retained block histogram. -/

@[expose] public section

noncomputable section
open C185Square C185Collar C185Complete C185Scan C185General C185Interior
open C185Refill C185Fine C185Poisson C185Multi Filter Finset Set MeasureTheory
open scoped Topology
namespace C185CutScan

/-- Read the regular-block histogram, discard boundary marks, and pool by interior label. -/
def blockPooled (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (w : Field N) : Labels P→ℕ :=
  pooled P M q (kept (atBoundary P q) (observe (ordinary P (m:=q-1)) (C185Complete.read hq w)))

open scoped Classical in
theorem actual_histogram_entry (P : Pair) {N q : ℕ} (hq : 21 ≤ q) (w : Field N) (i : Mark P q) :
    observe (ordinary P (m:=q-1)) (C185Complete.read hq w) i =
      ∑ b : Fin (copies N q), if C185Complete.read hq w b=i.val then 1 else 0 := by
  unfold observe hist
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro b _
  let x := C185Complete.read hq w b
  change inc (tag (ordinary P) x) i=(if x=i.val then 1 else 0)
  by_cases h : ordinary P x
  · simp only [tag,dite_eq_left h,inc]
    have X : x≠i.val := fun g=>i.property (g ▸ h)
    simp [X]
  · have H : (⟨x,h⟩:Mark P q)=i ↔ x=i.val :=
      ⟨fun e=>congrArg Subtype.val e,fun e=>Subtype.ext
        (show (⟨x,h⟩:Mark P q).val=i.val from e)⟩
    simp [tag,h,inc,H]

/-- Pathwise equality holds because both sides read the SAME B70 chart.
No correspondence with the differently offset B124 blocks is asserted. -/
theorem pooled_is_cut_count (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q)
    (w : Field N) (u : Labels P) :
    blockPooled P M hq w u=countCut hq u.val.2 w := by
  classical
  unfold blockPooled pooled groupTotal total
  simp_rw [recode_at,kept,actual_histogram_entry]
  have conv (t : Pos (q-1) u.val) :
      (dictionary P M q ⟨u,t⟩).val.val=(padAt (t.val+8) u.val.2 : C185Fine.Cell (q-1)) := by
    change padAt (8+t.val) u.val.2=_
    rw [Nat.add_comm]
  simp_rw [conv]
  unfold countCut
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro b _
  let E : Pos (q-1) u.val ≃ Fin (q-1+1-winLen u.val.1.val) :=
    finCongr (by unfold winLen; omega)
  apply Fintype.sum_equiv E
  intro i
  have H : cutHit hq u.val.2 w (b,E i) ↔
      C185Complete.read hq w b=padAt (i.val+8) u.val.2 := Iff.rfl
  simp only [H]

/-- Square measure of any label count differing between the overlapping scan and pooled blocks. -/
def bankMismatch (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (v : Bool) (s : ℝ) : ℝ :=
  (grid N (P v).μ).real {x | collared P (squareField N s x) ≠
    blockPooled P M hq (squareField N s x)}

theorem bank_mismatch_sum (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (v : Bool) (s : ℝ) :
    bankMismatch P M (N:=N) hq v s ≤ ∑ u : Labels P, mismatch (N:=N) hq u.val.2 (P v).μ s := by
  let E (u : Labels P) : Set (Site N→ℝ) :=
    {x | countScan u.val.2 (squareField N s x) ≠ countCut hq u.val.2 (squareField N s x)}
  have h : {x | collared P (squareField N s x) ≠ blockPooled P M hq (squareField N s x)} ⊆ ⋃ u,
    E u := by
    intro x hx
    apply Set.mem_iUnion.mpr
    by_contra! not
    apply hx
    funext u
    have J : ¬ (countScan u.val.2 (squareField N s x) ≠ countCut hq u.val.2 (squareField N s
      x)) := not u
    exact (Classical.not_not.mp J).trans (pooled_is_cut_count P M hq _ u).symm
  exact (measureReal_mono (h₂:=measure_ne_top _ _) h).trans (measureReal_iUnion_fintype_le E)

/-- Sum each label's collared window length weighted by its fourth-order coefficient. -/
def weightedSpan (P : Pair) (v : Bool) : ℝ :=
  ∑ u : Labels P,(winLen u.val.1.val:ℝ)*(beta P v u:ℝ)

/-- The entire observable bank and the B70 pooled block statistic disagree
with asymptotic probability at most B²/q times the actual weighted span
of the retained labels. Valid for every fixed period q≥25. -/
theorem readout_critical_bound (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q) (v : Bool)
    {s : ℕ → ℝ} {B : ℝ}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N in atTop, bankMismatch P M (N:=N) (show 21≤q by omega) v (s N) <
      (B^2/(q:ℝ))*weightedSpan P v+ε := by
  let hq' : 21≤q := by omega
  let c : ℝ := Fintype.card (Labels P)
  let δ := ε/(c+1)
  have d : 0<δ := div_pos he (by dsimp [c];positivity)
  have each (u : Labels P) := native_shape_overlap P M q hq v u hs h0 hB δ d
  filter_upwards [Filter.eventually_all.mpr each] with N H
  have b := (bank_mismatch_sum P M (N:=N) hq' v (s N)).trans
    (Finset.sum_le_sum (fun u _ => (H u).le))
  have hh : (∑ u : Labels P, (B^2*(winLen u.val.1.val:ℝ)/q*(beta P v u:ℝ)+δ)) =
      (B^2/(q:ℝ))*weightedSpan P v+c*δ := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,weightedSpan,mul_sum]
    congr 1
    apply sum_congr rfl;intro i _;ring
  rw [hh] at b
  have lt : c*δ<ε := by
    have t : δ*(c+1)=ε := div_mul_cancel₀ _ (by dsimp [c];positivity)
    linarith
  linarith only [b,lt]

end C185CutScan

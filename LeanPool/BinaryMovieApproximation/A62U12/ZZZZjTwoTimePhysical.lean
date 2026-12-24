/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZiEndpointMasks

/-! The actual stopped movie and the actual stationary CTMC agree on their
two-time binary law for every nonnegative lag, including lag zero. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Bridge
  A62U12.Family A62U12.Mark Matrix NormedSpace Filter
open scoped ENNReal NNReal Matrix.Norms.Operator Topology
/-- Movies whose initial and final colors have the two prescribed values. -/
def ends (T : ℝ) (h : 0 ≤ T) (b e : Bool) : Set (Icc 0 T→Bool) :=
  {m | m ⟨0,le_rfl,h⟩=b ∧ m ⟨T,h,le_rfl⟩=e}
theorem ends_meas (T : ℝ) (h : 0 ≤ T) (b e : Bool) : MeasurableSet (ends T h b e) :=
  (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Indicator that the initial and final registers carry the required colors. -/
def bothMasks (c : W → Bool) (b e : Bool) (u w : W) : ℝ := if c u=b ∧ c w=e then 1 else 0
theorem pair_tested (c : W → Bool) (T : ℝ) (hT : 0 ≤ T) (b e : Bool) (u : W) (n : ℕ) :
    positiveSimplex n T (fun ls r => ENNReal.ofReal (atOrigin A u (micro A r ls))*
      eventPay T (ends T hT b e) (painted c 0 (fun _ => c u) ls))=
    positiveSimplex n T (fun ls r => ENNReal.ofReal
      (originFunctional A u (bothMasks c b e u) (stratumM (Sblock A) (gate A) r ls))) := by
  apply simplex_support n T hT;intro ls r ok
  have ⟨h0,h1⟩ := endpoint_paint c T 0 le_rfl ls (by simpa using ok) u (fun _ => c u) rfl
  rw [functional_stratum]
  classical
  by_cases hit : c u=b ∧ c (lastReg u ls)=e
  · have em : (fun t : Icc 0 T => painted c 0 (fun _ => c u) ls t) ∈ ends T hT b e :=
      ⟨h0.trans hit.1,h1.trans hit.2⟩
    unfold eventPay;
    rw [Set.indicator_of_mem em];
    simp only [Pi.one_apply,bothMasks,hit,true_and,ite_true,mul_one]
  · have em : (fun t : Icc 0 T => painted c 0 (fun _ => c u) ls t) ∉ ends T hT b e :=
      fun hh => hit ⟨h0.symm.trans hh.1,h1.symm.trans hh.2⟩
    simp [eventPay,em,bothMasks,hit]
variable [MeasurableSpace W] [MeasurableSingletonClass W]
theorem physical_endpoint_pair (c : W → Bool) (T : ℝ) (hT : 0 ≤ T) (b e : Bool) :
    movieEvent (clockBase W) uniformFraction (clockBase W) c
      (draw (fun u => ENNReal.ofReal (A.ν u)) (rawRows (realRow A))) (regDraw (realMove A) (rawRows
        (realRow A))) T (ends T hT b e)=
    ∑ u,ENNReal.ofReal (originFunctional A u (bothMasks c b e u) (exp (T • full A))) := by
  rw [killed_movie_event A c T hT _ (ends_meas ..)]
  simp_rw [pair_tested,←ENNReal.finsetSum_iSup_of_monotone (fun _ => simplex_monotone ..)]
  apply Finset.sum_congr rfl;intro u _
  have pos (w : W) : 0≤bothMasks c b e u w := by unfold bothMasks;split <;> norm_num
  rw [unrestricted_simplex _ _ (silent_positive A) (gate_positive A) T hT _ (functional_positive A u
    _ pos),
    gates_partition,←full_split]
/-- Physical transition matrix after the specified elapsed time. -/
def forward (T : ℝ) := exp (T • full A)
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A0" => wordMachine k u J B ha G cal
/-- Discrete measurable structure used for the word-register path law. -/
local instance : MeasurableSpace (Reg k) := ⊤
local instance : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem word_physical_pair (T : ℝ) (hT : 0 ≤ T) (b e : Bool) :
    movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
      (draw (pRow k) (timedRow k u J B ha G cal))
      (regDraw (fun x y => ENNReal.ofReal ((A0).reg x y))
        (timedRow k u J B ha G cal)) T (ends T hT b e)=
    ∑ w,ENNReal.ofReal (originFunctional A0 w (bothMasks Prod.fst b e w) (forward A0 T)) := by
  have eq : timedRow k u J B ha G cal=rawRows (realRow A0) := by
    funext z;exact (s2_timed_row k u J B ha G cal z.1 z.2).symm
  rw [eq];exact physical_endpoint_pair A0 Prod.fst T hT b e
theorem word_physical_full_event (T : ℝ) (hT : 0 ≤ T) (E : Set (Icc 0 T → Bool)) (hm :
    MeasurableSet E) :
    movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
      (draw (pRow k) (timedRow k u J B ha G cal))
      (regDraw (fun x y => ENNReal.ofReal ((A0).reg x y)) (timedRow k u J B ha G cal)) T E=
    ⨆ n,∑ w,positiveSimplex n T (fun ls r => ENNReal.ofReal (atOrigin A0 w (micro A0 r ls))*
      eventPay T E (painted Prod.fst 0 (fun _ => w.1) ls)) := by
  have eq : timedRow k u J B ha G cal=rawRows (realRow A0) := by
    funext z;exact (s2_timed_row k u J B ha G cal z.1 z.2).symm
  rw [eq];exact killed_movie_event A0 Prod.fst T hT E hm
end A62U12.Path

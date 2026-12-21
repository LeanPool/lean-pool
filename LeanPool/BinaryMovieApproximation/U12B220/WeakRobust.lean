/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.RobustBin
public import LeanPool.BinaryMovieApproximation.U12B220.GateBoundary
public import LeanPool.BinaryMovieApproximation.U12B206.LocalWords

/-! Original weak-approximation interface: the actual finite native
regular source laws are projected exactly once; CP50's explicit
local clock chart supplies word convergence. Separate side and
selected-bin null assumptions suffice. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Path
open A62U12.Ideal hiding Film
open U12B105 U12B182 U12B203 U12B206 U12B209 U12B213 U12B216 U12B136 U12B176 U12B143
open scoped ENNReal Topology
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Probability law of the Boolean film obtained by applying the observation map to a random
regular path. -/
def rawObservedProbability (P : Measure (RegularPath X)) [IsProbabilityMeasure P] (d : X → Bool) :
    ProbabilityMeasure Film :=
  ⟨P.map (U12B213.colorFilm d),
    (Measure.isProbabilityMeasure_map_iff (colorFilm_measurable d).aemeasurable).mpr inferInstance⟩

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem sample_actual_source [Finite X] (P : Measure (RegularPath X)) (d : X → Bool) (h : ℝ) :
    (P.map (U12B213.colorFilm d)).map (sample h)=(P.map Subtype.val).map (rivalGridWord d h) := by
  classical
  let := Fintype.ofFinite X
  rw [Measure.map_map (sample_measurable _) (colorFilm_measurable _),
    Measure.map_map (rivalGridWord_measurable _ _) measurable_subtype_coe]
  rfl

open scoped Classical in
/-- Selected-bin population lower bound for actual finite native
weak approximants in the CP50 local clock chart. It uses only the
separate original side-boundary and bin-boundary null conditions. -/
theorem native_robust_bernoulli_localWeak
    {τ : TopologicalSpace Film} [@OpensMeasurableSpace Film τ inferInstance]
    [@HasOuterApproxClosed Film τ]
    (chart : LocalClockChart τ)
    {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
    (P : ∀ n, Measure (RegularPath (S n))) (Q : ∀ _j n, Measure (RegularPath (S n)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
    (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) ((P n).map Subtype.val))
    (lq : ∀ j n, hiddenLaw (rivalSkeleton (retimedRival (C n) (mesh j) (mesh_pos j)))
      ((Q j n).map Subtype.val))
    (V : ProbabilityMeasure Film) (st : lineStationary (V : Measure Film))
    (fin : Integrable trueCount (V : Measure Film)) (pos : 0 < ∫ f, trueCount f ∂(V : Measure Film))
    (weak : LocalFilmWeak τ (fun n => rawObservedProbability (P n) (opp (d n))) V)
    {k : ℕ} (hk : 0 < k) (proper : ∀ᵐ f ∂(V : Measure Film), properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w)
    (left : wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (binI : wholeMean (V : Measure Film) (2 * k - 1) (2 * k)
      (symmetricBinGate hk G (frontier (Ioc a (a + w)))) = 0)
    (binJ : wholeMean (V : Measure Film) (2 * k - 1) (2 * k)
      (symmetricBinGate hk G (frontier (Ioc b (b + w)))) = 0) :
    let rate := ∫ f,trueCount f ∂(V : Measure Film)
    let x := observedBin (V : Measure Film) hk G (Ioc a (a+w)) rate
    let y := observedBin (V : Measure Film) hk G (Ioc b (b+w)) rate
    let L := liminf (fun n=>ENNReal.ofReal (dissipation (C n))) atTop
    x<y→(x=0→L=⊤ ∧ Tendsto (fun n=>dissipation (C n)) atTop atTop) ∧
      (0<x→ENNReal.ofReal (rate*bernPrice y x/(k:ℝ))≤L) := by
  let Praw (n : ℕ) := (P n).map Subtype.val
  let _ (n : ℕ) : IsProbabilityMeasure (Praw n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have wc (j : ℕ) : WordConverges (fun n=>(Praw n).map (rivalGridWord (opp (d n)) (mesh j)))
      ((V : Measure Film).map (sample (mesh j))) := by
    have w := grid_words_from_localWeak chart (fun n=>rawObservedProbability (P n) (opp (d n))) V
      weak st (mesh j)
    change WordConverges (fun n=>((P n).map (U12B213.colorFilm (opp (d n)))).map (sample (mesh j)))
      ((V : Measure Film).map (sample (mesh j))) at w
    simp_rw [sample_actual_source] at w
    exact w
  exact native_robust_bernoulli C d seed Praw Q lp lq V st fin pos wc hk proper mG a0 ab w0
    (original_boundary_gives_joint V fin hk mG left right binI)
    (original_boundary_gives_joint V fin hk mG left right binJ)

end
end U12B220

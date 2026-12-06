/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Buckets

/-!
# Experiment in general
-/

@[expose] public section
noncomputable section
open C185Square C185Grade C185Fine C185Complete MeasureTheory Filter
open scoped Topology NNReal
namespace C185General
variable (P : Pair)
/-- The limiting Poisson mean of one rare word for period `q` and exposure `B`. -/
def means (q : ℕ) (B : ℝ≥0) (v : Bool) (i : Rare (ordinary P (m := q - 1))) : ℝ≥0 :=
  B^2/q*rate P v i
/-- The mass function of the rare-word counts over the retained cells. -/
def counting (N q : ℕ) (v : Bool) (s : ℝ) :=
  counts (ordinary P (m:=q-1)) (copies N q) (cellMass (q-1) (P v).μ s)
/-- The kernel that shuffles rare counts and fills ordinary cells from material `u`. -/
def redraw (N q : ℕ) (u : Bool) (s : ℝ) :=
  reverse (ordinary P (m:=q-1)) (copies N q) (cellMass (q-1) (P u).μ s)

/-- Exact forward channel: read complete words from recorded physical letters,
then histogram rare labels. No latent site heights are observed by the statistic. -/
theorem observed_counts (N q : ℕ) (hq : 21 ≤ q) (v : Bool) (s : ℝ) :
    C185Multi.push (observe (ordinary P (m:=q-1)) (n:=copies N q))
      (C185Multi.push (@read N q hq) (fullMass N (P v).μ s))=counting P N q v s := by
  classical
  rw [observed_product hq];funext k
  simp [counting,counts,C185Multi.push,runK,C185Multi.delta,mul_ite]

/-- For any 15-rate match: physical fixed-period Poisson reduction with a finite mark space
depending on q. The reference redraw does not know which alternative generated the data. -/
theorem fixed_poisson (M : submatch P) (q : ℕ) (hq : 21 ≤ q) (v : Bool) {s : ℕ → ℝ} {B : ℝ≥0}
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ))) :
    Tendsto (fun N => C185Poisson.tv (counting P N q v (s N)) (C185Poisson.pois (means P q B
      v))) atTop (𝓝 0) ∧
    Tendsto (fun N => C185Poisson.tv (runK (C185Poisson.pois (means P q B v)) (redraw P N q
      true (s N)))
        (@readMass N q hq (P v).μ (s N))) atTop (𝓝 0) := by
  let O := ordinary P (m:=q-1)
  have ev := hp.and (complement_positive P M (m:=q-1) hs hp)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  let t (N : ℕ) := s (max K N)
  have eq : t =ᶠ[atTop] s := (eventually_ge_atTop K).mono fun N g => by simp [t,max_eq_right g]
  have ht : Tendsto t atTop (𝓝 0) := hs.congr' eq.symm
  have hE : Tendsto (fun N : ℕ => (N:ℝ)*(t N)^2) atTop (𝓝 (B:ℝ)) :=
    hB.congr' (eq.symm.mono fun N h => by dsimp only;rw [h])
  have htpos (N : ℕ) : 0<t N := (hK _ (le_max_left K N)).1
  have PP := complete_poisson q hq (P true).μ (P v).μ O htpos ht hE
    (fun N => (hK _ (le_max_left K N)).2)
    (fun i => rare_limit P M true i ht (Eventually.of_forall htpos))
    (fun i => rare_limit P M v i ht (Eventually.of_forall htpos))
    (.inr (fun x => ordinary_orders P M v x ht (Eventually.of_forall htpos)))
  constructor
  · apply PP.1.congr';filter_upwards [eq] with N h;dsimp only [counting,O];rw [h];rfl
  · apply PP.2.congr';filter_upwards [eq] with N h;dsimp only [redraw,O];rw [h];rfl

/-- The kernel that turns rare counts into a reconstructed full square field. -/
def fullRedraw {N q : ℕ} (hq : 21 ≤ q) (u : Bool) (s : ℝ) :=
  compK (redraw P N q u s) (back (N:=N) hq (P u).μ s)

end C185General

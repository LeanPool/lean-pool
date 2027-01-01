/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Growth

/-! # The loss of half a gain for each additional horizontal bracket -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → VF E} {T : VF E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {U V Z : VF E}

/-- Closure of the test-family space under vector-field differentiation and one order shift. -/
def Stable (W : Set (ℝ → 𝓓_{K}(E, ℝ))) :=
  ∀ u ∈ W, ∀ V : VF E, lower (act V u) ∈ W

/-- Solvability of the test-family equation with outputs in the same family space. -/
def Resolves (T : VF E) (X : ι → VF E) (W : Set (ℝ → 𝓓_{K}(E, ℝ))) :=
  ∀ u ∈ W, ∃ v ∈ W, ∃ h : ι → (ℝ → 𝓓_{K}(E, ℝ)), (∀ i, h i ∈ W) ∧
    ∀ r, Equation T X (u r) (v r) (fun i => h i r)

variable (ν) in
/-- A uniform growth order for each member of the test-family space. -/
def Order (s : ℝ) (W : Set (ℝ → 𝓓_{K}(E, ℝ))) := ∀ u ∈ W, Growth ν s u

variable (ν) in
/-- The growth order of differentiated test families after an improvement by ε. -/
def Gain (s : ℝ) (W : Set (ℝ → 𝓓_{K}(E, ℝ))) (V : VF E) (ε : ℝ) :=
  ∀ u ∈ W, Growth ν (1+s-ε) (act V u)

theorem base (a : Order ν s W) (p : Resolves T X W) (i : ι) : Gain ν s W (X i) 1 := by
  intro u m
  obtain ⟨v,j,h,k,q⟩ := p u m
  rw [show 1+s-1 = s by ring]
  exact horizontal q (a u m) (a v j) (fun l => a _ (k l)) i

omit [FiniteDimensional ℝ E] in
theorem second (d : Stable W) (a : Gain ν s W U t) (m : u ∈ W) (V : VF E) :
    Growth ν (1+(1+s-t)) (act U (act V u)) := by
  apply Growth.unscale
  have e : lower (act U (act V u)) = act U (lower (act V u)) := by
    funext r
    simp [lower,act]
  rw [e]
  exact a _ (d u m V)

theorem move {a b c : ℝ} (p : Growth ν a u) (q : Growth ν b v)
    (l : Growth ν c (act U v)) (h : b ≤ c) :
    Rate (a+c) (fun r => dot ν (diff U (u r)) (v r)) := by
  have t := (p.dot l).neg.sub (p.dot ((q.mono h).coeff (divergence U)))
  simp_rw [parts U]
  exact t

theorem Gain.commute {α β : ℝ} (d : Stable W) (a : Order ν s W)
    (b : Gain ν s W U α) (c : Gain ν s W V β) (i : α ≤ 1) (j : β ≤ 1) :
    Gain ν s W (bracket U V) ((α+β-1)/2) := by
  intro u m
  let Z := bracket U V
  have z : Growth ν (1+s) (act Z u) := (a _ (d u m Z)).unscale
  have l := move (c u m) z (second d b m Z) (by linarith)
  have k := move (b u m) z (second d c m Z) (by linarith)
  have t := l.sub (k.mono (by linarith))
  apply Rate.of_sq (t := (1+s-β) + (1+(1+s-α))) _ (by linarith)
  have e (r : ℝ) : size ν (act Z u r)^2 =
      dot ν (diff U (act V u r)) (act Z u r) - dot ν (diff V (act U u r)) (act Z u r) := by
    rw [size_sq]
    conv_lhs => arg 1; rw [act,show Z = bracket U V from rfl,comm]
    rw [map_sub,LinearMap.sub_apply]
    rfl
  change Rate _ (fun r => size ν (act Z u r)^2)
  simp_rw [e]
  exact t


theorem temporal (d : Stable W) (a : Order ν s W) (p : Resolves T X W) :
    Gain ν s W T (1/2) := by
  intro u m
  have t : Growth ν (1+s) (act T u) := (a _ (d u m T)).unscale
  obtain ⟨v,j,h,k,q⟩ := p u m
  have b (i : ι) : Growth ν s (act (X i) u) := by
    simpa using base a p i u m
  have l (i : ι) : Growth ν (1+s) (act (X i) (act T u)) := by
    simpa using second d (base a p i) m T
  have n := (a v j).dot t
  have y := Rate.sum fun i => move ((b i).add (a _ (k i))) t (l i) le_rfl
  apply Rate.of_sq (t := s+(1+s)) _ (by linarith)
  have e (r) : size ν (act T u r)^2 = dot ν (v r) (act T u r) +
      ∑ i, dot ν (diff (X i) ((act (X i) u + h i) r)) (act T u r) := by
    rw [size_sq]
    exact (q r).test _
  simp_rw [e]
  exact n.add y

end
end LiYau.Subelliptic

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
public import LeanPool.FPPFluctuations.Curvature.Approach.Many.Schedule

/-! Exterior tests on finite lists of sampled scales. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

variable {ι α : Type*} (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- A threshold test on a conditional probability is determined by the exterior. -/
theorem many_threshold_determined (S : Set ι) (A : Set (ι → ℝ≥0)) (θ : ℝ≥0∞) :
    IsDeterminedOutside S {ω | θ ≤ condOutside ν S A ω} := by
  intro x y heq
  change (θ ≤ condOutside ν S A x) ↔ (θ ≤ condOutside ν S A y)
  rw [condOutside_congr ν S A heq]

open Classical in
/-- The passing sequences for the decreasing enumeration of a finite radius list.
The empty list imposes no conditions. -/
@[expose] noncomputable def manyListEvent (S : ℕ × α → Set ι) (d₀ : ℕ × α → Set (ι → ℝ≥0))
    (d : (ℕ × α) → (ℕ × α) → Set (ι → ℝ≥0)) (Z : ℕ → Finset α) (U : Finset ℕ) :
    Set (ι → ℝ≥0) :=
  if h : 0 < U.card then
    let m := U.card - 1
    let e (l : Fin (m + 1)) := manyDescending U (Fin.cast (Nat.sub_add_cancel h) l)
    {x | ∃ ch : Fin (m + 1) → α, (∀ l, ch l ∈ Z (e l)) ∧
      (∀ l : Fin m, S (e l.succ, ch l.succ) ⊆ S (e l.castSucc, ch l.castSucc)) ∧
      x ∈ d₀ (e 0, ch 0) ∧ ∀ l : Fin m, x ∈ d (e l.castSucc, ch l.castSucc) (e l.succ, ch l.succ)}
  else univ

open Classical in
/-- Apply the nested chain estimate at a prescribed list of scales. -/
theorem many_measure_list_le (S : ℕ × α → Set ι) (d₀ : ℕ × α → Set (ι → ℝ≥0))
    (d : (ℕ × α) → (ℕ × α) → Set (ι → ℝ≥0)) (Z : ℕ → Finset α) (U : Finset ℕ)
    (hU : 0 < U.card) (c₀ c : ℝ≥0∞)
    (hd₀ : ∀ z, MeasurableSet (d₀ z)) (hd : ∀ z w, MeasurableSet (d z w))
    (hdet₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (hdet : ∀ z w, IsDeterminedOutside (S w) (d z w))
    (h₀ : ∀ j ∈ U, ∑ z ∈ Z j, Measure.infinitePi ν (d₀ (j, z)) ≤ c₀)
    (h₁ : ∀ j ∈ U, ∀ j' ∈ U, j' < j → ∀ z ∈ Z j, ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ (Z j').filter (fun w => S (j', w) ⊆ S (j, z)),
        condOutside ν (S (j, z)) (d (j, z) (j', w)) x ≤ c) :
    Measure.infinitePi ν (manyListEvent S d₀ d Z U) ≤ c₀ * c ^ (U.card - 1) := by
  let m := U.card - 1
  let e (l : Fin (m + 1)) := manyDescending U (Fin.cast (Nat.sub_add_cancel hU) l)
  have he (l) : e l ∈ U := manyDescending_mem _ _
  let emb (l : ℕ) : α ↪ ℕ × α := ⟨Prod.mk (e ⟨l % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩),
    fun _ _ h => congrArg Prod.snd h⟩
  let lev (l : ℕ) := (Z (e ⟨l % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)).map (emb l)
  have hem (l : Fin (m + 1)) (z : α) : emb l z = (e l, z) := by
    have hh : (⟨(l : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 1)) = l :=
      Fin.ext (Nat.mod_eq_of_lt l.isLt)
    simp only [emb, Function.Embedding.coeFn_mk, hh]
  have hlev (l : Fin (m + 1)) : lev l = (Z (e l)).map (emb l) := by
    dsimp only [lev]
    rw [show e ⟨(l : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ = e l from
      congrArg e (Fin.ext (Nat.mod_eq_of_lt l.isLt))]
  have hh₀ : ∑ z ∈ lev 0, Measure.infinitePi ν (d₀ z) ≤ c₀ := by
    rw [show lev 0 = (Z (e 0)).map (emb 0) from hlev 0, Finset.sum_map]
    simp_rw [show ∀ z, emb 0 z = (e 0, z) from hem 0]
    exact h₀ _ (he 0)
  have hh₁ : ∀ l < m, ∀ z ∈ lev l, ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ (lev (l + 1)).filter (fun w => S w ⊆ S z), condOutside ν (S z) (d z w) x ≤ c := by
    intro l hl z hz
    let i : Fin m := ⟨l, hl⟩
    change z ∈ lev i.castSucc at hz
    rw [hlev] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have hdec : e i.succ < e i.castSucc :=
      manyDescending_strictAnti U (show Fin.cast (Nat.sub_add_cancel hU) i.castSucc <
        Fin.cast (Nat.sub_add_cancel hU) i.succ from i.castSucc_lt_succ)
    have hbound := h₁ _ (he i.castSucc) _ (he i.succ) hdec w hw
    filter_upwards [hbound] with x hx
    change (∑ v ∈ (lev i.succ).filter (fun v => S v ⊆ S (emb i.castSucc w)),
      condOutside ν (S (emb i.castSucc w)) (d (emb i.castSucc w) v) x) ≤ c
    rw [hlev, Finset.filter_map, Finset.sum_map, hem i.castSucc]
    simpa only [Function.comp_apply, hem i.succ] using hx
  refine (measure_mono ?_).trans
    (many_measure_chain_exists_le ν S d₀ d lev m c₀ c hd₀ hd hdet₀ hdet hh₀ hh₁)
  intro x hx
  simp only [manyListEvent, dite_eq_left hU] at hx
  obtain ⟨ch, hm, hs, hfirst, hstep⟩ := hx
  refine ⟨fun l => (e l, ch l), ?_, hs, hfirst, hstep⟩
  intro l
  change (e l, ch l) ∈ lev l
  rw [hlev, ← hem l]
  exact Finset.mem_map_of_mem _ (hm l)

/-- Exponents in a fixed residue class that are strictly ordered are spaced by at least the modulus.
-/
theorem many_add_le_of_mod_eq {j j' b : ℕ} (hjj : j' < j) (hmod : j' % b = j % b) :
    j' + b ≤ j := by
  have ha := Nat.mod_add_div j b
  have ha' := Nat.mod_add_div j' b
  have hdiv : j' / b < j / b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left b h
    omega
  have hh := Nat.mul_le_mul_left b (Nat.succ_le_iff.mpr hdiv)
  rw [Nat.mul_succ] at hh
  omega

end FPPCurvature

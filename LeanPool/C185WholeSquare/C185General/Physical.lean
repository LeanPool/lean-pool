/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Inventory
public import LeanPool.C185WholeSquare.C185Physical.Words

/-!
# Physical in general
-/

@[expose] public section
noncomputable section
open Set MeasureTheory C185Grade C185Physical Filter
open scoped Topology
namespace C185General
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}

private theorem first_orientation {m : ℕ} {w : Word m} {k : Fin m}
    (h : letters w k = C185Ternary.first) : w k = true := by
  by_cases hk : w k = true
  · exact hk
  · rw [letters, ite_eq_right hk] at h
    exact ((by decide : C185Ternary.second ≠ C185Ternary.first) h).elim

private theorem second_orientation {m : ℕ} {w : Word m} {k : Fin m}
    (h : letters w k = C185Ternary.second) : w k ≠ true := by
  intro hk
  rw [letters, ite_eq_left hk] at h
  exact (by decide : C185Ternary.first ≠ C185Ternary.second) h

private theorem concrete3 (w : Word 3) (s : ℝ) :
    cone (rel w) s=word3 s (w 0) (w 1) (w 2) := by
  ext x
  have char : (∀ i j, rel w i j → x i<s*x j) ↔ ∀ k : Fin 3,
      letter s (w k) (x k.castSucc) (x k.succ) := by
    constructor
    · intro h k;cases hk : w k <;> simp only [letter,Bool.false_eq_true,ite_false,ite_true]
      · exact h _ _ ⟨k,.inr ⟨by simp [letters,hk],rfl,rfl⟩⟩
      · exact h _ _ ⟨k,.inl ⟨by simp [letters,hk],rfl,rfl⟩⟩
    · rintro h i j ⟨k, ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩⟩
      · simpa only [letter, ite_eq_left (first_orientation z)] using h k
      · simpa only [letter, ite_eq_right (second_orientation z)] using h k
  change (∀ i j, rel w i j → _) ↔ _ ∧ _ ∧ _
  rw [char]
  constructor
  · intro h;exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨a,b,c⟩ k;fin_cases k <;> assumption

theorem exact_tight {m} (w : Word m) (T : allTight w) (H : LinearTail μ c r)
    (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) : raw (rel w) μ s=alpha w μ c*s^(e w) := by
  have tight : ∀ i j, rel w i j → d w i=d w j+1 := by
    rintro i j ⟨k, ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩⟩
    · simpa only [ite_eq_left (first_orientation z)] using T k
    · simpa only [ite_eq_right (second_orientation z)] using T k
  have box (x : Fin (m+1) → ℝ) :
      stretch (d w) s x ∈ cone (rel w) s ↔ x∈orderCone (rel w) (d w) := by
    have eq (i j) (h : rel w i j) : stretch (d w) s x i < s*stretch (d w) s x j ↔ x i<x j := by
      unfold stretch;rw [tight i j h,pow_succ',
        ←mul_assoc];exact mul_lt_mul_iff_right₀ (by positivity)
    exact ⟨fun g i j h _ => (eq i j h).mp (g i j h),
      fun g i j h => (eq i j h).mpr (g i j h (tight _ _ h))⟩
  rw [coefficient_identity (profile w) H hs h1 hr,
    show stretch (d w) s ⁻¹' cone (rel w) s = orderCone (rel w) (d w) from Set.ext box]
  unfold alpha coeff e;ring
private theorem raw3 (w : Word 3) (μ : Measure ℝ) (s : ℝ) :
    raw (rel w) μ s=wordMass μ s (w 0) (w 1) (w 2) := by
  unfold raw;rw [concrete3];rfl
theorem companion (H : LinearTail μ c r) : alpha mate μ c=leading4 μ c := by
  let s := min 1 r
  have hp : 0<s := lt_min zero_lt_one H.radius
  have a := exact_tight mate known_costs.2.2.2 H hp (min_le_left ..) (min_le_right ..)
  rw [raw3,known_costs.2.2.1] at a
  change wordMass μ s true true false=_ at a
  rw [(three_word_rates H hp (min_le_left ..) (min_le_right ..)).2.2] at a
  exact ((mul_left_inj' (pow_ne_zero 4 hp.ne')).mp a).symm

theorem exceptional_formula {m} (w : Word m) (ex : exceptional w) (H : LinearTail μ c r)
    (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) :
    e w=3 ∧ raw (rel w) μ s=leading3 μ c*s^3-alpha mate μ c*s^4/3 := by
  obtain ⟨hm,g⟩ := exception_three ex;subst m
  change w=slackA ∨ w=slackB at g
  rw [companion H]
  rcases g with rfl|rfl
  · exact ⟨known_costs.1,(raw3 ..).trans (three_word_rates H hs h1 hr).1⟩
  · exact ⟨known_costs.2.1,(raw3 ..).trans (three_word_rates H hs h1 hr).2.1⟩

/-- The leading coefficient in the finite inventory really is the physical normalized run limit. -/
theorem leading_limit {m} (w : Word m) (H : LinearTail μ c r) :
    Tendsto (fun s : ℝ => raw (rel w) μ s / s^(e w)) (𝓝[>] 0) (𝓝 (alpha w μ c)) := by
  let C : ℝ := amplitude (d w) c * Fintype.card (Fin (m+1)) * max c 1
  have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lower : Tendsto (fun s : ℝ => alpha w μ c-C*s) (𝓝[>] 0) (𝓝 (alpha w μ c)) := by
    simpa using (tendsto_const_nhds (x:=alpha w μ c)).sub (id0.const_mul C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  all_goals
    filter_upwards [self_mem_nhdsWithin,id0.eventually_lt_const zero_lt_one,
      id0.eventually_lt_const H.radius] with s hs h1 hr
    have pos : 0<s := hs
    obtain ⟨n,b,_,_⟩ := physical_expansion (profile w) H pos h1.le hr.le
    change 0 ≤ alpha w μ c*s^(e w)-raw (rel w) μ s at n
    change alpha w μ c*s^(e w)-raw (rel w) μ s≤C*s^(e w+1) at b
    rw [pow_succ] at b
  · apply (le_div_iff₀ (pow_pos pos _)).mpr;nlinarith only [b]
  · apply (div_le_iff₀ (pow_pos pos _)).mpr;linarith
theorem exceptional_leading {m} (w : Word m) (ex : exceptional w) (H : LinearTail μ c r) :
    alpha w μ c=leading3 μ c := by
  have z : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l : Tendsto (fun s : ℝ => leading3 μ c-(alpha mate μ c/3)*s) (𝓝[>] 0) (𝓝 (leading3 μ c))
    := by
    simpa using (tendsto_const_nhds (x:=leading3 μ c)).sub (z.const_mul (alpha mate μ c/3))
  apply tendsto_nhds_unique (leading_limit w H)
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,z.eventually_lt_const zero_lt_one,
    z.eventually_lt_const H.radius] with s hs h1 hr
  have hp : 0<s := hs
  obtain ⟨g,t⟩ := exceptional_formula w ex H hp h1.le hr.le
  rw [t,g];field_simp
end C185General

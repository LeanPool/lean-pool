/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinThirdLargestAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IntegratedTails

/-!
# Helpers for `thin_third_largest`: travel of chains and the assembly

A weakly increasing chain of indices in `[-I, I] × [-J, J]` is visited from the origin in at most `3
(I + J)` unit steps
(go to the first index, then telescope along the chain). The third largest values `D_idx` are
independent across the groups
with the tail `P (D_idx > t) ≤ (m A₀)³ / t³` (`t ≥ 1`), so `integrated_tails` (`q = 1`) on the index
lattice bounds
the expected supremum of `∑ D_idx 1{D_idx > T}` over such chains by `C' (3 (I + J) + 1) / √T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ThinThirdLargestAux

universe v

/-- The travel along a weakly increasing list telescopes to the increase of the coordinate sum, so
it is bounded by the
largest coordinate sum on the list. -/
theorem travel_le_aux (M : ℤ) :
    ∀ (l : List (ℤ × ℤ)) (p : ℤ × ℤ), (p :: l).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) →
      (∀ a ∈ l, a.1 + a.2 ≤ M) → p.1 + p.2 ≤ M →
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l (p :: l)).sum + (p.1 + p.2) ≤ M
      := by
  intro l
  induction l with
  | nil => intro p _ _ hp; simpa using hp
  | cons a l ih =>
    intro p hpw hM hp
    rw [List.pairwise_cons] at hpw
    have hpa := hpw.1 a (by simp)
    have ha : a.1 + a.2 ≤ M := hM a (by simp)
    have := ih a hpw.2 (fun b hb => hM b (by simp [hb])) ha
    simp only [List.zipWith_cons_cons, List.sum_cons]
    rw [abs_of_nonneg (by linarith [hpa.1]), abs_of_nonneg (by linarith [hpa.2])]
    linarith

/-- A weakly increasing chain of indices in `[-I, I] × [-J, J]` has travel at most `3 (I + J)`. -/
theorem travel_chain_le (I J : ℕ) (ch : List (ℤ × ℤ))
    (hpw : ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2))
    (hbox : ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)) :
    (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) ch ((0, 0) :: ch)).sum ≤
      ((3 * (I + J) : ℕ) : ℤ) := by
  cases ch with
  | nil =>
    simp only [List.zipWith_nil_left, List.sum_nil]
    positivity
  | cons a l =>
    have ha := hbox a (by simp)
    have h1 := abs_le.1 ha.1
    have h2 := abs_le.1 ha.2
    have key := travel_le_aux ((I : ℤ) + J) l a hpw
      (fun b hb => by
        have hb' := hbox b (by simp [hb])
        have := abs_le.1 hb'.1
        have := abs_le.1 hb'.2
        linarith) (by linarith)
    simp only [List.zipWith_cons_cons, List.sum_cons, sub_zero]
    push_cast
    have h3 : |a.1| + |a.2| ≤ (I : ℤ) + J := add_le_add ha.1 ha.2
    linarith

/-- The extended indicator of the event that the third largest value exceeds `T`. -/
theorem indicator_third_eq {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) {g : Set (ℤ × ℤ)} (hg : g.Finite) (T :
ℝ)
    (hT : 0 ≤ T) (ω : Ω) :
    (Set.Ioi (ENNReal.ofReal T)).indicator id (third Y g ω) =
      if T < (thirdNN Y g ω : ℝ) then (thirdNN Y g ω : ℝ≥0∞) else 0 := by
  rw [← coe_thirdNN Y hg ω]
  by_cases h : T < (thirdNN Y g ω : ℝ)
  · have : ENNReal.ofReal T < (thirdNN Y g ω : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hT h)).2 h
    simp [h, this]
  · have : ¬ ENNReal.ofReal T < (thirdNN Y g ω : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact fun h' => h ((ENNReal.ofReal_lt_ofReal_iff' ).1 h').1
    simp [h, this]

/-- The pointwise comparison: the chain sum of `m D 1{D > T}` is at most `m` times the list
functional of
`integrated_tails` with travel budget `3 (I + J)`. -/
theorem chain_le_levelMax {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) (m : ℕ) (G : ℤ × ℤ → Set (ℤ × ℤ))
    (hfin : ∀ idx, (G idx).Finite) (I J : ℕ) (T : ℝ) (hT : 0 ≤ T) (ω : Ω) :
    ⨆ (ch : List (ℤ × ℤ))
        (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
          ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
        (ch.map fun idx =>
          (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
            (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ G idx ∧ s.card = 3),
              ⨅ k ∈ s, (Y k ω : ℝ≥0∞))).sum ≤
      (m : ℝ≥0∞) * ⨆ (l : List (ℤ × ℤ))
        (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
          ((3 * (I + J) : ℕ) : ℤ)),
        ∑ z ∈ l.toFinset, (if T < (thirdNN Y (G z) ω : ℝ) then (thirdNN Y (G z) ω : ℝ≥0∞) else 0) :=
        by
  classical
  refine iSup₂_le fun ch ⟨hnd, hpw, hbox⟩ => ?_
  have hsum : (ch.map fun idx =>
      (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id (third Y (G idx) ω)).sum =
      (m : ℝ≥0∞) * ∑ z ∈ ch.toFinset,
        (if T < (thirdNN Y (G z) ω : ℝ) then (thirdNN Y (G z) ω : ℝ≥0∞) else 0) := by
    rw [List.sum_map_mul_left, ← List.sum_toFinset _ hnd]
    congr 1
    exact Finset.sum_congr rfl fun z _ => indicator_third_eq Y (hfin z) T hT ω
  refine hsum.le.trans ?_
  gcongr
  exact le_iSup₂_of_le (f := fun (l : List (ℤ × ℤ)) (_ : (List.zipWith
    (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤ ((3 * (I + J) : ℕ) : ℤ))
    =>
      ∑ z ∈ l.toFinset, (if T < (thirdNN Y (G z) ω : ℝ) then (thirdNN Y (G z) ω : ℝ≥0∞) else 0))
    ch (travel_chain_le I J ch hpw hbox) le_rfl

/-- Third-largest values above `T` along weakly increasing chains of groups have expected supremum
`≤ C (I+J+1)/√T`. -/
theorem thin_third_largest_aux.{u} (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ℤ × ℤ → Ω → ℝ≥0), (∀ k, Measurable (Y k)) → iIndepFun Y P →
        (∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal A₀) →
        ∀ G : ℤ × ℤ → Set (ℤ × ℤ), (Pairwise fun idx idx' => Disjoint (G idx) (G idx')) →
        (∀ idx, (G idx).Finite ∧ (G idx).ncard ≤ m) →
        ∀ (I J : ℕ) (T : ℝ), 1 ≤ T →
          ∫⁻ ω, ⨆ (ch : List (ℤ × ℤ))
              (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
                ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
              (ch.map fun idx =>
                (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
                  (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ G idx ∧ s.card = 3),
                    ⨅ k ∈ s, (Y k ω : ℝ≥0∞))).sum ∂P ≤
            ENNReal.ofReal (C * (((I : ℝ) + J) + 1) / Real.sqrt T) := by
  obtain ⟨C', hC', hbound⟩ := (integrated_tails.{u} 1).2 ((m * A₀) ^ 3) (by positivity)
  refine ⟨3 * m * C', by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                         positivity, ?_⟩
  intro Ω _ P _ Y hYm hind hmean G hG hfin I J T hT
  have hT0 : 0 < T := by linarith
  have hUm : ∀ z, Measurable (thirdNN Y (G z)) := fun z => measurable_thirdNN fun k _ => hYm k
  have hUind : iIndepFun (fun z => thirdNN Y (G z)) P := iIndepFun_thirdNN hYm hind G hG
  have hcol : ∀ r : Fin ((1 : ℕ+) : ℕ),
      iIndepFun (fun z : {z : ℤ × ℤ // (fun _ : ℤ × ℤ => (0 : Fin ((1 : ℕ+) : ℕ))) z = r} =>
        thirdNN Y (G z)) P := fun r => hUind.precomp Subtype.val_injective
  have htail : ∀ z : ℤ × ℤ, ∀ t : ℝ, 1 ≤ t →
      P {ω | t < (thirdNN Y (G z) ω : ℝ)} ≤ ENNReal.ofReal ((m * A₀) ^ 3 / t ^ 3) :=
    fun z t ht => measure_lt_thirdNN_le hYm hind hA₀ hmean (hfin z).1 (hfin z).2 ht
  have h1 := hbound Ω P (fun z => thirdNN Y (G z)) hUm (fun _ => 0) hcol htail T hT (3 * (I + J))
  calc _ ≤ ∫⁻ ω, (m : ℝ≥0∞) * ⨆ (l : List (ℤ × ℤ))
        (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
          ((3 * (I + J) : ℕ) : ℤ)),
        ∑ z ∈ l.toFinset, (if T < (thirdNN Y (G z) ω : ℝ) then (thirdNN Y (G z) ω : ℝ≥0∞) else 0) ∂P
        :=
        lintegral_mono fun ω => chain_le_levelMax Y m G (fun idx => (hfin idx).1) I J T hT0.le ω
    _ = (m : ℝ≥0∞) * ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
        (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
          ((3 * (I + J) : ℕ) : ℤ)),
        ∑ z ∈ l.toFinset, (if T < (thirdNN Y (G z) ω : ℝ) then (thirdNN Y (G z) ω : ℝ≥0∞) else 0) ∂P
        :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (C' * (((3 * (I + J) : ℕ) : ℝ) + 1) / Real.sqrt T) := by
        gcongr
    _ ≤ ENNReal.ofReal (3 * m * C' * (((I : ℝ) + J) + 1) / Real.sqrt T) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hs]
        push_cast
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have : (0 : ℝ) ≤ (I : ℝ) + J := by positivity
        nlinarith [mul_nonneg hm0 hC'.le]

end AhlbergHoffman.Strict.Improvement.ThinThirdLargestAux

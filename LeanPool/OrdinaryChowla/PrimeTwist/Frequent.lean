/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Charts
public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Lift.Normalization
public import LeanPool.OrdinaryChowla.PrimeTwist.FrequentStatement
public import LeanPool.OrdinaryChowla.PrimeTwist.SupportedGeometry
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Choose

/-! # From normalized comparisons to many raw horizontal obstructions

Normalize once. Every remaining dense induced graph then has a local
obstruction with the very same clearing multiplier. Delete all vertices
carrying one of these obstructions, and count the possible integral forms.
-/

@[expose] public section

/-! ## Deleting all vertices with a local witness

An ordered pair of prime labels determines at most one neighbor of a given
vertex. On a balanced graph, deleting a vertex therefore costs at most twice
the number of ordered pairs of labels. If every sufficiently large induced
graph contains a witness, the full graph has many witnesses.
-/

section

open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {S : Finset ι}
  {Y T : ℝ}

private theorem mass_rows_le (h : Labelling E P) (U V : Finset ι) :
    countEdges E U V ≤ U.card * (P.card : ℝ) ^ 2 := by
  classical
  rw [count_rows]
  calc
    _ ≤ ∑ _i ∈ U, (P.card : ℝ) ^ 2 := sum_le_sum fun i _ => by exact_mod_cast h.row_le V i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem mass_symm (h : Balanced E) (U V : Finset ι) :
    countEdges E U V = countEdges E V U := by
  unfold countEdges
  rw [sum_comm]
  exact congrArg Nat.cast (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.card i j)

private theorem mass_partition (E : Edges ι) (U V : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E U V =
      countEdges E (U.filter f) V + countEdges E (U.filter fun i => ¬ f i) V := by
  unfold countEdges
  rw [← Nat.cast_add, sum_filter_add_sum_filter_not]

theorem delete_bound (hl : Labelling E P) (hb : Balanced E) (S : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E S S ≤ 2 * (S.filter f).card * (P.card : ℝ) ^ 2 +
      countEdges E (S.filter fun i => ¬ f i) (S.filter fun i => ¬ f i) := by
  let U := S.filter f
  let V := S.filter fun i => ¬ f i
  have h₁ : countEdges E S S = countEdges E U S + countEdges E V S :=
    mass_partition E S S f
  have h₂ : countEdges E V S = countEdges E U V + countEdges E V V :=
    (mass_symm hb V S).trans (mass_partition E S V f)
  change countEdges E S S ≤ 2 * U.card * (P.card : ℝ) ^ 2 + countEdges E V V
  rw [h₁, h₂]
  linarith only [mass_rows_le hl U S, mass_rows_le hl U V]

/-- If every subset retaining at least a fraction `T⁻²` of the reference mass
contains a witness, there are at least `Y / T³` vertices with witnesses. -/
theorem many_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card : ℝ) ^ 2 ≤ T * countEdges E S S)
    (f : ι → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card : ℝ) ^ 2 ≤ T ^ 2 * countEdges E U U → ∃ i ∈ U, f i) :
    ∃ V ⊆ S, Y ≤ T ^ 3 * V.card ∧ ∀ i ∈ V, f i := by
  classical
  let U := S.filter fun i => ¬ f i
  let V := S.filter f
  have ht₀ : 0 ≤ T := by linarith
  have hu : T ^ 2 * countEdges E U U < Y * (P.card : ℝ) ^ 2 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨i, hi, hf⟩ := hs U (filter_subset _ _) h
    exact (mem_filter.mp hi).2 hf
  have hu' : 2 * T * countEdges E U U < Y * (P.card : ℝ) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2 * T ≤ T ^ 2 by nlinarith) (by unfold countEdges; positivity)) hu
  have hd : countEdges E S S ≤ 2 * V.card * (P.card : ℝ) ^ 2 + countEdges E U U :=
    delete_bound hl hb S f
  have hy : Y ≤ 4 * T * V.card := by
    by_contra! hn
    linarith only [hm, hu', mul_le_mul_of_nonneg_left hd ht₀,
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg (P.card : ℝ))]
  refine ⟨V, filter_subset _ _, hy.trans ?_, fun i hi => (mem_filter.mp hi).2⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht₀

end Chowla.PrimeTwist.Spectrum

end

/-! ## A common integral form after deleting exceptional vertices -/

section

open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι] {E : Edges α} {P : Finset ℕ} {S : Finset α}
  {Y T : ℝ}

private theorem palette_bound (ι : Type*) [Fintype ι] (k : ℕ) (ht : 2 ≤ T) :
    ((CentralLift.box (T ^ k) (0 : ι → ℝ)).card : ℝ) ≤ T ^ ((k + 3) * Fintype.card ι) := by
  rw [CentralLift.box_card, CentralLift.paletteSize, Nat.cast_pow, pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have ht₁ : 1 ≤ T := by linarith
  have hk : 1 ≤ T ^ k := one_le_pow₀ ht₁
  have hh : (CentralLift.digits (T ^ k) : ℝ) < T ^ k + 1 + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₃ : (8 : ℝ) ≤ T ^ 3 := by
    exact (show (8 : ℝ) = 2 ^ 3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ht 3)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, pow_add]
  linarith only [hh, hk, mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hk)]

/-- Extract a single nonzero bounded form whose property holds simultaneously
on many vertices. Both the vertex fraction and the coefficient bound are
explicit powers of the same parameter. -/
theorem common_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card : ℝ) ^ 2 ≤ T * countEdges E S S)
    (k : ℕ) (H : α → (ι → ℤ) → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card : ℝ) ^ 2 ≤ T ^ 2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T ^ k) ∧ H i m) :
    ∃ (U : Finset α) (m : ι → ℤ), U ⊆ S ∧
      Y ≤ T ^ (3 + (k + 3) * Fintype.card ι) * U.card ∧
      m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T ^ k) ∧ ∀ i ∈ U, H i m := by
  classical
  let f := fun i => ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T ^ k) ∧ H i m
  obtain ⟨V, hV, hsize, hf⟩ := many_of_supported hl hb ht hm f hs
  have hY : 0 < Y := by
    have hpos : 0 < Y * (P.card : ℝ) ^ 2 := by
      by_contra! h
      obtain ⟨i, hi, _⟩ := hs ∅ (empty_subset _) (by simpa [countEdges] using h)
      exact notMem_empty _ hi
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have ht₀ : 0 < T := by linarith
  have hV' : 0 < (V.card : ℝ) := pos_of_mul_pos_right (hY.trans_le hsize) (by positivity)
  unfold f at hf
  choose! m hm₀ hmt hmH using hf
  let A := CentralLift.box (T ^ k) (0 : ι → ℝ)
  have ha : ∀ i ∈ V, m i ∈ A := by
    intro i hi
    exact CentralLift.mem_box (fun t => by simpa using hmt i hi t)
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp hV')
  have hc : A.card • (Y / T ^ (3 + (k + 3) * Fintype.card ι)) ≤ (V.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), pow_add]
    calc
      _ ≤ T ^ ((k + 3) * Fintype.card ι) * (T ^ 3 * (V.card : ℝ)) :=
        mul_le_mul (palette_bound ι k ht) hsize hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨w, _, hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to ha ⟨_, ha i hi⟩ hc
  let U := V.filter fun i => m i = w
  have hu : Y ≤ T ^ (3 + (k + 3) * Fintype.card ι) * U.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hw
  have hu' : 0 < (U.card : ℝ) := pos_of_mul_pos_right (hY.trans_le hu) (by positivity)
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.cast_pos.mp hu')
  obtain ⟨hj', hw'⟩ := mem_filter.mp hj
  refine ⟨U, w, (filter_subset _ _).trans hV, hu, hw' ▸ hm₀ j hj', hw' ▸ hmt j hj', ?_⟩
  intro l h
  obtain ⟨hl', he⟩ := mem_filter.mp h
  exact he ▸ hmH l hl'

end Chowla.PrimeTwist.Spectrum

end

open Filter Finset Chowla.Lift Chowla.Lift.Poly ErdosGRH
namespace Chowla.PrimeTwist.Spectrum

universe u v

theorem eventually_frequent (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (r d : ℕ)
    (hn : Normalization.{u, v} r d (sampleDegree (2 * d) (d + 3))) :
    Frequent.{u, v} r d := by
  obtain ⟨A, a, hA, ha, hn⟩ := hn
  obtain ⟨C, c, _, hc, hg⟩ :=
    eventually_supported_geometry.{v, u} hGRH r d (d + 3) (by omega)
  let L := 4 + 2 * C + (2 * C + 3) * r
  have hL : 0 < L := by unfold L; omega
  have hal : 0 < ((A * 2 : ℕ) : ℝ) := by positivity
  refine ⟨A * L, min a (c / ((A * 2 : ℕ) : ℝ)), Nat.mul_pos hA hL,
    lt_min ha (div_pos hc hal), ?_⟩
  filter_upwards [hn, hg, eventually_scale hGRH] with Y hn hg hscale
  intro Q hQ₁ hQ₂ α ι _ _ _ _ B b₀ E x v z h T hr hp hb ht hT hh hh' hm hb₀ hb₁ hB he
  have hN : 1 ≤ ((dyadicPrimes Q).card : ℝ) := by linarith [(hscale Q hQ₁ hQ₂).n16]
  have hT' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _))
  obtain ⟨S, b, R, W, hb', hbk, hdiv, hsize, hW, hv, he'⟩ :=
    hn Q hQ₁ hQ₂ hr hp hb ht hT' hh hm hb₀ hb₁ he
  let K := T ^ A
  have ht₁ : 1 ≤ T := by linarith
  have htk : T ≤ K := le_self_pow₀ ht₁ hA.ne'
  have hk := ht.trans htk
  have hk₁ := ht₁.trans htk
  have hk₂ : K ≤ K ^ 2 := le_self_pow₀ hk₁ (by norm_num)
  have hk' : K ^ 2 ≤ ((dyadicPrimes Q).card : ℝ) ^ c := by
    have hT'' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))
    have ht₂ := pow_le_pow_left₀ (zero_le_one.trans ht₁) hT'' (A * 2)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN), div_mul_cancel₀ _ hal.ne',
      pow_mul] at ht₂
    exact ht₂
  let H := fun (i : α) (m : ι → ℤ) => ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * x i| ≤ h →
    |(b : ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ K ^ (2 * C)
  have hs : ∀ U ⊆ S, Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ K ^ 2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ K ^ (2 * C)) ∧ H i m := by
    intro U hU hu
    have hw := hg B x v (fun i => normalCenter B d b (v i) (z i) (R i)) b R W Q h T K (K ^ 2)
      E U hr hQ₁ hQ₂ hh hh' (hk.trans hk₂) hk' hk₁ hk₂ hB (htk.trans hk₂) hW hp hb hu
      (fun i hi => hv i (hU hi)) (fun {_ _ _ _} hi hj h => he' (hU hi) (hU hj) h)
    simpa only [H, pow_mul] using hw
  obtain ⟨U, m, _, hu, hm₀, hmt, hmH⟩ :=
    common_of_supported hp.labelling hb hk hsize (2 * C) H hs
  have hmass : K ^ (3 + (2 * C + 3) * Fintype.card ι) ≤ T ^ (A * L) := by
    rw [hr, pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hheight : K ^ (2 * C) ≤ T ^ (A * L) := by
    rw [pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hcost : K ≤ T ^ (A * L) := by
    rw [pow_mul T A L]
    exact le_self_pow₀ hk₁ hL.ne'
  refine ⟨U, b, m, hu.trans (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)),
    hb', hbk.trans hcost, hdiv, hm₀, fun t => (hmt t).trans hheight, ?_⟩
  intro i hi
  obtain ⟨D, hD⟩ := hmH i hi
  exact ⟨D, fun s hs => (hD s hs).trans hheight⟩

end Chowla.PrimeTwist.Spectrum

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AllDepth

/-! # Removing the scalar existence premise for the true signed lattice laws -/

@[expose] public section

namespace C200.Coding
open C200.Physical Finset Real Filter
open scoped ENNReal Topology
noncomputable section

/-- The pushforward on an actual finite subset is extension by zero. -/
theorem subtype_image (S : Finset ℤ) (a : S → ℝ≥0∞) (z : ℤ) :
    epush a Subtype.val z = if hz : z ∈ S then a ⟨z, hz⟩ else 0 := by
  classical
  unfold epush; rw [tsum_fintype]
  by_cases hz : z ∈ S
  · rw [dite_eq_left hz, Finset.sum_eq_single (⟨z, hz⟩ : S)]
    · simp
    · intro i _ hi
      have h : i.val ≠ z := fun e => hi (Subtype.ext e)
      simp [h]
    · simp
  · rw [dite_eq_right hz]; apply Finset.sum_eq_zero; intro i _
    have h : i.val ≠ z := fun e => hz (e ▸ i.property)
    simp [h]

/-- Finite nonnegative rational rows approximate each normalized unbounded
lattice law from below by the same target mass, on a shared finite alphabet. -/
theorem simultaneous_lower {R : ℕ} (p : Fin R → ℤ → ℝ≥0∞) (norm : ∀ j, ∑' z, p j z = 1)
    {s : ℝ} (hs : s < 1) :
    ∃ S : Finset ℤ,
      0 ∈ S ∧
        ∃ a : Fin R → S → ℚ,
          (∀ j i, 0 ≤ a j i) ∧
            (∀ j i, (a j i : ℝ) ≤ (p j i.val).toReal) ∧
              (∀ j, s ≤ ∑ i : S, (a j i : ℝ)) ∧ ∀ j, ∑ i : S, a j i ≤ 1 :=
  by
  classical
  let f := fun j z => (p j z).toReal
  have ne (j z) : p j z ≠ ∞ := ne_top_of_tsum_ne_top ((norm j).trans_ne ENNReal.one_ne_top) z
  have ss (j) : Summable (f j) :=
    ENNReal.summable_toReal ((norm j).trans_ne ENNReal.one_ne_top)
  have tsum (j) : ∑' z, f j z = 1 := by simp [f, ← ENNReal.tsum_toReal_eq (ne j), norm]
  have almost (j) : ∀ᶠ S : Finset ℤ in atTop, (1 + s) / 2 < ∑ z ∈ S, f j z :=
    by
    have h : Tendsto (fun S : Finset ℤ => ∑ z ∈ S, f j z) atTop (𝓝 1) :=
      tsum j ▸ (ss j).hasSum
    exact h.eventually_const_lt (by linarith only [hs])
  obtain ⟨S, mass, hzero⟩ :=
    ((Filter.eventually_all.mpr almost).and (eventually_ge_atTop ({0} : Finset ℤ))).exists
  have zero : (0 : ℤ) ∈ S := hzero (Finset.mem_singleton_self 0)
  let δ := (1 - s) / (2 * (S.card + 1))
  have del : 0 < δ := by dsimp [δ]; positivity
  have rh (j : Fin R) (i : S) : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ f j i.val ∧ f j i.val - δ ≤ q :=
    by
    have pp : 0 ≤ f j i.val := ENNReal.toReal_nonneg
    by_cases pos : 0 < f j i.val
    · obtain ⟨q, lo, hi⟩ := exists_rat_btwn (max_lt pos (sub_lt_self _ del))
      exact
        ⟨q, by exact_mod_cast ((le_max_left ..).trans lo.le : (0 : ℝ) ≤ q), hi.le,
          (le_max_right ..).trans lo.le⟩
    · refine ⟨0, le_rfl, by simpa using pp, ?_⟩; push_cast; linarith only [pp, del, pos]
  choose a hp hup hlo using rh
  refine ⟨S, zero, a, hp, hup, ?_, ?_⟩
  · intro j
    have e := Finset.sum_le_sum (s := univ) (fun (i : S) _ => hlo j i)
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul] at e
    have dt : δ * (2 * (S.card + 1)) = 1 - s := by dsimp [δ]; field_simp
    nlinarith [mass j]
  · intro j
    have up := Finset.sum_le_sum (s := univ) (fun (i : S) _ => hup j i)
    rw [Finset.sum_coe_sort] at up
    have le := (ss j).sum_le_tsum S (fun _ _ => ENNReal.toReal_nonneg)
    rw [tsum] at le
    exact_mod_cast (up.trans le)

/-- At any fixed depth the common-mass target is achieved by an ordinary
finite rational digit table. No entropy witness or whole-joint oracle is needed. -/
theorem exists_digit {R : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) (τ : ℝ) (L : ℕ) :
    Nonempty (DigitCertificate u T τ L) := by
  classical
  let f := fun n : ℕ => (1 : ℝ) - 1 / (n + 1 : ℝ)
  have tend : Tendsto f atTop (𝓝 1) := by
    simpa [f] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have close : Tendsto (fun n => 2 * (1 - ((f n) ^ R) ^ L)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tend.pow R).pow L))
  obtain ⟨N, err⟩ := (close.eventually_lt_const (Real.exp_pos (-τ * L))).exists
  let s := f N
  have spos : 0 ≤ s := by
    dsimp [s, f]; rw [sub_nonneg, div_le_one (by positivity)]
    linarith only [(Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
  have small : s < 1 := by dsimp [s, f]; apply sub_lt_self; positivity
  let p := fun j => thermalSite (u j) (T j)
  obtain ⟨S, zero, a, hp, hup, hlo, hn⟩ :=
    simultaneous_lower p (fun j => thermalSite_norm _ (hT j)) small
  let marker : S := ⟨0, zero⟩
  let q := fun (j : Fin R) (i : S) => a j i + if i = marker then 1 - ∑ t : S, a j t else 0
  have qa (j i) : a j i ≤ q j i := by unfold q; split <;> linarith only [hn j]
  let w := fun j => epush (fun i : S => posRat (a j i)) Subtype.val
  refine
    ⟨⟨S, inferInstance, q, fun j i => (hp j i).trans (qa j i), ?_, Subtype.val, w, ?_, ?_,
        ?_⟩⟩
  · intro j
    simp [q, Finset.sum_add_distrib]
  · intro j z
    rw [show w j z = _ from subtype_image S _ z]
    split
    · next hz =>
        apply (ENNReal.ofReal_le_iff_le_toReal ?_).mpr (hup j ⟨z, hz⟩)
        exact
          ne_top_of_tsum_ne_top ((thermalSite_norm (u j) (hT j)).trans_ne ENNReal.one_ne_top)
            z
    · exact bot_le
  · intro j z;
    exact
      image_le (fun i => ENNReal.ofReal_le_ofReal (by exact_mod_cast qa j i)) Subtype.val z
  · have mass (j) : (∑' z, w j z).toReal = ∑ i : S, (a j i : ℝ) :=
      by
      have v := epush_eval (fun i : S => posRat (a j i)) Subtype.val (fun _ : ℤ => 1)
      simp only [mul_one, tsum_fintype (β := S)] at v
      change (∑' z, epush _ _ z).toReal = _
      rw [v]
      unfold posRat
      rw [←
        ENNReal.ofReal_sum_of_nonneg
          (fun i _ => show 0 ≤ (a j i : ℝ) by exact_mod_cast hp j i),
        ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => by exact_mod_cast hp j i))]
    rw [ENNReal.toReal_pow, ENNReal.toReal_prod]
    have lower : s ^ R ≤ ∏ j, (∑' z, w j z).toReal :=
      by
      have h :=
        Finset.prod_le_prod₀ (s := univ) (fun (j : Fin R) _ => spos)
          (fun (j : Fin R) _ => show s ≤ (∑' z, w j z).toReal by rw [mass]; exact hlo j)
      simpa using h
    have powle := pow_le_pow_left₀ (pow_nonneg spos R) lower L
    change 2 * (1 - (s ^ R) ^ L) < _ at err
    linarith only [powle, err]

end
end C200.Coding

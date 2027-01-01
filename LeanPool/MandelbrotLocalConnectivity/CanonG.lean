/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Data.Fin.Tuple.Sort
public import LeanPool.MandelbrotLocalConnectivity.CanonF

/-!
# Canonical weighted arc diagrams, part G: the choice of the arcs and the numerical estimates

A maximal family of inequivalent good arcs, sorted by length. By the area inequality at most `8.4
p` arcs are good. The total length of all but the `3p` longest ones is small, because the region
over a long
interval has area close to `π / 3`. This gives a diagram with `card` without any topology of
surfaces.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/-! ## Numerical estimates -/

section
variable {l : ℝ} (hl : 2 < Real.exp (π * l))
include hl

lemma ang_aux : 0 < 2 / (Real.exp (π * l) - 1) ∧ 2 / (Real.exp (π * l) - 1) < 2 :=
  ⟨div_pos two_pos (by linarith), by rw [div_lt_iff₀ (by linarith)]; linarith⟩

lemma ang_ge : 3 / 8 ≤ ang l := by
  obtain ⟨h1, h2⟩ := ang_aux hl
  rw [ang]
  set x := 2 / (Real.exp (π * l) - 1)
  have h3 : √(3 * (1 + x) ^ 2 + 1) ≤ 16 / 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h4 : 0 < √(3 * (1 + x) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have h5 : 3 / 16 ≤ 1 / √(3 * (1 + x) ^ 2 + 1) := by rw [le_div_iff₀ h4]; linarith
  have h6 : 1 / √(3 * (1 + x) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one h4]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (1 + x)])
  have h7 := Real.sin_le (Real.arcsin_nonneg.2 (by positivity : 0 ≤ 1 / √(3 * (1 + x) ^ 2 + 1)))
  rw [Real.sin_arcsin (by linarith) h6] at h7
  linarith

lemma ang_sharp : π / 3 - √3 / 2 * (2 / (Real.exp (π * l) - 1)) ≤ ang l :=
  by
  obtain ⟨h1, h2⟩ := ang_aux hl
  rw [ang]
  set x := 2 / (Real.exp (π * l) - 1)
  have hp := Real.pi_pos
  have h4 : 0 < √(3 * (1 + x) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  set y := 1 / √(3 * (1 + x) ^ 2 + 1) with hy
  have h5 : 1 / 2 - 3 / 8 * x ≤ y :=
    by
    rcases le_total (4 / 3) x with hx | hx
    · have : 0 < y := by positivity
      linarith
    rw [hy, le_div_iff₀ h4]
    refine le_of_sq_le_sq ?_ zero_le_one |> fun h => h
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : 0 ≤ x ^ 2 * (60 - 27 * x ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    have h8 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have h6 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ h4]
    have : 2 ≤ √(3 * (1 + x) ^ 2 + 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have h0 : 0 < y := by positivity
  set θ := Real.arcsin y with hθ
  have h7 : Real.sin θ = y := Real.sin_arcsin (by linarith) (by linarith)
  have h8 : θ ≤ π / 6 := by
    rw [hθ, Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      Real.sin_pi_div_six];
    exact h6
  have h9 : 0 ≤ θ := Real.arcsin_nonneg.2 h0.le
  have h10 : √3 / 2 * (π / 6 - θ) ≤ Real.sin (π / 6) - Real.sin θ :=
    by
    refine
      Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 (π / 6))
        Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
        (fun t ht => ?_) θ ⟨h9, h8⟩ (π / 6) ⟨by positivity, le_rfl⟩ h8
    rw [interior_Icc] at ht
    rw [Real.deriv_sin, ← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith) ht.2.le
  rw [h7, Real.sin_pi_div_six] at h10
  have h11 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h12 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h13 : √3 * (√3 / 2 * (π / 6 - θ)) ≤ √3 * (3 / 8 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) h12.le
  have h14 : √3 * (√3 / 2 * (π / 6 - θ)) = 3 / 2 * (π / 6 - θ) := by
    rw [← mul_assoc, ← mul_div_assoc, h11]
  rw [h14] at h13
  linarith
end

lemma log_le_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ √y := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hs := Real.sqrt_nonneg y
  have h1 := Real.sum_le_exp_of_nonneg hs 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : √y ^ 2 = y := Real.sq_sqrt hy
  refine le_trans ?_ h1
  generalize √y = s at *
  rw [← h2]; norm_num
  nlinarith [mul_nonneg hs (sq_nonneg (s - 3 / 2))]

lemma sum_inv_sqrt (N m : ℕ) :
    ∑ i ∈ Finset.range m, (if N ≤ i then 1 / √((i : ℝ) + 1 - N) else 0) ≤
      2 * √((m : ℝ) - N) :=
  by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have h1 : (N : ℝ) ≤ m := by exact_mod_cast h
      have h2 : 0 < √((m : ℝ) + 1 - N) := Real.sqrt_pos.2 (by linarith)
      have h3 : √((m : ℝ) + 1 - N) ^ 2 = m + 1 - N := Real.sq_sqrt (by linarith)
      have h4 : √((m : ℝ) - N) ^ 2 = m - N := Real.sq_sqrt (by linarith)
      have h5 : 1 / √((m : ℝ) + 1 - N) ≤ 2 * √((m : ℝ) + 1 - N) - 2 * √((m : ℝ) - N) :=
        by
        rw [div_le_iff₀ h2]
        nlinarith [sq_nonneg (√((m : ℝ) + 1 - N) - √((m : ℝ) - N))]
      push_cast; linarith
    · rw [add_zero]; refine ih.trans ?_
      push_cast; gcongr; linarith

/-- **The numerical estimate.** `l i` are the lengths of the good arcs, in decreasing order; `D`
is the part of the ends in no good interval. -/
theorem numerics {p m : ℕ} (hp : 2 ≤ p) {l : Fin m → ℝ} (hl : ∀ i, 2 < Real.exp (π * l i))
    (hanti : Antitone l) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∑ i, 2 * ang (l i) + π / 2 * D ≤ 2 * π * (p - 1)) : D + 4 * m + 2 * ∑ i ∈
        Finset.univ.filter (fun i : Fin m => 3 * p ≤ i.val), l i ≤ 53 * p := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_d2
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  -- number of arcs
  have h1 : (m : ℝ) * (3 / 4) ≤ ∑ i, 2 * ang (l i) := by
    have : ∑ _i : Fin m, (3 / 4 : ℝ) ≤ ∑ i, 2 * ang (l i) := Finset.sum_le_sum fun i _ => by
        linarith [ang_ge (hl i)]
    simpa using this
  have hDpi : 0 ≤ π / 2 * D := by positivity
  have hm : (m : ℝ) ≤ 8.4 * p := by nlinarith
  have hDp : D ≤ 4 * p := by
    have h2 : 0 ≤ ∑ i, 2 * ang (l i) := Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two
        (ang_nonneg _)
    have : π * D ≤ π * (4 * (p - 1)) := by linarith
    linarith [le_of_mul_le_mul_left this hpi]
  -- the length of a dropped arc
  have key : ∀ i : Fin m, 3 * p ≤ (i : ℕ) → l i ≤ √(14 * p) / π * (1 / √((i : ℝ) + 1 - (3 * p :
      ℕ))) := fun i hi => by
    have hi' : (3 * p : ℝ) ≤ i := by exact_mod_cast hi
    have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    set x := 2 / (Real.exp (π * l i) - 1) with hx
    have hx0 : 0 < x := (ang_aux (hl i)).1
    have h3 : ((i : ℝ) + 1) * (2 * (π / 3 - √3 / 2 * x)) ≤ ∑ j, 2 * ang (l j) := by
      have e1 : ∑ j ∈ Finset.Iic i, 2 * (π / 3 - √3 / 2 * x) ≤ ∑ j ∈ Finset.Iic i, 2 * ang (l j)
          := Finset.sum_le_sum fun j hj => by
        have h4 := ang_sharp (hl j)
        have h5 : l i ≤ l j := hanti (Finset.mem_Iic.1 hj)
        have h6 : 2 / (Real.exp (π * l j) - 1) ≤ x := by
          have := hl i
          rw [hx]; gcongr; linarith
        have h7 : √3 / 2 * (2 / (Real.exp (π * l j) - 1)) ≤ √3 / 2 * x := by gcongr
        linarith
      rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at e1
      push_cast at e1
      exact e1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => mul_nonneg zero_le_two (ang_nonneg _))
    have hs3 : √3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    set j : ℝ := (i : ℝ) + 1 - (3 * p : ℕ) with hj
    have hj1 : 1 ≤ j := by rw [hj]; push_cast; linarith
    have hcast : ((3 * p : ℕ) : ℝ) = 3 * p := by push_cast; ring
    -- `(j + 3) (2π / 3) ≤ √3 (i + 1) x`
    have h4 : (j + 3) * (2 * π / 3) ≤ √3 * ((i : ℝ) + 1) * x := by
      have : ((i : ℝ) + 1) * (2 * (π / 3 - √3 / 2 * x)) = ((i : ℝ) + 1) * (2 * π / 3)
          - √3 * ((i : ℝ) + 1) * x := by ring
      rw [hj, hcast]; nlinarith
    have hE : 0 < Real.exp (π * l i) - 1 := by linarith [hl i]
    have hxE : x * (Real.exp (π * l i) - 1) = 2 := by rw [hx]; field_simp
    have h5 : j * (Real.exp (π * l i) - 1) ≤ 14 * p := by
      have h6 : (j + 3) * (2 * π / 3) * (Real.exp (π * l i) - 1) ≤ √3 * ((i : ℝ) + 1) * 2 := by
        have := mul_le_mul_of_nonneg_right h4 hE.le
        rwa [mul_assoc (√3 * _), hxE] at this
      have h7 : √3 * ((i : ℝ) + 1) ≤ 1.7321 * (8.4 * p) := mul_le_mul hs3 (him.trans hm)
          (by positivity) (by norm_num)
      have h8 : j * 2.09 * (Real.exp (π * l i) - 1) ≤ (j + 3) * (2 * π / 3) * (Real.exp (π * l i)
          - 1) := by gcongr <;> linarith
      nlinarith
    have h6 : π * l i ≤ √(14 * p / j) := by
      have h7 : Real.exp (π * l i) ≤ 1 + 14 * p / j := by
        have : Real.exp (π * l i) - 1 ≤ 14 * p / j := by rw [le_div_iff₀ (by linarith)]; linarith
        linarith
      refine le_trans ?_ (log_le_sqrt (y := 14 * p / j) (by positivity))
      rw [Real.le_log_iff_exp_le (by positivity)]; exact h7
    rw [Real.sqrt_div (by positivity)] at h6
    calc l i = π * l i / π := by field_simp
      _ ≤ (√(14 * p) / √j) / π := by gcongr
      _ = _ := by ring
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => 3 * p ≤ i.val), l i ≤ √(14 * p)
      / π * (2 * √((m : ℝ) - (3 * p : ℕ))) := by
    have e1 := sum_inv_sqrt (3 * p) m
    rw [← Fin.sum_univ_eq_sum_range (fun i => if 3 * p ≤ i then 1 / √((i : ℝ) + 1 - (3 * p : ℕ))
        else 0)] at e1
    rw [Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum (g := fun i : Fin m => √(14 * p) / π * (if 3 * p ≤ (i : ℕ)
        then 1 / √(((i : ℕ) : ℝ) + 1 - (3 * p : ℕ)) else 0)) fun i _ => ?_) ?_
    · split_ifs with h
      · exact key i h
      · simp
    · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have h3 : √(14 * p) * √((m : ℝ) - (3 * p : ℕ)) ≤ 8.7 * p := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast; nlinarith
  have h4 : √(14 * p) / π * (2 * √((m : ℝ) - (3 * p : ℕ))) ≤ 5.6 * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; nlinarith
  linarith

/-! ## The family of good arcs -/

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- both orientations of the arcs of a family -/
def ori (hp : ∀ e, 0 < h e) {m : ℕ} (A : Fin m → Arc P h) (u : Fin m × Bool) : Arc P h :=
  if u.2 then A u.1 else (A u.1).rev hp

variable (H : Sys Y F P h)
include H

lemma ori_neq {m : ℕ} {A : Fin m → Arc P h} (hA : ∀ i j, i ≠ j → ¬(A i).Rel H.pos (A j))
    (u v : Fin m × Bool) (huv : u ≠ v) : ¬(ori H.pos A u).Eqv (ori H.pos A v) :=
  by
  obtain ⟨i, s⟩ := u
  obtain ⟨j, t⟩ := v
  intro E
  by_cases hij : i = j
  · subst hij
    cases s <;> cases t <;> simp only [ori, ite_true, Bool.false_eq_true, ite_false] at E
    · exact huv rfl
    · exact (A i).not_eqv_rev H E.symm
    · exact (A i).not_eqv_rev H E
    · exact huv rfl
  · refine hA i j hij ?_
    cases s <;> cases t <;> simp only [ori, ite_true, Bool.false_eq_true, ite_false] at E
    · exact .inl (by simpa using E.rev H.pos)
    · exact .inr (by simpa using E.rev H.pos)
    · exact .inr E
    · exact .inl E

lemma ori_ell {m : ℕ} (A : Fin m → Arc P h) (u : Fin m × Bool) :
    (ori H.pos A u).ell = (A u.1).ell :=
  by
  obtain ⟨i, _ | _⟩ := u
  · exact Arc.ell_rev H _
  · rfl

open scoped Classical in
/-- **The good arcs**, all of them, with the two estimates that give `err`. -/
theorem select [Fintype ι] (hY : IsOpen Y) {p : ℕ} (hp : 2 ≤ p) (hB : ∫⁻ z in core Y P h,
    ENNReal.ofReal (Cusp.lam Y z ^ 2) ≤ ENNReal.ofReal (2 * π * (p - 1))) :
    ∃ (m : ℕ) (A : Fin m → Arc P h) (D : ι → ℝ), (∀ i j, i ≠ j → ¬ (A i).Rel H.pos (A j))
        ∧ (∀ b : Arc P h, b.Good → ∃ i, b.Rel H.pos (A i)) ∧ (∀ e, 0 ≤ D e) ∧
      (∀ e, 1 / h e ≤ D e + ∑ u with (ori H.pos A u).e = e, (A u.1).ell) ∧ ∑ e, D e + 4 * m + 2 *
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => 3 * p ≤ i.val), (A i).ell ≤ 53 * p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi := Real.pi_pos
  have hB0 : 0 ≤ 2 * π * ((p : ℝ) - 1) := by have : (0 : ℝ) ≤ p - 1 := by linarith
                                             positivity
  -- families of inequivalent good arcs
  let Q : ℕ → Prop := fun m => ∃ A : Fin m → Arc P h, (∀ i, (A i).Good) ∧ ∀ i j, i ≠ j → ¬ (A
      i).Rel H.pos (A j)
  have hgood : ∀ {m : ℕ} {A : Fin m → Arc P h}, (∀ i, (A i).Good) → ∀ u, (ori H.pos A u).Good :=
      fun {m A} hg u => by
    rw [Arc.Good, ori_ell H]; exact hg u.1
  have hbd : ∀ m, Q m → m ≤ 9 * p := by
    rintro m ⟨A, hg, hA⟩
    have h1 := total H hY hB0 hB (ori H.pos A) (hgood hg) (ori_neq H hA) (X := fun _ => ∅)
        (fun _ => .empty) (fun _ => empty_subset _) (by simp)
    have h2 : ∑ _u : Fin m × Bool, (3 / 8 : ℝ) ≤ ∑ u, ang (ori H.pos A u).ell := Finset.sum_le_sum
        fun u _ => ang_ge (hgood hg u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, measure_empty, ENNReal.toReal_zero, mul_zero] at h1 h2
    push_cast at h2
    have := Real.pi_lt_d2
    have h3 : (m : ℝ) ≤ 9 * p := by nlinarith
    exact_mod_cast h3
  have hQ0 : Q 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  set m := Nat.findGreatest Q (9 * p) with hm
  obtain ⟨A₀, hg₀, hA₀⟩ : Q m := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ¬ Q (m + 1) := fun h1 => absurd (Nat.le_findGreatest (hbd _ h1) h1) (by omega)
  -- sort them
  let σ := Tuple.sort fun i => -(A₀ i).ell
  have hσ := Tuple.monotone_sort fun i => -(A₀ i).ell
  let A : Fin m → Arc P h := fun i => A₀ (σ i)
  have hanti : Antitone fun i => (A i).ell := fun i j hij => by
    have := hσ hij; simp only [comp_apply] at this; linarith
  have hg : ∀ i, (A i).Good := fun i => hg₀ _
  have hA : ∀ i j, i ≠ j → ¬ (A i).Rel H.pos (A j) := fun i j hij => hA₀ _ _ fun h => hij
      (σ.injective h)
  have hcompl : ∀ b : Arc P h, b.Good → ∃ i, b.Rel H.pos (A i) := fun b hb => by
    by_contra! hnb
    refine hmax ⟨Fin.cons b A, fun i => ?_, fun i j => ?_⟩
    · cases i using Fin.cases <;> simp [hb, hg]
    · cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · intro _; simpa using hnb _
      · intro _; simpa using fun h => hnb _ (Arc.Rel.symm h)
      · intro hij; simpa using hA _ _ fun h => hij (by rw [h])
  have hcompl' : ∀ b : Arc P h, b.Good → ∃ u, b.Eqv (ori H.pos A u) := fun b hb => by
    obtain ⟨i, h | h⟩ := hcompl b hb
    · exact ⟨(i, true), h⟩
    · exact ⟨(i, false), h⟩
  -- the points in no good interval
  let O := ori H.pos A
  let Z : Fin m × Bool → Set ℝ := fun u => ⋃ n : ℤ, (fun x : ℝ => x + n) ⁻¹' (O u).J
  have hJo : ∀ u, IsOpen (O u).J := fun u => by
    obtain ⟨lo, hi, -, h2⟩ := H.Jv_Ioo (O u).L (O u).N
    rw [Arc.J, h2]; exact isOpen_Ioo
  have hJf : ∀ u, volume (O u).J ≠ ⊤ := fun u => by
    obtain ⟨lo, hi, -, h2⟩ := H.Jv_Ioo (O u).L (O u).N
    rw [Arc.J, h2]; simp
  have hZo : ∀ u, IsOpen (Z u) := fun u => isOpen_iUnion fun n => (hJo u).preimage (by fun_prop)
  let X : ι → Set ℝ := fun e => Ico 0 1 \ ⋃ u ∈ {u | (O u).e = e}, Z u
  have hX : ∀ e, MeasurableSet (X e) := fun e => measurableSet_Ico.diff (isOpen_biUnion fun u _ =>
      hZo u).measurableSet
  have hX1 : ∀ e, X e ⊆ Ico 0 1 := fun e => sdiff_subset
  have hXf : ∀ e, volume (X e) ≠ ⊤ := fun e => ((measure_mono (hX1 e)).trans_lt (by simp)).ne
  have hXb : ∀ e, ∀ x ∈ X e, ∀ b : Arc P h, b.e = e → b.Good → ∀ n : ℤ, x + n ∉ b.J := by
    rintro e x hx b rfl hb n h1
    obtain ⟨u, hu⟩ := hcompl' b hb
    obtain ⟨k, hk⟩ := hu.J
    refine hx.2 (mem_iUnion₂.2 ⟨u, hu.1.symm, mem_iUnion.2 ⟨n + k, ?_⟩⟩)
    have := (hk (x + n)).2 h1
    simp only [mem_preimage]; push_cast; rwa [← add_assoc]
  have hT := total H hY hB0 hB O (hgood hg) (ori_neq H hA) hX hX1 hXb
  -- translates of `J` in one period
  have hZv : ∀ u, volume (Ico (0 : ℝ) 1 ∩ Z u) ≤ volume (O u).J := fun u => by
    have e1 : Ico (0 : ℝ) 1 ∩ Z u = ⋃ n : ℤ, Ico (0 : ℝ) 1 ∩ (fun x : ℝ => x + n) ⁻¹' (O u).J :=
        inter_iUnion _ _
    have e2 : ∀ n : ℤ, volume (Ico (0 : ℝ) 1 ∩ (fun x : ℝ => x + n) ⁻¹' (O u).J) = volume (Ico (n :
      ℝ)
        (n + 1) ∩ (O u).J) := fun n => by
      rw [← measure_preimage_add_right volume (n : ℝ) (Ico (n : ℝ) (n + 1) ∩ (O u).J)]
      congr 1; ext x; simp [add_comm (n : ℝ) 1]
    rw [e1]
    refine (measure_iUnion_le _).trans ?_
    simp_rw [e2]
    rw [← measure_iUnion]
    · exact measure_mono (iUnion_subset fun n => inter_subset_right)
    · intro n k hnk
      refine disjoint_left.2 fun x h1 h2 => hnk ?_
      have h1 := h1.1; have h2 := h2.1
      have k1 : (n : ℝ) < k + 1 := by linarith [h1.1, h2.2]
      have k2 : (k : ℝ) < n + 1 := by linarith [h1.2, h2.1]
      have k3 : n < k + 1 := by exact_mod_cast k1
      have k4 : k < n + 1 := by exact_mod_cast k2
      omega
    · exact fun n => measurableSet_Ico.inter (hJo u).measurableSet
  have hcov : ∀ e, 1 ≤ (volume (X e)).toReal + ∑ u with (O u).e = e, (volume (O u).J).toReal :=
      fun e => by
    have h1 : volume (Ico (0 : ℝ) 1) ≤ volume (X e) + ∑ u with (O u).e = e, volume (O u).J := by
      have : Ico (0 : ℝ) 1 ⊆ X e ∪ ⋃ u ∈ (Finset.univ.filter fun u => (O u).e = e), (Ico (0 : ℝ)
          1 ∩ Z u) := fun x hx => by
        by_cases h2 : x ∈ ⋃ u ∈ {u | (O u).e = e}, Z u
        · obtain ⟨u, h3, h4⟩ := mem_iUnion₂.1 h2
          exact .inr (mem_iUnion₂.2 ⟨u, by simpa using h3, hx, h4⟩)
        · exact .inl ⟨hx, h2⟩
      refine (measure_mono this).trans ((measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u _ => hZv u))))
    have hsf : ∑ u with (O u).e = e, volume (O u).J ≠ ⊤ := ENNReal.sum_ne_top.2 fun u _ => hJf u
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hXf e, hsf⟩) h1
    rw [ENNReal.toReal_add (hXf e) hsf, ENNReal.toReal_sum fun u _ => hJf u] at h2
    simpa using h2
  refine ⟨m, A, fun e => (volume (X e)).toReal / h e, hA, hcompl, fun e => div_nonneg
      ENNReal.toReal_nonneg (H.pos e).le, fun e => ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (hcov e) (H.pos e).le
    rw [add_div, Finset.sum_div] at h1
    refine h1.trans (add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun u hu => ?_)))
    rw [← ori_ell H, Arc.ell]
    rw [show (ori H.pos A u).e = e from (Finset.mem_filter.1 hu).2]
  · refine numerics hp (l := fun i => (A i).ell) hg hanti (Finset.sum_nonneg fun e _ => div_nonneg
      ENNReal.toReal_nonneg (H.pos e).le) (le_trans (le_of_eq ?_) hT)
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [O, ori_ell H, Fintype.sum_bool]; ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
end

end MLC.CanonProof

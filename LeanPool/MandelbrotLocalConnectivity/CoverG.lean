/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import LeanPool.MandelbrotLocalConnectivity.CoverF

/-! ## 9. The return map is a Blaschke product of degree two -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.FinOrb MLC.Delay MLC.Centers

lemma le_one_of_bdry {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1))
    (hp :
      ∀ ε : ℝ,
        0 < ε → ε < 1 → ∃ r : ℝ, r < 1 ∧ ∀ b : ℂ, r < ‖b‖ → ‖b‖ < 1 → ‖g b‖ * (1 - ε) ≤ 1)
    {b : ℂ} (hb : ‖b‖ < 1) : ‖g b‖ ≤ 1 :=
  by
  by_contra! h
  set x := ‖g b‖
  have hx : 0 < x := one_pos.trans h
  have e : x * (1 - (x - 1) / (2 * x)) = (x + 1) / 2 := by field_simp; ring
  obtain ⟨r, hr, hr'⟩ :=
    hp ((x - 1) / (2 * x)) (div_pos (by linarith) (by positivity))
      (by rw [div_lt_one (by positivity)]; linarith)
  have h1 : 0 < 1 - (x - 1) / (2 * x) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hr hb)
  have hs0 : 0 < s := ((norm_nonneg b).trans (le_max_right _ _)).trans_lt hs1
  have h2 : x ≤ 1 / (1 - (x - 1) / (2 * x)) :=
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 s) isBounded_ball ?_
        (fun z hz => ?_)
        (subset_closure (mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hs1)))
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hs0.ne']; exact hd.mono (closedBall_subset_ball hs2)
    · rw [frontier_ball _ hs0.ne', mem_sphere_zero_iff_norm] at hz
      rw [le_div_iff₀ h1];
      exact hr' z (by rw [hz]; exact (le_max_left _ _).trans_lt hs1) (by rw [hz]; exact hs2)
  rw [le_div_iff₀ h1, e] at h2; linarith

/--
a function without zeros on the disk with `|h| → 1` at the boundary is a constant of modulus one
-/
lemma const_norm {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (h0 : ∀ b ∈ ball (0 : ℂ) 1, h b ≠ 0)
    (hp :
      ∀ ε : ℝ,
        0 < ε →
          ε < 1 →
            ∃ r : ℝ,
              r < 1 ∧ ∀ b : ℂ, r < ‖b‖ → ‖b‖ < 1 → 1 - ε ≤ ‖h b‖ ∧ ‖h b‖ * (1 - ε) ≤ 1) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ b ∈ ball (0 : ℂ) 1, h b = κ :=
  by
  have h1 : ∀ b ∈ ball (0 : ℂ) 1, ‖h b‖ = 1 := fun b hb =>
    by
    have hb' := mem_ball_zero_iff.1 hb
    have a1 :=
      le_one_of_bdry hd
        (fun ε e0 e1 =>
          (hp ε e0 e1).imp fun r hr => ⟨hr.1, fun b b1 b2 => (hr.2 b b1 b2).2⟩)
        hb'
    have a2 :=
      le_one_of_bdry (hd.inv h0)
        (fun ε e0 e1 =>
          (hp ε e0 e1).imp fun r hr =>
            ⟨hr.1, fun b b1 b2 =>
              by
              have h3 := norm_pos_iff.2 (h0 b (mem_ball_zero_iff.2 b2))
              rw [Pi.inv_apply, norm_inv, inv_mul_le_iff₀ h3, mul_one];
              exact (hr.2 b b1 b2).1⟩)
        hb'
    rw [Pi.inv_apply, norm_inv, inv_le_one₀ (norm_pos_iff.2 (h0 b hb))] at a2
    exact le_antisymm a1 a2
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact
    ⟨h 0, h1 0 h00, fun b hb =>
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hd h00 (fun u hu => by change ‖h u‖ ≤ ‖h 0‖; rw [h1 u hu, h1 0 h00]) hb⟩

lemma dslope_ne {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hd : DifferentiableOn ℂ g s)
    (hi : InjOn g s) {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) : dslope g a b ≠ 0 :=
  by
  by_cases h : b = a
  · rw [h, dslope_same]; exact Koebe.deriv_ne_zero_of_injOn hs hd hi ha
  · rw [dslope_of_ne _ h, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun he => h (hi hb ha he)) (sub_ne_zero.2 h)

lemma dslope_mul (g : ℂ → ℂ) (a b : ℂ) : g b - g a = (b - a) * dslope g a b := by
  rw [← smul_eq_mul, sub_smul_dslope]

lemma bl_id (a b : ℂ) : ‖1 - conj a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply]; simp; ring

lemma bl_den {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : 1 - conj a * b ≠ 0 := fun h =>
  by
  have h1 : ‖conj a * b‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : (1 : ℂ) = conj a * b := sub_eq_zero.1 h
  have h3 : ‖(1 : ℂ)‖ < 1 := by rw [h2]; exact h1
  rw [norm_one] at h3; exact lt_irrefl _ h3

/-- `b (b - a) / (1 - ā b)` -/
noncomputable def bb (a b : ℂ) : ℂ := b * (b - a) / (1 - conj a * b)

lemma bb_cont {a : ℂ} (ha : ‖a‖ < 1) : ContinuousOn (bb a) (closedBall 0 1) := by
  have h1 : Continuous fun b : ℂ => b * (b - a) := by fun_prop
  have h2 : Continuous fun b : ℂ => 1 - conj a * b := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun b hb => bl_den ha (mem_closedBall_zero_iff.1 hb)

lemma bb_le {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖bb a b‖ ≤ 1 :=
  by
  have h1 := bl_id a b
  have h2 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg b])
  have h3 : ‖b - a‖ ≤ ‖1 - conj a * b‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; linarith
  have h4 := norm_pos_iff.2 (bl_den ha hb)
  rw [bb, norm_div, norm_mul, div_le_one h4]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans h3

lemma bb_eq {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ = 1) : ‖bb a b‖ = 1 := by
  have h1 := bl_id a b
  rw [hb, one_pow, sub_self, mul_zero, sub_eq_zero] at h1
  have h2 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  rw [bb, norm_div, norm_mul, hb, one_mul, ← h2, div_self (norm_ne_zero_iff.2 (bl_den ha hb.le))]

/--
a continuous function on the closed disk of modulus one on the circle is small only away from the
circle
-/
lemma proper_of {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (h1 : ∀ b : ℂ, ‖b‖ = 1 → ‖g b‖ = 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ r < 1, ∀ b : ℂ, ‖b‖ ≤ 1 → ‖g b‖ ≤ ρ → ‖b‖ < r :=
  by
  have hC : IsClosed (closedBall (0 : ℂ) 1 ∩ (fun b => ‖g b‖) ⁻¹' Iic ρ) :=
    hg.norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  obtain ⟨r, hr, hr'⟩ :=
    exists_lt_subset_ball hC (x := 0) (r := 1) fun b hb =>
      by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hb.1) fun h => ?_
      have h2 : ‖g b‖ ≤ ρ := hb.2
      rw [h1 b h] at h2; linarith
  exact ⟨r, hr, fun b hb h => mem_ball_zero_iff.1 (hr' ⟨mem_closedBall_zero_iff.2 hb, h⟩)⟩

lemma iter_intK_iff {c z : ℂ} (j : ℕ) : (f c)^[j] z ∈ intK c ↔ z ∈ intK c := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply', f_intK_iff, ih]

/-- the return map is proper -/
lemma Ret.proper {c w : ℂ} {n : ℕ} {φ χ B : ℂ → ℂ} (R : Ret c w n φ χ B) {ρ : ℝ}
    (hρ : ρ < 1) : ∃ r < 1, ∀ b : ℂ, ‖b‖ < 1 → ‖B b‖ ≤ ρ → ‖b‖ < r :=
  by
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hK1 : IsCompact (φ '' closedBall 0 ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (R.rm.diff.continuousOn.mono hsub)
  have hK2 : IsCompact (closure (cp c w) ∩ (f c)^[n] ⁻¹' (φ '' closedBall 0 ρ)) :=
    cp_closure_compact.inter_right (hK1.isClosed.preimage (iter_cont c n))
  have hK3 : closure (cp c w) ∩ (f c)^[n] ⁻¹' (φ '' closedBall 0 ρ) ⊆ cp c w :=
    by
    rintro u ⟨h1, b, hb, h2⟩
    exact cp_closed h1 ((iter_intK_iff n).1 (h2 ▸ cp_sub (R.rm.maps (hsub hb))))
  obtain ⟨r, hr, hr'⟩ :=
    exists_lt_subset_ball
      (hK2.image_of_continuousOn (R.diff.continuousOn.mono hK3)).isClosed (x := 0) (r := 1)
      (by rintro _ ⟨u, hu, rfl⟩; exact R.maps (hK3 hu))
  refine ⟨r, hr, fun b hb h => ?_⟩
  have hb' := mem_ball_zero_iff.2 hb
  have h1 :=
    hr'
      (mem_image_of_mem χ
        (show φ b ∈ closure (cp c w) ∩ (f c)^[n] ⁻¹' (φ '' closedBall 0 ρ) from
          ⟨subset_closure (R.rm.maps hb'), B b, mem_closedBall_zero_iff.2 h,
            (R.B_conj b hb').symm⟩))
  rwa [R.left b hb', mem_ball_zero_iff] at h1

/-- **The return map of the critical basin**, in the Riemann coordinate -/
theorem Ret.blaschke {c w : ℂ} {n : ℕ} {φ χ B : ℂ → ℂ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hwK : w ∈ intK c) (h0 : 0 ∈ cp c w)
    (hinj : InjOn (f c)^[n - 1] (cp c (f c w))) (R : Ret c w n φ χ B) :
    ∃ κ a : ℂ,
      ‖κ‖ = 1 ∧
        ‖a‖ < 1 ∧
          κ * a = -deriv (f c)^[n] w ∧
            (w = 0 → a = 0) ∧ ∀ b ∈ ball (0 : ℂ) 1, B b = κ * bb a b :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hwm : w ∈ cp c w := mem_cp hwK
  have hnw := neg_mem_cp h0 hwm
  set a := χ (-w) with ha
  have ham : a ∈ ball (0 : ℂ) 1 := R.maps hnw
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ham
  have hφa : φ a = -w := R.right _ hnw
  set ψ : ℂ → ℂ := fun v => χ ((f c)^[n - 1] v) with hψ
  have hit : ∀ u, (f c)^[n - 1] (f c u) = (f c)^[n] u := fun u => by
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hgm : ∀ v ∈ cp c (f c w), (f c)^[n - 1] v ∈ cp c w := fun v hv =>
    by
    have := iter_cp (f_intK hwK) (n - 1)
    rw [hit, hw] at this; rw [← this]; exact mem_image_of_mem _ hv
  have hψd : DifferentiableOn ℂ ψ (cp c (f c w)) :=
    R.diff.comp (iter_diff c _).differentiableOn hgm
  have hψi : InjOn ψ (cp c (f c w)) := R.inj.comp hinj hgm
  have hfw : f c w ∈ cp c (f c w) := mem_cp (f_intK hwK)
  have hfm : ∀ b ∈ ball (0 : ℂ) 1, f c (φ b) ∈ cp c (f c w) := fun b hb => by
    rw [← f_cp hwK]; exact mem_image_of_mem _ (R.rm.maps hb)
  set H : ℂ → ℂ := fun b =>
    dslope φ 0 b * dslope φ a b * dslope ψ (f c w) (f c (φ b)) *
      (1 - conj a * b) with
    hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    by
    have a1 :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 R.rm.diff
    have a2 :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ham)).2 R.rm.diff
    have a3 := (Complex.differentiableOn_dslope (cp_open.mem_nhds hfw)).2 hψd
    exact
      ((a1.mul a2).mul
            (a3.comp ((differentiable_f c).comp_differentiableOn R.rm.diff)
              hfm)).mul
        (by fun_prop)
  have hH0 : ∀ b ∈ ball (0 : ℂ) 1, H b ≠ 0 := fun b hb => by
    exact
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (dslope_ne isOpen_ball R.rm.diff R.rm.inj h00 hb)
            (dslope_ne isOpen_ball R.rm.diff R.rm.inj ham hb))
          (dslope_ne cp_open hψd hψi hfw (hfm b hb)))
        (bl_den ha1 (mem_ball_zero_iff.1 hb).le)
  have hBH : ∀ b ∈ ball (0 : ℂ) 1, B b = H b * bb a b := fun b hb =>
    by
    have e1 : B b = (f c (φ b) - f c w) * dslope ψ (f c w) (f c (φ b)) := by
      rw [← dslope_mul, R.B_eq]; simp only [hψ];
      rw [hit, hit, hw, R.χw, sub_zero]
    have e2 : f c (φ b) - f c w = (φ b - φ 0) * (φ b - φ a) := by
      rw [R.rm.zero, hφa]; unfold f; ring
    have hdn := bl_den ha1 (mem_ball_zero_iff.1 hb).le
    rw [e1, e2, dslope_mul φ 0 b, dslope_mul φ a b]
    have e3 :
      ∀ x y z d : ℂ,
        d ≠ 0 →
          (b - 0) * x * ((b - a) * y) * z = x * y * z * d * (b * (b - a) / d) :=
      fun x y z d hd => by field_simp; ring
    exact e3 _ _ _ _ hdn
  obtain ⟨κ, hκ, hκH⟩ :=
    const_norm hHd hH0 fun ε e0 e1 =>
      by
      obtain ⟨r1, h1, h1'⟩ := R.proper (ρ := 1 - ε) (by linarith)
      obtain ⟨r2, h2, h2'⟩ :=
        proper_of (bb_cont ha1) (fun b hb => bb_eq ha1 hb) (ρ := 1 - ε)
          (by linarith)
      refine ⟨max r1 r2, max_lt h1 h2, fun b hb hb1 => ?_⟩
      have a1 : 1 - ε < ‖B b‖ :=
        not_le.1 fun h =>
          absurd (h1' b hb1 h) (not_lt.2 ((le_max_left _ _).trans hb.le))
      have a2 : 1 - ε < ‖bb a b‖ :=
        not_le.1 fun h =>
          absurd (h2' b hb1.le h) (not_lt.2 ((le_max_right _ _).trans hb.le))
      have a3 := bb_le ha1 hb1.le
      have a4 : ‖B b‖ < 1 :=
        mem_ball_zero_iff.1 (R.B_maps (mem_ball_zero_iff.2 hb1))
      rw [hBH b (mem_ball_zero_iff.2 hb1), norm_mul] at a1 a4
      have a5 := norm_nonneg (H b)
      exact
        ⟨a1.le.trans (mul_le_of_le_one_right a5 a3),
          (mul_le_mul_of_nonneg_left a2.le a5).trans a4.le⟩
  have hBκ : ∀ b ∈ ball (0 : ℂ) 1, B b = κ * bb a b := fun b hb => by
    rw [hBH b hb, hκH b hb]
  refine ⟨κ, a, hκ, ha1, ?_, fun h => ?_, hBκ⟩
  · have h1 : HasDerivAt (fun b => κ * bb a b) (κ * (-a)) 0 :=
      by
      have h2 :=
        (((hasDerivAt_id' (0 : ℂ)).fun_mul
                  ((hasDerivAt_id' (0 : ℂ)).sub_const a)).fun_div
              (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_sub 1)
              (bl_den ha1 (by simp))).const_mul
          κ
      refine h2.congr_deriv ?_
      simp
    have h2 :=
      (h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h00) hBκ)).deriv
    rw [R.B_deriv] at h2; rw [h2]; ring
  · rw [ha, h, neg_zero]
    have := R.χw; rwa [h] at this

/-! ### The attracting cycle whose critical basin contains `w` -/

/-- `w` is an attracting periodic point of exact period `n`, and `0` lies in its immediate basin -/
structure Att (c w : ℂ) (n : ℕ) : Prop where
  pos : 0 < n
  per : minimalPeriod (f c) w = n
  mult : ∀ i, ‖deriv (f c)^[n] ((f c)^[i] w)‖ < 1
  crit : 0 ∈ cp c w

namespace Att
variable {c w : ℂ} {n : ℕ} (A : Att c w n)
include A

lemma fix : (f c)^[n] w = w := by
  have := Function.iterate_minimalPeriod (f := f c) (x := w); rwa [A.per] at this

lemma intK' : w ∈ intK c := attr_intK A.pos A.fix (by simpa using A.mult 0)

lemma iter_mod (i : ℕ) : (f c)^[i % n] w = (f c)^[i] w := by
  have := Function.iterate_mod_minimalPeriod_eq (f := f c) (x := w) (n := i); rwa [A.per] at this

lemma disj (hRM : Ident.RiemannMapping) {i : ℕ} (hi : ¬n ∣ i) :
    Disjoint (cp c w) (cp c ((f c)^[i] w)) :=
  by
  have h1 :=
    cycle_disj hRM A.pos A.per A.mult (i := 0) (j := i % n) A.pos (Nat.mod_lt _ A.pos)
      fun h => hi (Nat.dvd_of_mod_eq_zero h.symm)
  rwa [A.iter_mod, iterate_zero, id] at h1

lemma crit_notMem (hRM : Ident.RiemannMapping) {i : ℕ} (hi : ¬n ∣ i) :
    0 ∉ cp c ((f c)^[i] w) := fun h => disjoint_left.1 (A.disj hRM hi) A.crit h

/-- **[Jas26b, Lemma 5.1(a)]**, the part on the critical basin -/
theorem main (hRM : Ident.RiemannMapping) :
    ∃ (φ : ℂ → ℂ) (κ a : ℂ),
      RiemannMap φ (cp c w) w ∧
        ‖κ‖ = 1 ∧
          ‖a‖ < 1 ∧
            κ * a = -deriv (f c)^[n] w ∧
              (w = 0 → a = 0) ∧ ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (φ b) = φ (κ * bb a b) :=
  by
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp A.intK')
  obtain ⟨χ, B, R⟩ := exists_ret A.fix A.intK' H
  obtain ⟨κ, a, h1, h2, h3, h4, h5⟩ :=
    R.blaschke A.pos A.fix A.intK' A.crit
      (iter_inj hRM (f_intK A.intK') _ fun i hi => by
        rw [← iterate_succ_apply]
        exact A.crit_notMem hRM fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  exact ⟨φ, κ, a, H, h1, h2, h3, h4, fun b hb => by rw [R.B_conj b hb, h5 b hb]⟩

/-- the critical orbit returns to the critical basin only at the multiples of the period -/
lemma orbit (hRM : Ident.RiemannMapping) {i : ℕ} (hi : ¬n ∣ i) {u : ℂ} (hu : u ∈ cp c w) :
    (f c)^[i] u ∉ cp c w := fun h =>
  disjoint_left.1 (A.disj hRM hi) h
    (by rw [← iter_cp A.intK' i]; exact mem_image_of_mem _ hu)

end Att

/-- the critical basin of an attracting cycle with multiplier `u ≠ 0` -/
lemma exists_att (hRM : Ident.RiemannMapping) {c z u : ℂ} {n : ℕ} (h : IsCycle c n z u)
    (h0 : 0 < ‖u‖) (h1 : ‖u‖ < 1) : ∃ w, Att c w n ∧ deriv (f c)^[n] w = u :=
  by
  have hd : ∀ i, deriv (f c)^[n] ((f c)^[i] z) = u := fun i =>
    (h.hasDerivAt (norm_pos_iff.1 h0) (h.mem i)).deriv
  obtain ⟨i, -, hi⟩ := exists_crit hRM h.pos h.fix (by rw [h.mult]; exact h1)
  refine ⟨(f c)^[i] z, ⟨h.pos, ?_, fun j => ?_, hi⟩, hd i⟩
  · rw [minimalPeriod_apply_iterate (mem_periodicPts.2 ⟨n, h.pos, h.fix⟩), h.per]
  · rw [← iterate_add_apply, hd]; exact h1

/-- **`Vertex.BasinFact`** from the Riemann mapping theorem -/
theorem basinFact (hRM : Ident.RiemannMapping) : Vertex.BasinFact :=
  by
  intro c z n hn hp h0 h1
  obtain ⟨w, A, hw⟩ := exists_att hRM (⟨hn, hp, rfl⟩ : IsCycle c n z (Vertex.m n c z)) h0 h1
  obtain ⟨φ, κ, a, H, k1, k2, k3, -, k5⟩ := A.main hRM
  refine
    ⟨φ, H.diff, H.inj, by have := A.crit; rwa [← H.image] at this,
      ⟨κ, a, k1, k2, by rw [k3, hw], fun b hb => ?_⟩, fun j j0 jn b hb => ?_⟩
  · rw [k5 b hb]; congr 1; rw [bb]; ring
  · rw [H.image];
    exact A.orbit hRM (fun h => absurd (Nat.le_of_dvd j0 h) (by omega)) (H.maps hb)

/-- **`Delay.BlaschkeModel`** from the Riemann mapping theorem -/
theorem blaschkeModel (hRM : Ident.RiemannMapping) : BlaschkeModel :=
  by
  intro c m z u hz h0 h1
  obtain ⟨w, A, hw⟩ := exists_att hRM hz h0 h1
  obtain ⟨φ, κ, a, H, k1, k2, k3, -, k5⟩ := A.main hRM
  have hc := A.crit
  rw [← H.image] at hc
  obtain ⟨b₀, hb₀, hb₀'⟩ := hc
  refine
    ⟨φ, a, κ, b₀, H.diff, H.inj, k1, ?_, fun b hb => ?_, hb₀, hb₀', fun i hi => by
      rw [H.image]; exact A.orbit hRM hi A.crit⟩
  · have := congrArg norm k3; rwa [norm_mul, k1, one_mul, norm_neg, hw] at this
  · rw [k5 b hb]; congr 1; rw [bb]; ring

/-! ### Centers -/

lemma att_center {c : ℂ} {n : ℕ} (hc : IsCycle c n 0 0) : Att c 0 n :=
  by
  have hd : ∀ i, deriv (f c)^[n] ((f c)^[i] 0) = 0 := fun i =>
    by
    rw [(iter_deriv c _ n).deriv, Finset.prod_eq_zero_iff]
    refine ⟨(n - i % n) % n, Finset.mem_range.2 (Nat.mod_lt _ hc.pos), ?_⟩
    have hm := Nat.mod_lt i hc.pos
    have h1 : (f c)^[(n - i % n) % n + i] 0 = 0 :=
      by
      have h2 :=
        Function.iterate_mod_minimalPeriod_eq (f := f c) (x := 0) (n := (n - i % n) % n + i)
      rw [hc.per] at h2
      rw [← h2,
        show ((n - i % n) % n + i) % n = 0 by
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel hm.le, Nat.mod_self]];
      rfl
    rw [← iterate_add_apply, h1, mul_zero]
  refine
    ⟨hc.pos, hc.per, fun i => by rw [hd, norm_zero]; exact one_pos,
      mem_cp (attr_intK hc.pos hc.fix ?_)⟩
  rw [hc.mult, norm_zero]; exact one_pos

/-- **`Delay.CenterBasins`** from the Riemann mapping theorem -/
theorem centerBasins (hRM : Ident.RiemannMapping) : CenterBasins :=
  by
  intro c n hc
  have A := att_center hc
  have hn := A.pos
  have hK : ∀ i, (f c)^[i] 0 ∈ intK c := fun i => iter_intK A.intK' i
  obtain ⟨φ, κ, a, H, k1, k2, -, k4, k5⟩ := A.main hRM
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [k1]; exact one_pos)
  have hrm : ∀ {ω b : ℂ}, ‖ω‖ = 1 → b ∈ ball (0 : ℂ) 1 → ω * b ∈ ball (0 : ℂ) 1 :=
    fun hω hb => by rw [mem_ball_zero_iff] at hb ⊢; rwa [norm_mul, hω, one_mul]
  have k1' : ‖κ⁻¹‖ = 1 := by rw [norm_inv, k1, inv_one]
  set β : ℂ → ℂ := fun b => φ (κ⁻¹ * b) with hβ
  have Hβ : RiemannMap β (cp c 0) 0 :=
    by
    refine
      ⟨H.diff.comp (by fun_prop) fun b hb => hrm k1' hb, fun a ha b hb h =>
        mul_left_cancel₀ (inv_ne_zero hκ0) (H.inj (hrm k1' ha) (hrm k1' hb) h), ?_, by
        simp only [hβ]; rw [mul_zero, H.zero]⟩
    refine
      Subset.antisymm (image_subset_iff.2 fun b hb => H.maps (hrm k1' hb)) fun u hu => ?_
    rw [← H.image] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    exact ⟨κ * b, hrm k1 hb, by simp only [hβ]; rw [inv_mul_cancel_left₀ hκ0]⟩
  have hsq : ∀ b ∈ ball (0 : ℂ) 1, b ^ 2 ∈ ball (0 : ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢; rw [norm_pow];
    exact pow_lt_one₀ (norm_nonneg _) hb two_ne_zero
  have hβF : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (β b) = β (b ^ 2) := fun b hb => by
    simp only [hβ]; rw [k5 _ (hrm k1' hb), k4 rfl, bb]; congr 1; simp; field_simp
  obtain ⟨χ, X⟩ := Hβ.inv
  have key :
    ∀ i,
      ∃ B : ℂ → ℂ,
        i < n →
          RiemannMap B (basin c i) ((f c)^[i] 0) ∧
            (i = 0 → B = β) ∧ (0 < i → ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n - i] (B b) = β b) :=
    fun i => by
    by_cases hi : i < n
    swap
    · exact ⟨β, fun h => absurd h hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨β, fun _ => ⟨Hβ, fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩⟩
    obtain ⟨φi, Hi⟩ := exists_cp hRM (mem_cp (hK i))
    have him := iter_cp (hK i) (n - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hi.le, A.fix] at him
    have hm : ∀ u ∈ cp c ((f c)^[i] 0), (f c)^[n - i] u ∈ cp c 0 := fun u hu => by
      rw [← him]; exact mem_image_of_mem _ hu
    have hinj : InjOn (f c)^[n - i] (cp c ((f c)^[i] 0)) :=
      iter_inj hRM (hK i) _ fun j hj => by
        rw [← iterate_add_apply]
        exact A.crit_notMem hRM fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have HG : RiemannMap (fun b => χ ((f c)^[n - i] (φi b))) (ball 0 1) 0 :=
      by
      refine
        ⟨X.diff.comp ((iter_diff c _).comp_differentiableOn Hi.diff) fun b hb =>
            hm _ (Hi.maps hb),
          ?_, ?_, ?_⟩
      · exact fun a ha b hb h =>
          Hi.inj ha hb
            (hinj (Hi.maps ha) (Hi.maps hb)
              (X.inj (hm _ (Hi.maps ha)) (hm _ (Hi.maps hb)) h))
      · refine
          Subset.antisymm (image_subset_iff.2 fun b hb => X.maps (hm _ (Hi.maps hb)))
            fun b hb => ?_
        have h1 := Hβ.maps hb
        rw [← him, ← Hi.image] at h1
        obtain ⟨_, ⟨b', hb', rfl⟩, h2⟩ := h1
        exact ⟨b', hb', (congrArg χ h2).trans (X.left b hb)⟩
      · rw [Hi.zero, ← iterate_add_apply, Nat.sub_add_cancel hi.le, A.fix, X.χw]
    obtain ⟨γ, Y⟩ := HG.inv
    refine
      ⟨fun b => φi (γ b), fun _ =>
        ⟨⟨Hi.diff.comp Y.diff Y.maps, fun a ha b hb h =>
            Y.inj ha hb (Hi.inj (Y.maps ha) (Y.maps hb) h), ?_,
            (congrArg φi Y.χw).trans Hi.zero⟩,
          fun h => absurd h hi0.ne', fun _ b hb => ?_⟩⟩
    · refine
        Subset.antisymm (image_subset_iff.2 fun b hb => Hi.maps (Y.maps hb)) fun u hu => ?_
      rw [basin_eq, ← Hi.image] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      exact ⟨_, HG.maps hb, by simp only []; rw [Y.left b hb]⟩
    · have h1 := Y.right b hb
      simp only [] at h1 ⊢
      rw [← X.right _ (hm _ (Hi.maps (Y.maps hb))), h1]
  choose B hB using key
  refine
    ⟨B, fun i hi => ⟨(hB i hi).1, fun z hz => ?_⟩⟩
      -- both sides lie in the next component and have the same image in `D_0`
  set z' : ℂ := if i = 0 then z ^ 2 else z with hz'
  have hz'm : z' ∈ ball (0 : ℂ) 1 := by rw [hz']; split_ifs <;> [exact hsq z hz; exact hz]
  have h1 : (f c)^[n - (i + 1)] (f c (B i z)) = β z' :=
    by
    rw [← iterate_succ_apply, show (n - (i + 1)).succ = n - i by omega]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [(hB 0 hi).2.1 rfl, Nat.sub_zero, hβF z hz, hz', ite_eq_left rfl]
    · rw [(hB i hi).2.2 hi0 z hz, hz', ite_eq_right hi0.ne']
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    have hinj : InjOn (f c)^[n - (i + 1)] (cp c ((f c)^[i + 1] 0)) :=
      iter_inj hRM (hK _) _ fun j hj => by
        rw [← iterate_add_apply]
        exact A.crit_notMem hRM fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    refine hinj ?_ ((hB _ h).1.maps hz'm) (h1.trans ((hB _ h).2.2 (by omega) z' hz'm).symm)
    rw [iterate_succ_apply', ← f_cp (hK i)]; exact mem_image_of_mem _ ((hB i hi).1.maps hz)
  · have : i + 1 = n := by omega
    rw [this, Nat.sub_self, iterate_zero, id] at h1
    rw [h1, this, Nat.mod_self, (hB 0 hn).2.1 rfl]

end MLC.CoverFacts

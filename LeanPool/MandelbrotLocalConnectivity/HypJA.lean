/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverF
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-!
# Expansion of `z² + c` near the Julia set, without the hyperbolic metric

Let `w` be an attracting periodic point. `exists_trap`: there is a compact set `L` in the interior
of the filled Julia set that contains `c` and is mapped into its interior. `Adm L z p`: there is a
holomorphic disk
`Q` in the complement of `L` with center `z` and `|Q'(0)| = p`. Such a disk at `f z` can be lifted
to `z` by a square root, since `c ∈ L`; the lift has a distance `≥ η` from `L`, so `Q + η e u` is
still a disk in the
complement of `L` (`Adm.lift`). Since `p` is bounded for bounded `z` (`Adm.bound`), the
derivatives of the iterates grow geometrically (`Trap.expand`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.HypJ
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts

/-! ## 1. Holomorphic disks in the complement of `L` -/

/--
a holomorphic disk in the complement of `L` with center `z` and derivative of modulus `p` -/
def Adm (L : Set ℂ) (z : ℂ) (p : ℝ) : Prop :=
  ∃ Q : ℂ → ℂ,
    DifferentiableOn ℂ Q (ball 0 1) ∧
      (∀ u ∈ ball (0 : ℂ) 1, Q u ∉ L) ∧ Q 0 = z ∧ ‖deriv Q 0‖ = p

/--
`L` contains the critical value, and points with image outside `L` have distance `≥ η` from `L`
-/
structure Trap (c : ℂ) (L : Set ℂ) (η : ℝ) : Prop where
  mem : c ∈ L
  pos : 0 < η
  far : ∀ z, f c z ∉ L → ∀ y ∈ ball z η, y ∉ L
  ball : ∃ s > 0, ball c s ⊆ L

variable {L : Set ℂ} {c z : ℂ} {η p : ℝ}

lemma Adm.of_ball (hη : 0 < η) (h : ∀ y ∈ ball z η, y ∉ L) : Adm L z η :=
  by
  refine ⟨fun u => z + η * u, by fun_prop, fun u hu => h _ ?_, by simp, ?_⟩
  · rw [mem_ball_zero_iff] at hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hη.le];
    nlinarith
  · have h1 : HasDerivAt (fun u : ℂ => z + η * u) (η * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul (η : ℂ)).const_add z
    rw [h1.deriv, mul_one, norm_real, Real.norm_of_nonneg hη.le]

lemma exists_dir (a : ℂ) {η : ℝ} (hη : 0 < η) : ∃ e : ℂ, ‖e‖ = η ∧ ‖a + e‖ = ‖a‖ + η :=
  by
  by_cases h : a = 0
  · exact
      ⟨η, by rw [norm_real, Real.norm_of_nonneg hη.le], by
        rw [h, zero_add, norm_zero, zero_add, norm_real, Real.norm_of_nonneg hη.le]⟩
  have h1 : 0 < ‖a‖ := norm_pos_iff.2 h
  have h1' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  refine ⟨(η / ‖a‖ : ℝ) * a, by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp, ?_⟩
  have h2 : a + (η / ‖a‖ : ℝ) * a = ((1 + η / ‖a‖ : ℝ) : ℂ) * a := by push_cast; ring
  rw [h2, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp

lemma Adm.lift (T : Trap c L η) (hz : f c z ∉ L) (h : Adm L (f c z) p) :
    Adm L z (p / ‖2 * z‖ + η) :=
  by
  obtain ⟨P, h1, h2, h3, h4⟩ := h
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; simpa [f] using T.mem)
  obtain ⟨s, s1, s2⟩ :=
    Quad.NT.exists_sqrt one_pos (h1.sub_const c) fun u hu h =>
      h2 u hu (by rw [sub_eq_zero.1 h]; exact T.mem)
  obtain ⟨Q, q1, q2, q3⟩ :
    ∃ Q : ℂ → ℂ,
      DifferentiableOn ℂ Q (Metric.ball 0 1) ∧
        (∀ u ∈ Metric.ball (0 : ℂ) 1, Q u ^ 2 = P u - c) ∧ Q 0 = z :=
    by
    have h5 : s 0 ^ 2 = z ^ 2 := by rw [s2 0 h00, h3, f, add_sub_cancel_right]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h | h
    · exact ⟨s, s1, s2, h⟩
    · exact ⟨fun u => -s u, s1.neg, fun u hu => by rw [neg_sq]; exact s2 u hu, by
      change -s 0 = z
      rw [h, neg_neg]⟩
  have hQf : ∀ u ∈ Metric.ball (0 : ℂ) 1, f c (Q u) = P u := fun u hu => by
    rw [f, q2 u hu, sub_add_cancel]
  have hQd := (q1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hd : 2 * z * deriv Q 0 = deriv P 0 :=
    by
    have e1 :=
      (hQd.pow 2).congr_of_eventuallyEq (f₁ := fun u => P u - c)
        (eventually_of_mem (isOpen_ball.mem_nhds h00) fun u hu => (q2 u hu).symm)
    have e2 := (h1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.sub_const c
    have e3 := e1.unique e2
    rw [q3] at e3; simpa using e3
  have hn : ‖deriv Q 0‖ = p / ‖2 * z‖ := by
    rw [← h4, ← hd, norm_mul, mul_div_cancel_left₀]
    exact norm_ne_zero_iff.2 (mul_ne_zero two_ne_zero hz0)
  obtain ⟨e, e1, e2⟩ := exists_dir (deriv Q 0) T.pos
  refine
    ⟨fun u => Q u + e * u, q1.add (by fun_prop), fun u hu =>
      T.far (Q u) (by rw [hQf u hu]; exact h2 u hu) _ ?_, by simp [q3], ?_⟩
  · have h6 := mem_ball_zero_iff.1 hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, e1]; nlinarith [T.pos]
  · have h6 : HasDerivAt (fun u => Q u + e * u) (deriv Q 0 + e * 1) 0 :=
      hQd.add ((hasDerivAt_id (0 : ℂ)).const_mul e)
    rw [h6.deriv, mul_one, e2, hn]

lemma Adm.bound {a : ℂ} {s : ℝ} (hs : 0 < s) (hL : Metric.ball a s ⊆ L) (h : Adm L z p) :
    p ≤ 2 * ‖z - a‖ ^ 2 / s :=
  by
  obtain ⟨Q, h1, h2, h3, rfl⟩ := h
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h4 : ∀ u ∈ Metric.ball (0 : ℂ) 1, s ≤ ‖Q u - a‖ := fun u hu => by
    by_contra! h
    exact h2 u hu (hL (by rwa [mem_ball, dist_eq_norm]))
  have h5 : ∀ u ∈ Metric.ball (0 : ℂ) 1, Q u - a ≠ 0 := fun u hu =>
    norm_pos_iff.1 (hs.trans_le (h4 u hu))
  have hd :=
    ((h1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.sub_const a).inv (h5 0 h00)
  have h6 : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖(Q u - a)⁻¹‖ ≤ s⁻¹ := fun u hu => by
    rw [norm_inv]; exact inv_anti₀ hs (h4 u hu)
  have h7 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (f := fun u => (Q u - a)⁻¹) (c := 0) (R₁ := 1)
      (R₂ := 2 / s) ((h1.sub_const a).inv h5)
      (fun u hu => by
        rw [mem_closedBall, dist_eq_norm]
        refine
          (norm_sub_le _ _).trans
            ((add_le_add (h6 u hu) (h6 0 h00)).trans (le_of_eq (by ring))))
      one_pos
  have h8 : deriv (fun u => (Q u - a)⁻¹) 0 = -deriv Q 0 / (Q 0 - a) ^ 2 := hd.deriv
  have h9 := pow_pos (norm_pos_iff.2 (h5 0 h00)) 2
  rw [h8, norm_div, norm_neg, norm_pow, div_one, div_le_iff₀ h9, h3] at h7
  exact h7.trans (le_of_eq (by ring))

/-! ## 2. Expansion -/

lemma deriv_f (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have h := (hasDerivAt_pow 2 z).add_const c
  have e : f c = fun x => x ^ 2 + c := rfl
  rw [e]; simpa using h

lemma deriv_iter_succ (c z : ℂ) (m : ℕ) :
    deriv (f c)^[m + 1] z = deriv (f c)^[m] (f c z) * (2 * z) :=
  (((iter_diff c m) (f c z)).hasDerivAt.comp z (deriv_f c z)).deriv

lemma Trap.notMem (T : Trap c L η) (h : f c z ∉ L) : z ∉ L := T.far z h z (mem_ball_self T.pos)

lemma Trap.iter (T : Trap c L η) (m : ℕ) (h : (f c)^[m] z ∉ L) : z ∉ L := by
  induction m generalizing z with
  | zero => exact h
  | succ m ih => exact T.notMem (ih h)

/--
**Expansion**: the derivatives of the iterates grow geometrically as long as the orbit stays
outside `L`
-/
theorem Trap.expand (T : Trap c L η) (R : ℝ) :
    ∃ C ϑ : ℝ,
      0 < C ∧
        0 < ϑ ∧
          ϑ < 1 ∧
            ∀ (m : ℕ) (z : ℂ),
              (∀ i ≤ m, ‖(f c)^[i] z‖ ≤ R) →
                (f c)^[m + 1] z ∉ L → 1 ≤ C * ϑ ^ m * ‖deriv (f c)^[m] z‖ :=
  by
  obtain ⟨s, hs, hsL⟩ := T.ball
  have hη := T.pos
  set C₀ := 2 * (R + ‖c‖) ^ 2 / s + 2 * η with hC₀
  have hC₀' : 2 * η ≤ C₀ := le_add_of_nonneg_left (by positivity)
  have hC₀p : 0 < C₀ := by linarith
  have hb : ∀ {z : ℂ} {p : ℝ}, ‖z‖ ≤ R → Adm L z p → p ≤ C₀ := fun {z p} hz h =>
    by
    refine (h.bound hs hsL).trans ?_
    have h1 : ‖z - c‖ ≤ R + ‖c‖ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖z - c‖ ^ 2 ≤ (R + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 2 * ‖z - c‖ ^ 2 / s ≤ 2 * (R + ‖c‖) ^ 2 / s := by gcongr
    linarith
  set ϑ := 1 - η / C₀ with hϑ
  have h1 : η / C₀ ≤ 1 / 2 := by rw [div_le_iff₀ hC₀p]; linarith
  have h2 : 0 < η / C₀ := div_pos hη hC₀p
  have hϑ0 : 0 < ϑ := by linarith
  have key :
    ∀ (m : ℕ) (z : ℂ),
      (∀ i ≤ m, ‖(f c)^[i] z‖ ≤ R) →
        (f c)^[m + 1] z ∉ L → ∃ p, Adm L z p ∧ η ≤ p * ϑ ^ m * ‖deriv (f c)^[m] z‖ :=
    by
    intro m
    induction m with
    | zero => exact fun z _ h => ⟨η, .of_ball hη (T.far z h), by simp⟩
    | succ m ih =>
      intro z hR h
      obtain ⟨p, p1, p2⟩ := ih (f c z) (fun i hi => hR (i + 1) (by omega)) h
      have hz : f c z ∉ L := T.iter (m + 1) h
      have hz0 : z ≠ 0 := fun h => hz (by rw [h]; simpa [f] using T.mem)
      have h3 := p1.lift T hz
      refine ⟨_, h3, ?_⟩
      set q := p / ‖2 * z‖ + η with hq
      have h4 : q ≤ C₀ := hb (hR 0 (by omega)) h3
      have h5 : 0 < ‖2 * z‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hz0)
      have h6 : p ≤ q * ϑ * ‖2 * z‖ :=
        by
        rw [← div_le_iff₀ h5]
        have h7 : q * (η / C₀) ≤ η := by
          calc
            q * (η / C₀) ≤ C₀ * (η / C₀) := by gcongr
            _ = η := by field_simp
        have h8 : q * ϑ = q - q * (η / C₀) := by rw [hϑ]; ring
        rw [h8]; linarith
      rw [deriv_iter_succ, norm_mul]
      calc
        η ≤ p * ϑ ^ m * ‖deriv (f c)^[m] (f c z)‖ := p2
        _ ≤ (q * ϑ * ‖2 * z‖) * ϑ ^ m * ‖deriv (f c)^[m] (f c z)‖ := by gcongr
        _ = _ := by ring
  refine ⟨C₀ / η, ϑ, div_pos hC₀p hη, hϑ0, by linarith, fun m z hR h => ?_⟩
  obtain ⟨p, p1, p2⟩ := key m z hR h
  have h3 : p ≤ C₀ := hb (hR 0 (by omega)) p1
  have h4 : η ≤ C₀ * ϑ ^ m * ‖deriv (f c)^[m] z‖ := p2.trans (by gcongr)
  calc
    (1 : ℝ) = η / η := (div_self hη.ne').symm
    _ ≤ C₀ * ϑ ^ m * ‖deriv (f c)^[m] z‖ / η := by gcongr
    _ = _ := by ring

/-! ## 3. The trap -/

lemma exists_contr {F : ℂ → ℂ} {w : ℂ} (hF : DifferentiableAt ℂ F w) (hw : F w = w)
    (hd : ‖deriv F w‖ < 1) :
    ∃ s q : ℝ, 0 < s ∧ 0 ≤ q ∧ q < 1 ∧ ∀ z ∈ closedBall w s, ‖F z - w‖ ≤ q * ‖z - w‖ :=
  by
  have h1 :=
    (hasDerivAt_iff_isLittleO.1 hF.hasDerivAt).def (c := (1 - ‖deriv F w‖) / 2)
      (by linarith)
  obtain ⟨s, hs, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  refine ⟨s, (1 + ‖deriv F w‖) / 2, hs, by positivity, by linarith, fun z hz => ?_⟩
  have h3 := h2 hz
  rw [hw, smul_eq_mul] at h3
  have h4 : F z - w = (F z - w - (z - w) * deriv F w) + (z - w) * deriv F w := by ring
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]; linarith

theorem exists_trap {w : ℂ} {n : ℕ} (hn : 0 < n) (hw : (f c)^[n] w = w)
    (hd : ‖deriv (f c)^[n] w‖ < 1) (hcr : ∀ s > 0, ∃ k : ℕ, (f c)^[k] c ∈ Metric.ball w s) :
    ∃ L η, IsCompact L ∧ L ⊆ intK c ∧ Trap c L η :=
  by
  obtain ⟨s, q, hs, hq0, hq1, hq⟩ := exists_contr (iter_diff c n w) hw hd
  obtain ⟨k, hk⟩ := hcr s hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let σ : ℕ → ℝ := fun j => s * (1 - (1 - q) * j / n)
  have σ0 : σ 0 = s := by simp [σ]
  have σs : ∀ j, σ (j + 1) < σ j := fun j =>
    by
    have : (1 - q) * j / n < (1 - q) * (j + 1 : ℕ) / n :=
      by
      have : 0 < 1 - q := by linarith
      gcongr; exact_mod_cast Nat.lt_succ_self j
    exact mul_lt_mul_of_pos_left (by linarith) hs
  have σn : q * s < σ (n - 1) :=
    by
    have h1 : (1 - q) * (n - 1 : ℕ) / n < 1 - q := by
      rw [div_lt_iff₀ hn', Nat.cast_sub hn]; push_cast; nlinarith
    calc
      q * s = s * (1 - (1 - q)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hs
  have σle : ∀ j, σ j ≤ s := fun j => by
    rw [← σ0]
    exact antitone_nat_of_succ_le (fun j => (σs j).le) (Nat.zero_le j)
  set L := ⋃ j ∈ Finset.range n, (f c)^[k + j] ⁻¹' closedBall w (σ j) with hL
  set O := ⋃ j ∈ Finset.range n, (f c)^[k + j] ⁻¹' Metric.ball w (σ j) with hO
  have hOL : O ⊆ L := iUnion₂_mono fun j _ => preimage_mono ball_subset_closedBall
  have hOo : IsOpen O := isOpen_biUnion fun j _ => isOpen_ball.preimage (iter_cont c _)
  have hLc : IsClosed L :=
    (Finset.range n).finite_toSet.isClosed_biUnion fun j _ =>
      isClosed_closedBall.preimage (iter_cont c _)
  have hLO : ∀ z ∈ L, f c z ∈ O := fun z hz =>
    by
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hz
    rw [mem_preimage] at h1
    rcases j with _ | j
    · refine mem_iUnion₂.2 ⟨n - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [mem_preimage, ← iterate_succ_apply,
        show (k + (n - 1)).succ = n + (k + 0) by omega, iterate_add_apply, mem_ball,
        dist_eq_norm]
      rw [σ0] at h1
      refine (hq _ h1).trans_lt (lt_of_le_of_lt ?_ σn)
      rw [mem_closedBall, dist_eq_norm] at h1; gcongr
    · refine
        mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega), ?_⟩
      rw [mem_preimage, ← iterate_succ_apply]
      exact closedBall_subset_ball (σs j) h1
  have hball : ∀ i : ℕ, ∀ z ∈ closedBall w s, (f c)^[n * i] z ∈ closedBall w s :=
    fun i z hz => by
    induction i with
    | zero => exact hz
    | succ i
      ih =>
      rw [Nat.mul_succ, add_comm, iterate_add_apply, mem_closedBall, dist_eq_norm]
      have h1 := hq _ ih
      rw [mem_closedBall, dist_eq_norm] at ih
      nlinarith [norm_nonneg ((f c)^[n * i] z - w)]
  have hLK : ∀ z ∈ L, Gr c z = 0 := fun z hz =>
    by
    obtain ⟨j, -, h1⟩ := mem_iUnion₂.1 hz
    have h2 :=
      Gr_zero_of hn (B := ‖w‖ + s) fun i =>
        by
        have h3 := hball i _ (closedBall_subset_closedBall (σle j) h1)
        rw [mem_closedBall, dist_eq_norm] at h3
        have := norm_le_norm_add_norm_sub' ((f c)^[n * i] ((f c)^[k + j] z)) w
        linarith
    rw [Gr_iter] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  have hOK : O ⊆ intK c := interior_maximal (fun z hz => hLK z (hOL hz)) hOo
  have hLcp : IsCompact L :=
    isCompact_of_isClosed_isBounded hLc
      (isBounded_iff_forall_norm_le.2 ⟨1 + ‖c‖, fun z hz => norm_le_of_Gr' (hLK z hz)⟩)
  obtain ⟨η, hη, h1⟩ := hLcp.exists_thickening_subset_open (hOo.preimage (f_cont c)) hLO
  have hcO : c ∈ O := mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hn, by rw [σ0]; exact hk⟩
  refine
    ⟨L, η, hLcp, fun z hz => f_intK_iff.1 (hOK (hLO z hz)), hOL hcO, hη,
      fun z hz y hy hyL => ?_, ?_⟩
  · exact hz (hOL (h1 (mem_thickening_iff.2 ⟨y, hyL, by rw [dist_comm]; exact hy⟩)))
  · obtain ⟨s', hs', h2⟩ := Metric.isOpen_iff.1 hOo c hcO
    exact ⟨s', hs', h2.trans hOL⟩

/-- points of the immediate basin are attracted -/
lemma basin_to (hRM : Ident.RiemannMapping) {w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hd : ‖deriv (f c)^[n] w‖ < 1) {u : ℂ} (hu : u ∈ cp c w) :
    ∀ s > 0, ∃ k : ℕ, (f c)^[n * k] u ∈ Metric.ball w s :=
  by
  intro s hs
  have hK := attr_intK hn hw hd
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp hK)
  obtain ⟨χ, B, R⟩ := exists_ret hw hK H
  have h1 : ‖χ u‖ < 1 := mem_ball_zero_iff.1 (R.maps hu)
  obtain ⟨q, q0, q1, q2⟩ :=
    contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv]; exact hd) h1
  have h2 : ∀ j, (f c)^[n * j] u = φ (B^[j] (χ u)) ∧ B^[j] (χ u) ∈ Metric.ball (0 : ℂ) 1 :=
    fun j => by
    induction j with
    | zero => exact ⟨(R.right u hu).symm, R.maps hu⟩
    | succ j ih =>
      exact
        ⟨by
          rw [Nat.mul_succ, add_comm, iterate_add_apply, ih.1, R.B_conj _ ih.2,
            iterate_succ_apply'],
          by rw [iterate_succ_apply']; exact R.B_maps ih.2⟩
  have h3 : φ ⁻¹' Metric.ball w s ∈ 𝓝 (0 : ℂ) :=
    (H.diff.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.preimage_mem_nhds
      (by rw [H.zero]; exact ball_mem_nhds _ hs)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h3
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr q1
  refine ⟨k, ?_⟩
  rw [(h2 k).1]
  exact
    hr'
      (mem_ball_zero_iff.2
        (((contr_iter q0 q1 q2 le_rfl k).trans
              (mul_le_of_le_one_right (pow_nonneg q0 k) h1.le)).trans_lt
          hk))

/-- the critical value is attracted by the cycle (Fatou) -/
lemma crit_to (hRM : Ident.RiemannMapping) {w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hd : ‖deriv (f c)^[n] w‖ < 1) :
    ∀ s > 0, ∃ k : ℕ, (f c)^[k] c ∈ Metric.ball w s :=
  by
  intro s hs
  obtain ⟨i, hi, h0⟩ := exists_crit hRM hn hw hd
  have hK := attr_intK hn hw hd
  have hvK : (f c)^[i] w ∈ intK c :=
    by
    have := iter_cp hK i
    exact cp_sub (this ▸ mem_image_of_mem _ (mem_cp hK))
  have h1 : (f c)^[n - i] 0 ∈ cp c w :=
    by
    have h2 := iter_cp hvK (n - i)
    rw [← iterate_add_apply, show n - i + i = n by omega, hw] at h2
    rw [← h2]; exact mem_image_of_mem _ h0
  obtain ⟨k, hk⟩ := basin_to hRM hn hw hd h1 s hs
  refine ⟨n * k + (n - i - 1), ?_⟩
  have h3 : (f c)^[n - i] 0 = (f c)^[n - i - 1] c :=
    by
    conv_lhs => rw [show n - i = (n - i - 1) + 1 by omega, iterate_succ_apply]
    simp [f]
  rwa [iterate_add_apply, ← h3]

end MLC.HypJ

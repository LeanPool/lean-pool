/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Potential.ObstacleDecay

/-!
# The essential lower envelope and continuous representatives
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped NNReal

namespace PLaplace

/-- The essential lower envelope is the supremum of essential lower bounds on Euclidean
neighbourhoods. -/
@[expose] noncomputable def essLow {n : ℕ} (h : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  sSup {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s : Set (Fin n → ℝ))), L ≤ h x}

/-- Essential bounds on a ball give bounds for the lower-envelope representative there. -/
theorem rep_bounds {n : ℕ} {h : (Fin n → ℝ) → ℝ} {y z : Fin n → ℝ} {ρ L ε : ℝ}
    (hρ : 0 < ρ)
    (hy : ∀ᵐ x ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))), L ≤ h x ∧ h x ≤ L + ε)
    (hz : z ∈ (euclidBall y (ρ / 2) : Set (Fin n → ℝ))) :
    BddAbove {L' : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s : Set (Fin n → ℝ))),
        L' ≤ h x} ∧
      L ≤ sSup {L' : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L' ≤ h x} ∧
      sSup {L' : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L' ≤ h x} ≤ L + ε := by
  have hsub : ∀ s, s ≤ ρ / 2 → (euclidBall z s : Set (Fin n → ℝ)) ⊆ euclidBall y ρ :=
    fun s hs => PLaplace.euclidBall_sub hz (by linarith)
  have hLz : L ∈ {L' : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
      Set (Fin n → ℝ))), L' ≤ h x} :=
    ⟨ρ / 2, by positivity, ae_restrict_of_ae_restrict_of_subset (hsub _ le_rfl)
      (hy.mono fun x hx => hx.1)⟩
  have hbdd : ∀ L' ∈ {L' : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
      Set (Fin n → ℝ))), L' ≤ h x}, L' ≤ L + ε := by
    rintro L' ⟨s, hs, h'⟩
    have hm : 0 < min s (ρ / 2) := lt_min hs (by positivity)
    have h1 := ae_restrict_of_ae_restrict_of_subset (show (euclidBall z (min s (ρ / 2)) :
      Set (Fin n → ℝ)) ⊆ euclidBall z s from fun x hx =>
        show len (x - z) < s from lt_of_lt_of_le hx (min_le_left _ _)) h'
    have h2 := ae_restrict_of_ae_restrict_of_subset (hsub (min s (ρ / 2)) (min_le_right _ _)) hy
    obtain ⟨x, hx1, hx2⟩ := PLaplace.exists_mem_euclidBall_of_ae hm (h1.and h2)
    linarith [hx2.2]
  exact ⟨⟨L + ε, hbdd⟩, le_csSup ⟨L + ε, hbdd⟩ hLz, csSup_le ⟨L, hLz⟩ hbdd⟩

/-- Local regularity means that obstacle solutions have continuous representatives up to the
boundary. -/
@[expose] def ObstacleRegular {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (Q : Set (Fin n → ℝ)) ∧
    ∀ ψ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K ψ) →
    ∀ w : zeroTraceSubspace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p,
      0 ≤ᵐ[volume.restrict (Metric.ball x r)]
        ⇑(w : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).value →
      (∀ z : zeroTraceSubspace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p,
        0 ≤ᵐ[volume.restrict (Metric.ball x r)]
          ⇑(z : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).value →
        0 ≤ ∫ y in Metric.ball x r, dot (b y ((fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
            (EuclideanSpace.equiv (Fin n) ℝ)
              ((w : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).grad y)))
          ((EuclideanSpace.equiv (Fin n) ℝ)
              ((z : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).grad y) -
            (EuclideanSpace.equiv (Fin n) ℝ)
              ((w : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).grad y))) →
      ∃ h : (Fin n → ℝ) → ℝ,
        h =ᵐ[volume.restrict (Metric.ball x r)] (fun y => ψ y +
          (w : SobolevSpace ⟨Metric.ball x r, Metric.isOpen_ball⟩ p).value y) ∧
        ContinuousOn h (Metric.closedBall x r) ∧
        (∀ y ∈ Metric.closedBall x r, ψ y ≤ h y) ∧
        ∀ y ∈ Metric.sphere x r, h y ≤ ψ y

/-- The lower-envelope representative lies above a Lipschitz lower bound. -/
theorem rep_ge {n : ℕ} {h ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hge : ∀ᵐ x ∂(volume.restrict U), ψ x ≤ h x)
    {z : Fin n → ℝ} (hz : z ∈ U)
    (hbdd : BddAbove {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
      Set (Fin n → ℝ))), L ≤ h x}) :
    ψ z ≤ essLow h z := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨t, ht, htU⟩ := PLaplace.exists_euclidBall_sub hU hz
  set s : ℝ := min t (δ / ((K : ℝ) + 1)) with hs
  have hspos : 0 < s := lt_min ht (by positivity)
  have hsU : (euclidBall z s : Set (Fin n → ℝ)) ⊆ U := fun x hx =>
    htU (show len (x - z) < t from lt_of_lt_of_le hx (min_le_left _ _))
  have hmem : ψ z - δ ∈ {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
      Set (Fin n → ℝ))), L ≤ h x} := by
    refine ⟨s, hspos, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsU hge,
      ae_restrict_mem (euclidBall z s).isOpen.measurableSet] with x hx hxE
    have h1 : |ψ x - ψ z| ≤ K * dist x z := by
      rw [← Real.dist_eq]
      exact hψ.dist_le_mul x z
    have h2 : dist x z < s := by
      rw [dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans_lt hxE
    have h3 : s ≤ δ / ((K : ℝ) + 1) := min_le_right _ _
    have h4 : (K : ℝ) * dist x z ≤ δ := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith [dist_nonneg (x := x) (y := z)]
    linarith [(abs_le.1 h1).1]
  have := le_csSup hbdd hmem
  rw [essLow]
  linarith

/-- The boundary upper estimate passes to the lower-envelope representative. -/
theorem rep_le_bdry {n : ℕ} {h : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y0 z : Fin n → ℝ} {ρ M : ℝ}
    (hb : ∀ᵐ x ∂(volume.restrict (euclidBall y0 ρ : Set (Fin n → ℝ))), x ∈ U → h x ≤ M)
    (hz : z ∈ U) (hzy : z ∈ (euclidBall y0 (ρ / 2) : Set (Fin n → ℝ)))
    (hne : {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
      Set (Fin n → ℝ))), L ≤ h x}.Nonempty) :
    essLow h z ≤ M := by
  refine csSup_le hne ?_
  rintro L' ⟨s, hs, h'⟩
  obtain ⟨t, ht, htU⟩ := PLaplace.exists_euclidBall_sub hU hz
  have hρ : 0 < ρ := by
    have : len (z - y0) < ρ / 2 := hzy
    linarith [PLaplace.len_nonneg (z - y0)]
  set r : ℝ := min (min s (ρ / 2)) t with hr
  have hrpos : 0 < r := lt_min (lt_min hs (by positivity)) ht
  have hr1 : r ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ t := min_le_right _ _
  have h1 := ae_restrict_of_ae_restrict_of_subset (show (euclidBall z r : Set (Fin n → ℝ)) ⊆
    euclidBall z s from fun x hx => show len (x - z) < s from lt_of_lt_of_le hx hr1) h'
  have h2 := ae_restrict_of_ae_restrict_of_subset (PLaplace.euclidBall_sub (s := r) hzy (by
      linarith))
    hb
  have h3 : ∀ᵐ x ∂(volume.restrict (euclidBall z r : Set (Fin n → ℝ))), x ∈ U := by
    filter_upwards [ae_restrict_mem (euclidBall z r).isOpen.measurableSet] with x hx
    exact htU (show len (x - z) < t from lt_of_lt_of_le hx hr3)
  obtain ⟨x, hx1, hx2, hx3⟩ := PLaplace.exists_mem_euclidBall_of_ae hrpos (h1.and (h2.and h3))
  exact hx1.trans (hx2 hx3)

/-- The lower-envelope representative agrees almost everywhere with the original function under the
local oscillation estimate. -/
theorem rep_ae {n : ℕ} {h : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hint : ∀ y ∈ U, ∀ ε > 0, ∃ ρ L : ℝ, 0 < ρ ∧
      ∀ᵐ z ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))), L ≤ h z ∧ h z ≤ L + ε) :
    ∀ᵐ z ∂(volume.restrict U), essLow h z = h z := by
  have key : ∀ m : ℕ, volume {z | z ∈ U ∧ 1 / ((m : ℝ) + 1) < |h z - essLow h z|} = 0 := by
    intro m
    refine measure_null_of_locally_null _ fun z hz => ?_
    obtain ⟨ρ, L, hρ, hy⟩ := hint z hz.1 (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨{z | z ∈ U ∧ 1 / ((m : ℝ) + 1) < |h z - essLow h z|} ∩ euclidBall z (ρ / 2),
      inter_mem_nhdsWithin _ ((euclidBall z (ρ / 2)).isOpen.mem_nhds
        (PLaplace.mem_euclidBall_self z (by positivity))), ?_⟩
    have hae : ∀ᵐ x ∂volume, x ∈ (euclidBall z (ρ / 2) : Set (Fin n → ℝ)) →
        |h x - essLow h x| ≤ 1 / ((m : ℝ) + 1) := by
      rw [← ae_restrict_iff' (euclidBall z (ρ / 2)).isOpen.measurableSet]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (show (euclidBall z (ρ / 2) :
        Set (Fin n → ℝ)) ⊆ euclidBall z ρ from fun x hx =>
          show len (x - z) < ρ from lt_of_lt_of_le hx (by linarith)) hy,
        ae_restrict_mem (euclidBall z (ρ / 2)).isOpen.measurableSet] with x hx hxE
      obtain ⟨-, hb1, hb2⟩ := rep_bounds hρ hy hxE
      rw [abs_le]
      constructor <;> simp only [essLow] <;> linarith [hx.1, hx.2]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    intro hcon
    have := hcon hx.2
    linarith [hx.1.2]
  rw [ae_restrict_iff' hU.measurableSet]
  have hall : ∀ᵐ z ∂volume, ∀ m : ℕ,
      z ∉ {z | z ∈ U ∧ 1 / ((m : ℝ) + 1) < |h z - essLow h z|} :=
    ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (key m)
  filter_upwards [hall] with z hz hzU
  by_contra hne
  have hpos : 0 < |h z - essLow h z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact hz m ⟨hzU, hm⟩

/-- The obstacle solution has a continuous representative on the closed solution ball. -/
theorem continuous_rep {n : ℕ} {c : Fin n → ℝ} {R : ℝ} {h ψ : (Fin n → ℝ) → ℝ}
    {K : NNReal} (hψ : LipschitzWith K ψ)
    (hint : ∀ y ∈ Metric.ball c R, ∀ ε > 0, ∃ ρ L : ℝ, 0 < ρ ∧
      ∀ᵐ z ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))), L ≤ h z ∧ h z ≤ L + ε)
    (hbdry : ∀ y ∈ Metric.sphere c R, ∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ z ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))),
        z ∈ Metric.ball c R → h z ≤ ψ y + ε)
    (hge : ∀ᵐ z ∂(volume.restrict (Metric.ball c R)), ψ z ≤ h z) :
    ∃ h' : (Fin n → ℝ) → ℝ, h' =ᵐ[volume.restrict (Metric.ball c R)] h ∧
      ContinuousOn h' (Metric.closedBall c R) ∧
      (∀ y ∈ Metric.closedBall c R, ψ y ≤ h' y) ∧ ∀ y ∈ Metric.sphere c R, h' y ≤ ψ y := by
  classical
  have hU : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  -- the set of lower bounds is nonempty and bounded above at points of the ball
  have hS : ∀ z ∈ Metric.ball c R,
      BddAbove {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L ≤ h x} ∧
      {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L ≤ h x}.Nonempty := by
    intro z hz
    obtain ⟨ρ, L, hρ, hy⟩ := hint z hz 1 one_pos
    obtain ⟨hbdd, -, -⟩ := rep_bounds hρ hy (PLaplace.mem_euclidBall_self z (by positivity))
    exact ⟨hbdd, L, ρ, hρ, hy.mono fun x hx => hx.1⟩
  set h' : (Fin n → ℝ) → ℝ := fun z => if z ∈ Metric.ball c R then essLow h z else ψ z
    with hh'
  have hsph : ∀ y ∈ Metric.sphere c R, y ∉ Metric.ball c R := fun y hy hyb => by
    rw [Metric.mem_sphere] at hy
    rw [Metric.mem_ball] at hyb
    linarith
  have hge' : ∀ z ∈ Metric.ball c R, ψ z ≤ essLow h z := fun z hz =>
    rep_ge hψ hU hge hz (hS z hz).1
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 (rep_ae hU hint)] with z hz hzU
    rw [show h' z = essLow h z from ite_eq_left hzU]
    exact hz hzU
  · intro y hy
    rcases (le_iff_lt_or_eq.1 (Metric.mem_closedBall.1 hy)) with hyb | hys
    · -- interior points
      have hyB : y ∈ Metric.ball c R := Metric.mem_ball.2 hyb
      have hcont : ContinuousAt (essLow h) y := by
        rw [Metric.continuousAt_iff']
        intro ε hε
        obtain ⟨ρ, L, hρ, hL⟩ := hint y hyB (ε / 2) (by positivity)
        filter_upwards [(euclidBall y (ρ / 2)).isOpen.mem_nhds
          (PLaplace.mem_euclidBall_self y (by positivity))] with z hz
        obtain ⟨-, h1, h2⟩ := rep_bounds hρ hL hz
        obtain ⟨-, h3, h4⟩ := rep_bounds hρ hL (PLaplace.mem_euclidBall_self y (by positivity))
        rw [Real.dist_eq, abs_lt]
        constructor <;> simp only [essLow] <;> linarith
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [hU.mem_nhds hyB] with z hz
      exact (ite_eq_left hz).symm
    · -- points of the sphere
      have hyS : y ∈ Metric.sphere c R := Metric.mem_sphere.2 hys
      have hy' : h' y = ψ y := ite_eq_right (hsph y hyS)
      rw [ContinuousWithinAt, hy', Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨ρ, hρ, hbd⟩ := hbdry y hyS (ε / 2) (by positivity)
      set t : ℝ := min (ρ / 2) (ε / (2 * ((K : ℝ) + 1))) with ht
      have htpos : 0 < t := lt_min (by positivity) (by positivity)
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [(euclidBall y t).isOpen.mem_nhds (PLaplace.mem_euclidBall_self y htpos)]
        with z hz
      have hψz : |ψ z - ψ y| < ε / 2 := by
        have h1 : |ψ z - ψ y| ≤ K * dist z y := by
          rw [← Real.dist_eq]
          exact hψ.dist_le_mul z y
        have h2 : dist z y < t := by
          rw [dist_eq_norm]
          exact (PLaplace.norm_le_len _).trans_lt hz
        have h3 : t ≤ ε / (2 * ((K : ℝ) + 1)) := min_le_right _ _
        have h4 : (K : ℝ) * dist z y < ε / 2 := by
          have h5 : ((K : ℝ) + 1) * t ≤ ε / 2 := by
            have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
            rw [show ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) = ε / 2 by
              field_simp] at this
            exact this
          nlinarith [dist_nonneg (x := z) (y := y)]
        linarith
      rw [Real.dist_eq]
      by_cases hzB : z ∈ Metric.ball c R
      · have hz2 : z ∈ (euclidBall y (ρ / 2) : Set (Fin n → ℝ)) :=
          show len (z - y) < ρ / 2 from lt_of_lt_of_le hz (min_le_left _ _)
        have hup := rep_le_bdry hU hbd hzB hz2 (hS z hzB).2
        have hlo := hge' z hzB
        rw [show h' z = essLow h z from ite_eq_left hzB, abs_lt]
        constructor <;> linarith [(abs_lt.1 hψz).1]
      · rw [show h' z = ψ z from ite_eq_right hzB]
        linarith
  · intro y hy
    by_cases hyB : y ∈ Metric.ball c R
    · rw [show h' y = essLow h y from ite_eq_left hyB]
      exact hge' y hyB
    · rw [show h' y = ψ y from ite_eq_right hyB]
  · intro y hy
    rw [show h' y = ψ y from ite_eq_right (hsph y hy)]

/-- The interior and boundary estimates establish local regularity for the obstacle problem. -/
theorem obstacleRegular {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b) :
    ObstacleRegular Q p b := by
  intro x hx
  obtain ⟨δ, hδ, hδQ⟩ := Metric.isOpen_iff.1 Q.isOpen x hx
  have hcQ : Metric.closedBall x (δ / 2) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδQ
  refine ⟨δ / 2, by positivity, hcQ, fun ψ hψ w hw0 hvi => ?_⟩
  obtain ⟨K, hK⟩ := hψ
  have hBQ : ((⟨Metric.ball x (δ / 2), Metric.isOpen_ball⟩ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ)) ⊆ Q := Metric.ball_subset_closedBall.trans hcQ
  have : IsFiniteMeasure (volume.restrict
      ((⟨Metric.ball x (δ / 2), Metric.isOpen_ball⟩ : TopologicalSpace.Opens (Fin n → ℝ)) :
        Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  refine continuous_rep hK (fun y hy ε hε => ?_) (fun y hy ε hε => ?_) ?_
  · exact PLaplace.interior_decay hp hνΛ hb hBQ hK hw0 hvi hy hε
  · exact PLaplace.boundary_decay hp hνΛ hb (half_pos hδ) hcQ rfl hK hw0 hvi hy hε
  · filter_upwards [hw0] with z hz
    simp only [Pi.zero_apply] at hz
    linarith

end PLaplace

/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Potential.ObstacleExistence
public import LeanPool.SolaUnique.Library.Common.Potential.ObstacleRepresentative

/-!
# Lipschitz approximation from below and ordered approximations of caps
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped NNReal

namespace PLaplace

/-- A lower semicontinuous extended-real function avoiding minus infinity is bounded below on a
compact set. -/
theorem exists_lower_bound {n : ℕ} {S : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hS : IsCompact S) (hbot : ∀ x ∈ S, u x ≠ ⊥) (hlsc : LowerSemicontinuousOn u S) :
    ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ u x := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · exact ⟨0, fun x hx => by simp [hS0] at hx⟩
  obtain ⟨a, ha, hmin⟩ := hlsc.exists_isMinOn hne hS
  refine ⟨(u a).toReal, fun x hx => ?_⟩
  have hax : u a ≤ u x := isMinOn_iff.1 hmin x hx
  rcases eq_or_ne (u a) ⊤ with htop | htop
  · rw [htop] at hax
    rw [top_le_iff.1 hax]
    exact le_top
  · rw [EReal.coe_toReal htop (hbot a ha)]
    exact hax

/-- The real cap of a lower semicontinuous extended-real function is lower semicontinuous. -/
theorem lowerSemicontinuousOn_cap {n : ℕ} {S : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hbot : ∀ x ∈ S, u x ≠ ⊥) (hlsc : LowerSemicontinuousOn u S) (k : ℝ) :
    LowerSemicontinuousOn (fun x => (min (u x) (k : EReal)).toReal) S := by
  have hlsc' : LowerSemicontinuousOn (fun x => min (u x) (k : EReal)) S :=
    hlsc.inf lowerSemicontinuousOn_const
  have hne : ∀ x ∈ S, min (u x) (k : EReal) ≠ ⊥ := fun x hx =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot x hx)) (EReal.bot_lt_coe k)).ne'
  have hnt : ∀ x, min (u x) (k : EReal) ≠ ⊤ := fun x =>
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne
  intro x hx y hy
  have h1 := hlsc' x hx (y : EReal) ((PLaplace.coe_lt_iff (hnt x) (hne x hx)).2 hy)
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzS
  exact (PLaplace.coe_lt_iff (hnt z) (hne z hzS)).1 hz

/-- A lower semicontinuous function bounded below on a compact set admits increasing Lipschitz
approximants from below. -/
theorem exists_lipschitz_approx {n : ℕ} {S : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ} {m : ℝ}
    (hlsc : LowerSemicontinuousOn v S) (hm : ∀ x ∈ S, m ≤ v x) :
    ∃ ψ : ℕ → (Fin n → ℝ) → ℝ, (∀ j : ℕ, LipschitzWith (j : NNReal) (ψ j)) ∧
      (∀ (j : ℕ) x, ψ j x ≤ ψ (j + 1) x) ∧ (∀ (j : ℕ) x, m ≤ ψ j x) ∧
      (∀ j : ℕ, ∀ x ∈ S, ψ j x ≤ v x) ∧
      ∀ x ∈ S, Tendsto (fun j => ψ j x) atTop (𝓝 (v x)) := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · refine ⟨fun _ _ => m, fun j => (LipschitzWith.const m).weaken zero_le,
      fun _ _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩ <;> simp [hS0]
  have : Nonempty S := hne.to_subtype
  set ψ : ℕ → (Fin n → ℝ) → ℝ :=
    fun j y => ⨅ z : S, (v z + j * dist y (z : Fin n → ℝ)) with hψ
  have hB : ∀ (j : ℕ) (y : Fin n → ℝ),
      BddBelow (Set.range fun z : S => v z + j * dist y (z : Fin n → ℝ)) := fun j y =>
    ⟨m, by
      rintro w ⟨z, rfl⟩
      have h1 := hm z z.property
      have h2 : (0 : ℝ) ≤ j * dist y (z : Fin n → ℝ) := by positivity
      dsimp only
      linarith⟩
  have hle : ∀ (j : ℕ) (y : Fin n → ℝ) (z : S), ψ j y ≤ v z + j * dist y (z : Fin n → ℝ) :=
    fun j y z => ciInf_le (hB j y) z
  have hge : ∀ (j : ℕ) (y : Fin n → ℝ) (a : ℝ),
      (∀ z : S, a ≤ v z + j * dist y (z : Fin n → ℝ)) → a ≤ ψ j y :=
    fun j y a h => le_ciInf h
  refine ⟨ψ, fun j => ?_, fun j x => ?_, fun j x => ?_, fun j x hx => ?_, fun x hx => ?_⟩
  · refine LipschitzWith.of_le_add_mul (j : NNReal) fun x y => ?_
    rw [NNReal.coe_natCast, ← sub_le_iff_le_add]
    refine hge j y _ fun z => ?_
    rw [sub_le_iff_le_add]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle x y (z : Fin n → ℝ)) hj
    rw [mul_add] at h3
    have h4 := hle j x z
    linarith
  · refine hge (j + 1) x _ fun z => (hle j x z).trans ?_
    have := dist_nonneg (x := x) (y := (z : Fin n → ℝ))
    push_cast
    rw [add_mul, one_mul]
    linarith
  · refine hge j x _ fun z => ?_
    have h1 := hm z z.property
    have h2 : (0 : ℝ) ≤ j * dist x z := by positivity
    linarith
  · simpa using hle j x ⟨x, hx⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun j => ?_⟩
    · obtain ⟨a', haa', ha'v⟩ := exists_between ha
      have h1 := hlsc x hx a' ha'v
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨r, hr, hball⟩ := h1
      obtain ⟨J, hJ⟩ := exists_nat_ge ((a' - m) / r)
      filter_upwards [eventually_ge_atTop J] with j hj
      refine lt_of_lt_of_le haa' (hge j x a' fun z => ?_)
      by_cases hz : dist (z : Fin n → ℝ) x < r
      · have h2 := hball hz z.property
        have h3 : (0 : ℝ) ≤ j * dist x z := by positivity
        linarith
      · rw [not_lt, dist_comm] at hz
        have hmz := hm z z.property
        have hJr : a' - m ≤ J * r := by rwa [div_le_iff₀ hr] at hJ
        have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
        have h4 := mul_le_mul hjJ hz hr.le (Nat.cast_nonneg j)
        linarith
    · exact lt_of_le_of_lt (by simpa using hle j x ⟨x, hx⟩) ha

/-- A real cap of a superharmonic function admits increasing Lipschitz approximants on a compact
set. -/
theorem exists_lipschitz_approx_cap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) (k : ℝ) {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hSQ : S ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ m : ℝ, ∃ ψ : ℕ → (Fin n → ℝ) → ℝ, (∀ j : ℕ, LipschitzWith (j : NNReal) (ψ j)) ∧
      (∀ (j : ℕ) x, ψ j x ≤ ψ (j + 1) x) ∧ (∀ (j : ℕ) x, m ≤ ψ j x) ∧
      (∀ j : ℕ, ∀ x ∈ S, ψ j x ≤ (min (u x) (k : EReal)).toReal) ∧
      ∀ x ∈ S, Tendsto (fun j => ψ j x) atTop (𝓝 ((min (u x) (k : EReal)).toReal)) := by
  obtain ⟨-, -, hbot, hlsc, -, -⟩ := hu
  have hbotS : ∀ x ∈ S, u x ≠ ⊥ := fun x hx => hbot x (hSQ hx)
  obtain ⟨m, hm⟩ := exists_lower_bound hS hbotS (hlsc.mono hSQ)
  have hm' : ∀ x ∈ S, min m k ≤ (min (u x) (k : EReal)).toReal := by
    intro x hx
    have hne : min (u x) (k : EReal) ≠ ⊥ :=
      (lt_min (bot_lt_iff_ne_bot.2 (hbotS x hx)) (EReal.bot_lt_coe k)).ne'
    have hnt : min (u x) (k : EReal) ≠ ⊤ :=
      ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne
    refine (PLaplace.coe_le_iff hnt hne).1 (le_min ?_ ?_)
    · exact (EReal.coe_le_coe_iff.2 (min_le_left m k)).trans (hm x hx)
    · exact EReal.coe_le_coe_iff.2 (min_le_right m k)
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
    exists_lipschitz_approx (lowerSemicontinuousOn_cap hbotS (hlsc.mono hSQ) k) hm'
  exact ⟨min m k, ψ, h1, h2, h3, h4, h5⟩

/-- An increasing sequence of continuous obstacle supersolutions approximates a superharmonic cap
from below. -/
theorem exists_continuous_approx_cap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ) :
    ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (Q : Set (Fin n → ℝ)) ∧
      ∃ (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (m : ℝ),
        (∀ j, IsSupersolution ⟨Metric.ball x r, Metric.isOpen_ball⟩ p b (h j) (H j)) ∧
        (∀ j, ContinuousOn (h j) (Metric.closedBall x r)) ∧
        (∀ j, ∀ y ∈ Metric.ball x r,
          m ≤ h j y ∧ h j y ≤ (min (u y) (k : EReal)).toReal) ∧
        (∀ j, ∀ y ∈ Metric.ball x r, h j y ≤ h (j + 1) y) ∧
        ∀ y ∈ Metric.ball x r,
          Tendsto (fun j => h j y) atTop (𝓝 ((min (u y) (k : EReal)).toReal)) := by
  have : Fact (1 ≤ p) := ⟨by linarith [hp.1]⟩
  have hp1 : 1 < p := by linarith [hp.1]
  have hΛ : 0 ≤ Λ := by linarith [hνΛ.1, hνΛ.2]
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith [hp.1, hp.2]
    exact_mod_cast this
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne'
  have hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η) := by
    obtain ⟨⟨ν', Λ', -, -, -, hm⟩, -⟩ := hu
    exact hm
  have hmono : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η) := by
    filter_upwards [hm] with x hx ξ η
    by_cases h : ξ = η
    · subst h
      simp [dot]
    · exact (hx ξ η h).le
  have hv := PLaplace.isSuperharmonic_min hn hu k
  have hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥ := hu.2.2.1
  have hne : ∀ x ∈ (Q : Set (Fin n → ℝ)), min (u x) (k : EReal) ≠ ⊥ := fun x hx =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot x hx)) (EReal.bot_lt_coe k)).ne'
  have hnt : ∀ x, min (u x) (k : EReal) ≠ ⊤ := fun x =>
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne
  intro x hx
  obtain ⟨r, hr, hrQ, hsolve⟩ := PLaplace.obstacleRegular hp hνΛ hb x hx
  obtain ⟨m, ψ, hψL, hψmono, hψm, hψle, hψlim⟩ :=
    exists_lipschitz_approx_cap hu k (isCompact_closedBall x r) hrQ
  set B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x r, Metric.isOpen_ball⟩ with hB
  have hBs : (B : Set (Fin n → ℝ)) = Metric.ball x r := rfl
  have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := Metric.ball_subset_closedBall.trans hrQ
  have hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)) := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  have hbB : StructureOn B p ν Λ b := PLaplace.structureOn_mono hb hBQ
  -- the obstacle solutions `ψ_j + w_j` (`PLaplace.exists_obstacle_VI`), kept with their obstacles
  choose w hw0 hvi using fun j : ℕ => PLaplace.exists_obstacle_VI hn1 hp.1.le hBb hνΛ.1 hΛ hbB
    (ae_restrict_of_ae_restrict_of_subset hBQ hmono) (PLaplace.memLp_lipschitzGrad (hψL j) _)
  -- their continuous representatives `h_j` (`PLaplace.obstacleRegular`)
  choose h hh hcont hge hbdry using fun j : ℕ =>
    hsolve (ψ j) ⟨(j : NNReal), hψL j⟩ (w j) (hw0 j) (hvi j)
  choose H hjet hvis using fun j : ℕ => PLaplace.obstacleVI_of_sol hp1 hΛ hb hBQ hBb (hψL j) (w j)
    (hvi j) (hh j)
  have hsolj := fun j : ℕ =>
    PLaplace.obstacleSolvable_of_VI_sol (b := b) Fact.out (hψL j) (hjet j) (hcont j) (hge j)
        (hvis j)
  -- the order `h_j ≤ h_{j+1}`: ordered obstacles give ordered solutions
  have hord : ∀ j, ∀ y ∈ Metric.ball x r, h j y ≤ h (j + 1) y := by
    intro j
    have hae := PLaplace.obstacle_VI_le hn1 hp1 hBb hΛ hbB
      (ae_restrict_of_ae_restrict_of_subset hBQ hm) (hψL j) (hψL (j + 1)) (hψmono j)
      (hw0 j) (hw0 (j + 1)) (hvi j) (hvi (j + 1))
    refine PLaplace.le_of_ae_le Metric.isOpen_ball ((hcont j).mono Metric.ball_subset_closedBall)
      ((hcont (j + 1)).mono Metric.ball_subset_closedBall) ?_
    filter_upwards [hae, hh j, hh (j + 1)] with y h1 h2 h3
    rw [h2, h3]
    exact h1
  have hBcl : closure (B : Set (Fin n → ℝ)) ⊆ Metric.closedBall x r :=
    Metric.closure_ball_subset_closedBall
  have hBc : IsCompact (closure (B : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hBcl
  have hfr : frontier (B : Set (Fin n → ℝ)) ⊆ Metric.sphere x r := by
    rw [hBs, frontier_ball x hr.ne']
  have hle : ∀ j, ∀ y ∈ (B : Set (Fin n → ℝ)), h j y ≤ (min (u y) (k : EReal)).toReal := by
    intro j y hy
    have h1 := PLaplace.le_of_contact hv (B := B) hBc (hBcl.trans hrQ) ((hcont j).mono hBcl)
      ((hψL j).continuous.continuousOn)
      (fun z hz => (PLaplace.coe_le_iff (hnt z) (hne z (hrQ (hBcl hz)))).2 (hψle j z (hBcl hz)))
      (fun z hz => hbdry j z (hfr hz)) (fun U hU hpos => (hsolj j).2 U hU hpos) y hy
    exact (PLaplace.coe_le_iff (hnt y) (hne y (hrQ (Metric.ball_subset_closedBall hy)))).1 h1
  refine ⟨r, hr, hrQ, h, H, m, fun j => (hsolj j).1, hcont, fun j y hy =>
    ⟨(hψm j y).trans (hge j y (Metric.ball_subset_closedBall hy)), hle j y hy⟩, hord,
    fun y hy => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hψlim y (Metric.ball_subset_closedBall hy))
    tendsto_const_nhds (fun j => hge j y (Metric.ball_subset_closedBall hy)) (fun j => hle j y hy)

end PLaplace

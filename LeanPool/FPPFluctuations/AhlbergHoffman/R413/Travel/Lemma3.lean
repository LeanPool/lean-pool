/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Travel.ShapeProb
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.RayGlue

/-!
# Local near-optimal travel

`tubeEvent μ c ρ p q` is the event that some walk from `p` to `q` costs at most `μ(q - p) + c`
and stays within Euclidean distance `ρ` of the segment `[p, q]`.

* `lemma3`: for fixed `D, η, δ > 0`, uniformly in `p, q` with `|q - p| ≤ D s`,
  `P(tubeEvent μ (η s) (δ s) p q) → 1` as `s → ∞`.

Proof: cut `[p, q]` into `B` pieces at rounded lattice points `v_i`, apply the shape theorem in
probability at each `v_i` (translation invariance), and concatenate near-geodesics between
consecutive `v_i`. A walk from `v_i` of cost below `κ s` cannot leave the ball of radius `δ s / 2`
about `v_i`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Convex

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}

/-- **The event of the local travel lemma**: a walk from `p` to `q` of cost at most `μ(q - p) + c`
within
distance `ρ` of the segment `[p, q]`. -/
def tubeEvent (μ : PlaneNorm) (c ρ : ℝ) (p q : ℤ × ℤ) : Set Config :=
  {ω | ∃ w : grid.Walk p q, (walkCost ω w : ℝ) ≤ μ.val (toPlane q - toPlane p) + c ∧
    ∀ x ∈ w.support, Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q)) ≤ ρ}

theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  rw [eq_iff]; simp [toPlane]

theorem toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  rw [eq_iff]; simp [toPlane]

theorem norm_le_abs_add_abs (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hd := decomp x
  calc ‖x‖ = ‖x 0 • e0 + x 1 • e1‖ := by rw [← hd]
    _ ≤ ‖x 0 • e0‖ + ‖x 1 • e1‖ := norm_add_le _ _
    _ = |x 0| + |x 1| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        simp

/-- The passage time between translates. -/
theorem passageTime_shift (ω : Config) (v z : ℤ × ℤ) :
    passageTime (ω ∘ edgeShift v) 0 z = passageTime ω v (z + v) := by
  rw [passageTime_comp_edgeShift, zero_add]

/-- A walk from `u` whose cost is below every `T(u, x)` with `‖x - u‖ ≥ r` stays in the open ball
of radius `r` about `u`. -/
theorem norm_sub_lt_of_walkCost_lt {ω : Config} {u v : ℤ × ℤ} (w : grid.Walk u v) {r κ : ℝ}
    (hlow : ∀ x : ℤ × ℤ, r ≤ ‖toPlane x - toPlane u‖ → κ ≤ (passageTime ω u x : ℝ))
    (hw : (walkCost ω w : ℝ) < κ) {x : ℤ × ℤ} (hx : x ∈ w.support) :
    ‖toPlane x - toPlane u‖ < r := by
  by_contra hge
  push Not at hge
  have h1 := hlow x hge
  have h2 : passageTime ω u x ≤ walkCost ω (w.takeUntil x hx) := Glue.passageTime_le ω _
  have h3 : walkCost ω (w.takeUntil x hx) ≤ walkCost ω w := by
    conv_rhs => rw [← w.take_spec hx]
    rw [Glue.walkCost_append]
    exact le_self_add
  have h4 : (passageTime ω u x : ℝ) ≤ walkCost ω w := by exact_mod_cast h2.trans h3
  linarith

theorem exists_walk_lt (ω : Config) (u v : ℤ × ℤ) :
    ∃ w : grid.Walk u v, (walkCost ω w : ℝ) < passageTime ω u v + 1 := by
  have : Nonempty (grid.Walk u v) := grid_connected.preconnected u v
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (f := fun w : grid.Walk u v => walkCost ω w)
    (show passageTime ω u v < passageTime ω u v + 1 from lt_add_one _)
  exact ⟨w, by exact_mod_cast hw⟩

/-! ### Subdivision points -/

/-- The `i`-th of `B` rounded subdivision points of `[p, q]`. -/
noncomputable def subdiv (B : ℕ) (p q : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  p + (⌊(i / B : ℝ) * (q.1 - p.1 : ℤ)⌋, ⌊(i / B : ℝ) * (q.2 - p.2 : ℤ)⌋)

theorem subdiv_zero (B : ℕ) (p q : ℤ × ℤ) : subdiv B p q 0 = p := by
  simp [subdiv]

theorem subdiv_last {B : ℕ} (hB : 1 ≤ B) (p q : ℤ × ℤ) : subdiv B p q B = q := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  simp only [subdiv, div_self hB', one_mul, Int.floor_intCast]
  ext <;> simp

/-- The exact subdivision point `p + (i / B) (q - p)`. -/
noncomputable def subdivR (B : ℕ) (p q : ℤ × ℤ) (i : ℕ) : Plane :=
  toPlane p + (i / B : ℝ) • (toPlane q - toPlane p)

theorem norm_subdiv_sub_le (B : ℕ) (p q : ℤ × ℤ) (i : ℕ) :
    ‖toPlane (subdiv B p q i) - subdivR B p q i‖ ≤ 2 := by
  refine (norm_le_abs_add_abs _).trans ?_
  have key : ∀ a : ℝ, |(⌊a⌋ : ℝ) - a| ≤ 1 := fun a => by
    rw [abs_le]; constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]
  have h0 : (toPlane (subdiv B p q i) - subdivR B p q i) 0 =
      (⌊(i / B : ℝ) * (q.1 - p.1 : ℤ)⌋ : ℝ) - (i / B : ℝ) * (q.1 - p.1 : ℤ) := by
    simp [subdiv, subdivR, toPlane]
  have h1 : (toPlane (subdiv B p q i) - subdivR B p q i) 1 =
      (⌊(i / B : ℝ) * (q.2 - p.2 : ℤ)⌋ : ℝ) - (i / B : ℝ) * (q.2 - p.2 : ℤ) := by
    simp [subdiv, subdivR, toPlane]
  rw [h0, h1]
  linarith [key ((i / B : ℝ) * (q.1 - p.1 : ℤ)), key ((i / B : ℝ) * (q.2 - p.2 : ℤ))]

theorem subdivR_mem_segment {B : ℕ} (p q : ℤ × ℤ) {i : ℕ} (hi : i ≤ B) (hB : 1 ≤ B) :
    subdivR B p q i ∈ segment ℝ (toPlane p) (toPlane q) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ht0 : (0 : ℝ) ≤ i / B := by positivity
  have ht1 : (i / B : ℝ) ≤ 1 := by
    rw [div_le_one hB']; exact_mod_cast hi
  refine ⟨1 - i / B, i / B, by linarith, ht0, by ring, ?_⟩
  simp only [subdivR]
  module

theorem subdivR_succ_sub (B : ℕ) (p q : ℤ × ℤ) (i : ℕ) :
    subdivR B p q (i + 1) - subdivR B p q i = (1 / B : ℝ) • (toPlane q - toPlane p) := by
  simp only [subdivR]
  push_cast
  rw [add_div]
  module

/-! ### Lemma 3 -/

/-- **Local near-optimal travel.** -/
theorem lemma3 {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hμ : IsShapeNorm P μ) {D η δ : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hδ : 0 < δ) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ p q : ℤ × ℤ, ‖toPlane q - toPlane p‖ ≤ D * s →
      P (tubeEvent μ (η * s) (δ * s) p q)ᶜ ≤ ε := by
  obtain ⟨c, hc, hcμ⟩ := exists_pos_mul_norm_le μ.property
  obtain ⟨β, hβ0, hβ⟩ := exists_le_mul_norm μ.val
  -- the number of pieces
  obtain ⟨B, hB⟩ := exists_nat_gt (16 * β * D / (c * δ) + 1)
  have hB1 : 1 ≤ B := by
    have : (0 : ℝ) ≤ 16 * β * D / (c * δ) := by positivity
    exact_mod_cast (show (1 : ℝ) ≤ B by linarith)
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hβD : β * D / B ≤ c * δ / 16 := by
    rw [div_le_iff₀ hBpos]
    have h1 : 16 * β * D / (c * δ) < B := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  set η' := min (η / (2 * B)) (c * δ / 32) with hη'
  have hη'pos : 0 < η' := lt_min (by positivity) (by positivity)
  set C := D / B + 1 with hC
  set ρ := δ / 2 with hρ
  set κ := c * δ / 4 with hκ
  have hG := tendsto_measure_shapeGood_compl hμ hc hcμ (C := C) (η := η') (ρ := ρ) (κ := κ)
    (by positivity) hη'pos (by positivity) (by rw [hκ, hρ]; ring_nf; rfl)
  have hGB : Tendsto (fun s : ℝ => (B : ℝ≥0∞) * P (shapeGood μ C η' ρ κ s)ᶜ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hG (Or.inr (ENNReal.natCast_ne_top B))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hGB.eventually (Iic_mem_nhds hε))
  refine ⟨max (max s₁ 4) (max (4 / δ) ((4 * B * β + B) * 2 / η + 32 * (2 * β + 1) / (c * δ))),
    fun s hs p q hpq => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs3 : 4 ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hsδ : 4 / δ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsb : (4 * B * β + B) * 2 / η + 32 * (2 * β + 1) / (c * δ) ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hs0 : 0 < s := by linarith
  have hslack1 : 4 * B * β + B ≤ η * s / 2 := by
    have h1 : (4 * B * β + B) * 2 / η ≤ s := le_trans (le_add_of_nonneg_right (by positivity)) hsb
    rw [div_le_iff₀ hη] at h1
    linarith
  have hslack2 : 2 * β + 1 ≤ c * δ * s / 32 := by
    have h1 : 32 * (2 * β + 1) / (c * δ) ≤ s := le_trans (le_add_of_nonneg_left (by positivity)) hsb
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hδs : 2 ≤ δ * s / 2 := by
    rw [div_le_iff₀ hδ] at hsδ
    linarith
  set v := subdiv B p q with hv
  -- the good event
  set G : Set Config := ⋂ i ∈ Finset.range B,
    (fun ω : Config => ω ∘ edgeShift (v i)) ⁻¹' shapeGood μ C η' ρ κ s with hGdef
  have hGc : P Gᶜ ≤ ε := by
    rw [hGdef, compl_iInter₂]
    calc P (⋃ i ∈ Finset.range B, ((fun ω : Config => ω ∘ edgeShift (v i)) ⁻¹'
          shapeGood μ C η' ρ κ s)ᶜ)
        ≤ ∑ i ∈ Finset.range B, P ((fun ω : Config => ω ∘ edgeShift (v i)) ⁻¹'
          shapeGood μ C η' ρ κ s)ᶜ := measure_biUnion_finset_le _ _
      _ = ∑ _i ∈ Finset.range B, P (shapeGood μ C η' ρ κ s)ᶜ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← preimage_compl, measure_preimage_comp_edgeShift hP]
      _ = (B : ℝ≥0∞) * P (shapeGood μ C η' ρ κ s)ᶜ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε := hs₁ s hs1
  refine le_trans (measure_mono (compl_subset_compl.2 ?_)) hGc
  intro ω hω
  simp only [hGdef, mem_iInter, Finset.mem_range, mem_preimage] at hω
  -- each piece
  have hpiece : ∀ i < B, ∃ w : grid.Walk (v i) (v (i + 1)),
      (walkCost ω w : ℝ) ≤ μ.val (toPlane q - toPlane p) / B + 4 * β + η' * s + 1 ∧
      ∀ x ∈ w.support, Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q)) ≤ δ * s := by
    intro i hi
    obtain ⟨hup, hlow⟩ := hω i hi
    set d := v (i + 1) - v i with hd
    have hdd : d + v i = v (i + 1) := by rw [hd]; abel
    -- the displacement is short
    have hdnorm : ‖toPlane d‖ ≤ ‖toPlane q - toPlane p‖ / B + 4 := by
      have e : toPlane d = (subdivR B p q (i + 1) - subdivR B p q i) +
          (toPlane (v (i + 1)) - subdivR B p q (i + 1)) -
            (toPlane (v i) - subdivR B p q i) := by
        rw [hd, toPlane_sub]; abel
      rw [e, subdivR_succ_sub]
      have h1 := norm_subdiv_sub_le B p q (i + 1)
      have h2 := norm_subdiv_sub_le B p q i
      calc ‖(1 / B : ℝ) • (toPlane q - toPlane p) + (toPlane (v (i + 1)) - subdivR B p q (i + 1)) -
            (toPlane (v i) - subdivR B p q i)‖
          ≤ ‖(1 / B : ℝ) • (toPlane q - toPlane p)‖ +
              ‖toPlane (v (i + 1)) - subdivR B p q (i + 1)‖ +
              ‖toPlane (v i) - subdivR B p q i‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
        _ ≤ ‖toPlane q - toPlane p‖ / B + 2 + 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
            linarith
        _ = _ := by ring
    have hdC : ‖toPlane d‖ ≤ C * s := by
      have : ‖toPlane q - toPlane p‖ / B ≤ D / B * s := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hBpos]; exact hpq
      rw [hC]; nlinarith
    have hμd : μ.val (toPlane d) ≤ μ.val (toPlane q - toPlane p) / B + 4 * β := by
      have e : toPlane d = (1 / B : ℝ) • (toPlane q - toPlane p) +
          ((toPlane (v (i + 1)) - subdivR B p q (i + 1)) - (toPlane (v i) - subdivR B p q i)) := by
        rw [hd, toPlane_sub, ← subdivR_succ_sub]; abel
      rw [e]
      have h1 := norm_subdiv_sub_le B p q (i + 1)
      have h2 := norm_subdiv_sub_le B p q i
      calc μ.val ((1 / B : ℝ) • (toPlane q - toPlane p) +
            ((toPlane (v (i + 1)) - subdivR B p q (i + 1)) - (toPlane (v i) - subdivR B p q i)))
          ≤ μ.val ((1 / B : ℝ) • (toPlane q - toPlane p)) +
              μ.val ((toPlane (v (i + 1)) - subdivR B p q (i + 1)) -
                (toPlane (v i) - subdivR B p q i)) := map_add_le_add _ _ _
        _ ≤ μ.val (toPlane q - toPlane p) / B + β * (2 + 2) := by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
              inv_mul_eq_div]
            have := hβ ((toPlane (v (i + 1)) - subdivR B p q (i + 1)) -
              (toPlane (v i) - subdivR B p q i))
            have h3 := norm_sub_le (toPlane (v (i + 1)) - subdivR B p q (i + 1))
              (toPlane (v i) - subdivR B p q i)
            nlinarith
        _ = _ := by ring
    -- a near-geodesic between consecutive points
    obtain ⟨w, hw⟩ := exists_walk_lt ω (v i) (v (i + 1))
    have hT : (passageTime ω (v i) (v (i + 1)) : ℝ) ≤ μ.val (toPlane d) + η' * s := by
      have := hup d hdC
      rwa [passageTime_shift, hdd] at this
    refine ⟨w, by linarith, fun x hx => ?_⟩
    -- it stays near `v i`
    have hesc : ‖toPlane x - toPlane (v i)‖ < ρ * s := by
      refine norm_sub_lt_of_walkCost_lt (ω := ω) w (κ := κ * s) (fun y hy => ?_) ?_ hx
      · have := hlow (y - v i) (by rwa [toPlane_sub])
        rwa [passageTime_shift, sub_add_cancel] at this
      · have h1 : μ.val (toPlane d) ≤ β * ‖toPlane d‖ := hβ _
        have h2 : β * ‖toPlane d‖ ≤ β * (D / B * s + 4) := by
          gcongr
          have : ‖toPlane q - toPlane p‖ / B ≤ D / B * s := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hBpos]; exact hpq
          linarith
        have h3 : β * (D / B) ≤ c * δ / 16 := by rw [← mul_div_assoc]; exact hβD
        have h4 : η' ≤ c * δ / 32 := min_le_right _ _
        rw [hκ]
        nlinarith
    have hmem := subdivR_mem_segment p q (i := i) (by omega) hB1
    calc Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q))
        ≤ dist (toPlane x) (subdivR B p q i) := Metric.infDist_le_dist_of_mem hmem
      _ ≤ ‖toPlane x - toPlane (v i)‖ + ‖toPlane (v i) - subdivR B p q i‖ := by
          rw [dist_eq_norm]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ * s + 2 := add_le_add hesc.le (norm_subdiv_sub_le B p q i)
      _ ≤ δ * s := by rw [hρ]; linarith
  -- concatenation
  have hcat : ∀ k ≤ B, ∃ w : grid.Walk p (v k),
      (walkCost ω w : ℝ) ≤ k * (μ.val (toPlane q - toPlane p) / B + 4 * β + η' * s + 1) ∧
      ∀ x ∈ w.support, Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q)) ≤ δ * s := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SimpleGraph.Walk.nil.copy rfl (subdiv_zero B p q).symm, ?_, fun x hx => ?_⟩
      · rw [Glue.walkCost_copy]; simp [walkCost]
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hx
        subst hx
        rw [Metric.infDist_zero_of_mem (left_mem_segment ℝ _ _)]
        positivity
    | succ k ih =>
      intro hk
      obtain ⟨W, hW1, hW2⟩ := ih (by omega)
      obtain ⟨w, hw1, hw2⟩ := hpiece k (by omega)
      refine ⟨W.append w, ?_, fun x hx => ?_⟩
      · rw [Glue.walkCost_append]; push_cast; linarith
      · rcases (SimpleGraph.Walk.mem_support_append_iff W w).1 hx with h | h
        · exact hW2 x h
        · exact hw2 x h
  obtain ⟨W, hW1, hW2⟩ := hcat B le_rfl
  refine ⟨W.copy rfl (subdiv_last hB1 p q), ?_, ?_⟩
  · rw [Glue.walkCost_copy]
    have h1 : (B : ℝ) * (μ.val (toPlane q - toPlane p) / B + 4 * β + η' * s + 1) =
        μ.val (toPlane q - toPlane p) + (4 * B * β + B) + B * η' * s := by
      field_simp
      ring
    have h2 : (B : ℝ) * η' ≤ η / 2 := by
      have : η' ≤ η / (2 * B) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h3 : (B : ℝ) * η' * s ≤ η / 2 * s := by gcongr
    linarith
  · intro x hx
    rw [SimpleGraph.Walk.support_copy] at hx
    exact hW2 x hx

end AhlbergHoffman.R413

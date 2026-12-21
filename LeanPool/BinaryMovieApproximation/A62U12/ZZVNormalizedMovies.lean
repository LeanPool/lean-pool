/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZURegisterLift

/-! Supports the binary-movie formalization, beginning with `draw_total`. -/

@[expose] public section

noncomputable section

namespace A62U12.Bridge
open A62U12.Mark A62U12.Window MeasureTheory Set
open scoped ENNReal NNReal
variable {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
theorem draw_total {q : Marked M → ℝ≥0∞} (mq : Measurable q) (q1 : ∀ m, (∫⁻ t, q (m,
    t) ∂clockVol) = 1)
    (k : M → ℝ≥0∞) (hk : ∑ m, k m = 1) : (∫⁻ z,draw k q z ∂clockBase M)=1 := by
  rw [draw_integral clockVol k q mq];simp [q1,hk]
/-- A refresh may depend on the incoming state: in particular it can preserve
the deterministic color flip while resampling the opposite color's word. -/
def blend (s d : ℝ≥0∞) (K R : M → M → ℝ≥0∞) (i j : M) :=
  s * K i j + d * R i j
omit [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem blend_invariant (s d : ℝ≥0∞) (hs : s + d = 1) (p : M → ℝ≥0∞) (K R : M → M → ℝ≥0∞)
    (k : ∀ j, ∑ i, p i * K i j = p j) (r : ∀ j, ∑ i, p i * R i j = p j) (j : M) :
    ∑ i, p i * blend s d K R i j = p j := by
  simp only [blend, mul_add, mul_left_comm (p _) s, mul_left_comm (p _) d,
    Finset.sum_add_distrib, ← Finset.mul_sum, k, r, ← add_mul, hs, one_mul]
/-- Actual normalized ideal/refreshed stopped laws on the closed real window,
with no entrance-count assumption, no nonexplosion assumption, and no bound
on the number of visits. The origin weight is the joint duration times the
ordinary entrance density; uniform fraction is a particular legal choice. -/
theorem normalized_movies {a W : ℝ} {e : ℝ≥0∞} (u : Rows M a e) (ha : 0 < a) (hW : 0 ≤ W)
    (ξ : Measure Fraction) [IsProbabilityMeasure ξ] (color : M → Bool) (K : M → M → ℝ≥0∞)
    (hK : ∀ i, ∑ j, K i j = 1) (R : M → M → ℝ≥0∞) (hR : ∀ i, ∑ j, R i j = 1) (s d : ℝ≥0∞)
    (hs : s + d = 1) :
    let B := e + (s * e + d * (1 + 1)) * ENNReal.ofReal (2 + 4 * W / a)
    ∃ P Q : Measure (Icc 0 W → Bool),
      IsProbabilityMeasure P ∧
        IsProbabilityMeasure Q ∧
          ∀ E,
            MeasurableSet E →
              P E =
                  movieEvent (clockBase M) ξ (clockBase M) color (draw u.r u.f)
                    (regDraw K u.f) W E ∧
                Q E =
                    movieEvent (clockBase M) ξ (clockBase M) color (draw u.r u.q)
                      (regDraw (blend s d K R) u.q) W E ∧
                  P E ≤ Q E + B ∧ Q E ≤ P E + B := by
  let p := draw u.r u.f; let q := draw u.r u.q; let b := draw u.r u.b
  let F := regDraw K u.f; let K' := blend s d K R; let G := regDraw K' u.q
  have hk' i : ∑ j, K' i j = 1 := mixedK_sum s d hs hK (hR i) i
  have hf (h : Tape M) : (∫⁻ z, F (h, z) ∂clockBase M) = 1 :=
    draw_total u.mf u.f1 (K h.2.1) (hK h.2.1)
  have hg (h : Tape M) : (∫⁻ z, G (h, z) ∂clockBase M) = 1 :=
    draw_total u.mq u.q1 (K' h.2.1) (hk' h.2.1)
  have sf (h : Tape M) :
    (∫⁻ z, F (h, z) * smallTime (a / 2) z ∂clockBase M) ≤ ENNReal.ofReal (1 / 2) :=
    short_row a ha u.f u.mf u.fb (K h.2.1) (hK h.2.1)
  have sg (h : Tape M) :
    (∫⁻ z, G (h, z) * smallTime (a / 2) z ∂clockBase M) ≤ ENNReal.ofReal (1 / 2) :=
    short_row a ha u.q u.mq u.qb (K' h.2.1) (hk' h.2.1)
  have mf := regDraw_meas K u.f u.mf; have mg := regDraw_meas K' u.q u.mq
  have mp := draw_meas u.r u.f u.mf; have mq := draw_meas u.r u.q u.mq
  have hp := weighted_origin u.r u.f u.mf u.poolf;
  have hq := weighted_origin u.r u.q u.mq u.poolq
  have hc := measurable_of_countable color
  have pq z : p z ≤ q z + b z := by
    simpa [p, q, b, draw, mul_add] using mul_le_mul_right (u.fq z) (u.r z.1)
  have qp z : q z ≤ p z + b z := by
    simpa [p, q, b, draw, mul_add] using mul_le_mul_right (u.qf z) (u.r z.1)
  obtain ⟨P, hP⟩ := exists_movieMeasure (clockBase M) ξ (clockBase M) color hc p mp F mf W
  obtain ⟨Q, hQ⟩ := exists_movieMeasure (clockBase M) ξ (clockBase M) color hc q mq G mg W
  refine
    ⟨P, Q,
      ⟨(hP univ MeasurableSet.univ).trans (full_movie_mass mf ha hf sf p mp hp ξ color hc)⟩,
      ⟨(hQ univ MeasurableSet.univ).trans (full_movie_mass mg ha hg sg q mq hq ξ color hc)⟩,
      ?_⟩
  intro E hE; refine ⟨hP E hE, hQ E hE, ?_⟩; rw [hP E hE, hQ E hE]
  let bnd := fun z : Tape M × Marked M =>
    refreshError s d (K z.1.2.1) (R z.1.2.1) u.f u.q u.b z.2
  have eq (z : Tape M × Marked M) : G z = refreshed s d (K z.1.2.1) (R z.1.2.1) u.q z.2 := by
    simp [G, K', regDraw, blend, refreshed, draw, add_mul, mul_assoc]
  have cmp (z : Tape M × Marked M) :=
    refresh_dominates s d hs (K z.1.2.1) (R z.1.2.1) u.f u.q u.b u.fq u.qf z.2 (J := M) (T :=
      ℝ≥0)
  have h :=
    movieEvent_transfer (clockBase M) ξ (clockBase M) color hc p q b mp mq
      (draw_meas u.r u.b u.mb) F G bnd mf mg W E hE (s * e + d * (1 + 1)) _ pq qp
      (fun z => by rw [eq]; exact (cmp z).1) (fun z => by rw [eq]; exact (cmp z).2)
      (fun h => (hg h).le)
      (fun h _ =>
        refresh_error_integral clockVol s d (K h.2.1) (R h.2.1) (hK _) (hR _) u.f u.q u.b u.mf
          u.mq u.mb e (fun j => (u.f1 j).le) (fun j => (u.q1 j).le) u.ordinary)
      (initial_count mf ha hW (fun h => (hf h).le) sf p mp hp ξ color)
  have b0 := weighted_origin_error u.r u.r1 u.b u.mb e u.weighted
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
end A62U12.Bridge

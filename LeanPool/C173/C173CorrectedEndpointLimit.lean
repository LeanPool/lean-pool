/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformStopGrid

/-! # C173 Corrected Endpoint Limit -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped NNReal Topology

namespace C173

noncomputable section

/-- Count the cells whose left endpoint precedes the given physical time. -/
def gridTimePrefix (t : ℕ → ℝ≥0) (n : ℕ) (s : ℝ) : ℕ := by
  classical
  exact ((range n).filter fun j ↦ (t j : ℝ) < s).card

/-- The right endpoint of that prefix stays in the window and is within
one mesh length of the desired physical time. -/
theorem gridTimePrefix_spec {t : ℕ → ℝ≥0} {n : ℕ} {s H δ : ℝ}
    (hs : s ∈ Icc 0 H) (hδ : 0 ≤ δ) (ht : Monotone t)
    (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = H)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    let k := gridTimePrefix t n s
    k ≤ n ∧ (∀ j ≤ n, (t j : ℝ) < s ↔ j < k) ∧
      (t k : ℝ) ∈ Icc s H ∧ (t k : ℝ) - s ≤ δ := by
  classical
  let Q := fun j : ℕ ↦ (t j : ℝ) < s
  have hBack (j k : ℕ) (hjk : j ≤ k) : Q k → Q j :=
    fun hk ↦ lt_of_le_of_lt (by exact_mod_cast ht hjk) hk
  have hLast : ¬ Q n := by dsimp [Q]; rw [hend]; exact not_lt_of_ge hs.2
  obtain ⟨k, hk, hcut⟩ := Call11.strict_active_cutoff Q hBack n hLast
  have he : gridTimePrefix t n s = k := by
    have hs' : ((range n).filter Q) = range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, hj⟩ ↦ (hcut j).1 hj, fun hj ↦ ⟨hj.trans_le hk, (hcut j).2 hj⟩⟩
    unfold gridTimePrefix
    rw [show ((range n).filter (fun j ↦ (t j : ℝ) < s)) = range k from hs', Finset.card_range]
  dsimp only
  rw [he]
  have hlo : s ≤ (t k : ℝ) := le_of_not_gt fun h ↦ (Nat.lt_irrefl k) ((hcut k).1 h)
  have hhi : (t k : ℝ) ≤ H := by rw [← hend]; exact_mod_cast ht hk
  refine ⟨hk, fun j _ ↦ hcut j, ⟨hlo, hhi⟩, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [h0]
    linarith only [hs.1, hδ]
  · have hp : k-1 < k := by omega
    have hprev : (t (k-1) : ℝ) < s := (hcut _).2 hp
    have hx := hm _ (hp.trans_le hk)
    rw [show k-1 + 1 = k by omega] at hx
    linarith only [hprev, hx]

theorem gridTimePrefix_min (t : ℕ → ℝ≥0) (n : ℕ) {H s ρ δ : ℝ}
    (hs : s ∈ Icc 0 H) (hρ : ρ ∈ Icc 0 H) (hδ : 0 ≤ δ)
    (ht : Monotone t) (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = H)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    gridTimePrefix t n (min s ρ) = min (gridTimePrefix t n s) (gridTimePrefix t n ρ) := by
  have hs' := gridTimePrefix_spec hs hδ ht h0 hend hm
  have hρ' := gridTimePrefix_spec hρ hδ ht h0 hend hm
  have hC := gridTimePrefix_spec ⟨le_min hs.1 hρ.1, min_le_left s ρ |>.trans hs.2⟩ hδ ht h0 hend hm
  dsimp only at hs' hρ' hC
  have hcut (j : ℕ) (hj : j ≤ n) :
      j < gridTimePrefix t n (min s ρ) ↔ j < min (gridTimePrefix t n s) (gridTimePrefix t n ρ) := by
    simp only [← hC.2.1 j hj, lt_min_iff, hs'.2.1 j hj, hρ'.2.1 j hj]
  have h1 := hcut _ hC.1
  have h2 := hcut (min (gridTimePrefix t n s) (gridTimePrefix t n ρ)) ((min_le_left _
    _).trans hs'.1)
  omega

/-- On a continuous path, snapping each desired sample time to the right
end of its grid cell and applying the exact left increments gives the
continuous stopped corrected-driver values. -/
theorem corrected_grid_endpoint_tendsto {A : Type*} {l : Filter A}
    {x B : ℝ → ℝ} {H s ρ : ℝ} (hs : s ∈ Icc 0 H) (hρ : ρ ∈ Icc 0 H)
    (hx : ContinuousOn x (Icc 0 H)) (hB : ContinuousOn B (Icc 0 H))
    (u : ℝ) {n : A → ℕ} {t : A → ℕ → ℝ≥0} {δ : A → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = H) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    Tendsto (fun a ↦ B (t a (gridTimePrefix (t a) (n a) s)) +
      u * (∑ j ∈ range (min (gridTimePrefix (t a) (n a) s) (gridTimePrefix (t a) (n a) ρ)),
        (x (t a j)) ^ 3 * ((t a (j + 1) : ℝ) - t a j))) l
      (𝓝 (B s + u * ∫ v in 0..min s ρ, (x v) ^ 3)) := by
  let k (a : A) := gridTimePrefix (t a) (n a) s
  let aCut (a : A) := gridTimePrefix (t a) (n a) (min s ρ)
  let p (a : A) (j : ℕ) : ℝ := t a j
  have hv : min s ρ ∈ Icc 0 H := ⟨le_min hs.1 hρ.1, (min_le_left s ρ).trans hs.2⟩
  have hks (a : A) := gridTimePrefix_spec hs (hδ a) (ht a) (h0 a) (hend a) (hm a)
  have hkc (a : A) := gridTimePrefix_spec hv (hδ a) (ht a) (h0 a) (hend a) (hm a)
  have hTs : Tendsto (fun a ↦ p a (k a)) l (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun a ↦ s + δ a) tendsto_const_nhds ?_
      (fun a ↦ (hks a).2.2.1.1) (fun a ↦ by linarith only [(hks a).2.2.2])
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hlim
  have hBs : Tendsto (fun a ↦ B (p a (k a))) l (𝓝 (B s)) :=
    (hB s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hTs, Eventually.of_forall (fun a ↦ ⟨hs.1.trans (hks a).2.2.1.1, (hks a).2.2.1.2⟩)⟩)
  have hP (a : A) : Monotone (p a) := fun _ _ h ↦ by exact_mod_cast ht a h
  have hR := stopped_left_integral_tendsto hv (hx.pow 3) (continuousOn_const (c := (1 : ℝ)))
    p aCut δ hP h0 (fun a ↦ (hkc a).2.2.1) (fun a j hj ↦ hm a j (hj.trans_le (hkc a).1))
    (fun a ↦ (hkc a).2.2.2) hlim
  have hmin (a : A) : aCut a = min (k a) (gridTimePrefix (t a) (n a) ρ) :=
    gridTimePrefix_min (t a) (n a) hs hρ (hδ a) (ht a) (h0 a) (hend a) (hm a)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, Pi.pow_apply, hmin, p, k] using
    hBs.add ((tendsto_const_nhds (x := u)).mul hR)

end
end C173

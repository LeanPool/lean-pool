/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Enclosing

/-! Compactness of the pass-test walks in the smaller cylinder (pl:4153–4154). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A padded cut portion of a pass-test walk has bounded cost by comparison with the cut
minimum. All visits in the test window lie in that portion. -/
theorem resample_pass_controlled (μ : PtNorm 1) (t : ℝ) {L ρ T₀ : ℕ} (hL : 2 ≤ L)
    (hρ : 1 ≤ ρ) (i h a b : ℤ) (f g : ℤ → EReal) (ω : Config 1)
    {D₀ B Cc Cw Creg : ℝ} (hB : (T₀ : ℝ) + 4 ≤ B) (hBD : D₀ ≤ B)
    (hCreg : Cw ≤ Creg)
    (ha : a ≤ gridCut ρ i - (T₀ + 3) * ρ) (hb : gridCut ρ i + (T₀ + 3) * ρ ≤ b)
    (hQ : 0 < scaleR μ (ρ * L) t) (hW : 1 ≤ scaleW μ (ρ * L) t)
    {y w : ℤ} (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsPassTestWalk μ t L a b f g 1 D₀ T₀ ρ (cutSite L i h) ω π)
    (hc :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ a b y w : ℤ, InSq (cutSite L a y) → InSq (cutSite L b w) →
        1 / B ≤ ((b - a) * L : ℝ) / r →
        ∃ s : ℝ, cutReduced μ t L ω a b y w = (s : EReal) ∧ |s| ≤ Cc * scaleR μ r t)
    (hw :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ a b : ℤ, ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (Cc + 1) * scaleR μ r t →
        (∀ m n, m ≤ n → n ≤ π.length → |segmentReduced μ t ω π m n| ≤ Cw * scaleR μ r t) ∧
        ∀ m n, m ≤ π.length → n ≤ π.length → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert n) - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert n) - scaledY μ t o r (π.getVert m)| ≤
              Cw * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ)) :
    let κ := gridCut ρ i
    let z := cutSite L κ (gridHeight μ t L ρ i h)
    let T := T₀ + 2
    let r : ℝ := ρ * L
    WalkControlled μ t ω ((κ - T * ρ) * L) ((κ + T * ρ) * L) z
      ((D₀ + 2) * scaleW μ r t) (Creg * scaleR μ r t) π ∧
    ∀ k k' : ℤ, κ - T * ρ ≤ k → k ≤ κ + T * ρ →
      κ - T * ρ ≤ k' → k' ≤ κ + T * ρ → |k - k'| ≤ ρ →
      |lineOffset t 0 (cutSite L k (walkCutHeight L k π) - cutSite L k' (walkCutHeight L k' π))| ≤
        Creg * ((|((k - k' : ℤ) : ℝ)| + 1) / ρ) ^ (1 / 20 : ℝ) * scaleW μ r t := by
  dsimp only at hc hw ⊢
  let κ := gridCut ρ i
  let o := cutSite L i h
  let z := cutSite L κ (gridHeight μ t L ρ i h)
  let r : ℝ := ρ * L
  let T : ℤ := ((T₀ + 2 : ℕ) : ℤ)
  let l : ℤ := κ - (T + 1) * ρ
  let u : ℤ := κ + (T + 1) * ρ
  let lo : ℤ := (κ - T * ρ) * L
  let hi : ℤ := (κ + T * ρ) * L
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hr : 0 < r := mul_pos hρ' hL₀
  have hWp : 0 < scaleW μ r t := zero_lt_one.trans_le hW
  have hBb : 1 ≤ B := by linarith only [hB, (Nat.cast_nonneg T₀ : (0 : ℝ) ≤ T₀)]
  have hT : (0 : ℤ) ≤ T * ρ := by dsimp [T]; positivity
  have hl : l * L < lo := by
    have hh : l < κ - T * ρ := by change κ - (T + 1) * ρ < _; rw [add_mul, one_mul]; omega
    exact mul_lt_mul_of_pos_right hh (by exact_mod_cast (show 0 < L by omega))
  have hu : hi < u * L := by
    have hh : κ + T * ρ < u := by change _ < κ + (T + 1) * ρ; rw [add_mul, one_mul]; omega
    exact mul_lt_mul_of_pos_right hh (by exact_mod_cast (show 0 < L by omega))
  have hlu : l < u := by change κ - (T + 1) * ρ < κ + (T + 1) * ρ; rw [add_mul, one_mul]; omega
  have h3 : (2 : ℤ) + 1 = 3 := by decide
  have hla : a ≤ l := by simpa only [l, T, κ, Nat.cast_add, Nat.cast_ofNat, h3, add_assoc] using ha
  have hub : u ≤ b := by simpa only [u, T, κ, Nat.cast_add, Nat.cast_ofNat, h3, add_assoc] using hb
  obtain ⟨hlay, ht, hbot, hprice, hoff⟩ := hπ
  obtain ⟨p, q, s, hsplit, hp, hq, hs⟩ := compact_two_cut_split hL₁ hla hlu.le hub π hlay
  have hsup (j : ℤ) (h₁ : l ≤ j) (h₂ : j ≤ u) : cutSite L j (walkCutHeight L j π) ∈ π.support := by
    obtain ⟨m, _, hm, _, _⟩ := center_walkCutHeight_spec_closed (by omega : 0 < L)
      π hlay (hla.trans h₁) (h₂.trans hub)
    exact hm ▸ π.getVert_mem_support _
  have hwide (v : Vertex 1) (hlo : l * L ≤ v.1) (hhi : v.1 ≤ u * L) :
      |((v.1 - o.1 : ℤ) : ℝ)| ≤ ((T₀ : ℝ) + 4) * r :=
    (resample_abs_time_of_grid_window hρ i h (T + 1) v hlo hhi).trans
      (mul_le_mul_of_nonneg_right (by dsimp [T]; push_cast; linarith) hr.le)
  have hcut (j : ℤ) (hj : l ≤ j) (hj' : j ≤ u) :
      |scaledU o r (cutSite L j (walkCutHeight L j π))| ≤ B ∧
        |scaledY μ t o r (cutSite L j (walkCutHeight L j π))| ≤ B := by
    let v := cutSite L j (walkCutHeight L j π)
    have htime := hwide v (mul_le_mul_of_nonneg_right hj (by positivity))
      (mul_le_mul_of_nonneg_right hj' (by positivity))
    have hwidth := hoff v (hsup j hj hj') htime
    refine ⟨?_, ?_⟩
    · rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact htime.trans (mul_le_mul_of_nonneg_right hB hr.le)
    · rw [scaledY, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
      exact hwidth.trans (mul_le_mul_of_nonneg_right hBD hWp.le)
  have hsep : 1 / B ≤ ((u - l) * L : ℝ) / r := by
    have hsep' : (1 : ℝ) ≤ ((u - l) * L : ℝ) / r := by
      apply (le_div_iff₀ hr).mpr
      rw [one_mul]
      have hη : (ρ : ℤ) ≤ u - l := by
        dsimp [u, l]
        rw [add_mul, one_mul]
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hη) hL₀.le
    exact (div_le_one_of_le₀ hBb (by linarith only [hBb])).trans hsep'
  obtain ⟨Q, hQeq, hQabs⟩ := hc l u _ _ (hcut l le_rfl hlu.le) (hcut u hlu.le le_rfl) hsep
  have hab : a < b := hla.trans_lt (hlu.trans_le hub)
  have hsome := compact_cutReduced_eq_real hL hab μ t ω y w
  have hfix := encounter_reducedCost_le_cutReduced_add μ t L a b f g ω π _ ⟨ht, hbot⟩ hprice
  rw [hsome, ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul] at hfix
  have hcost' : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Q + scaleR μ r t :=
    compact_cut_portion_upper hla hlu.le hub p q s hp hs hsome hQeq
      ((congrArg (reducedCost μ t (deriv (slopeCost μ) t) ω) hsplit) ▸ hfix)
  have hcost : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ (Cc + 1) * scaleR μ r t := by
    rw [add_one_mul]
    exact hcost'.trans (add_le_add_left ((le_abs_self Q).trans hQabs) _)
  have H := hw l u q hq (hcut l le_rfl hlu.le) (hcut u hlu.le le_rfl) hcost
  have hindex (m : ℕ) (hm : m ≤ π.length) (hlo : lo ≤ (π.getVert m).1) (hhi : (π.getVert m).1 ≤ hi)
  :
      p.length ≤ m ∧ m ≤ p.length + q.length := by
    have hlen := congrArg Walk.length hsplit
    have hv := congrArg (fun w => w.getVert m) hsplit
    exact whole_index_in_middle hL₁ p q s hp hs m (hlen ▸ hm)
      (Or.inr (hv ▸ hl.trans_le hlo)) (Or.inr (hv ▸ hhi.trans_lt hu))
  have hv (m : ℕ) (hm : p.length ≤ m) (hm' : m ≤ p.length + q.length) :
      π.getVert m = q.getVert (m - p.length) :=
    (congrArg (fun w => w.getVert m) hsplit).trans (whole_getVert_middle p q s hm hm')
  refine ⟨resample_walkControlled_of_indexed μ t ω lo hi z _ _ π ?_ ?_, ?_⟩
  · intro v hvs hvl hvr
    have ht := hwide v (hl.le.trans hvl) (hvr.trans hu.le)
    have hWv := hoff _ hvs ht
    have hshift := abs_lineOffset_sub_gridHeight_le μ t L ρ hρ i h hW
    refine (encounter_abs_lineOffset_le t hWv hshift).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hWp.le
  · intro m n hmn hn hml hmr hnl hnr
    have hj := hindex m (hmn.trans hn) hml hmr
    have hj' := hindex n hn hnl hnr
    have he := (congrArg (fun w => segmentReduced μ t ω w m n) hsplit).trans
      (whole_segmentReduced_middle μ t ω p q s hj.1 hmn hj'.2)
    rw [he]
    exact (H.1 _ _ (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right hCreg hQ.le)
  · intro k k' hk hk' hk₁ hk₂ hkk
    change κ - T * ρ ≤ k at hk
    change k ≤ κ + T * ρ at hk'
    change κ - T * ρ ≤ k' at hk₁
    change k' ≤ κ + T * ρ at hk₂
    have hlk : l ≤ κ - T * ρ := by change κ - (T + 1) * ρ ≤ _; rw [add_mul, one_mul]; omega
    have hku : κ + T * ρ ≤ u := by change _ ≤ κ + (T + 1) * ρ; rw [add_mul, one_mul]; omega
    have hkL : l ≤ k := hlk.trans hk
    have hkU : k ≤ u := hk'.trans hku
    have hkL' : l ≤ k' := hlk.trans hk₁
    have hkU' : k' ≤ u := hk₂.trans hku
    obtain ⟨m, hm, hmv, _, _⟩ := center_walkCutHeight_spec_closed (by omega : 0 < L)
      π hlay (hla.trans hkL) (hkU.trans hub)
    obtain ⟨n, hn, hnv, _, _⟩ := center_walkCutHeight_spec_closed (by omega : 0 < L)
      π hlay (hla.trans hkL') (hkU'.trans hub)
    have hmi := hindex m hm (hmv.symm ▸ mul_le_mul_of_nonneg_right hk (by positivity))
      (hmv.symm ▸ mul_le_mul_of_nonneg_right hk' (by positivity))
    have hni := hindex n hn (hnv.symm ▸ mul_le_mul_of_nonneg_right hk₁ (by positivity))
      (hnv.symm ▸ mul_le_mul_of_nonneg_right hk₂ (by positivity))
    have hm' := hmv.symm.trans (hv m hmi.1 hmi.2)
    have hn' := hnv.symm.trans (hv n hni.1 hni.2)
    let v : ℝ := |((k - k' : ℤ) : ℝ)| / ρ
    have hv₁ : v ≤ 1 := (div_le_one hρ').mpr (by exact_mod_cast hkk)
    have htime :
        |scaledU o r (q.getVert (m - p.length)) - scaledU o r (q.getVert (n - p.length))| ≤ v := by
      rw [← hm', ← hn']
      simp only [scaledU, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have he : (((k : ℝ) * L - (o.1 : ℝ)) / r - ((k' : ℝ) * L - (o.1 : ℝ)) / r) =
          ((k : ℝ) - k') / ρ := by
        dsimp only [r]
        field_simp
        ring
      rw [he, abs_div, abs_of_pos hρ']
      simp only [v, Int.cast_sub, le_refl]
    have hmotion := H.2 (n - p.length) (m - p.length) (by omega) (by omega) v hv₁ htime
    rw [← hm', ← hn', scaledY, scaledY, ← sub_div, abs_div, abs_of_pos hWp,
      div_le_iff₀ hWp] at hmotion
    rw [encounter_lineOffset_sub t (cutSite L k (walkCutHeight L k π))
      (cutSite L k' (walkCutHeight L k' π)) o, add_sub_cancel_right] at hmotion
    rw [show v + (L : ℝ) / r = (|((k - k' : ℤ) : ℝ)| + 1) / ρ by
      dsimp only [v, r]; field_simp] at hmotion
    exact hmotion.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCreg (by positivity)) hWp.le)

end FPPCurvature

/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.EdgeFiber
public import LeanPool.IrregularRegular.EndpointMeasure
public import LeanPool.IrregularRegular.Supply
public import LeanPool.IrregularRegular.Lattice
import Mathlib.Tactic

/-! Lemma 3.4: the uniform signed edge-atom lower bound. -/

public section
open Finset MeasureTheory
open scoped ENNReal Sym2
namespace IrregularRegular

private theorem erased_eq_hits {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (z : V → ℝ) :
    ((thresholdGraph G z).neighborFinset u).erase v =
      blockHits ((G.neighborFinset u).erase v) {r | 1 ≤ z u + r} z := by
  classical
  ext i
  simp only [mem_erase, SimpleGraph.mem_neighborFinset, blockHits, mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

private theorem unit_interval_mass {l r : ℝ} (h : Set.Icc l r ⊆ Set.Icc 0 1) :
    uniformUnit (Set.Icc l r) = ENNReal.ofReal (r - l) := by
  rw [uniformUnit, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr h,
    Real.volume_Icc]

private theorem ordered_candidate_bound : ∃ γ : ℝ, 0 < γ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d a b : ℕ), 2 ≤ d → G.IsRegularOfDegree d → a ≤ b → b < d →
      (a + b = d - 2 ∨ a + b = d - 1) → ∀ u v : V, G.Adj u v → ∀ p : Bool,
      γ / (d : ℝ) ^ 4 ≤ (labelMeasure V).real (candidateEvent G u v a b p) := by
  obtain ⟨γ, hγ, hfiber⟩ := orderedFiber_bound
  refine ⟨γ / 256, by positivity, ?_⟩
  intro V _ _ G _ d a b hd hG hab hb hsum u v huv p
  classical
  let s := d - 1
  let S := (G.neighborFinset u).erase v
  let T := (G.neighborFinset v).erase u
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hs0 : (0 : ℝ) < s := by positivity
  have hS : S.card = s := by
    dsimp [S, s]; rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hG.degree_eq]
  have hT : T.card = s := by
    dsimp [T, s]; rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      G.card_neighborFinset_eq_degree, hG.degree_eq]
  have huv' := huv.ne
  have hbs : b ≤ s := by dsimp [s]; omega
  have hss : a + b = s - 1 ∨ a + b = s := by dsimp [s]; omega
  obtain ⟨A, B, hR⟩ := threshold_rectangle s a b hs hab hbs hss p
  let I := Set.Icc (((a : ℝ) + A - 1 / 32) / s) (((a : ℝ) + A + 1 / 32) / s)
  let J := Set.Icc (((b : ℝ) + B - 1 / 32) / s) (((b : ℝ) + B + 1 / 32) / s)
  let R := I ×ˢ J
  have hgeom (w : ℝ × ℝ) (hw : w ∈ R) :
      (3 / 16 : ℝ) / s ≤ w.1 ∧ (3 / 16 : ℝ) / s ≤ w.2 - w.1 ∧ (3 / 16 : ℝ) / s ≤ 1 - w.2 ∧
      |(s : ℝ) * w.1 - a|+|(s : ℝ) * w.2 - b| ≤ 2 ∧
      (if p then 1 < w.1 + w.2 else w.1 + w.2 < 1) := by
    obtain ⟨hI, hJ⟩ := hw
    obtain ⟨hx₁, hx₂⟩ := hI
    obtain ⟨hy₁, hy₂⟩ := hJ
    have hx₁' := (div_le_iff₀ hs0).mp hx₁
    have hx₂' := (le_div_iff₀ hs0).mp hx₂
    have hy₁' := (div_le_iff₀ hs0).mp hy₁
    have hy₂' := (le_div_iff₀ hs0).mp hy₂
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hR ((s : ℝ) * w.1 - a) ((s : ℝ) * w.2 - b)
      (abs_le.mpr ⟨by nlinarith only [hx₁'], by nlinarith only [hx₂']⟩)
      (abs_le.mpr ⟨by nlinarith only [hy₁'], by nlinarith only [hy₂']⟩)
    refine ⟨(div_le_iff₀ hs0).mpr (by nlinarith only [h₁]),
      (div_le_iff₀ hs0).mpr (by nlinarith only [h₃]),
      (div_le_iff₀ hs0).mpr (by nlinarith only [h₂]), h₄, ?_⟩
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte] at h₅ ⊢
      apply lt_of_mul_lt_mul_right _ hs0.le
      nlinarith only [h₅]
    · simp only [↓reduceIte] at h₅ ⊢
      apply lt_of_mul_lt_mul_right _ hs0.le
      nlinarith only [h₅]
  have hδ : 0 < (3 / 16 : ℝ) / s := by positivity
  have hI0 : ((a : ℝ) + A) / s ∈ I := ⟨div_le_div_of_nonneg_right (by linarith) hs0.le,
    div_le_div_of_nonneg_right (by linarith) hs0.le⟩
  have hJ0 : ((b : ℝ) + B) / s ∈ J := ⟨div_le_div_of_nonneg_right (by linarith) hs0.le,
    div_le_div_of_nonneg_right (by linarith) hs0.le⟩
  have hIs : I ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨h₁, h₂, h₃, _, _⟩ := hgeom (x, _) ⟨hx, hJ0⟩
    exact ⟨by linarith only [h₁, hδ], by linarith only [h₂, h₃, hδ]⟩
  have hJs : J ⊆ Set.Icc 0 1 := by
    intro y hy
    obtain ⟨h₁, h₂, h₃, _, _⟩ := hgeom (_, y) ⟨hI0, hy⟩
    exact ⟨by linarith only [h₁, h₂, hδ], by linarith only [h₃, hδ]⟩
  have hIR : uniformUnit I = ENNReal.ofReal (1 / (16 * (s : ℝ))) := by
    rw [unit_interval_mass hIs]; congr 1; ring
  have hJR : uniformUnit J = ENNReal.ofReal (1 / (16 * (s : ℝ))) := by
    rw [unit_interval_mass hJs]; congr 1; ring
  let M := uniformUnit.prod uniformUnit
  let E := candidateEvent G u v a b p
  let F := fillEndpoints u v ⁻¹' E
  have hFm : MeasurableSet F := (measurableSet_candidateEvent G u v a b p).preimage
    (measurable_fillEndpoints u v)
  have hEF : labelMeasure V E = (M.prod (labelMeasure V)) F := by
    rw [← Measure.map_apply (measurable_fillEndpoints u v) (measurableSet_candidateEvent G u v a b
      p), fillEndpoints_map huv']
  let L := ENNReal.ofReal (γ / ((s + 1 : ℕ) : ℝ) ^ 2)
  have hD (w : ℝ × ℝ) (hw : w ∈ R) : L ≤ labelMeasure V (Prod.mk w ⁻¹' F) := by
    obtain ⟨hx, hxy, hy, herr, hp⟩ := hgeom w hw
    refine (hfiber S T s a b hS hT hs hab hbs hss w.1 w.2 hx hxy hy herr).trans (measure_mono ?_)
    intro z hz
    let z' := fillEndpoints u v (w, z)
    have hu : z' u = w.1 := by simp [z', fillEndpoints]
    have hv : z' v = w.2 := by simp [z', fillEndpoints, huv'.symm]
    have hzS : blockHits S {r | 1 ≤ w.1 + r} z' = blockHits S {r | 1 ≤ w.1 + r} z := by
      ext i
      simp only [blockHits, mem_filter]
      refine and_congr_right fun hi => ?_
      have hi' := mem_erase.mp hi
      have hiu : i ≠ u := (G.mem_neighborFinset _ i |>.mp hi'.2).ne.symm
      simp only [z', fillEndpoints, ite_eq_right hiu, ite_eq_right hi'.1]
    have hzT : blockHits T {r | 1 ≤ w.2 + r} z' = blockHits T {r | 1 ≤ w.2 + r} z := by
      ext i
      simp only [blockHits, mem_filter]
      refine and_congr_right fun hi => ?_
      have hi' := mem_erase.mp hi
      have hiv : i ≠ v := (G.mem_neighborFinset _ i |>.mp hi'.2).ne.symm
      simp only [z', fillEndpoints, ite_eq_right hiv, ite_eq_right hi'.1]
    change IsCandidate G (thresholdGraph G z') u v a b p
    refine ⟨huv, ?_, Or.inl ⟨?_, ?_⟩⟩
    · change (G.Adj u v ∧ 1 ≤ z' u + z' v) ↔ p = true
      rw [hu, hv]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact iff_false_intro (fun hh => (not_le_of_gt hp) hh.2)
      · simp only [↓reduceIte] at hp
        exact iff_of_true ⟨huv, hp.le⟩ rfl
    · rw [erased_eq_hits, hu, hzS]; exact hz.1
    · rw [erased_eq_hits, hv, hzT]; exact hz.2
  have hEn : L * M R ≤ labelMeasure V E := by
    have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    rw [hEF, Measure.prod_apply hFm, ← lintegral_indicator_const hRm]
    apply lintegral_mono
    intro w
    by_cases hw : w ∈ R
    · simpa only [Set.indicator_of_mem hw] using hD w hw
    · simp only [Set.indicator_of_notMem hw, zero_le]
  have hEn' := ENNReal.toReal_mono (measure_ne_top _ _) hEn
  rw [ENNReal.toReal_mul, Measure.prod_prod, ENNReal.toReal_mul, hIR, hJR] at hEn'
  simp only [L, ENNReal.toReal_ofReal (by positivity : 0 ≤ γ / ((s + 1 : ℕ) : ℝ) ^ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (16 * (s : ℝ)))] at hEn'
  have hsd : s + 1 = d := by dsimp [s]; omega
  rw [hsd] at hEn'
  have hd0 : (0 : ℝ) < d := by positivity
  have hsq : (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hs0.le (by exact_mod_cast (show s ≤ d by
    dsimp [s]; omega)) 2
  refine le_trans ?_ hEn'
  have heq : γ / (d : ℝ) ^ 2 * (1 / (16 * (s : ℝ)) * (1 / (16 * (s : ℝ)))) =
      γ / (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) := by ring
  rw [heq, div_div]
  apply div_le_div_of_nonneg_left hγ.le (by positivity)
  calc
    _ ≤ 256 * (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

private theorem candidateEvent_swap_type {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (a b : ℕ) (p : Bool) :
    candidateEvent G u v a b p = candidateEvent G u v b a p := by
  ext z
  simp only [candidateEvent, Set.mem_ofPred_eq, IsCandidate, or_comm]

/-- For every edge and either sign, the candidate mass is at least `γ/d^4`. -/
theorem edge_atom_bound : ∃ γ : ℝ, 0 < γ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 2 ≤ d → G.IsRegularOfDegree d →
      ∀ a b : ℕ, AllowedType d a b → ∀ p : Bool, ∀ e ∈ G.edgeFinset,
      γ / (d : ℝ) ^ 4 ≤ (labelMeasure V).real (edgeCandidateEvent G a b p e) := by
  obtain ⟨γ, hγ, h⟩ := ordered_candidate_bound
  refine ⟨γ, hγ, ?_⟩
  intro V _ _ G _ d hd hG a b hab p e he
  let u := (endpoints e).1
  let v := (endpoints e).2
  have hE : s(u, v) = e := endpoints_mk e
  have huv : G.Adj u v := by
    rw [← hE] at he
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
  have ha := hab.1
  have hb := hab.2.1
  have hs := hab.2.2
  change γ / (d : ℝ) ^ 4 ≤ (labelMeasure V).real (candidateEvent G u v a b p)
  rcases le_total a b with h₁ | h₂
  · exact h G d a b hd hG h₁ hb hs u v huv p
  · rw [candidateEvent_swap_type]
    exact h G d b a hd hG h₂ ha (by simpa only [Nat.add_comm b a] using hs) u v huv p

end IrregularRegular

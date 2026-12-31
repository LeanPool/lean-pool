/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowRate.Cuts
public import LeanPool.FPPFluctuations.Lattice.PowRate.Events
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime

/-! A finite deterministic cover from first-exit cut records. -/

public section

open Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private noncomputable def powRateSlotEdges {S : Finset (Vertex 1)} (s r : ℝ)
    (a : Option (S × S)) : Finset (Edge 1) :=
  match a with
  | none => ∅
  | some (u, v) => powRateChordEdges u v (s + 1) r

private noncomputable def powRateRecordEdges {S : Finset (Vertex 1)} {q : ℕ} (s r : ℝ)
    (a : S × (Fin q → Option (S × S))) : Finset (Edge 1) :=
  (powRateChordEdges a.1 a.1 s s) ∪
    Finset.univ.biUnion (fun i => powRateSlotEdges s r (a.2 i))

private noncomputable def powRateFamily (S : Finset (Vertex 1)) (q : ℕ) (s r : ℝ) :
    Finset (Finset (Edge 1)) :=
  Finset.univ.image (powRateRecordEdges (S := S) (q := q) s r)

private theorem powRateFamily_mem_of_cuts {S : Finset (Vertex 1)} {q : ℕ} {s r : ℝ}
    {a : Vertex 1} (ha : a ∈ S) {cuts : List (Vertex 1 × Vertex 1)}
    (hcuts : ∀ uv ∈ cuts, uv.1 ∈ S ∧ uv.2 ∈ S) (hlen : cuts.length ≤ q)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (hγ : corWalkIn (↑(powRateChordEdges a a s s) ∪
      ⋃ uv ∈ cuts, ↑(powRateChordEdges uv.1 uv.2 (s + 1) r)) γ) :
    ∃ A ∈ powRateFamily S q s r, corWalkIn (↑A) γ := by
  classical
  let f (i : Fin q) : Option (S × S) :=
    if hi : (i : ℕ) < cuts.length then
      let uv := cuts[i.val]
      let hm := hcuts uv (List.getElem_mem hi)
      some (⟨uv.1, hm.1⟩, ⟨uv.2, hm.2⟩)
    else none
  let a' : S × (Fin q → Option (S × S)) := (⟨a, ha⟩, f)
  refine ⟨powRateRecordEdges s r a', Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩, ?_⟩
  apply hγ.mono
  intro e he
  change e ∈ powRateRecordEdges s r a'
  apply Finset.mem_union.mpr
  rcases he with he | he
  · exact Or.inl he
  · obtain ⟨uv, huv, he⟩ := mem_iUnion₂.mp he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huv
    refine Or.inr (Finset.mem_biUnion.mpr ⟨⟨j, hj.trans_le hlen⟩, Finset.mem_univ _, ?_⟩)
    simpa only [a', f, dite_eq_left hj, powRateSlotEdges, Finset.mem_coe] using he

private theorem powRateFamily_edge_card {S : Finset (Vertex 1)} {q : ℕ} {s r : ℝ}
    (hs : 2 ≤ s) (hr : 1 ≤ r) (hrs : r ≤ s) {A : Finset (Edge 1)}
    (hA : A ∈ powRateFamily S q s r) :
    (A.card : ℝ) ≤ 300 * s ^ 2 + q * (400 * s * r) := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
  have ha := corCoverTube_card_le 0 (a.1.val.1 : ℝ) (a.1.val.2 0 : ℝ)
    (a.1.val.1 : ℝ) (a.1.val.2 0 : ℝ) (d := s) (r := s) (by linarith) (by linarith)
  have ha' : ((powRateChordEdges a.1 a.1 s s).card : ℝ) ≤ 300 * s ^ 2 := by
    refine ha.trans_eq ?_
    ring
  have hslot (i : Fin q) : ((powRateSlotEdges s r (a.2 i)).card : ℝ) ≤ 400 * s * r := by
    cases a.2 i with
    | none => simp only [powRateSlotEdges, Finset.card_empty, Nat.cast_zero]; positivity
    | some uv =>
      rw [powRateSlotEdges]
      have ht := corCoverTube_card_le 0 (uv.1.val.1 : ℝ) (uv.1.val.2 0 : ℝ)
        (uv.2.val.1 : ℝ) (uv.2.val.2 0 : ℝ) (d := s + 1) (r := r) (by positivity) hr
      refine ht.trans ?_
      calc
        100 * (s + 1 + 2 * r) * r ≤ (400 * s) * r :=
          mul_le_mul_of_nonneg_right (by linarith only [hs, hrs]) (by linarith)
        _ = _ := rfl
  change (((powRateChordEdges a.1 a.1 s s) ∪
    Finset.univ.biUnion (fun i => powRateSlotEdges s r (a.2 i))).card : ℝ) ≤ _
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  push_cast
  refine add_le_add ha' ?_
  calc
    _ ≤ ∑ i : Fin q, ((powRateSlotEdges s r (a.2 i)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, 400 * s * r := Finset.sum_le_sum fun i _ => hslot i
    _ = _ := by simp

private theorem powRateFamily_card {S : Finset (Vertex 1)} {q : ℕ} {s r : ℝ} :
    ((powRateFamily S q s r).card : ℝ) ≤
      ((S.card : ℝ) ^ 2 + 1) ^ (q + 1) := by
  have hh : (powRateFamily S q s r).card ≤ S.card * (S.card ^ 2 + 1) ^ q := by
    simpa only [powRateFamily, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_option, Fintype.card_coe, Fintype.card_fin, pow_two] using
      (Finset.card_image_le (s := (Finset.univ : Finset (S × (Fin q → Option (S × S)))))
        (f := powRateRecordEdges s r))
  have hbase : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 + 1 := by
    nlinarith only [sq_nonneg ((S.card : ℝ) - 1 / 2)]
  calc
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) ^ 2 + 1) ^ q := by exact_mod_cast hh
    _ ≤ ((S.card : ℝ) ^ 2 + 1) * ((S.card : ℝ) ^ 2 + 1) ^ q :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem powRateFamily_box_bounds {C s : ℝ} (hC : 0 < C) (hs : 2 ≤ s)
    (hl : 1 ≤ Real.log s) {r : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    let S := stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊
    let q := ⌈C * s ^ (4 : ℕ)⌉₊
    let B := (C + 2) * (Real.log (1 + (2 * C + 3) ^ (4 : ℕ)) + 20)
    ((powRateFamily S q s r).card : ℝ) ≤ Real.exp (B * (s ^ (4 : ℕ)) * Real.log s) ∧
      ∀ A ∈ powRateFamily S q s r,
        (A.card : ℝ) ≤ (300 + 400 * (C + 1)) * s ^ (5 : ℕ) * r := by
  let S := stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊
  let q := ⌈C * s ^ (4 : ℕ)⌉₊
  let D := 2 * C + 3
  let B := (C + 2) * (Real.log (1 + D ^ (4 : ℕ)) + 20)
  change ((powRateFamily S q s r).card : ℝ) ≤ Real.exp (B * s ^ (4 : ℕ) * Real.log s) ∧ _
  have hs₀ : 0 < s := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hsq : 1 ≤ s ^ (4 : ℕ) := one_le_pow₀ hs₁
  have hqraw : (q : ℝ) < C * s ^ (4 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq : (q : ℝ) ≤ (C + 1) * s ^ (4 : ℕ) := by
    rw [add_mul, one_mul]
    linarith
  have hq' : (q : ℝ) + 1 ≤ (C + 2) * s ^ (4 : ℕ) := by
    rw [add_mul]
    linarith only [hqraw, hsq]
  have hcard : (S.card : ℝ) ≤ (2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast stripCompare_card_box_le 0 ⌈C * s ^ (5 : ℕ)⌉₊
  have hside : 2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 ≤ D * s ^ (5 : ℕ) := by
    have hc := (Nat.ceil_lt_add_one (show 0 ≤ C * s ^ (5 : ℕ) by positivity)).le
    have hp : 1 ≤ s ^ (5 : ℕ) := one_le_pow₀ hs₁
    dsimp [D]
    rw [add_mul, mul_assoc]
    linarith only [hc, hp]
  constructor
  · have hbase : (S.card : ℝ) ^ 2 + 1 ≤ (1 + D ^ (4 : ℕ)) * s ^ (20 : ℕ) := by
      have hh := pow_le_pow_left₀ (by positivity)
        (hcard.trans (pow_le_pow_left₀ (by positivity) hside 2)) 2
      have he : ((D * s ^ (5 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) = D ^ (4 : ℕ) * s ^ (20 : ℕ) := by ring
      rw [he] at hh
      rw [add_mul, one_mul]
      linarith only [hh, (one_le_pow₀ hs₁ : 1 ≤ s ^ (20 : ℕ))]
    have hlog := Real.log_le_log (show 0 < (S.card : ℝ) ^ 2 + 1 by positivity) hbase
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hD : 0 ≤ D := by dsimp [D]; linarith
    have hd : 0 ≤ Real.log (1 + D ^ (4 : ℕ)) := by
      exact Real.log_nonneg (by linarith only [pow_nonneg hD 4])
    have hlog' : Real.log ((S.card : ℝ) ^ 2 + 1) ≤
        (Real.log (1 + D ^ (4 : ℕ)) + 20) * Real.log s := by
      push_cast at hlog
      rw [add_mul]
      linarith only [hlog, le_mul_of_one_le_right hd hl]
    refine powRateFamily_card.trans ?_
    rw [← Real.exp_log (pow_pos (by positivity : 0 < (S.card : ℝ) ^ 2 + 1) _),
      Real.exp_le_exp, Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul hq' hlog' (Real.log_nonneg (by linarith only [sq_nonneg (S.card : ℝ)]))
      (by positivity)).trans_eq (by dsimp only [B]; ring)
  · intro A hA
    have hball : s ^ (2 : ℕ) ≤ s ^ (5 : ℕ) * r :=
      (pow_le_pow_right₀ hs₁ (by decide : 2 ≤ 5)).trans
        (le_mul_of_one_le_right (by positivity) hr)
    refine (powRateFamily_edge_card hs hr hrs hA).trans ?_
    calc
      _ ≤ 300 * (s ^ (5 : ℕ) * r) + ((C + 1) * s ^ (4 : ℕ)) * (400 * s * r) := by
        gcongr
      _ = _ := by ring

/-- At each scale the deterministic family contains a cover of every regular
short geodesic in the box. The two counts use constants uniform in the endpoint. -/
theorem powRate_exists_cover_family (μ : PtNorm 1) {C M : ℝ} (hC : 0 < C) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧ ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      let n := (s : ℝ) ^ (5 : ℕ)
      let S := stripCompareBox 0 ⌈C * n⌉₊
      let r := (s : ℝ) / Real.log s ^ M
      ∃ family : Finset (Finset (Edge 1)),
        (family.card : ℝ) ≤ Real.exp (D * (n / s) * Real.log s) ∧
        (∀ A ∈ family, (A.card : ℝ) ≤ D * n * r) ∧
        ∀ (ω : Config 1),
          (∀ (u v : Vertex 1) (γ : (latticeGraph 1).Walk u v),
            walkCost ω γ = passageTime ω u v →
            (s : ℝ) ≤ ‖point v - point u‖ → ‖point v - point u‖ ≤ (s : ℝ) + 1 →
            (∀ i : ℕ, i < γ.length → ‖point (γ.getVert i) - point u‖ ≤ s) →
            (∀ x ∈ γ.support, ∀ y ∈ γ.support,
              |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ (s : ℝ) ^ (3 / 4 : ℝ)) →
            ∀ x ∈ γ.support, ∃ d ∈ segment ℝ (point u) (point v), ‖point x - d‖ ≤ r) →
          powRateShape μ S s ω → ∀ (w : Vertex 1) (γ : (latticeGraph 1).Walk 0 w),
          walkCost ω γ = passageTime ω 0 w → (γ.length : ℝ) ≤ C * n →
            ∃ A ∈ family, corWalkIn (↑A) γ := by
  let B := (C + 2) * (Real.log (1 + (2 * C + 3) ^ (4 : ℕ)) + 20)
  let D := max B (300 + 400 * (C + 1))
  have hD : 0 < D := (by positivity : 0 < 300 + 400 * (C + 1)).trans_le (le_max_right _ _)
  have hsmall : Tendsto (fun s : ℝ => Real.log s ^ M / s) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop M (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and
      (hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp he
  refine ⟨D, hD, max 2 s₀, le_max_left _ _, ?_⟩
  intro s hs
  obtain ⟨hl, hsmall'⟩ := hs₀ s ((le_max_right _ _).trans hs)
  have hs₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs₂
  have hs₀' : 0 < (s : ℝ) := by linarith
  let n := (s : ℝ) ^ (5 : ℕ)
  let r := (s : ℝ) / Real.log s ^ M
  let S := stripCompareBox 0 ⌈C * n⌉₊
  let q := ⌈C * (s : ℝ) ^ (4 : ℕ)⌉₊
  have hl₀ : 0 < Real.log s := zero_lt_one.trans_le hl
  have hr : 1 ≤ r :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hl₀ _)).mpr (by
      simpa only [one_mul] using ((div_lt_iff₀ hs₀').mp hsmall').le)
  have hrs : r ≤ s := div_le_self hs₀'.le (Real.one_le_rpow hl hM.le)
  obtain ⟨hcard, hsize⟩ := powRateFamily_box_bounds hC hsR hl hr hrs
  have hscale : n / (s : ℝ) = (s : ℝ) ^ (4 : ℕ) := by dsimp [n]; field_simp
  refine ⟨powRateFamily S q s r, hcard.trans (Real.exp_le_exp.mpr ?_), ?_, ?_⟩
  · rw [hscale]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      hl₀.le
  · intro A hA
    exact (hsize A hA).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith))
  · intro ω htube hfit w γ hγ hlen
    have hS (x : Vertex 1) (hx : x ∈ γ.support) : x ∈ S :=
      stripCompare_mem_box ((norm_point_sub_le_length_of_mem γ hx).trans
        (hlen.trans (Nat.le_ceil _)))
    obtain ⟨a, cuts, ha, hcuts, hlength, hin⟩ :=
      powRate_walk_cuts μ S s r hs₂ (by linarith) ω hfit htube γ hγ hS
    have hlength' : (cuts.length : ℝ) * s ≤ C * n :=
      (by exact_mod_cast hlength : (cuts.length : ℝ) * s ≤ γ.length).trans hlen
    have hq : cuts.length ≤ q := by
      have hh := (le_div_iff₀ hs₀').mpr hlength'
      rw [mul_div_assoc, hscale] at hh
      exact Nat.cast_le.mp (hh.trans (Nat.le_ceil (C * (s : ℝ) ^ (4 : ℕ))))
    exact powRateFamily_mem_of_cuts ha hcuts hq γ hin

end FPPLattice

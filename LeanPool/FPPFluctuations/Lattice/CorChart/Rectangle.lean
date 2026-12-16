/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
public import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Paths in chart rectangles (corridors.tex, lines 311–315 and 558–570). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem cor_single_restricted {k a b : ℤ} {B : Set (Vertex 1)} {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) (hu : corInStrip k a b u) (hv : corInStrip k a b v)
    (hub : u ∈ B) (hvb : v ∈ B)
    (hf : corColumn k u ≠ corColumn k v ∨ a < corColumn k u ∧ corColumn k u < b) :
    corWalkIn (corStripEdges k a b ∩ corInternalEdges B) h.toWalk := by
  intro d hd
  have hd' : d = ⟨(u, v), h⟩ := by
    simpa only [Adj.darts_toWalk, List.mem_singleton] using hd
  subst d
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun x hx => ?_⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv
  · rintro ⟨c, hc, heq⟩
    have hu' := heq u (Sym2.mem_mk_left u v)
    have hv' := heq v (Sym2.mem_mk_right u v)
    rcases hf with hne | hi
    · exact hne (hu'.trans hv'.symm)
    · rcases hc with ha | hb
      · change c = a at ha
        omega
      · change c = b at hb
        omega
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hub
    · exact hvb

private theorem cor_interval_walk {A : Set (Edge 1)} (f : ℤ → Vertex 1) {L U : ℤ}
    (n : ℕ)
    (step : ∀ t : ℤ, L ≤ t → t + 1 ≤ U →
      ∃ γ : (latticeGraph 1).Walk (f t) (f (t + 1)), corWalkIn A γ ∧ γ.length ≤ n)
    {s t : ℤ} (hs : s ∈ Icc L U) (ht : t ∈ Icc L U) :
    ∃ γ : (latticeGraph 1).Walk (f s) (f t),
      corWalkIn A γ ∧ (γ.length : ℤ) ≤ n * |s - t| := by
  have forward (x : ℤ) (hx : L ≤ x) (m : ℕ) (hm : x + m ≤ U) :
      ∃ γ : (latticeGraph 1).Walk (f x) (f (x + m)),
        corWalkIn A γ ∧ γ.length ≤ n * m := by
    induction m with
    | zero =>
      have hx0 : x + ((0 : ℕ) : ℤ) = x := by omega
      rw [hx0, Nat.mul_zero]
      exact ⟨.nil, corWalkIn.nil _ _, le_rfl⟩
    | succ m ih =>
      have heq : x + (↑m + 1) = x + m + 1 := (add_assoc _ _ _).symm
      rw [Nat.cast_succ, heq] at hm ⊢
      obtain ⟨p, hp, hpl⟩ := ih (by omega)
      obtain ⟨q, hq, hql⟩ := step (x + m) (by omega) hm
      refine ⟨p.append q, hp.append hq, ?_⟩
      rw [Walk.length_append, Nat.mul_succ]
      exact add_le_add hpl hql
  have ordered {x y : ℤ} (hL : L ≤ x) (hU : y ≤ U) (hxy : x ≤ y) :
      ∃ γ : (latticeGraph 1).Walk (f x) (f y),
        corWalkIn A γ ∧ (γ.length : ℤ) ≤ n * |x - y| := by
    have hy : x + ((y - x).toNat : ℤ) = y := by omega
    have hyU : x + ((y - x).toNat : ℤ) ≤ U := hy.trans_le hU
    have hex := forward x hL (y - x).toNat hyU
    rw [hy] at hex
    obtain ⟨p, hp, hpl⟩ := hex
    refine ⟨p, hp, ?_⟩
    have hcast : ((y - x).toNat : ℤ) = |x - y| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), Int.toNat_of_nonneg (sub_nonneg.mpr
        hxy)]
    have hb : (p.length : ℤ) ≤ (n * (y - x).toNat : ℕ) := by exact_mod_cast hpl
    simpa only [Nat.cast_mul, hcast] using hb
  by_cases h : s ≤ t
  · exact ordered hs.1 ht.2 h
  · obtain ⟨p, hp, hpl⟩ := ordered ht.1 hs.2 (le_of_not_ge h)
    exact ⟨p.reverse, hp.reverse, by simpa only [Walk.length_reverse, abs_sub_comm s t] using hpl⟩

private theorem cor_chart_single {k a b : ℤ} {B : Set (Vertex 1)} {L U J K : ℤ}
    (hs : Icc L U ⊆ Icc a b)
    (hB : ∀ l ∈ Icc L U, ∀ j ∈ Icc J K, corVtx k l j ∈ B)
    {l l' j j' : ℤ} (hl : l ∈ Icc L U) (hl' : l' ∈ Icc L U)
    (hj : j ∈ Icc J K) (hj' : j' ∈ Icc J K)
    (hf : l ≠ l' ∨ a < l ∧ l < b)
    (h : (latticeGraph 1).Adj (corVtx k l j) (corVtx k l' j')) :
    corWalkIn (corStripEdges k a b ∩ corInternalEdges B) h.toWalk := by
  have hstrip (t : ℤ) (i : ℤ) (ht : t ∈ Icc L U) : corInStrip k a b (corVtx k t i) := by
    simpa only [corInStrip, corColumn_corVtx, mem_Icc] using hs ht
  exact cor_single_restricted h (hstrip l j hl) (hstrip l' j' hl') (hB l hl j hj)
    (hB l' hl' j' hj') (by simpa only [corColumn_corVtx] using hf)

private theorem cor_chart_horizontal (k l l' j : ℤ) (h : |l' - l| = 1) :
    (latticeGraph 1).Adj (corVtx k l j) (corVtx k l' j) := by
  apply cor_adj_iff.mpr
  left
  exact ⟨by simpa only [corVtx_fst, sub_sub_sub_cancel_right] using h, by simp only [corVtx_height]⟩

private theorem cor_chart_vertical (k l j : ℤ) :
    (latticeGraph 1).Adj (corVtx k l j) (corVtx k (l + k) (j + 1)) := by
  apply cor_adj_iff.mpr
  right
  simp only [corVtx_fst, corVtx_height, add_sub_cancel_left, abs_one, and_true]
  ring

private theorem cor_horizontal_walk {k a b : ℤ} {B : Set (Vertex 1)} {L U J K : ℤ}
    (hs : Icc L U ⊆ Icc a b)
    (hB : ∀ l ∈ Icc L U, ∀ j ∈ Icc J K, corVtx k l j ∈ B)
    {s t j : ℤ} (hs' : s ∈ Icc L U) (ht' : t ∈ Icc L U) (hj : j ∈ Icc J K) :
    ∃ γ : (latticeGraph 1).Walk (corVtx k s j) (corVtx k t j),
      corWalkIn (corStripEdges k a b ∩ corInternalEdges B) γ ∧ (γ.length : ℤ) ≤ |s - t| := by
  have hstep (l : ℤ) (hl : L ≤ l) (hu : l + 1 ≤ U) :
      ∃ γ : (latticeGraph 1).Walk (corVtx k l j) (corVtx k (l + 1) j),
        corWalkIn (corStripEdges k a b ∩ corInternalEdges B) γ ∧ γ.length ≤ 1 := by
    have ha := cor_chart_horizontal k l (l + 1) j (by rw [add_sub_cancel_left, abs_one])
    exact ⟨ha.toWalk, cor_chart_single hs hB ⟨hl, by omega⟩ ⟨by omega, hu⟩ hj hj
      (Or.inl (by omega)) ha, le_rfl⟩
  simpa only [Nat.cast_one, one_mul] using
    cor_interval_walk (fun l => corVtx k l j) 1 hstep hs' ht'

private theorem cor_height_walk {k a b : ℤ} {B : Set (Vertex 1)} {L U J K c : ℤ}
    (hs : Icc L U ⊆ Icc a b)
    (hB : ∀ l ∈ Icc L U, ∀ j ∈ Icc J K, corVtx k l j ∈ B)
    (hc : c ∈ Icc L U) (hLU : L < U) (hk : |k| ≤ 1)
    (hface : k = 0 → a < c ∧ c < b)
    {s t : ℤ} (hs' : s ∈ Icc J K) (ht' : t ∈ Icc J K) :
    ∃ γ : (latticeGraph 1).Walk (corVtx k c s) (corVtx k c t),
      corWalkIn (corStripEdges k a b ∩ corInternalEdges B) γ ∧ (γ.length : ℤ) ≤ 2 * |s - t| := by
  have hstep (j : ℤ) (hl : J ≤ j) (hu : j + 1 ≤ K) :
      ∃ γ : (latticeGraph 1).Walk (corVtx k c j) (corVtx k c (j + 1)),
        corWalkIn (corStripEdges k a b ∩ corInternalEdges B) γ ∧ γ.length ≤ 2 := by
    have hj : j ∈ Icc J K := ⟨hl, by omega⟩
    have hj' : j + 1 ∈ Icc J K := ⟨by omega, hu⟩
    by_cases hz : k = 0
    · have h : (latticeGraph 1).Adj (corVtx k c j) (corVtx k c (j + 1)) := by
        simpa only [hz, add_zero] using cor_chart_vertical k c j
      exact ⟨h.toWalk, cor_chart_single hs hB hc hc hj hj' (Or.inr (hface hz)) h,
        by rw [Adj.length_toWalk]; decide⟩
    have hk' : |k| = 1 := by
      obtain ⟨h1, h2⟩ := abs_le.mp hk
      have hh : k = 1 ∨ k = -1 := by omega
      rcases hh with rfl | rfl <;> simp only [abs_neg, abs_one]
    by_cases hd : c + k ∈ Icc L U
    · have h₁ := cor_chart_vertical k c j
      have h₂ := cor_chart_horizontal k (c + k) c (j + 1) (by
        rw [abs_sub_comm, add_sub_cancel_left, hk'])
      refine ⟨h₁.toWalk.append h₂.toWalk, ?_, by simp only [Walk.length_append, Adj.length_toWalk,
        le_refl]⟩
      exact (cor_chart_single hs hB hc hd hj hj' (Or.inl (by omega)) h₁).append
        (cor_chart_single hs hB hd hc hj' hj' (Or.inl (by omega)) h₂)
    · have hd' : c - k ∈ Icc L U := by
        obtain ⟨h1, h2⟩ := abs_le.mp hk
        have hmin := hc.1
        have hmax := hc.2
        simp only [mem_Icc] at hd ⊢
        omega
      have h₁ := cor_chart_horizontal k c (c - k) j (by
        rw [sub_sub_cancel_left, abs_neg, hk'])
      have h₂ : (latticeGraph 1).Adj (corVtx k (c - k) j) (corVtx k c (j + 1)) := by
        simpa only [sub_add_cancel] using cor_chart_vertical k (c - k) j
      exact ⟨h₁.toWalk.append h₂.toWalk,
        (cor_chart_single hs hB hc hd' hj hj (Or.inl (by omega)) h₁).append
          (cor_chart_single hs hB hd' hc hj hj' (Or.inl (by omega)) h₂), by simp only
            [Walk.length_append, Adj.length_toWalk, le_refl]⟩
  exact cor_interval_walk (corVtx k c) 2 hstep hs' ht'

theorem exists_corWalkIn_box_isPath {k a b : ℤ} (hk : |k| ≤ 1) (hab : a + 2 ≤ b)
    {p u v : Vertex 1} {r : ℕ} (hr : 1 ≤ r) (hp : corInStrip k a b p)
    (hu : u ∈ corBox k p r) (hv : v ∈ corBox k p r)
    (hus : corInStrip k a b u) (hvs : corInStrip k a b v) :
    ∃ γ : (latticeGraph 1).Walk u v, γ.IsPath ∧
      corWalkIn (corStripEdges k a b ∩ corInternalEdges (corBox k p r)) γ ∧
      (γ.length : ℤ) ≤ |corColumn k u - corColumn k v| + 2 * |u.2 0 - v.2 0| + 2 := by
  classical
  let L : ℤ := max a (corColumn k p - r)
  let U : ℤ := min b (corColumn k p + r)
  let J : ℤ := p.2 0 - r
  let K : ℤ := p.2 0 + r
  let l := corColumn k u
  let l' := corColumn k v
  obtain ⟨hpa, hpb⟩ := hp
  have hLU : L < U := by dsimp [L, U]; omega
  have hs : Icc L U ⊆ Icc a b := by
    intro x hx
    exact ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hB (x : ℤ) (hx : x ∈ Icc L U) (j : ℤ) (hj : j ∈ Icc J K) :
      corVtx k x j ∈ corBox k p r := by
    rw [mem_corBox_iff, corColumn_corVtx, corVtx_height]
    exact ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _), hj.1, hj.2⟩
  obtain ⟨hul, huL, huj, huJ⟩ := (mem_corBox_iff k p u r).mp hu
  obtain ⟨hvl, hvL, hvj, hvJ⟩ := (mem_corBox_iff k p v r).mp hv
  have hl : l ∈ Icc L U := ⟨max_le hus.1 hul, le_min hus.2 huL⟩
  have hl' : l' ∈ Icc L U := ⟨max_le hvs.1 hvl, le_min hvs.2 hvL⟩
  have hj : u.2 0 ∈ Icc J K := ⟨huj, huJ⟩
  have hj' : v.2 0 ∈ Icc J K := ⟨hvj, hvJ⟩
  obtain ⟨c, hc, hface, hclose⟩ :
      ∃ c ∈ Icc L U, (k = 0 → a < c ∧ c < b) ∧ |l - c| ≤ 1 := by
    by_cases hz : k = 0
    · obtain ⟨hla, hlb⟩ := hs hl
      have hLl := hl.1
      have hlU := hl.2
      by_cases ha : l = a
      · refine ⟨l + 1, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, ?_⟩
        have h : l - (l + 1) = -1 := by omega
        rw [h, abs_neg, abs_one]
      by_cases hb : l = b
      · refine ⟨l - 1, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, ?_⟩
        have h : l - (l - 1) = 1 := by omega
        rw [h, abs_one]
      exact ⟨l, hl, fun _ => ⟨by omega, by omega⟩, by simp⟩
    · exact ⟨l, hl, fun h => (hz h).elim, by simp⟩
  obtain ⟨q₁, h₁, hlen₁⟩ := cor_horizontal_walk hs hB hl hc hj
  obtain ⟨q₂, h₂, hlen₂⟩ := cor_height_walk hs hB hc hLU hk hface hj hj'
  obtain ⟨q₃, h₃, hlen₃⟩ := cor_horizontal_walk hs hB hc hl' hj'
  let q := (q₁.append q₂).append q₃
  have hq : corWalkIn (corStripEdges k a b ∩ corInternalEdges (corBox k p r)) q :=
    (h₁.append h₂).append h₃
  have hdetour : |c - l'| ≤ |l - c| + |l - l'| := by
    rw [abs_sub_comm l c, ← sub_add_sub_cancel c l l']
    exact abs_add_le _ _
  have hlen : (q.bypass.length : ℤ) ≤ |l - l'| + 2 * |u.2 0 - v.2 0| + 2 := by
    have hlenq : (q.bypass.length : ℤ) ≤ q.length := by
      exact_mod_cast q.length_bypass_le_length
    have hlenApp : (q.length : ℤ) = q₁.length + q₂.length + q₃.length := by
      simp only [q, Walk.length_append, Nat.cast_add]
    rw [hlenApp] at hlenq
    omega
  have hex : ∃ γ : (latticeGraph 1).Walk (corVtx k l (u.2 0)) (corVtx k l' (v.2 0)),
      γ.IsPath ∧ corWalkIn (corStripEdges k a b ∩ corInternalEdges (corBox k p r)) γ ∧
      (γ.length : ℤ) ≤ |l - l'| + 2 * |u.2 0 - v.2 0| + 2 :=
    ⟨q.bypass, q.bypass_isPath, hq.bypass, hlen⟩
  rw [show corVtx k l (u.2 0) = u from corVtx_corColumn k u,
    show corVtx k l' (v.2 0) = v from corVtx_corColumn k v] at hex
  exact hex

theorem corTime_lt_top {k a b : ℤ} (hk : |k| ≤ 1) (hab : a + 2 ≤ b) (ω : Config 1)
    {u v : Vertex 1} (hu : corInStrip k a b u) (hv : corInStrip k a b v) :
    corTime k a b ω u v < ⊤ := by
  let r := max 1 (corRadius k (v - u))
  have hu' : u ∈ corBox k u r := by
    change corRadius k (u - u) ≤ r
    simp [corRadius, corColumn]
  obtain ⟨γ, _, hγ, _⟩ := exists_corWalkIn_box_isPath hk hab (le_max_left _ _) hu hu'
    (show corRadius k (v - u) ≤ r from le_max_right _ _) hu hv
  exact (corTimeIn_le_walkCost ω (hγ.mono Set.inter_subset_left)).trans_lt ENNReal.coe_lt_top

end FPPLattice

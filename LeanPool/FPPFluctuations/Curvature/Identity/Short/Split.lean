/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compactness for a layered walk with a displacement at a cut (pl:3738). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem short_dart_columns {L : ℕ} (hL : 1 ≤ L) (d : (latticeGraph 1).Dart)
    (hn : ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) :
    let i := layerOf L ⟨d.edge, d.edge_mem⟩
    (i * L ≤ d.fst.1 ∧ d.fst.1 ≤ (i + 1) * L) ∧
      (i * L ≤ d.snd.1 ∧ d.snd.1 ≤ (i + 1) * L) := by
  let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
  have he := (inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hn, rfl⟩
  exact ⟨he.1 _ (Sym2.mem_mk_left _ _), he.1 _ (Sym2.mem_mk_right _ _)⟩

/-- All visits lie in the time range of the layers of a nonempty walk. -/
private theorem short_walk_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (hne : ¬π.Nil) :
    ∀ v ∈ π.support, a * L ≤ v.1 ∧ v.1 ≤ b * L := by
  intro v hv
  obtain ⟨e, he, hv'⟩ := (π.mem_support_iff_exists_mem_edges_of_not_nil hne).mp hv
  rw [Walk.edges_eq_map_darts, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨hn, ha, hb⟩ := hπ.1 d hd
  have hL' : 0 ≤ (L : ℤ) := by positivity
  have hlo := mul_le_mul_of_nonneg_right ha hL'
  have hhi := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hb) hL'
  obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := short_dart_columns hL d hn
  change v ∈ s(d.fst, d.snd) at hv'
  rcases Sym2.mem_iff.mp hv' with rfl | rfl
  · exact ⟨hlo.trans hx₁, hx₂.trans hhi⟩
  · exact ⟨hlo.trans hy₁, hy₂.trans hhi⟩

/-- The used layers start and end within one layer length of the endpoint columns. -/
private theorem short_tight_layers {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (hne : ¬π.Nil) :
    ∃ i j : ℤ, i < j ∧ IsLayeredWalk L i j π ∧
      x.1 - L ≤ i * L ∧ j * L ≤ y.1 + L := by
  have hp : π.darts ≠ [] := by
    intro he
    apply hne
    rw [← Walk.length_eq_zero_iff, ← Walk.length_darts, he]
    rfl
  have hpLen : 0 < π.darts.length := List.length_pos_iff.mpr hp
  have lastLt : π.darts.length - 1 < π.darts.length := by omega
  let first := π.darts[0]
  let last := π.darts[π.darts.length - 1]
  let k := fun d : (latticeGraph 1).Dart => layerOf L ⟨d.edge, d.edge_mem⟩
  have hpair := List.pairwise_map.mp hπ.2
  have hf : first ∈ π.darts := List.getElem_mem hpLen
  have hl : last ∈ π.darts := List.getElem_mem lastLt
  have hmin (d : (latticeGraph 1).Dart) (hd : d ∈ π.darts) : k first ≤ k d := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases hz : 0 < i
    · exact List.pairwise_iff_getElem.mp hpair 0 i hpLen hi hz
    · have he : i = 0 := by omega
      subst i
      exact le_rfl
  have hmax (d : (latticeGraph 1).Dart) (hd : d ∈ π.darts) : k d ≤ k last := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases he : i = π.darts.length - 1
    · subst i
      exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i _ hi lastLt (by omega)
  have hfirst : first.fst = x := by
    dsimp only [first]
    rw [Walk.darts_getElem_eq_getVert]
    exact π.getVert_zero
  have hlast : last.snd = y := by
    dsimp only [last]
    rw [Walk.darts_getElem_eq_getVert]
    apply π.getVert_of_length_le
    rw [Walk.length_darts] at hpLen ⊢
    omega
  have hstart : x.1 ≤ (k first + 1) * L := hfirst ▸
    (short_dart_columns hL first (hπ.1 first hf).1).1.2
  have hend : k last * L ≤ y.1 := hlast ▸
    (short_dart_columns hL last (hπ.1 last hl).1).2.1
  refine ⟨k first, k last + 1, by have := hmin last hl; omega,
    ⟨fun d hd => ⟨(hπ.1 d hd).1, hmin d hd, Int.lt_add_one_iff.mpr (hmax d hd)⟩, hπ.2⟩,
    ?_, ?_⟩
  · rw [add_mul, one_mul] at hstart
    omega
  · rw [add_mul, one_mul]
    omega

private theorem short_log_error_bound {C H₀ : ℝ} (hC : 0 < C) (hH₀ : 1 ≤ H₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z M H : ℝ, 0 ≤ Z → 0 ≤ M → 1 ≤ H →
      H ≤ H₀ * (1 + M) → (Z + Real.log H) ^ C ≤
        K * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ) := by
  let d : ℝ := 1 / (2 * C)
  have hd : 0 < d := by dsimp [d]; positivity
  let A : ℝ := 1 + H₀ ^ d / d
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ C, by positivity, ?_⟩
  intro Z M H hZ hM hH hle
  have hbase : 1 ≤ (1 + M) ^ d := Real.one_le_rpow (by linarith) hd.le
  have hlog : Real.log H ≤ (H₀ ^ d / d) * (1 + M) ^ d := calc
    Real.log H ≤ H ^ d / d := Real.log_le_rpow_div (by linarith) hd
    _ ≤ (H₀ * (1 + M)) ^ d / d :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hle hd.le) hd.le
    _ = _ := by rw [Real.mul_rpow (by linarith : 0 ≤ H₀) (by linarith : 0 ≤ 1 + M)]; ring
  have hsum : Z + Real.log H ≤ (A * (1 + Z)) * (1 + M) ^ d := calc
    _ ≤ Z * (1 + M) ^ d + (H₀ ^ d / d) * (1 + M) ^ d :=
      add_le_add (le_mul_of_one_le_right hZ hbase) hlog
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [A]
      nlinarith only [mul_nonneg hZ (show 0 ≤ H₀ ^ d / d by positivity)]
  have he : d * C = 1 / 2 := by dsimp [d]; field_simp
  calc
    _ ≤ ((A * (1 + Z)) * (1 + M) ^ d) ^ C :=
      Real.rpow_le_rpow (add_nonneg hZ (Real.log_nonneg hH)) hsum hC.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ A * (1 + Z)) (by positivity : 0 ≤ (1 + M) ^ d),
        Real.mul_rpow hA.le (by positivity : 0 ≤ 1 + Z),
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + M), he]

private theorem short_window {L : ℕ} (hL : 1 ≤ L) {a b i j : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L i j π)
    (hx : a * L + L ≤ x.1) (hy : y.1 + L ≤ b * L) :
    IsLayeredWalk L a b π := by
  by_cases hn : π.Nil
  · cases hn
    simp [IsLayeredWalk]
  obtain ⟨i', j', _, hπ', hStart, hEnd⟩ := short_tight_layers hL π hπ hn
  have hL' : 0 < (L : ℤ) := by exact_mod_cast (show 0 < L by omega)
  exact hπ'.mono (le_of_mul_le_mul_right (show a * L ≤ i' * L by omega) hL')
    (le_of_mul_le_mul_right (hEnd.trans hy) hL')

private theorem short_cut_columns {L : ℕ} (hL : 1 ≤ L) {a c b y₁ e : ℤ}
    {x z : Vertex 1}
    (π₁ : (latticeGraph 1).Walk x (cutSite L c y₁))
    (π₂ : (latticeGraph 1).Walk (cutSite L c (y₁ - e)) z)
    (h₁ : IsLayeredWalk L a c π₁) (h₂ : IsLayeredWalk L c b π₂) :
    x.1 ≤ c * L ∧ c * L ≤ z.1 := by
  constructor
  · by_cases hn : π₁.Nil
    · cases hn
      exact le_rfl
    exact (short_walk_columns hL π₁ h₁ hn x π₁.start_mem_support).2
  · by_cases hn : π₂.Nil
    · cases hn
      exact le_rfl
    exact (short_walk_columns hL π₂ h₂ hn z π₂.end_mem_support).1

private theorem short_reducedCost_append (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y z : Vertex 1} (π₁ : (latticeGraph 1).Walk x y) (π₂ : (latticeGraph 1).Walk y z) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (π₁.append π₂) =
      reducedCost μ t (deriv (slopeCost μ) t) ω π₁ +
        reducedCost μ t (deriv (slopeCost μ) t) ω π₂ := by
  simp only [reducedCost, CurvatureVariance.Infra.FPP.walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem short_walk_height {L : ℕ} {a b : ℤ} (Y : Vertex 1 → ℝ)
    (cost : ∀ {u v : Vertex 1}, (latticeGraph 1).Walk u v → ℝ)
    (hadd : ∀ {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (q : (latticeGraph 1).Walk v w), cost (p.append q) = cost p + cost q)
    {A E B : ℝ} (hA : 0 < A)
    (hlin : ∀ {u v : Vertex 1} (p : (latticeGraph 1).Walk u v),
      IsLayeredWalk L a b p → ∀ M : ℝ, |Y u| ≤ M → |Y v| ≤ M →
        A * |Y v - Y u| - E * Real.sqrt (1 + M) ≤ cost p)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    (hB : |Y u| ≤ B ∨ |Y v| ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ p.support, |Y x| ≤ M) ∧
      A / 2 * M - (A * B + A / 2 + 2 * E ^ 2 / A) ≤ cost p := by
  classical
  have hu : u ∈ p.support := p.start_mem_support
  have hv : v ∈ p.support := p.end_mem_support
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image p.support.toFinset (fun x => |Y x|)
    ⟨u, List.mem_toFinset.mpr hu⟩
  have hmax' : ∀ w ∈ p.support, |Y w| ≤ |Y x| :=
    fun w hw => hmax w (List.mem_toFinset.mpr hw)
  have hx' := List.mem_toFinset.mp hx
  refine ⟨|Y x|, abs_nonneg _, hmax', ?_⟩
  have h₁ := hlin (p.takeUntil x hx') (hp.takeUntil hx') _ (hmax' u hu) le_rfl
  have h₂ := hlin (p.dropUntil x hx') (hp.dropUntil hx') _ le_rfl (hmax' v hv)
  have hpCost : cost p = cost (p.takeUntil x hx') + cost (p.dropUntil x hx') :=
    (congrArg (fun q => cost q) (p.take_spec hx')).symm.trans (hadd _ _)
  have hdiff : |Y x| - B ≤ |Y x - Y u| + |Y v - Y x| := by
    rcases hB with h | h
    · have htriangle := abs_sub_abs_le_abs_sub (Y x) (Y u)
      linarith only [h, htriangle, abs_nonneg (Y v - Y x)]
    · have htriangle := abs_sub_abs_le_abs_sub (Y x) (Y v)
      rw [abs_sub_comm] at htriangle
      linarith only [h, htriangle, abs_nonneg (Y x - Y u)]
  have hcost : A * (|Y x| - B) - 2 * E * Real.sqrt (1 + |Y x|) ≤ cost p := by
    linarith only [h₁, h₂, hpCost, mul_le_mul_of_nonneg_left hdiff hA.le]
  have hs := Real.sq_sqrt (show 0 ≤ 1 + |Y x| by positivity)
  have hEcancel : (2 * E ^ 2 / A) * A = 2 * E ^ 2 := div_mul_cancel₀ _ hA.ne'
  have hyoung : 2 * E * Real.sqrt (1 + |Y x|) ≤ A / 2 * (1 + |Y x|) + 2 * E ^ 2 / A := by
    apply le_of_mul_le_mul_right _ hA
    rw [add_mul, hEcancel]
    nlinarith only [sq_nonneg (A * Real.sqrt (1 + |Y x|) - 2 * E),
      congrArg (fun n => A ^ 2 * n) hs]
  linarith only [hcost, hyoung]

private theorem short_linear {μ : PtNorm 1} {t r s ℓ D g C c₂ γ Z : ℝ}
    (o : Vertex 1) (h : ℝ) (hoff : ∀ x, lineOffset t h x = lineOffset t 0 (x - o))
    (hD : 1 ≤ D) (hg : 0 < g) (hC : 0 < C) (hc₂ : 0 < c₂) (hγ : 0 ≤ γ)
    (hZ : 0 ≤ Z) (hr : 0 < r) (hrs : r ≤ s) (hsl : s ≤ ℓ) (hsr : s ≤ D * r)
    (hqr : 0 < scaleR μ r t) (hqs : g * scaleR μ r t ≤ scaleR μ s t)
    (hql : 0 < scaleR μ ℓ t) (hqlr : scaleR μ ℓ t ≤ D * scaleR μ r t)
    {K₀ : ℝ} (hK₀ : 0 < K₀) (hlog : ∀ Z M H : ℝ, 0 ≤ Z → 0 ≤ M → 1 ≤ H →
      H ≤ (2 + 2 / g ^ 2) * (1 + M) → (Z + Real.log H) ^ C ≤
        K₀ * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ))
    {L : ℕ} {a b : ℤ} {uStar ε : ℝ} {ω : Config 1}
    (hL : 1 ≤ L) (hℓ : ℓ = ((b : ℝ) - a) * L) (hℓmax : ℓ ≤ 2 * s)
    (tests : TestsWithError μ t L a b (2 * s) c₂ uStar ε
      (fun l x y => C * (Z + Real.log (profileH μ t h s x y)) ^ C *
        chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hCols : ∀ v ∈ π.support, a * L ≤ v.1 ∧ v.1 ≤ b * L)
    (M : ℝ) (hx : |scaledY μ t o r x| ≤ M) (hy : |scaledY μ t o r y| ≤ M) :
    c₂ / D * |scaledY μ t o r y - scaledY μ t o r x| -
      (C * K₀ * D ^ γ * 2 ^ γ * D * (1 + Z) ^ C) * Real.sqrt (1 + M) ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω π / scaleR μ r t := by
  let Q := scaleR μ r t
  let W := scaleW μ r t
  let Wₛ := scaleW μ s t
  let H := profileH μ t h s x y
  have hw : 0 < W := scaleW_pos μ hr t
  have hws : 0 < Wₛ := scaleW_pos μ (hr.trans_le hrs) t
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  have hQsq : g ^ 2 * W ≤ Wₛ := by
    change g ^ 2 * Q ^ 2 ≤ scaleR μ s t ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hg.le hqr.le) hqs 2
  have hH : H = 2 + (|scaledY μ t o r x| + |scaledY μ t o r y|) * (W / Wₛ) := by
    dsimp only [H, profileH, scaledY]
    simp only [hoff, abs_div, abs_of_pos (show 0 < scaleW μ r t from hw), ← add_div]
    rw [div_mul_div_cancel₀ hw.ne']
  have hlo : 1 ≤ H := by
    rw [hH]
    have hn : 0 ≤ (|scaledY μ t o r x| + |scaledY μ t o r y|) * (W / Wₛ) := by positivity
    linarith
  have hratio : W / Wₛ ≤ 1 / g ^ 2 := by
    apply (div_le_div_iff₀ hws (sq_pos_of_pos hg)).mpr
    simpa only [one_mul, mul_comm W] using hQsq
  have hHle : H ≤ (2 + 2 / g ^ 2) * (1 + M) := calc
    H ≤ 2 + (M + M) * (1 / g ^ 2) := by
      rw [hH]
      exact add_le_add_right (mul_le_mul (add_le_add hx hy) hratio
        (by positivity) (by positivity)) _
    _ ≤ _ := by
      have hh : 0 ≤ 2 / g ^ 2 := by positivity
      linarith only [hM, hh, show (2 + 2 / g ^ 2) * (1 + M) =
        2 + (M + M) * (1 / g ^ 2) + (2*M + 2 / g ^ 2) by ring]
  have hχ : chiRatio s r ≤ D := by
    exact max_le ((div_le_iff₀ hr).2 hsr)
      (((div_le_iff₀ (hr.trans_le hrs)).2 (by simpa only [one_mul] using hrs)).trans hD)
  have he : 1 + s / ℓ ≤ 2 := by
    have hdiv : s / ℓ ≤ 1 := (div_le_iff₀ (hr.trans_le (hrs.trans hsl))).2
      (by simpa only [one_mul] using hsl)
    linarith only [hdiv]
  have hrpow := hlog Z M H hZ hM hlo hHle
  rw [← Real.sqrt_eq_rpow] at hrpow
  have herr :
      C * (Z + Real.log H) ^ C * chiRatio s r ^ γ * (1 + s / ℓ) ^ γ * scaleR μ ℓ t ≤
        ((C * K₀ * D ^ γ * 2 ^ γ * D * (1 + Z) ^ C) * Real.sqrt (1 + M)) * Q := calc
    _ ≤ C * (K₀ * (1 + Z) ^ C * Real.sqrt (1 + M)) * D ^ γ * 2 ^ γ * (D * Q) := by
      have hs : 0 < s := hr.trans_le hrs
      have hl : 0 < ℓ := hs.trans_le hsl
      have hχ₀ : 0 ≤ chiRatio s r :=
        (div_nonneg hs.le hr.le).trans (le_max_left _ _)
      have hχ' := Real.rpow_le_rpow hχ₀ hχ hγ
      have he' := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + s / ℓ) he hγ
      gcongr
    _ = _ := by ring
  have hdiff : |lineOffset t 0 (y - x)| =
      |scaledY μ t o r y - scaledY μ t o r x| * W := by
    rw [scaledY, scaledY, ← sub_div, lineOffset_sub]
    rw [abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne']
    congr 2
    abel
  have hfirst : (c₂ / D * |scaledY μ t o r y - scaledY μ t o r x|) * Q ≤
      c₂ * |lineOffset t 0 (y - x)| / scaleR μ ℓ t := by
    apply (le_div_iff₀ hql).mpr
    rw [hdiff]
    calc
      _ ≤ (c₂ / D * |scaledY μ t o r y - scaledY μ t o r x| * Q) * (D * Q) := by
        exact mul_le_mul_of_nonneg_left hqlr (by positivity)
      _ = _ := by
        change _ = _ * (_ * Q ^ 2)
        field_simp
  have hα : (a : ℝ) * L + ℓ = (b : ℝ) * L := by rw [hℓ]; ring
  have hlen : (L : ℝ) ≤ ℓ := by
    have hpos : 0 < ℓ := hr.trans_le (hrs.trans hsl)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hab : (0 : ℝ) < (b : ℝ) - a := pos_of_mul_pos_left (hℓ ▸ hpos) hLpos.le
    have hab' : a < b := by exact_mod_cast (sub_pos.mp hab)
    have hOne : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_iff.mpr hab'
    rw [hℓ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ (b : ℝ) - a by linarith)
      hLpos.le
  have ht := tests.1 ℓ ((a : ℝ) * L) hlen hℓmax le_rfl hα.le x y π hπ (by
    intro v hv
    obtain ⟨hl, hh⟩ := hCols v hv
    rw [hα]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩)
  apply (le_div_iff₀ hqr).mpr
  rw [sub_mul]
  exact (sub_le_sub hfirst herr).trans ht

private theorem short_normalized_pair_estimates {A B K C Z M₁ M₂ cost₁ cost₂ : ℝ}
    (hA : 0 < A) (hBpos : 0 < B) (hC : 0 < C) (hZ : 0 ≤ Z)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hcost₁ : A / 2 * M₁ - (A * B + A / 2 + 2 * (K * (1 + Z) ^ C) ^ 2 / A) ≤ cost₁)
    (hcost₂ : A / 2 * M₂ - (A * B + A / 2 + 2 * (K * (1 + Z) ^ C) ^ 2 / A) ≤ cost₂) :
    let G := A * B + A / 2 + 2 * K ^ 2 / A
    let CB := 2 * G + (2 / A) * (B + 2 * G) + (B + G) + 2 * C
    let bound := CB * (1 + Z) ^ CB
    (-bound ≤ cost₁ + cost₂) ∧
      (cost₁ + cost₂ ≤ B → M₁ ≤ bound ∧ M₂ ≤ bound ∧ |cost₁| ≤ bound ∧ |cost₂| ≤ bound) := by
  intro G CB bound
  have hG : 0 < G := by dsimp [G]; positivity
  have hCB : 0 < CB := by dsimp [CB]; positivity
  let pZ := (1 + Z) ^ (2 * C)
  have hpZ : 1 ≤ pZ := Real.one_le_rpow (by linarith) (by positivity)
  have hE : A * B + A / 2 + 2 * (K * (1 + Z) ^ C) ^ 2 / A ≤ G * pZ := by
    have hpow : ((1 + Z) ^ C) ^ 2 = pZ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : 0 ≤ 1 + Z)]
      simp only [Nat.cast_ofNat, pZ, mul_comm C]
    rw [mul_pow, hpow]
    calc
      _ = A * B + A / 2 + (2 * K ^ 2 / A) * pZ := by ring
      _ ≤ (A * B + A / 2) * pZ + (2 * K ^ 2 / A) * pZ :=
        add_le_add_left (le_mul_of_one_le_right (by positivity) hpZ) _
      _ = G * pZ := by dsimp only [G]; ring
  have hcost₁' : A / 2 * M₁ - G * pZ ≤ cost₁ := (sub_le_sub_left hE _).trans hcost₁
  have hcost₂' : A / 2 * M₂ - G * pZ ≤ cost₂ := (sub_le_sub_left hE _).trans hcost₂
  have hnon₁ : 0 ≤ A / 2 * M₁ := by positivity
  have hnon₂ : 0 ≤ A / 2 * M₂ := by positivity
  have hCst : CB * pZ ≤ CB * (1 + Z) ^ CB :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        dsimp only [CB]
        have hrest : 0 ≤ 2 * G + (2 / A) * (B + 2 * G) + (B + G) := by positivity
        linarith only [hrest])) hCB.le
  have hsum : -(CB * (1 + Z) ^ CB) ≤ cost₁ + cost₂ := by
    have hCG : 2 * G ≤ CB := by
      dsimp only [CB]
      have hrest : 0 ≤ (2 / A) * (B + 2 * G) + (B + G) + 2 * C := by positivity
      linarith only [hrest]
    linarith only [hcost₁', hcost₂', hnon₁, hnon₂, hCst,
      mul_le_mul_of_nonneg_right hCG (zero_le_one.trans hpZ)]
  refine ⟨hsum, fun htot => ?_⟩
  have hpoly : B + 2 * (G * pZ) ≤ (B + 2 * G) * pZ := by
    calc
      _ ≤ B * pZ + 2 * (G * pZ) :=
        add_le_add_left (le_mul_of_one_le_right hBpos.le hpZ) _
      _ = _ := by ring
  have hheight : ∀ M' : ℝ, A / 2 * M' ≤ B + 2 * (G * pZ) →
      M' ≤ CB * (1 + Z) ^ CB := by
    intro M' hM'
    have hMG : 2 / A * (B + 2 * G) ≤ CB := by
      dsimp only [CB]
      have hrest : 0 ≤ 2 * G + (B + G) + 2 * C := by positivity
      linarith only [hrest]
    apply le_trans _ hCst
    calc
      M' = (2 / A) * (A / 2 * M') := by field_simp
      _ ≤ (2 / A) * ((B + 2 * G) * pZ) :=
        mul_le_mul_of_nonneg_left (hM'.trans hpoly) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hMG (zero_le_one.trans hpZ)
  have habs : ∀ T : ℝ, -(G * pZ) ≤ T → T ≤ B + G * pZ → |T| ≤ CB * (1 + Z) ^ CB := by
    intro T hlo' hhi'
    have hCG : B + G ≤ CB := by
      dsimp only [CB]
      have hrest : 0 ≤ 2 * G + 2 / A * (B + 2 * G) + 2 * C := by positivity
      linarith only [hrest]
    have hbound : B + G * pZ ≤ CB * (1 + Z) ^ CB := calc
      _ ≤ (B + G) * pZ := by
        rw [add_mul B G pZ]
        exact add_le_add_left (le_mul_of_one_le_right hBpos.le hpZ) _
      _ ≤ CB * pZ := mul_le_mul_of_nonneg_right hCG (zero_le_one.trans hpZ)
      _ ≤ _ := hCst
    exact abs_le.mpr ⟨by linarith only [hlo', hbound, hBpos], hhi'.trans hbound⟩
  exact ⟨hheight _ (by linarith only [htot, hcost₁', hcost₂', hnon₂]),
    hheight _ (by linarith only [htot, hcost₁', hcost₂', hnon₁]),
    habs cost₁ (by linarith only [hcost₁', hnon₁]) (by linarith only [htot, hcost₂', hnon₂]),
    habs cost₂ (by linarith only [hcost₂', hnon₂]) (by linarith only [htot, hcost₁', hnon₁])⟩

/-- The statement assumed as `h_scaleR_growth` in `compact_split_of_shellZ_le_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_joinedTests_of_shellZ_le` in
`compact_split_of_shellZ_le_of_inputs`. -/
private abbrev JoinedTestsOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω

/-- The conclusion of `compact_split_of_shellZ_le_of_inputs`. -/
private abbrev CompactSplitOfShellZLeOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω₁ ω₂ : Config 1) (Z :
      ℝ), 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₁ ≤
        ENNReal.ofReal Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₂ ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ (a c b : ℤ) (x z : Vertex 1) (y₁ e : ℤ), 0 ≤ e → e ≤ respShift μ k t →
      ∀ (π₁ : (latticeGraph 1).Walk x (cutSite ((k ^ 19)) c y₁))
        (π₂ : (latticeGraph 1).Walk (cutSite ((k ^ 19)) c (y₁ - e)) z),
        IsLayeredWalk ((k ^ 19)) a c π₁ → IsLayeredWalk ((k ^ 19)) c b π₂ → InSq x → InSq z →
        -(Cst * scaleR μ r t) ≤
            reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t)
            ω₂ π₂ ∧
        (reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t) ω₂
        π₂ ≤
            B * scaleR μ r t →
          (∀ v ∈ π₁.support, |scaledY μ t o r v| ≤ Cst) ∧ (∀ v ∈ π₂.support, |scaledY μ t o r v| ≤
          Cst) ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁| ≤ Cst * scaleR μ r t ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₂ π₂| ≤ Cst * scaleR μ r t)

/-- The proof of `compact_split_of_shellZ_le_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem compact_split_of_shellZ_le_of_inputs_core (h_scaleR_growth : ScaleRGrowthInput)
    (h_joinedTests_of_shellZ_le : JoinedTestsOfShellZLeInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CompactSplitOfShellZLeOfInputsConclusion μ := by
  unfold CompactSplitOfShellZLeOfInputsConclusion
  obtain ⟨g, hg, growth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let γ : ℝ := 1 / 80
  let ε' : ℝ := 1 / 20
  have hγ : 0 < γ := by norm_num [γ]
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨ε₀, hε₀, joined⟩ :=
    h_joinedTests_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu γ ε'
      hγ (by norm_num [γ]) (by norm_num [ε']) (by norm_num [ε'])
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεlt Cε hCε
  obtain ⟨lam₀, hlam₀, joined⟩ := joined ε hε hεlt Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlamle B hB
  obtain ⟨c₂, C, hc₂, hC, k₀, joined⟩ := joined lam hlam hlamle
  obtain ⟨K₀, hK₀, hlog⟩ := short_log_error_bound hC
    (show 1 ≤ 2 + 2 / g ^ 2 by
      have hh : 0 ≤ 2 / g ^ 2 := by positivity
      linarith only [hh])
  let D := 2 * (B + 2)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let A := c₂ / D
  have hA : 0 < A := div_pos hc₂ (by linarith)
  let K := C * K₀ * D ^ γ * 2 ^ γ * D
  let G := A * B + A / 2 + 2 * K ^ 2 / A
  have hBpos : 0 < B := by linarith
  have hG : 0 < G := by dsimp [G]; positivity
  let CB := 2 * G + (2 / A) * (B + 2 * G) + (B + G) + 2 * C
  have hCB : 0 < CB := by dsimp [CB]; positivity
  refine ⟨CB, hCB, max k₀ 1, ?_⟩
  intro k hk t ht r hrL hrN i₀ y₀ ω₁ ω₂ Z hZ hZ₁ hZ₂
  dsimp only
  intro a c b x z y₁ e _he _hed π₁ π₂ hπ₁ hπ₂ hx hz
  let L : ℕ := k ^ 19
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let o := cutSite L i₀ y₀
  let h : ℝ := y₀ - t * (i₀ * (k ^ 19))
  -- The extra margin leaves at least one full layer after rounding the window.
  let s := (B + 2) * r
  let m : ℕ := ⌊s / (L : ℝ)⌋₊
  let lo : ℤ := i₀ - m
  let hi : ℤ := i₀ + m
  let ℓ : ℝ := 2 * m * L
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  have hk₀ := (le_max_left k₀ 1).trans hk
  have hk₁ := (le_max_right k₀ 1).trans hk
  have hL : 1 ≤ L := Nat.one_le_pow _ _ hk₁
  have hLr : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hrL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₁ := hL₁.trans hLr
  have hr : 0 < r := by linarith
  have hrs : r ≤ s := by
    simpa only [s, one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ B + 2 by linarith) hr.le
  have hs : 0 < s := hr.trans_le hrs
  have hrN' : r * (2 * B) ≤ N := (le_div_iff₀ (by positivity)).mp hrN
  have hsN : s ≤ N := by
    apply le_trans _ hrN'
    dsimp [s]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hr.le]
  have hsD : s ≤ D * r := by
    dsimp [s, D]
    linarith only [hs]
  have hLpos : (0 : ℝ) < L := by linarith
  have hfloorU : (m : ℝ) * L ≤ s :=
    (le_div_iff₀ hLpos).mp (Nat.floor_le (by positivity))
  have hfloorL : s < ((m : ℝ) + 1) * L :=
    (div_lt_iff₀ hLpos).mp (Nat.lt_floor_add_one (s / (L : ℝ)))
  have hmargin : B * r + (L : ℝ) ≤ (m : ℝ) * L := by
    dsimp [s] at hfloorL
    nlinarith only [hfloorL, hLr]
  have hsl : s ≤ ℓ := by
    dsimp only [ℓ, s]
    nlinarith only [hmargin, mul_nonneg (sub_nonneg.mpr hB) hr.le]
  have hℓmax : ℓ ≤ 2 * s := by dsimp [ℓ]; linarith only [hfloorU]
  have hℓ : ℓ = ((hi : ℝ) - lo) * L := by
    simp only [ℓ, hi, lo, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  have hℓD : ℓ / r ≤ D := by
    apply (div_le_iff₀ hr).2
    simpa only [D, s, mul_assoc] using hℓmax
  have hq : 0 < Q := by
    have hgrowth := (growth t ht r r hr₁ le_rfl).2.2
    exact (mul_pos hg (by positivity)).trans_le hgrowth
  have hqs : g * Q ≤ scaleR μ s t := calc
    _ ≤ g * (s / r) ^ (1 / 10 : ℝ) * Q := by
      have hsr : 1 ≤ s / r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hrs)
      have hpow := Real.one_le_rpow hsr (show 0 ≤ (1 / 10 : ℝ) by norm_num)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hg.le) hq.le
    _ ≤ _ := (growth t ht r s hr₁ hrs).1
  have hrl := hrs.trans hsl
  obtain ⟨_, hqlr, hql⟩ := growth t ht r ℓ hr₁ hrl
  have hqlpos : 0 < scaleR μ ℓ t :=
    (mul_pos hg (by have := hr.trans_le hrl; positivity)).trans_le hql
  have hqℓ : scaleR μ ℓ t ≤ D * Q := by
    apply hqlr.trans
    have hsqrt : Real.sqrt (ℓ / r) ≤ D :=
      (Real.sqrt_le_sqrt hℓD).trans (Real.sqrt_le_self_iff.mpr (Or.inr hD))
    exact mul_le_mul_of_nonneg_right hsqrt hq.le
  have hTest (ω : Config 1)
      (hZω : shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z) :
      TestsWithError μ t L lo hi (2 * s) c₂ (uStar / 2) ε'
        (fun l x y => C * (Z + Real.log (profileH μ t h s x y)) ^ C *
          chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω := by
    simpa only [lo, hi, m, L, Nat.cast_pow] using
      joined k hk₀ t ht i₀ y₀ ω r Z hrL (hrs.trans hsN) hZ hZω s (hrL.trans hrs) hsN
  have hoff (v : Vertex 1) : lineOffset t h v = lineOffset t 0 (v - o) := by
    simp only [lineOffset, h, o, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, Int.cast_mul, L, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    ring
  have hlin (ω : Config 1)
      (hZω : shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z)
      {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L lo hi π)
      (M : ℝ) (hu : |Y u| ≤ M) (hv : |Y v| ≤ M) :
      A * |Y v - Y u| - (K * (1 + Z) ^ C) * Real.sqrt (1 + M) ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π / Q := by
    by_cases hn : π.Nil
    · cases hn
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hzero : reducedCost μ t (deriv (slopeCost μ) t) ω
          (.nil : (latticeGraph 1).Walk u u) = 0 := by
        simp [reducedCost, walkCost, tangentLine]
      rw [hzero, zero_div, sub_self, abs_zero, mul_zero, zero_sub, neg_nonpos]
      positivity
    · exact short_linear o h hoff hD hg hC hc₂ hγ.le hZ hr hrs hsl hsD hq hqs hqlpos hqℓ hK₀
        hlog hL hℓ hℓmax (hTest ω hZω) π hp (short_walk_columns hL π hp hn) M hu hv
  have hcols (v : Vertex 1) (hv : |scaledU o r v| ≤ B) :
      lo * L + L ≤ v.1 ∧ v.1 + L ≤ hi * L := by
    have hh := abs_le.mp hv
    have h₁ := (le_div_iff₀ hr).mp hh.1
    have h₂ := (div_le_iff₀ hr).mp hh.2
    simp only [Int.cast_sub, o, cutSite, vtx, Int.cast_mul, Int.cast_natCast] at h₁ h₂
    constructor
    · have hleft : (lo : ℝ) * L + L ≤ v.1 := by
        simp only [lo, Int.cast_sub, Int.cast_natCast]
        linarith only [h₁, hmargin, neg_mul B r, sub_mul (i₀ : ℝ) (m : ℝ) (L : ℝ)]
      exact_mod_cast hleft
    · have hright : (v.1 : ℝ) + L ≤ (hi : ℝ) * L := by
        simp only [hi, Int.cast_add, Int.cast_natCast]
        linarith only [h₂, hmargin, add_mul (i₀ : ℝ) (m : ℝ) (L : ℝ)]
      exact_mod_cast hright
  obtain ⟨hxc, hcz⟩ := short_cut_columns hL π₁ π₂ hπ₁ hπ₂
  obtain ⟨hxlo, _⟩ := hcols x hx.1
  obtain ⟨_, hzhi⟩ := hcols z hz.1
  have hπ₁' : IsLayeredWalk L lo hi π₁ :=
    short_window hL π₁ hπ₁ hxlo (show c * L + L ≤ hi * L by omega)
  have hπ₂' : IsLayeredWalk L lo hi π₂ :=
    short_window hL π₂ hπ₂ (show lo * L + L ≤ c * L by omega) hzhi
  let cost (ω : Config 1) {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :=
    reducedCost μ t (deriv (slopeCost μ) t) ω π / Q
  have hadd (ω : Config 1) {u v w : Vertex 1}
      (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) :
      cost ω (p.append q) = cost ω p + cost ω q := by
    simp only [cost, short_reducedCost_append, add_div]
  -- Each piece has a bounded outer endpoint, even when both cut heights are large.
  obtain ⟨M₁, hM₁, hm₁, hcost₁⟩ :=
    short_walk_height Y (cost ω₁) (hadd ω₁) hA (hlin ω₁ hZ₁) π₁ hπ₁' (Or.inl hx.2)
  obtain ⟨M₂, hM₂, hm₂, hcost₂⟩ :=
    short_walk_height Y (cost ω₂) (hadd ω₂) hA (hlin ω₂ hZ₂) π₂ hπ₂' (Or.inr hz.2)
  obtain ⟨hsum, hbounded⟩ :=
    short_normalized_pair_estimates hA hBpos hC hZ hM₁ hM₂ hcost₁ hcost₂
  constructor
  · have hh := mul_le_mul_of_nonneg_right hsum hq.le
    simpa only [cost, ← add_div, div_mul_cancel₀ _ hq.ne', neg_mul] using hh
  intro hupper
  have htot : cost ω₁ π₁ + cost ω₂ π₂ ≤ B := by
    simp only [cost, ← add_div]
    exact (div_le_iff₀ hq).mpr hupper
  obtain ⟨h₁, h₂, ha₁, ha₂⟩ := hbounded htot
  refine ⟨fun v hv => (hm₁ v hv).trans h₁, fun v hv => (hm₂ v hv).trans h₂, ?_, ?_⟩
  · simpa only [cost, abs_div, abs_of_pos hq, div_mul_cancel₀ _ hq.ne'] using
      mul_le_mul_of_nonneg_right ha₁ hq.le
  · simpa only [cost, abs_div, abs_of_pos hq, div_mul_cancel₀ _ hq.ne'] using
      mul_le_mul_of_nonneg_right ha₂ hq.le

/-- (CG-SHORT) Paragraph pl:3738: the bounds of l:compact (2) and l:short for a walk split at a cut
with a displacement `0 ≤ e ≤ d` between its two pieces, the pieces in two fields (original or
modified), with `Z` bounding `Z_r` of both fields. -/
theorem compact_split_of_shellZ_le_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω₁ ω₂ : Config 1) (Z :
      ℝ), 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₁ ≤
        ENNReal.ofReal Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω₂ ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ (a c b : ℤ) (x z : Vertex 1) (y₁ e : ℤ), 0 ≤ e → e ≤ respShift μ k t →
      ∀ (π₁ : (latticeGraph 1).Walk x (cutSite ((k ^ 19)) c y₁))
        (π₂ : (latticeGraph 1).Walk (cutSite ((k ^ 19)) c (y₁ - e)) z),
        IsLayeredWalk ((k ^ 19)) a c π₁ → IsLayeredWalk ((k ^ 19)) c b π₂ → InSq x → InSq z →
        -(Cst * scaleR μ r t) ≤
            reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t)
            ω₂ π₂ ∧
        (reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁ + reducedCost μ t (deriv (slopeCost μ) t) ω₂
        π₂ ≤
            B * scaleR μ r t →
          (∀ v ∈ π₁.support, |scaledY μ t o r v| ≤ Cst) ∧ (∀ v ∈ π₂.support, |scaledY μ t o r v| ≤
          Cst) ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₁ π₁| ≤ Cst * scaleR μ r t ∧
          |reducedCost μ t (deriv (slopeCost μ) t) ω₂ π₂| ≤ Cst * scaleR μ r t) :=
  compact_split_of_shellZ_le_of_inputs_core h_scaleR_growth h_joinedTests_of_shellZ_le F hU P hP μ
    hμ

end FPPCurvature

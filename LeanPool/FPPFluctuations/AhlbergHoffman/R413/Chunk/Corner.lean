/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Count
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Corner
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Lattice
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Unique
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The corner is excluded

Take scales `s, L` satisfying the scale conditions and block events of probability at most
`q ≤ 392^{-16}`. Then the probabilities of the bad-path events are summable, so by
Borel–Cantelli almost surely every sufficiently long simple path from `0` with `N` full chunks has
`H(P) ≥ Nηs/2`. A near-geodesic simple path to `(t, ⌊bt⌋)` has about `t / (2L)` full chunks,
while the shape theorem gives `H = o(t)`. This contradiction is
`false_of_chunkHyp` (the conclusion `c = 0` at a single fixed scale).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Convex

variable {m₀ aL aR b : ℝ} {L s : ℕ} {η K : ℝ}

/-! ### Summability and Borel–Cantelli -/

theorem bound_le_geom (N : ℕ) :
    (196 : ℝ≥0) ^ N * ((1 / 392 : ℝ≥0) ^ 16) ^ (N / 16) ≤ 392 ^ 15 * (1 / 2) ^ N := by
  set T := N / 16
  have hT : N ≤ 16 * T + 15 := by omega
  have h392 : (392 : ℝ≥0) ^ N ≤ 392 ^ (16 * T) * 392 ^ 15 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ≥0) < 392 ^ (16 * T) := by positivity
  rw [← pow_mul, one_div_pow, one_div_pow, mul_one_div, mul_one_div,
    div_le_div_iff₀ hpos (by positivity)]
  have e1 : (196 : ℝ≥0) ^ N * 2 ^ N = 392 ^ N := by rw [← mul_pow]; norm_num
  rw [e1]
  calc (392 : ℝ≥0) ^ N ≤ 392 ^ (16 * T) * 392 ^ 15 := h392
    _ = 392 ^ 15 * 392 ^ (16 * T) := mul_comm _ _

theorem tsum_bound_ne_top :
    ∑' N : ℕ, ((392 ^ 15 * (1 / 2) ^ N : ℝ≥0) : ℝ≥0∞) ≠ ∞ := by
  simp_rw [ENNReal.coe_mul, ENNReal.coe_pow]
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top (by simp) ?_
  rw [ENNReal.tsum_geometric]
  simp

/-- **Borel–Cantelli**: almost surely every sufficiently long simple path from `0`
has `H(P) ≥ Nηs/2`. -/
theorem ae_eventually_notMem_chunkEvent (H : ChunkHyp m₀ aL aR b L s η K) {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0)
    {q : ℝ≥0∞} (hq0 : q ≤ (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞))
    (hq : ∀ p, P (pathEvent (famBlock m₀ aL aR b L s η K p)) ≤ q) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ chunkEvent m₀ aL aR b L s η N := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top tsum_bound_ne_top
    (tsum_le_tsum fun N => ?_))
  refine (measure_chunkEvent_le H hP hF hq N).trans ?_
  calc (196 : ℝ≥0∞) ^ N * q ^ (N / 16)
      ≤ (196 : ℝ≥0∞) ^ N * (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞) ^ (N / 16) := by gcongr
    _ = (((196 : ℝ≥0) ^ N * ((1 / 392 : ℝ≥0) ^ 16) ^ (N / 16) : ℝ≥0) : ℝ≥0∞) := by
        push_cast; rfl
    _ ≤ _ := ENNReal.coe_le_coe.2 (bound_le_geom N)

/-! ### Near-geodesic simple paths -/

theorem grid_eq_squareLattice : grid = Planar.squareLattice :=
  Planar.squareLattice_eq_fromRel.symm

theorem grid_connected : grid.Connected := by
  rw [grid_eq_squareLattice]; exact Planar.squareLattice_connected

theorem toEdge_dart {x y : ℤ × ℤ} (h : grid.Adj x y) :
    toEdge x y = ⟨s(x, y), h⟩ := Subtype.ext (coe_toEdge h)

/-- The cost of a walk is the sum of the weights along its vertex sequence. -/
theorem walkCost_eq_sum (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkCost ω p : ℝ) = ∑ k ∈ Finset.range p.length,
      (ω (toEdge (p.getVert k) (p.getVert (k + 1))) : ℝ) := by
  induction p with
  | nil => simp [walkCost]
  | @cons a b' c h p ih =>
    rw [SimpleGraph.Walk.length_cons, Finset.sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    rw [← ih]
    have : walkCost ω (SimpleGraph.Walk.cons h p) = ω ⟨s(a, b'), h⟩ + walkCost ω p := by
      simp [walkCost, SimpleGraph.Walk.darts_cons]
    rw [this, toEdge_dart h]
    push_cast
    ring

theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le

/-- A simple path from `0` to `v` with cost at most `T(0, v) + 1`, as a vertex sequence. -/
theorem exists_simple_seq (ω : Config) (v : ℤ × ℤ) :
    ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), IsLPath z n ∧ IsSimpleOn z n ∧ z 0 = 0 ∧ z n = v ∧
      segCost ω z 0 n ≤ passageTime ω 0 v + 1 := by
  have : Nonempty (grid.Walk 0 v) := grid_connected.preconnected 0 v
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (f := fun p : grid.Walk 0 v => walkCost ω p)
    (show passageTime ω 0 v < passageTime ω 0 v + 1 from lt_add_one _)
  set p' := p.bypass
  have hpath : p'.IsPath := p.bypass_isPath
  refine ⟨p'.getVert, p'.length, fun k hk => p'.adj_getVert_succ hk, ?_, p'.getVert_zero,
    p'.getVert_length, ?_⟩
  · intro i hi j hj h
    exact hpath.getVert_injOn (Set.mem_ofPred.2 hi) (Set.mem_ofPred.2 hj) h
  · rw [segCost, ← Finset.range_eq_Ico, ← walkCost_eq_sum]
    have h1 := walkCost_bypass_le ω p
    have h2 : (walkCost ω p' : ℝ) ≤ walkCost ω p := by exact_mod_cast h1
    have h3 : (walkCost ω p : ℝ) < passageTime ω 0 v + 1 := by exact_mod_cast hp
    linarith

/-! ### Longitudinal progress of chunks -/

/-- A path whose full chunks number `N` advances by less than `2L (N + 1)` in `x`. -/
theorem fst_sub_lt (hb : |b| ≤ 1) (hL : 1 ≤ L) (hs : 1 ≤ s) {z : ℕ → ℤ × ℤ} {n : ℕ}
    (hz : IsLPath z n) : (z n).1 - (z 0).1 < 2 * L * (nFull b L s z n + 1) := by
  set N := nFull b L s z n
  have key : ∀ M, M ≤ N → (z (bd b L s z n M)).1 - (z 0).1 ≤ 2 * L * M := by
    intro M
    induction M with
    | zero => intro _; simp [bd_zero]
    | succ M ih =>
      intro hM
      have hfull := isFull_of_lt_nFull (b := b) (L := L) (s := s) (z := z) (n := n) (m := M)
        (by omega)
      obtain ⟨h1, -⟩ := abs_sub_le_of_mem_chunk hb hz hL hs hfull
        (chunkEnd_spec hfull).1.le le_rfl
      rw [bd_succ]
      have := ih (by omega)
      rw [abs_le] at h1
      push_cast
      linarith [h1.2]
  have h1 := key N le_rfl
  obtain ⟨h2, -⟩ := abs_sub_lt_of_not_isFull hL hs (not_isFull_nFull (b := b) (L := L) (s := s)
    (z := z) (n := n)) (k := n) (bd_le_n le_rfl) le_rfl
  rw [abs_lt] at h2
  linarith [h2.2]

/-! ### The contradiction with the shape theorem -/

/-- The lattice point `(t, ⌊bt⌋)`. -/
noncomputable def zt (b : ℝ) (t : ℕ) : ℤ × ℤ := ((t : ℤ), ⌊b * t⌋)

theorem zt_injective (b : ℝ) : Function.Injective (zt b) := fun t t' h => by
  have := congrArg Prod.fst h
  simpa [zt] using this

theorem toPlane_zt (b : ℝ) (t : ℕ) :
    toPlane (zt b t) = (t : ℝ) • dirVec b + ((⌊b * t⌋ : ℝ) - b * t) • e1 := by
  rw [eq_iff]
  constructor
  · simp [toPlane, zt]
  · simp [toPlane, zt]; ring

theorem abs_floor_sub_le (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem norm_toPlane_zt_le (hb : |b| ≤ 1) (t : ℕ) : ‖toPlane (zt b t)‖ ≤ 2 * t + 1 := by
  have hd := decomp (toPlane (zt b t))
  have h0 : toPlane (zt b t) 0 = t := by simp [toPlane, zt]
  have h1 : toPlane (zt b t) 1 = ⌊b * t⌋ := by simp [toPlane, zt]
  have hn0 : ‖(e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hn1 : ‖(e1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hfl : |(⌊b * t⌋ : ℝ)| ≤ t + 1 := by
    have h2 := abs_floor_sub_le (b * t)
    have h3 : |b * t| ≤ t := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hb
    calc |(⌊b * t⌋ : ℝ)| = |((⌊b * t⌋ : ℝ) - b * t) + b * t| := by ring_nf
      _ ≤ |(⌊b * t⌋ : ℝ) - b * t| + |b * t| := abs_add_le _ _
      _ ≤ t + 1 := by linarith
  calc ‖toPlane (zt b t)‖
      = ‖toPlane (zt b t) 0 • e0 + toPlane (zt b t) 1 • e1‖ := by rw [← hd]
    _ ≤ ‖toPlane (zt b t) 0 • e0‖ + ‖toPlane (zt b t) 1 • e1‖ := norm_add_le _ _
    _ = t + |(⌊b * t⌋ : ℝ)| := by
        rw [norm_smul, norm_smul, hn0, hn1, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
          Nat.abs_cast]
        ring
    _ ≤ 2 * t + 1 := by linarith

theorem seminorm_toPlane_zt_le (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    μ (toPlane (zt b t)) ≤ t * μ (dirVec b) + μ e1 := by
  rw [toPlane_zt]
  calc μ ((t : ℝ) • dirVec b + ((⌊b * t⌋ : ℝ) - b * t) • e1)
      ≤ μ ((t : ℝ) • dirVec b) + μ (((⌊b * t⌋ : ℝ) - b * t) • e1) := map_add_le_add _ _ _
    _ = t * μ (dirVec b) + |(⌊b * t⌋ : ℝ) - b * t| * μ e1 := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    _ ≤ t * μ (dirVec b) + 1 * μ e1 := by
        have h1 := abs_floor_sub_le (b * t)
        have h2 := apply_nonneg μ e1
        nlinarith
    _ = _ := by ring

theorem linZ_zt_ge (m₀ a : ℝ) (t : ℕ) : m₀ * t - |a| ≤ linZ m₀ a b (zt b t) := by
  have : linZ m₀ a b (zt b t) = m₀ * t + a * ((⌊b * t⌋ : ℝ) - b * t) := by
    simp [linZ, zt]
  rw [this]
  have h1 : |a * ((⌊b * t⌋ : ℝ) - b * t)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_floor_sub_le _)
  linarith [neg_abs_le (a * ((⌊b * t⌋ : ℝ) - b * t))]

/-- **The corner is excluded at one scale.** Take one scale `s, L` satisfying the scale conditions,
and
block events of probability at most `q ≤ 392^{-16}`. Then the shape theorem is contradicted. Here
  `m₀` must
be `μ(1, b)`; the slopes `aL ≤ aR` enter only through the scale conditions and the block events. -/
theorem false_of_chunkHyp {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (H : ChunkHyp (μ.val (dirVec b)) aL aR b L s η K) {q : ℝ≥0∞}
    (hq0 : q ≤ (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞))
    (hq : ∀ p, P (pathEvent (famBlock (μ.val (dirVec b)) aL aR b L s η K p)) ≤ q) : False := by
  set m₀ := μ.val (dirVec b) with hm₀
  set a := (aL + aR) / 2 with ha
  have hs1 : 1 ≤ s := by have := H.hs; omega
  have hBC := ae_eventually_notMem_chunkEvent H hP hF hq0 hq
  obtain ⟨ω, hω1, hω2⟩ := (hBC.and hμ).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω1
  set A : ℝ := η * s with hA
  have hApos : 0 < A := by have := H.hη; have := H.hs; positivity
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast H.hL
  set ε : ℝ := A / (16 * L) with hε
  have hεpos : 0 < ε := by positivity
  -- the shape theorem along `(t, ⌊bt⌋)`
  have hshape : ∀ᶠ t : ℕ in atTop, |(passageTime ω 0 (zt b t) : ℝ) - μ.val (toPlane (zt b t))| /
      ‖toPlane (zt b t)‖ < ε := by
    have ht : Tendsto (zt b) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact (zt_injective b).tendsto_cofinite
    exact (hω2.comp ht) (Iio_mem_nhds hεpos)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hshape
  set C₀ : ℝ := μ.val e1 + 1 + |a| + ε with hC₀
  have hC₀pos : 0 ≤ C₀ := by have := apply_nonneg μ.val e1; positivity
  set t : ℕ := t₀ + 1 + 2 * L * (N₀ + 1) + ⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ with htdef
  have ht1 : 1 ≤ t := by omega
  have htbig : (16 * L * C₀ + 8 * A * L + A) ≤ 2 * A * t := by
    have h1 := Nat.le_ceil ((16 * L * C₀ + 8 * A * L + A) / (2 * A))
    have h2 : (⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ : ℝ) ≤ t := by
      have h0 : (0 : ℝ) ≤ 2 * L * (N₀ + 1) := by positivity
      rw [htdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t₀]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  -- a near-geodesic simple path
  obtain ⟨z, n, hz, hsimp, hz0, hzn, hcost⟩ := exists_simple_seq ω (zt b t)
  set Nt := nFull b L s z n with hNt
  have hprog := fst_sub_lt (b := b) (L := L) (s := s) H.hb H.hL hs1 hz
  rw [hzn, hz0] at hprog
  simp only [zt, Prod.fst_zero, sub_zero] at hprog
  have hprogR : (t : ℝ) < 2 * L * (Nt + 1) := by exact_mod_cast hprog
  have hNtN₀ : N₀ ≤ Nt := by
    by_contra h
    push Not at h
    have : (Nt : ℝ) + 1 ≤ N₀ := by exact_mod_cast h
    have h2 : (2 * L * (N₀ + 1) : ℝ) ≤ t := by
      have h0 : (0 : ℝ) ≤ (⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ : ℝ) := Nat.cast_nonneg _
      rw [htdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t₀]
    nlinarith
  have hnot := hN₀ Nt hNtN₀
  have hdef : (Nt : ℝ) * A / 2 ≤ segDef ω (linZ m₀ a b) z 0 n := by
    by_contra h
    push Not at h
    exact hnot ⟨z, n, hz, hsimp, hz0, rfl, h⟩
  -- upper bound on the defect
  have hseg : segDef ω (linZ m₀ a b) z 0 n ≤ (passageTime ω 0 (zt b t) : ℝ) + 1 -
      linZ m₀ a b (zt b t) := by
    simp only [segDef, hzn, hz0]
    have : linZ m₀ a b 0 = 0 := by simp [linZ]
    rw [this]
    linarith
  have hsh := ht₀ t (by omega)
  have hnpos : 0 < ‖toPlane (zt b t)‖ := by
    refine norm_pos_iff.2 (Shape.toPlane_ne_zero fun h => ?_)
    have := congrArg Prod.fst h
    simp [zt] at this
    omega
  rw [div_lt_iff₀ hnpos] at hsh
  have hnorm := norm_toPlane_zt_le H.hb t
  have hmu := seminorm_toPlane_zt_le (b := b) μ.val t
  have hlin := linZ_zt_ge (b := b) m₀ a t
  have hT : (passageTime ω 0 (zt b t) : ℝ) ≤ μ.val (toPlane (zt b t)) + ε * (2 * t + 1) := by
    have := (abs_lt.1 hsh).2
    nlinarith
  -- combine
  have h2 : (Nt : ℝ) * A / 2 ≤ C₀ + 2 * ε * t := by
    have : ε * (2 * t + 1) = 2 * ε * t + ε := by ring
    linarith
  have h2' : 8 * L * Nt * A ≤ 16 * L * C₀ + 2 * A * t := by
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * L)
    have h4 : (16 * L : ℝ) * (2 * ε * t) = 2 * A * t := by
      rw [hε]; field_simp
    nlinarith
  have h1' : 4 * A * t < 8 * A * L * Nt + 8 * A * L := by
    have := mul_lt_mul_of_pos_left hprogR (by positivity : (0 : ℝ) < 4 * A)
    nlinarith
  nlinarith

end AhlbergHoffman.R413

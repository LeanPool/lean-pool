/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScCentral.Laws
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScCentral.Chord
import LeanPool.FPPFluctuations.Lattice.ScCentral.Scale
import LeanPool.FPPFluctuations.Lattice.ScCentral.Strip
import LeanPool.FPPFluctuations.Lattice.ScCentral.Walk
import LeanPool.FPPFluctuations.Lattice.ScTightLoc
import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTrim
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The central bound for a deterministic convex limit profile. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_central_good_probability (P : Measure (Config 1))
    (A B C D E : Set (Config 1))
    (hA : P A ≤ ENNReal.ofReal (Real.exp (-3))) (hB : P B ≤ ENNReal.ofReal (1 / 8))
    (hC : P C ≤ ENNReal.ofReal (1 / 8)) (hD : P D ≤ ENNReal.ofReal (1 / 8))
    (hE : P E ≤ ENNReal.ofReal (1 / 8)) :
    P (A ∪ (B ∪ (C ∪ (D ∪ E)))) < 1 := by
  let ε : ℝ := 1 / 8
  have hε : 0 < ε := by norm_num [ε]
  let Bad := A ∪ (B ∪ (C ∪ (D ∪ E)))
  have hbound : P Bad ≤ ENNReal.ofReal (Real.exp (-3)) + (ENNReal.ofReal ε +
      (ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε))) :=
    (measure_union_le _ _).trans (add_le_add hA
      ((measure_union_le _ _).trans (add_le_add hB
        ((measure_union_le _ _).trans (add_le_add hC
          ((measure_union_le _ _).trans (add_le_add hD hE)))))))
  have hexp3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (3 : ℝ)])
  apply hbound.trans_lt
  refine (add_le_add (ENNReal.ofReal_le_ofReal hexp3) le_rfl).trans_lt ?_
  rw [← ENNReal.ofReal_add hε.le hε.le,
    ← ENNReal.ofReal_add hε.le (add_nonneg hε.le hε.le),
    ← ENNReal.ofReal_add hε.le (by positivity),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity),
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  norm_num [ε]

private theorem sc_central_origin_box (b : ScStripFrame) {N l s : ℕ} {r : ℝ}
    (ht : |b.t| ≤ 2) (hn : (1 : ℝ) ≤ b.n) (hnr : 2 * (r + 1) + 2 ≤ b.n)
    (hs : (s : ℝ) ≤ (r + 1) * b.n) (hcol : l * N ≤ s) :
    |((scCentralOrigin b N l).1 : ℝ)| ≤ (b.n : ℝ) ^ 2 ∧
      |((scCentralOrigin b N l).2 0 : ℝ)| ≤ (b.n : ℝ) ^ 2 := by
  have hn₀ : 0 ≤ (b.n : ℝ) := Nat.cast_nonneg _
  have ho₁ : |((scCentralOrigin b N l).1 : ℝ)| ≤ (b.n : ℝ) ^ 2 := by
    have ht₁ : ((l * N : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcol
    change |(((l * N : ℕ) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith only [ht₁, hs, mul_le_mul_of_nonneg_right hnr hn₀, hn]
  have ho₂ : |((scCentralOrigin b N l).2 0 : ℝ)| ≤ (b.n : ℝ) ^ 2 := by
    let z := b.t * (l * N : ℕ)
    have hdist := sc_tight_round_dist z
    have habs := abs_add_le ((⌊z⌋ : ℝ) - z) z
    rw [sub_add_cancel] at habs
    have ht₁ : ((l * N : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcol
    have hz : |z| ≤ 2 * (s : ℝ) := by
      dsimp only [z]
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ((l * N : ℕ) : ℝ) by positivity)]
      exact mul_le_mul ht ht₁ (Nat.cast_nonneg _) (by norm_num)
    change |(⌊z⌋ : ℝ)| ≤ _
    nlinarith only [habs, hdist, hz, hs,
      mul_le_mul_of_nonneg_right hnr hn₀, hn]
  exact ⟨ho₁, ho₂⟩

private theorem sc_central_short_minimizer (b : ScStripFrame) {z : Vertex 1}
    (ω : Config 1) (p : (latticeGraph 1).Walk 0 z) (hpPath : p.IsPath)
    {a B : ℝ} (ha : 0 < a) (hB : B / a ≤ b.n) (hcost : (walkCost ω p : ℝ) ≤ B * b.n)
    (hcheap : ¬ ∃ (u : Vertex 1) (p : (latticeGraph 1).Walk 0 u),
      p.IsPath ∧ b.n ^ 2 ≤ p.length ∧ (walkCost ω p : ℝ) ≤ a * p.length) :
    p.length ≤ b.n ^ 2 := by
  by_contra! hlong
  apply hcheap
  refine ⟨z, p, hpPath, hlong.le, hcost.trans ?_⟩
  have haB : B ≤ a * (b.n : ℝ) := (div_le_iff₀ ha).mp hB |>.trans_eq
    (mul_comm _ _)
  have hlen : (b.n : ℝ) ^ 2 ≤ p.length := by exact_mod_cast hlong.le
  exact (by nlinarith only [mul_le_mul_of_nonneg_right haB ((Nat.cast_nonneg b.n : (0 : ℝ) ≤
    b.n))] :
    B * b.n ≤ a * (b.n : ℝ) ^ 2).trans (mul_le_mul_of_nonneg_left hlen ha.le)

private theorem sc_central_end_height (b : ScStripFrame) (μ : PtNorm 1) (s : ℕ) :
    |scCoordY b.t (b.width μ) (vtx s ⌊b.t * s⌋)| ≤ (b.width μ)⁻¹ := by
  change |((⌊b.t * s⌋ : ℝ) - b.t * (s : ℤ)) / b.width μ| ≤ _
  rw [Int.cast_natCast, abs_div, abs_of_pos (b.sc_tight_width_pos μ), ← one_div]
  exact div_le_div_of_nonneg_right (sc_tight_round_dist _) (b.sc_tight_width_pos μ).le

private theorem sc_central_end_profile {H : ℝ → ℝ} (hH : Continuous H) {Y : ℕ → ℝ}
    (hY : Tendsto Y atTop (𝓝 0)) {k η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, H 0 - η < H (Y j / k) := by
  have hlim : Tendsto (fun j => H (Y j / k)) atTop (𝓝 (H 0)) :=
    (hH.continuousAt (x := 0)).tendsto.comp (by simpa only [zero_div] using hY.div_const k)
  exact hlim.eventually_const_lt (sub_lt_self _ hη)

private theorem sc_central_eventually_small_walk_tail (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    {a D ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ j in atTop, D * Real.exp (-(a * ((n j ^ 2 : ℕ) : ℝ))) ≤ ε := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsquare := ((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hnR).const_mul_atTop ha
  have hlimexp : Tendsto (fun j => D * Real.exp (-(a * ((n j : ℝ) ^ 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsquare).const_mul D
  filter_upwards [hlimexp.eventually_lt_const hε] with j hj
  simpa only [Nat.cast_pow] using hj.le

private theorem sc_central_profile_upper_part1 (μ : PtNorm (1 : ℕ)) (ρ : ℝ) (c : ℕ → ScStripFrame)
    (ht : ∀ (j : ℕ), |(c j).t| ≤ (2 : ℝ)) (N : ℕ → ℕ) (h d : ℝ) (mode : ScPenaltyChoice) (lam : ℝ)
    (U : ℕ → Config (1 : ℕ) → C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) (H : ℝ → ℝ)
    (hconv : ConvexOn ℝ univ H) :
    let ξ : ℝ := match mode with
        | ScPenaltyChoice.symm M => M * lam
        | ScPenaltyChoice.asymm δ => (((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 :
            ℝ) (1 : ℝ)) - δ) * lam / d
    let η : ℝ := (H (0 : ℝ) - (2 : ℝ) * ξ) / (5 : ℝ)
    let φ : ℕ → Fin (2 : ℕ) → ℝ → ℝ := fun (j : ℕ) ↦ (c j).penalty μ mode lam
    ∀ (q : ℝ)
      (_hscale : ∀ (j : ℕ), q * (↑(c j).n : ℝ) ^ ρ ≤ (c j).Q ∧ q * (c j).Q ≤ (c j).width μ ∧ |(c
          j).secant μ| + (c j).Q / (c j).width μ ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) →
          ℝ) (pt2 (0 : ℝ) (1 : ℝ)))
      (_hp : ∀ (j : ℕ), |(c j).secant μ| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2
          (0 : ℝ) (1 : ℝ))) (C : ℝ) (_hC : (0 : ℝ) < C) (k : ℕ) (_hk : (0 : ℕ) < k)
      (_hr : (1 : ℝ) < (↑k : ℝ) * h)
      (_hRsmall : C * ((↑k : ℝ) * h) ^ ((1 : ℝ) - ρ / (2 : ℝ)) < (↑k : ℝ) * η),
    let s : ℕ → ℕ := fun (j : ℕ) ↦ k * N j
    let r : ℝ := (↑k : ℝ) * h
    let R : ℝ := C * r ^ ((1 : ℝ) - ρ / (2 : ℝ))
    ∀ (_hR : (0 : ℝ) < R),
    let v : ℕ → Vertex (1 : ℕ) := fun (j : ℕ) ↦ vtx (↑(s j) : ℤ) ⌊(c j).t * (↑(s j) : ℝ)⌋
    let Y : ℕ → Vertex (1 : ℕ) → ℝ := fun (j : ℕ) ↦ scCoordY (c j).t ((c j).width μ)
    let W : ℕ → Config (1 : ℕ) → ℝ := fun (j : ℕ) (ω : Config (1 : ℕ)) ↦ (c j).reduced μ (0 :
        Vertex (1 : ℕ)) (v j) (↑(passageTime ω (0 : Vertex (1 : ℕ)) (v j)) : ℝ)
    ∀ (_hvY : ∀ (j : ℕ), |Y j (v j)| ≤ ((c j).width μ)⁻¹)
      (_hY₀ : ∀ (j : ℕ), Y j (0 : Vertex (1 : ℕ)) = (0 : ℝ)) (Dtrim : ℝ),
    let T : ℕ → ℕ → Vertex (1 : ℕ) := fun (j l : ℕ) ↦ scCentralOrigin (c j) (N j) l
    let Trim : ℕ → ℕ → Set (Config (1 : ℕ)) := fun (j l : ℕ) ↦ scCentralTrimBad (c j) μ (T j l) (N
        j) (φ j) (3 : ℕ) Dtrim
    ∀ (L : ℝ),
    let Loc : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ∃ (i : ℤ) (m : ℤ),
        |(c j).startHeight μ i| ≤ (1 : ℝ) ∧ |(c j).endHeight μ (s j) m| ≤ (1 : ℝ) ∧ ∃ (p :
        (latticeGraph (1 : ℕ)).Walk ((0 : Vertex (1 : ℕ)) + vtx (0 : ℤ) i) ((0 : Vertex (1 : ℕ)) +
        vtx (↑(s j) : ℤ) m)), (c j).reduced μ ((0 : Vertex (1 : ℕ)) + vtx (0 : ℤ) i) ((0 : Vertex
        (1 : ℕ)) + vtx (↑(s j) : ℤ) m) (↑(walkCost ω p) : ℝ) ≤ R ∧ ∃ u ∈ p.support, (0 : Vertex (1
        : ℕ)).1 ≤ u.1 ∧ u.1 ≤ (0 : Vertex (1 : ℕ)).1 + (↑(s j) : ℤ) ∧ L < |scCoordY (c j).t ((c
        j).width μ) (u - (0 : Vertex (1 : ℕ)))|}
    let FieldBad : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ∃ z ∈
        scCentralWindow (L + (1 : ℝ)), η < |(U j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z - H
        (z.ofLp (1 : Fin (2 : ℕ)) - z.ofLp (0 : Fin (2 : ℕ)))|}
    let E : ℕ → ℕ → Set (Config (1 : ℕ)) := fun (j l : ℕ) ↦ translate (T j l) ⁻¹' FieldBad j
    let K : Finset ℕ := Finset.range k
    let TR : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ ⋃ l ∈ K, Trim j l
    let FL : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ ⋃ l ∈ K, E j l
    ∀ (a : ℝ) (_ha : (0 : ℝ) < a),
    let Cheap : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ∃ (u : Vertex (1 :
        ℕ)) (p : (latticeGraph (1 : ℕ)).Walk (0 : Vertex (1 : ℕ)) u), p.IsPath ∧ (c j).n ^ (2 : ℕ)
        ≤ p.length ∧ (↑(walkCost ω p) : ℝ) ≤ a * (↑p.length : ℝ)}
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    let B : ℝ := (r + (1 : ℝ)) * (slopeCost μ (0 : ℝ) + (2 : ℝ) * V) + V + R
    let M : ℝ := max (B / a) ((2 : ℝ) * (r + (1 : ℝ)) + (2 : ℝ))
    ∀ (m : ℕ) (_hm : M ≤ (↑m : ℝ)) (j : ℕ)
      (_hjready : m ≤ (c j).n ∧ (c j).width μ ≤ (1 : ℝ) * (↑(c j).n : ℝ) ∧ (2 : ℕ) ≤ s j ∧ (↑(s j)
          : ℝ) ≤ ((↑k : ℝ) * h + (1 : ℝ)) * (↑(c j).n : ℝ)) (_hjQn : (c j).Q ≤ (↑(c j).n : ℝ))
      (_hjw : (1 : ℝ) ≤ (c j).width μ) (_hjend : H (0 : ℝ) - η < H (Y j (v j) / (↑k : ℝ)))
      (_hjerror : Dtrim * Real.log ((2 : ℝ) + (↑(c j).n : ℝ)) ^ (2 : ℕ) / (c j).Q ≤ η)
      (_hjpen : φ j (0 : Fin (2 : ℕ)) (0 : ℝ) + φ j (1 : Fin (2 : ℕ)) (0 : ℝ) < (2 : ℝ) * ξ + η),
    let b : ScStripFrame := c j
    ∀ (ω : Config (1 : ℕ))
      (_hrepω : ∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin (2 : ℕ))), b.penalized μ (0 : Vertex (1 : ℕ))
          (N j) (φ j) (translate (T j l) ω) z = (↑((U j (translate (T j l) ω) : EuclideanSpace ℝ
          (Fin (2 : ℕ)) → ℝ) z) : EReal))
      (p : (latticeGraph (1 : ℕ)).Walk (0 : Vertex (1 : ℕ)) (v j)) (_hpPath : p.IsPath)
      (_hpCost : walkCost ω p = passageTime ω (0 : Vertex (1 : ℕ)) (v j)) (_hcostω : ¬R < W j ω)
      (_hlocω : ω ∉ Loc j) (_htrimω : ω ∉ TR j) (_hfieldω : ω ∉ FL j) (_hcheapω : ω ∉ Cheap j)
      (_hpRed : b.reduced μ (0 : Vertex (1 : ℕ)) (v j) (↑(walkCost ω p) : ℝ) ≤ R),
    False := by
  intro ξ η φ q hscale hp C hC k hk hr hRsmall s r R hR v Y W hvY hY₀ Dtrim T Trim L Loc FieldBad
    E K TR FL a ha Cheap V B M m hm j hjready hjQn hjw hjend hjerror hjpen b ω hrepω p hpPath
      hpCost hcostω hlocω htrimω hfieldω hcheapω hpRed
  have hphysical := sc_central_walk_cost_le_linear b μ (s j) (ht j) hR.le
    hjready.2.2.2 hjQn (hp j) hpRed
  have hn1 : (1 : ℝ) ≤ b.n := by exact_mod_cast b.hn
  have hnM : M ≤ (b.n : ℝ) := hm.trans (by exact_mod_cast hjready.1)
  have hpLen := sc_central_short_minimizer b ω p hpPath ha ((le_max_left _ _).trans hnM)
    hphysical hcheapω
  have hwin (u : Vertex 1) (hu : u ∈ p.support) (hu₀ : 0 ≤ u.1) (hu₁ : u.1 ≤ (s j : ℤ)) :
      |Y j u| ≤ L := by
    by_contra! h
    apply hlocω
    have hEnd : |b.endHeight μ (s j) ⌊b.t * s j⌋| ≤ 1 := by
      change |Y j (v j)| ≤ 1
      exact (hvY j).trans (inv_le_one_of_one_le₀ hjw)
    let p' : (latticeGraph 1).Walk (0 + vtx 0 0) (0 + v j) :=
      p.copy (by rw [zero_add]; rfl) (zero_add _).symm
    refine ⟨0, ⌊b.t * s j⌋, by simp [ScStripFrame.startHeight], hEnd, p', ?_,
      u, by simpa [p'] using hu, ?_⟩
    · simpa only [p', v, zero_add, CurvatureVariance.Infra.Geodesics.walkCost_copy,
        show vtx 0 0 = (0 : Vertex 1) by rfl] using hpRed
    · simpa only [Prod.fst_zero, zero_add, sub_zero] using And.intro hu₀ (And.intro hu₁ h)
  let Ecost := η + (φ j 0 0 + φ j 1 0) + Dtrim * Real.log (2 + b.n) ^ 2 / b.Q
  have hpieces : ∀ l < k, ∀ {u u' : Vertex 1} (γ : (latticeGraph 1).Walk u u'),
      u.1 = (l * N j : ℕ) → u'.1 = ((l + 1) * N j : ℕ) →
      (∀ z ∈ γ.support, z ∈ p.support) →
      H (Y j u' - Y j u) - Ecost ≤ b.reduced μ u u' (walkCost ω γ : ℝ) := by
    intro l hl u u' γ hu hu' hsub
    have hlK : l ∈ K := Finset.mem_range.mpr hl
    have hbadTrim : ω ∉ Trim j l := fun h =>
      htrimω (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hlK, h⟩⟩)
    have hbadField : translate (T j l) ω ∉ FieldBad j := fun h =>
      hfieldω (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hlK, h⟩⟩)
    have hfield : ∀ z ∈ scCentralWindow (L + 1),
        ((H (z 1 - z 0) - η : ℝ) : EReal) ≤ b.penalized μ (T j l) (N j) (φ j) ω z := by
      intro z hz
      rw [← sc_central_penalized_translate, hrepω l z, EReal.coe_le_coe_iff]
      have h := le_of_not_gt (fun h => hbadField ⟨z, hz, h⟩)
      have hd' := neg_abs_le (U j (translate (T j l) ω) z - H (z 1 - z 0))
      linarith only [h, hd']
    have hcol : (l * N j : ℕ) ≤ s j := Nat.mul_le_mul_right _ hl.le
    have hcol' : ((l + 1) * N j : ℕ) ≤ s j := Nat.mul_le_mul_right _ hl
    obtain ⟨ho₁, ho₂⟩ := sc_central_origin_box b (ht j) hn1
      ((le_max_right (B / a) _).trans hnM) hjready.2.2.2 hcol
    exact sc_central_piece_lower b μ (N j) l 3 (φ j) ω H L Dtrim η hjw hbadTrim hfield γ hu hu'
      (hwin u (hsub _ γ.start_mem_support) (by rw [hu]; positivity) (by rw [hu]; exact_mod_cast
        hcol))
      (hwin u' (hsub _ γ.end_mem_support) (by rw [hu']; positivity) (by rw [hu']; exact_mod_cast
        hcol'))
      (fun z hz => sc_central_support_box p hpLen ho₁ ho₂ z (hsub z hz))
  have hav := sc_central_walk_average b μ ω (N j) H hconv (Y j) Ecost (· ∈ p.support) k hk
    hpieces p rfl (show (v j).1 = (k * N j : ℕ) from rfl) (fun _ h => h)
  rw [hY₀, sub_zero] at hav
  have hbottom : η ≤ H (Y j (v j) / k) - Ecost := by
    dsimp only [Ecost, η] at *
    linarith only [hjend, hjpen, hjerror]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hbottom (Nat.cast_nonneg k)).trans
    (hav.trans hpRed))) hRsmall

theorem sc_central_profile_upper
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (H : ℝ → ℝ) (hH : Continuous H) (hconv : ConvexOn ℝ univ H)
    (hprofile : ∀ᵐ f : C(EuclideanSpace ℝ (Fin 2), ℝ) ∂(Λ : Measure _),
      ∀ z, f z = H (z 1 - z 0)) :
    H 0 ≤ 2 * (match mode with
      | .symm M => M * lam
      | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) := by
  classical
  let ξ := match mode with
    | .symm M => M * lam
    | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d
  change H 0 ≤ 2 * ξ
  by_contra! hgap
  let η := (H 0 - 2 * ξ) / 5
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by norm_num)
  let φ (j : ℕ) := (c j).penalty μ mode lam
  have hpenlim : Tendsto (fun j => φ j 0 0 + φ j 1 0) atTop (𝓝 (ξ + ξ)) := by
    have hzero (i : Fin 2) : Tendsto (fun j => φ j i 0) atTop (𝓝 ξ) := by
      cases mode <;> exact sc_penalty_at_zero_tendsto μ c d hd _ lam hlam hmode i
    exact (hzero 0).add (hzero 1)
  have hpenupper := hpenlim.eventually_lt_const (show ξ + ξ < 2 * ξ + η by linarith only [hη])
  obtain ⟨q, hq, hscale⟩ :=
    sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA (fun j => (hx j).1) hQ
  have hQtop : Tendsto (fun j => (c j).Q) atTop atTop :=
    tendsto_atTop_mono (fun j => (hscale j).1)
      (((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop hq)
  have hwtop : Tendsto (fun j => (c j).width μ) atTop atTop :=
    tendsto_atTop_mono (fun j => (hscale j).2.1) (hQtop.const_mul_atTop hq)
  have hp (j : ℕ) : |(c j).secant μ| ≤ μ.val (pt2 0 1) := by
    have := (div_pos (c j).hQ ((c j).sc_tight_width_pos μ)).le
    linarith only [this, (hscale j).2.2]
  obtain ⟨C, hC, hquant⟩ := sc_central_chord_quantile F hexp hatom P hP μ hμ ρ hρ hρ' c A x
    ht hA (fun j => (hx j).1) hreg hQ hQtop hwtop hp
  obtain ⟨k, hk, hr, hRsmall⟩ := sc_central_exists_long_chord hρ hh (C := C) hη
  let s (j : ℕ) := k * N j
  let r := (k : ℝ) * h
  let R := C * r ^ (1 - ρ / 2)
  have hR : 0 < R := mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _)
  let v (j : ℕ) := vtx (s j) ⌊(c j).t * s j⌋
  let Y (j : ℕ) := scCoordY (c j).t ((c j).width μ)
  let W (j : ℕ) (ω : Config 1) :=
    (c j).reduced μ 0 (v j) (passageTime ω 0 (v j) : ℝ)
  have hs : Tendsto (fun j => (s j : ℝ) / (c j).n) atTop (𝓝 r) := by
    simpa only [s, r, Nat.cast_mul, mul_div_assoc] using hN.const_mul (k : ℝ)
  have hquant' : ∀ᶠ j in atTop, P {ω | R < W j ω} ≤ ENNReal.ofReal (Real.exp (-3)) :=
    hquant s r hr hs
  have hvY (j : ℕ) : |Y j (v j)| ≤ ((c j).width μ)⁻¹ :=
    sc_central_end_height (c j) μ (s j)
  have hY₀ (j : ℕ) : Y j 0 = 0 := by simp [Y, scCoordY]
  have hYlim : Tendsto (fun j => Y j (v j)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero (fun _ => abs_nonneg _) hvY (tendsto_inv_atTop_zero.comp hwtop)
  have hHend : ∀ᶠ j in atTop, H 0 - η < H (Y j (v j) / k) := sc_central_end_profile hH hYlim hη
  have hstrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨κ, _, _, hκ, _, _, hderiv⟩ :=
    sc_penalty_estimates μ hstrict c ht hw d hd mode lam hlam hlam₁ hmode
  obtain ⟨Dtrim, hDtrim, htrim⟩ :=
    sc_measure_trim_bad_le_of_atom_lt_half F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
      hatom) P hP μ hμ κ hκ 3 (by decide)
  have herror := sc_central_trim_error_small c hn hq hρ (fun j => (hscale j).1) hDtrim hη
  let ε : ℝ := 1 / 8
  have hε : 0 < ε := by norm_num [ε]
  let εk : ℝ := ε / k
  have hεk : 0 < εk := div_pos hε (Nat.cast_pos.mpr hk)
  have hkε : (k : ℝ) * εk = ε := by dsimp [εk]; field_simp
  let T (j l : ℕ) := scCentralOrigin (c j) (N j) l
  let Trim (j l : ℕ) := scCentralTrimBad (c j) μ (T j l) (N j) (φ j) 3 Dtrim
  have htrimSmall : ∀ᶠ j in atTop, ∀ l, P (Trim j l) ≤ ENNReal.ofReal εk := by
    have hinv : Tendsto (fun j => (2 + (c j).n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j => show ((c j).n : ℝ) ≤ 2 + (c j).n by
        linarith)
        (tendsto_natCast_atTop_atTop.comp hn))
    filter_upwards [hderiv, (sc_tight_eventually_scale μ c N hh hn hw hN 0 zero_lt_one),
      hinv.eventually_lt_const hεk] with j hder hj hinvj
    intro l
    exact (htrim (c j) (T j l) (N j) hj.2.2.1 (φ j)
      (fun i a => ((hder i).2.1 a).2.1.differentiableAt)
      (fun i a => ((hder i).2.1 a).2.2.2)).trans (ENNReal.ofReal_le_ofReal hinvj.le)
  obtain ⟨L, e, n₀, hL, he, _, hloc⟩ :=
    sc_measure_exists_low_cost_walk_leaves_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      X₀ (r + 1) hX₀ (by linarith only [hr]) 1 R ε zero_lt_one hR hε
  let Loc (j : ℕ) : Set (Config 1) := {ω | ∃ (i m : ℤ),
    |(c j).startHeight μ i| ≤ 1 ∧ |(c j).endHeight μ (s j) m| ≤ 1 ∧
    ∃ p : (latticeGraph 1).Walk (0 + vtx 0 i) (0 + vtx (s j) m),
      (c j).reduced μ (0 + vtx 0 i) (0 + vtx (s j) m) (walkCost ω p : ℝ) ≤ R ∧
      ∃ u ∈ p.support, (0 : Vertex 1).1 ≤ u.1 ∧ u.1 ≤ (0 : Vertex 1).1 + (s j : ℤ) ∧
        L < |scCoordY (c j).t ((c j).width μ) (u - 0)|}
  have hlocSmall : ∀ᶠ j in atTop, P (Loc j) ≤ ENNReal.ofReal ε := by
    filter_upwards [sc_tight_eventually_scale μ c s (zero_lt_one.trans hr) hn hw hs n₀ he]
      with j hj
    exact hloc (c j) (A j) (x j) hj.1 (hA j) (hx j).1 (hx j).2 (ht j) (hreg j) (hQ j)
      hj.2.1 0 (s j) hj.2.2.1 hj.2.2.2
  let FieldBad (j : ℕ) : Set (Config 1) :=
    {ω | ∃ z ∈ scCentralWindow (L + 1), η < |U j ω z - H (z 1 - z 0)|}
  have hfieldSmall : ∀ᶠ j in atTop, P (FieldBad j) ≤ ENNReal.ofReal εk :=
    ENNReal.tendsto_nhds_zero.mp
      (sc_central_profile_window ⟨P, inferInstance⟩ U hU Λ hlim H hH hprofile
        _ (sc_central_window_isCompact _) η hη) _ (ENNReal.ofReal_pos.mpr hεk)
  let E (j l : ℕ) := (translate (T j l)) ⁻¹' FieldBad j
  let K := Finset.range k
  let TR (j : ℕ) := ⋃ l ∈ K, Trim j l
  let FL (j : ℕ) := ⋃ l ∈ K, E j l
  have htr : ∀ᶠ j in atTop, P (TR j) ≤ ENNReal.ofReal ε := htrimSmall.mono fun j hj => by
    simpa only [TR, K, Finset.card_range, hkε] using
      sc_central_measure_finset P K (Trim j) εk (fun l _ => hj l)
  have hfl : ∀ᶠ j in atTop, P (FL j) ≤ ENNReal.ofReal ε := hfieldSmall.mono fun j hj => by
    simpa only [FL, K, Finset.card_range, hkε] using sc_central_measure_finset P K (E j) εk
      (fun l _ => ((IsIIDWeights.measurePreserving_translate hP (T j l)).measure_preimage_le
        _).trans hj)
  have hatom0 := zero_atom_lt_bondCriticalProb_of_minWeight hatom
  obtain ⟨a, a', D, ha, ha', _, hcheap⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hatom0
  let Cheap (j : ℕ) : Set (Config 1) := {ω | ∃ (u : Vertex 1) (p : (latticeGraph 1).Walk 0 u),
    p.IsPath ∧ (c j).n ^ 2 ≤ p.length ∧ (walkCost ω p : ℝ) ≤ a * p.length}
  have hcheapSmall : ∀ᶠ j in atTop, P (Cheap j) ≤ ENNReal.ofReal ε :=
    (sc_central_eventually_small_walk_tail (fun j => (c j).n) hn ha' hε).mono fun j hj =>
      (hcheap P hP 0 ((c j).n ^ 2)).trans (ENNReal.ofReal_le_ofReal hj)
  have hQn : ∀ᶠ j in atTop, (c j).Q ≤ ((c j).n : ℝ) := by
    filter_upwards [hw.eventually_lt_const hq] with j hj
    have hn₀ : 0 < ((c j).n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (c j).hn)
    have h := (div_lt_iff₀ hn₀).mp hj
    exact le_of_lt ((lt_of_mul_lt_mul_left ((hscale j).2.1.trans_lt h) hq.le))
  let V := μ.val (pt2 0 1)
  let B := (r + 1) * (slopeCost μ 0 + 2 * V) + V + R
  let M := max (B / a) (2 * (r + 1) + 2)
  obtain ⟨m, hm⟩ := exists_nat_ge M
  have hready := sc_tight_eventually_scale μ c s (zero_lt_one.trans hr) hn hw hs m zero_lt_one
  have hall := hquant'.and (hlocSmall.and (htr.and (hfl.and hcheapSmall)))
  obtain ⟨j, hj, hjready, hjQn, hjw, hjend, hjerror, hjpen, hjrepr⟩ :=
    (hall.and (hready.and (hQn.and ((hwtop.eventually_ge_atTop 1).and
      (hHend.and (herror.and (hpenupper.and hrepr))))))).exists
  obtain ⟨hjquant, hjloc, hjtr, hjfl, hjcheap⟩ := hj
  let b := c j
  let Bad := {ω | R < W j ω} ∪ (Loc j ∪ (TR j ∪ (FL j ∪ Cheap j)))
  have hb : P Bad < 1 := sc_central_good_probability P _ _ _ _ _
    hjquant hjloc hjtr hjfl hjcheap
  have hae : ∀ᵐ ω ∂P,
      (∀ l : ℕ, ∀ z, b.penalized μ 0 (N j) (φ j) (translate (T j l) ω) z =
        (U j (translate (T j l) ω) z : EReal)) ∧
      (∃ p : (latticeGraph 1).Walk 0 (v j), p.IsPath ∧ walkCost ω p = passageTime ω 0 (v j)) := by
    refine Eventually.and (ae_all_iff.mpr fun l =>
      (IsIIDWeights.measurePreserving_translate hP (T j l)).quasiMeasurePreserving.ae hjrepr) ?_
    exact (CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
      le_rfl F hatom0 P hP).mono fun _ hg => hg 0 (v j)
  obtain ⟨ω, ⟨hrepω, p, hpPath, hpCost⟩, hGood⟩ := sc_central_exists_good P hae Bad hb
  obtain ⟨hcostω, hlocω, htrimω, hfieldω, hcheapω⟩ :
      ¬ R < W j ω ∧ ω ∉ Loc j ∧ ω ∉ TR j ∧ ω ∉ FL j ∧ ω ∉ Cheap j := by
    simpa only [Bad, mem_union, not_or, mem_ofPred_eq] using hGood
  have hpRed : b.reduced μ 0 (v j) (walkCost ω p : ℝ) ≤ R := hpCost.symm ▸ le_of_not_gt hcostω
  exact sc_central_profile_upper_part1 μ ρ c ht N h d mode lam U H hconv q hscale hp C hC k hk hr
    hRsmall hR hvY hY₀ Dtrim L a ha m hm j hjready hjQn hjw hjend hjerror hjpen ω hrepω p hpPath
    hpCost hcostω hlocω htrimω hfieldω hcheapω hpRed

end FPPLattice

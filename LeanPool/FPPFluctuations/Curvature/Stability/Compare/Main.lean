/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Typical
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Geometry
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Counting
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Substitute
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Scales
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional sparse comparison on a prescribed partition, pl:2814–2850. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The statement assumed as `h_scaleW_ratio_of_useful` in
`compare_partition_of_useful_of_inputs`. -/
private abbrev ScaleWRatioOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
          scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t

/-- The statement assumed as `h_crossing_typical_pieces_of_useful` in
`compare_partition_of_useful_of_inputs`. -/
private abbrev CrossingTypicalPiecesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
          (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
            ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
          ∀ (h : ℝ) (G : Set (Edge 1)),
          let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
              IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
              x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
              2 * ((Finset.range m).filter fun j =>
                |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
                -(B * scaleR μ (s / m : ℕ) t) ≤
                  segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                    tangentLine μ t (deriv (slopeCost μ) t)
                      (π.getVert (firstHitIndex π (cut (j + 1))) -
                        π.getVert (firstHitIndex π (cut j)))).card < m}
          (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
          P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m)))

/-- The statement assumed as `h_scaleR_growth` in `compare_partition_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `compare_partition_of_useful_of_inputs`. -/
private abbrev ComparePartitionOfUsefulOfInputsConclusion (F : Measure ℝ≥0)
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar →
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
    ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
    ∀ (a : ℤ) (h : ℝ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
    (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
      ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
    (∀ j < m, ∀ h' : ℝ, |h' - h| + L₀ * scaleW μ (s / m : ℕ) t ≤ 2 * R * scaleW μ s t →
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' Adm B L₀ (s / m) (cut j) (cut (j + 1) - cut j).toNat)) →
    ∀ {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
      (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
      (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
    (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
    Measurable Z →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      (avail k ω ↔ avail k ω')) →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      ω ≤ ω' → val k ω ≤ val k ω') →
    (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
      (∃ j < m, x.1 = cut j ∧ y.1 = cut (j + 1)) →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s t)) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
    (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      Z ω = Z ω') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
      {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
        ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
          IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
      ENNReal.ofReal (C * (m : ℝ) ^ (-γ))

/-- The proof of `compare_partition_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem compare_partition_of_useful_of_inputs_core
    (h_scaleW_ratio_of_useful : ScaleWRatioOfUsefulInput)
    (h_crossing_typical_pieces_of_useful : CrossingTypicalPiecesOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ComparePartitionOfUsefulOfInputsConclusion F P μ := by
  unfold ComparePartitionOfUsefulOfInputsConclusion
  obtain ⟨η, C1, hη, hη', hC1, hratio⟩ := h_scaleW_ratio_of_useful F hU P hP μ hμ
  obtain ⟨B, c2, C2, hB, hc2, hC2, m2, htyp⟩ :=
    h_crossing_typical_pieces_of_useful F hU P hP μ hμ
  obtain ⟨c3, hc3, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let γ := η / 10
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγ' : γ ≤ 1 / 4 := by dsimp only [γ]; linarith only [hη']
  refine ⟨γ, B, hγ, hB.le, ?_⟩
  intro L pstar hp
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * |L| + 1)
  have hD₀ : 0 < D := by
    exact_mod_cast ((show (0 : ℝ) < 2 * |L| + 1 by positivity).trans hD)
  obtain ⟨m3, hm3⟩ := exists_nat_gt (((|L| + 1) / c3 ^ 2) ^ (5 : ℕ))
  let C := C2 * c2⁻¹ + 2 * D * Real.sqrt (10 * C1 / pstar)
  refine ⟨C, 2, by dsimp only [C]; positivity, by norm_num, max 1 (max m2 m3), ?_⟩
  intro t ht Adm hL m hm s hs R hR hRm d hd hd' a h cut hcut₀ hcutₘ hcut hbox ι _ src tgt wk avail
    val U Z
    havail hval hUm hZm havel hmono hsubst hmin hZ
  let l := s / m
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := hm₁
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hmR₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hs₀ : 0 < s := by
    have hh : 2 * m ≤ s := by exact_mod_cast hs
    omega
  have hs' : 2 * m ≤ s := by exact_mod_cast hs
  have hm2 : m2 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3' : (m3 : ℝ) ≤ m := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hm) : m3 ≤ m)
  have hL₀ : 0 ≤ L := by linarith only [hB, hL]
  have hDL : 2 * L < D := by
    rw [abs_of_nonneg hL₀] at hD
    linarith only [hD]
  have hsize : |L| + 1 ≤ c3 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 5) := by
    have hpos : 0 ≤ (|L| + 1) / c3 ^ 2 := by positivity
    have hpw := Real.rpow_le_rpow (pow_nonneg hpos 5) (hm3.le.trans hm3')
      (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast hpos (by norm_num : (5 : ℕ) ≠ 0)] at hpw
    simpa only [mul_comm (c3 ^ 2), one_div, Nat.cast_ofNat] using
      (div_le_iff₀ (sq_pos_of_pos hc3)).mp hpw
  obtain ⟨hl, hl₁, hls, _, _⟩ := compare_length_ratio hm₀ hs'
  obtain ⟨hbelow, habove, _⟩ := hgrowth t ht l s hl₁ hls
  obtain ⟨hW, hQ, hTW, hN, hq⟩ :=
    compare_grid_scale_bounds μ t hm₀ hs' hc3 hC1 hη hη' hR hd hsize hbelow habove
      (hratio t ht l s hl₁ hls) hd'
  have hRγ : R ≤ (m : ℝ) ^ ((1 : ℝ) / 4) :=
    hRm.trans (Real.rpow_le_rpow_of_exponent_le hmR₁ hγ')
  let W := scaleW μ l t
  let T := R * scaleW μ s t
  let S := bandBox t h a s (2 * R * scaleW μ s t)
  let I := compareGrid m T W L
  let len (i : ℕ × ℤ) := (cut (i.1 + 1) - cut i.1).toNat
  let center (i : ℕ × ℤ) := h + (i.2 : ℝ) * W
  let S' (i : ℕ × ℤ) := bandBox t (center i) (cut i.1) (len i) (L * W)
  let K (i : ℕ × ℤ) := (compare_bandBox_finite t (center i) (cut i.1) (len i) (L * W)).toFinset
  let E (i : ℕ × ℤ) := boxEvent μ t (center i) Adm B L l (cut i.1) (len i)
  let Ai (i : ℕ × ℤ) := comparePartEvent wk avail val U Z μ t (center i) B d l (cut i.1) (cut (i.1
    + 1))
  let A := compareWitnessEvent wk avail val U Z μ t h R d a s
  let Bad := compareAtypicalEvent μ t h B s m a cut S
  let H : Set (Config 1) := {ω | U ω < Z ω - d}
  let J (ω : Config 1) := (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω
  let M := Measure.infinitePi fun _ : Edge 1 => F
  have hPM : P = M := Infra.FPP.IsIIDWeights.eq_infinitePi hP
  obtain ⟨hBadloc, hBad⟩ :
      (∀ ω ω' : Config 1, (∀ e ∈ S, ω e = ω' e) → (ω ∈ Bad ↔ ω' ∈ Bad)) ∧
        M Bad ≤ ENNReal.ofReal (C2 * Real.exp (-(c2 * m))) := by
    rw [← hPM]
    exact htyp t ht s m hm2 hl a cut hcut₀ hcutₘ hcut h S
  have hAm : MeasurableSet A := compare_witnessEvent_measurable wk avail val U Z
    havail hval hUm hZm μ t h R d a s
  have hBadm : MeasurableSet Bad := compare_atypical_measurable μ t h B s m a cut S
  have hHm : MeasurableSet H := measurableSet_lt hUm (hZm.sub_const d)
  have hAim i : MeasurableSet (Ai i) := compare_partEvent_measurable wk avail val U Z
    havail hval hUm hZm μ t (center i) B d l (cut i.1) (cut (i.1 + 1))
  have hcut' (j : ℕ) (hj : j < m) : cut j < cut (j + 1) := by
    have hlen : 0 < ((cut (j + 1) - cut j : ℤ) : ℝ) :=
      (div_pos (by exact_mod_cast hs₀) (by positivity)).trans_le (hcut j hj).1
    exact sub_pos.mp (by exact_mod_cast hlen)
  have hcutmono : Monotone (fun j : Fin (m + 1) => cut j) :=
    (Fin.strictMono_iff_lt_succ.mpr fun j => hcut' j j.isLt).monotone
  have hi (i) (hiI : i ∈ I) : i.1 < m := ((compare_mem_grid hW hL₀ i).mp hiI).1
  have hend (i) (hiI : i ∈ I) : cut i.1 + len i = cut (i.1 + 1) := by
    unfold len
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hcut' _ (hi i hiI)).le), add_sub_cancel]
  have hcenter (i) (hiI : i ∈ I) : |center i - h| + L * W ≤ 2 * R * scaleW μ s t := by
    simpa only [center, add_sub_cancel_left, T, mul_assoc] using
      ((compare_mem_grid hW hL₀ i).mp hiI).2
  have hsubset (i) (hiI : i ∈ I) : S' i ⊆ S := by
    refine compare_bandBox_subset ?_ ?_ (hcenter i hiI)
    · rw [← hcut₀]
      exact hcutmono (Fin.zero_le (⟨i.1, by have := hi i hiI; omega⟩ : Fin (m + 1)))
    · rw [hend i hiI, ← hcutₘ]
      exact hcutmono (Fin.le_last (⟨i.1 + 1, by have := hi i hiI; omega⟩ : Fin (m + 1)))
  have hK (i) : (↑(K i) : Set (Edge 1)) = S' i := Set.Finite.coe_toFinset _
  have hlocal (i) : IsDeterminedOutside (↑(K i) : Set (Edge 1))ᶜ (E i) := by
    rw [hK]
    intro ξ ζ hξ
    exact compare_boxEvent_congr μ t (center i) Adm B L l (cut i.1) (len i)
      (fun e he => hξ e (not_not.mpr he))
  have hJ : ∀ᵐ ω ∂M, J ω := hPM ▸ hmin
  have hAE := ae_ae_refill (fun _ : Edge 1 => F) S hJ
  rw [hPM]
  filter_upwards [hAE] with ω hω
  have hfibre : ∀ i ∈ I, ∀ ξ ζ : Config 1, (∀ e ∉ S, ξ e = ζ e) → ζ ≤ ξ →
      J ξ → J ζ → ξ ∈ H ∨ ξ ∈ Ai i ∧ ζ ∈ E i → ζ ∈ H := by
    intro i hiI ξ ζ hagree hle hξ hζ hcases
    have hz : Z ξ = Z ζ := hZ ξ ζ hagree
    rcases hcases with hlow | ⟨hpart, hbox'⟩
    · obtain ⟨k, hk, hv⟩ := hξ.2
      have hh := (hζ.1 k ((havel k ξ ζ hagree).mp hk)).trans
        ((hmono k ζ ξ (fun e he => (hagree e he).symm) hle).trans_eq hv)
      change U ξ < Z ξ - d at hlow
      change U ζ < Z ζ - d
      linarith only [hh, hlow, hz]
    · have hp' : ξ ∈ comparePartEvent wk avail val U Z μ t (center i) B d l
          (cut i.1) (cut i.1 + len i) := by rwa [hend i hiI]
      apply compare_part_forces_threshold wk avail val U Z Adm μ t (center i) B L d l
        (cut i.1) (len i) S (hsubset i hiI) ?_ hagree hle
        (fun k => (havel k ξ ζ hagree).mp) hζ.1 hz hq hp' hbox'
      intro k x y p q r hw hx hy
      exact hsubst k x y p q r hw ⟨i.1, hi i hiI, hx, (hend i hiI) ▸ hy⟩
  let colors := Finset.Ico (0 : ℤ) D
  let color (i : ℕ × ℤ) := i.2 % (D : ℤ)
  have hDℤ : (0 : ℤ) < D := by exact_mod_cast hD₀
  have hcolors (i : ℕ × ℤ) (_hi : i ∈ I) : color i ∈ colors :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hDℤ), Int.emod_lt_of_pos _ hDℤ⟩
  have hcount := compare_condOutside_mul_le_count F I colors color hcolors S K
    (fun i hiI => hK i ▸ hsubset i hiI)
    (fun i hiI j hjI hij hc => by
      rw [hK, hK]
      exact compare_grid_boxes_disjoint hcut' hW hDL (hi i hiI) (hi j hjI) hij hc)
    E Ai (A \ Bad) H (fun i _ => compare_boxEvent_measurable μ t (center i) Adm B L l (cut i.1)
      (len i))
    (fun i _ => hAim i) (hAm.diff hBadm) hHm (fun i _ => hlocal i)
    (fun i _ => compare_boxEvent_isLowerSet μ t (center i) Adm B L l (cut i.1) (len i))
    (fun i _ => Set.disjoint_left.mpr fun ξ hξ hHξ => (abs_le.mp hξ.1).1.not_gt
      (by change U ξ < Z ξ - d at hHξ; linarith only [hHξ]))
    J ω hω hfibre hp
    (fun i hiI => by
      change ENNReal.ofReal pstar ≤ M (E i)
      rw [← hPM]
      exact hbox i.1 (hi i hiI) (center i) (hcenter i hiI))
    ((m : ℝ) / 2)
    (fun ξ hξ => compare_count_parts wk avail val U Z μ t h R B L d a s m cut
      hcut₀ hcutₘ hcut' hs₀ hB.le hL₀ hW hRγ hQ hTW hξ.1 hξ.2)
  have hWT : W ≤ T := (le_mul_of_one_le_left hW.le (by linarith only [hL₀])).trans hTW
  have hcard := (compare_grid_card_le (m := m) hW hWT (L := L)).trans hN
  have hcc : colors.card = D := by simp [colors, Int.card_Ico]
  rw [hcc] at hcount
  have hgood := compare_sqrt_count_decay hmR₁ (Nat.cast_nonneg D) hC1 hRm hp
    (show 3 * γ ≤ η by dsimp only [γ]; linarith only [hη]) hcard hcount
  have hbad : (condOutside (fun _ : Edge 1 => F) S Bad ω).toReal ≤
      (C2 * c2⁻¹) * (m : ℝ) ^ (-γ) := by
    rw [compare_condOutside_eq_of_local F S Bad hBadloc]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (compare_exp_decay hmR₁ hc2 (hγ'.trans (by norm_num))) hC2.le)
  have hunion : condOutside (fun _ : Edge 1 => F) S A ω ≤
      condOutside (fun _ : Edge 1 => F) S (A \ Bad) ω + condOutside (fun _ : Edge 1 =>
        F) S Bad ω := by
    refine (condOutside_mono _ _ (show A ⊆ (A \ Bad) ∪ Bad by
      intro ξ hξ
      by_cases hh : ξ ∈ Bad
      · exact Or.inr hh
      · exact Or.inl ⟨hξ, hh⟩) _).trans ?_
    let ν := Measure.infinitePi (fun _ : Edge 1 => F)
    let r := refill S ω
    change ν (r ⁻¹' ((A \ Bad) ∪ Bad)) ≤ ν (r ⁻¹' (A \ Bad)) + ν (r ⁻¹' Bad)
    rw [preimage_union]
    exact measure_union_le _ _
  have hfin (B : Set (Config 1)) : condOutside (fun _ : Edge 1 => F) S B ω ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (condOutside_le_one _ _ _ _)
  have htotal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) hunion
  rw [ENNReal.toReal_add (hfin _) (hfin _)] at htotal
  change condOutside (fun _ : Edge 1 => F) S A ω ≤ _
  rw [← ENNReal.ofReal_toReal (hfin A)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  linarith only [htotal, hgood, hbad]

/-- The comparison estimate with short boxes aligned to the prescribed cuts. -/
theorem compare_partition_of_useful_of_inputs
    (h_scaleW_ratio_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
          scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t)
    (h_crossing_typical_pieces_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
          (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
            ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
          ∀ (h : ℝ) (G : Set (Edge 1)),
          let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
              IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
              x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
              2 * ((Finset.range m).filter fun j =>
                |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
                -(B * scaleR μ (s / m : ℕ) t) ≤
                  segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                    tangentLine μ t (deriv (slopeCost μ) t)
                      (π.getVert (firstHitIndex π (cut (j + 1))) -
                        π.getVert (firstHitIndex π (cut j)))).card < m}
          (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
          P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar →
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
    ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
    ∀ (a : ℤ) (h : ℝ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
    (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
      ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
    (∀ j < m, ∀ h' : ℝ, |h' - h| + L₀ * scaleW μ (s / m : ℕ) t ≤ 2 * R * scaleW μ s t →
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' Adm B L₀ (s / m) (cut j) (cut (j + 1) - cut j).toNat)) →
    ∀ {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
      (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
      (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
    (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
    Measurable Z →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      (avail k ω ↔ avail k ω')) →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      ω ≤ ω' → val k ω ≤ val k ω') →
    (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
      (∃ j < m, x.1 = cut j ∧ y.1 = cut (j + 1)) →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s t)) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
    (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      Z ω = Z ω') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
      {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
        ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
          IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
      ENNReal.ofReal (C * (m : ℝ) ^ (-γ)) :=
  compare_partition_of_useful_of_inputs_core h_scaleW_ratio_of_useful
    h_crossing_typical_pieces_of_useful h_scaleR_growth F hU P hP μ hμ

end FPPCurvature

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntReturnPin.Middle
import LeanPool.FPPFluctuations.Lattice.IntReturnPin.Geometry
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-sided profile of the physically penalized intrinsic return. -/

public section

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem return_pin_upper (P : Measure (Config 1)) (μ : PtNorm 1)
    (n N a m : ℕ → ℕ) (c : ℕ → ℤ) (t q b : ℕ → ℝ)
    (hc : ∀ j, c j = (a j : ℤ) + (n j : ℤ)) (hq : ∀ j, 0 < q j)
    (Box : ℕ → Set (ℤ × ℤ)) (νj : ℕ → ProbabilityMeasure intEpiSpace)
    (ν : ProbabilityMeasure intEpiSpace)
    {τ v σ r r₀ C γ η ε T lam : ℝ} (hr : 0 < r) (hr₀' : 6 * r ≤ r₀) (hC : 0 < C)
    (hσ : |σ| = 1) (hγ : |γ| ≤ 1) (hη : 0 < η) (hε : 0 < ε) (hbudget : T + ε + η ≤ r)
    (hsupport : ∀ᵐ E ∂(ν : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hmean : ∀ x r' : ℝ, 0 < r' → r' ≤ r₀ →
      let y := x + v + σ * r'
      (∀ᵐ E ∂(ν : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) (ν : Measure intEpiSpace) ∧
      (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(ν : Measure intEpiSpace)) ≤ C * r') :
    let v₀ := v + 4 * σ * r
    let w (j : ℕ) := q j ^ 2
    let hw (j : ℕ) := sq_pos_of_pos (hq j)
    let p (j : ℕ) := b j + γ / q j
    let X (j : ℕ) (k i : ℤ) := intSpace (t j) (w j) (hw j) k i
    let C₂ := 1200 * C + 3
    let B := |v₀| + r + η + 1
    let U (j : ℕ) (i z : ℤ) := {ω | powPinCost μ (N j) (t j) (p j) lam i z ω ≤ (C₂ * r * q j : ℝ)}
    let E (j : ℕ) := intGridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) (a j) (c j)
    let BadStrip (j : ℕ) (l k : ℤ) := {ω | ∃ i z : ℤ,
      |X j l i| ≤ B ∧ |X j k z| ≤ B ∧
      (passageTime ω (vtx l i) (vtx k z) : ℝ≥0∞) + ENNReal.ofReal (ε * q j) <
        stripTime l k ω (vtx l i) (vtx k z)}
    let BadFree (j : ℕ) (x : Vertex 1) := {ω | ∃ d : Vertex 1,
      |(d.1 : ℝ) - τ * n j| ≤ η * n j ∧ |(d.2 0 : ℝ) - t j * d.1| ≤ η * w j ∧
      (T < intFreeCost μ (t j) (b j) (q j) (hq j) ω x (x + d) ∨
        T < intFreeCost μ (t j) (b j) (q j) (hq j) ω (x - d) x)}
    (∀ j, Measurable (E j)) →
    (∀ j, (νj j : Measure intEpiSpace) = P.map (E j)) →
    Tendsto νj atTop (𝓝 ν) →
    (∀ j i z, (i, z) ∈ Box j → |X j 0 i| ≤ r ∧ |X j (N j) z - v₀| ≤ r) →
    (∀ᶠ j in atTop, ∀ x : Vertex 1, P (BadFree j x) ≤ ENNReal.ofReal 0.005) →
    (∀ᶠ j in atTop, P (BadStrip j 0 (a j)) ≤ ENNReal.ofReal 0.005 ∧
      P (BadStrip j (c j) (N j)) ≤ ENNReal.ofReal 0.005) →
    (∀ᶠ j in atTop, N j = a j + n j + m j ∧
      |(a j : ℝ) - τ * n j| ≤ η * n j ∧ |(m j : ℝ) - τ * n j| ≤ η * n j) →
    ∀ᶠ j in atTop, ∀ i z : ℤ, (i, z) ∈ Box j → ENNReal.ofReal (0.97 : ℝ) ≤ P (U j i z) := by
  classical
  intro v₀ w hw p X C₂ B U E BadStrip BadFree hE hνMap hν hbox hfree hstrip hsplit
  by_contra hh
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  push Not at hbad
  choose i z hmem hfail using hbad
  -- The centered box stays fixed along the violating sequence.
  let pos (k : ℕ) := (X (φ k) 0 (i k), X (φ k) (N (φ k)) (z k) - v₀)
  have hp (k : ℕ) : pos k ∈ Icc (-r) r ×ˢ Icc (-r) r :=
    ⟨abs_le.mp (hbox _ _ _ (hmem k)).1, abs_le.mp (hbox _ _ _ (hmem k)).2⟩
  obtain ⟨xy, hxy, ψ, hψ, hlimxy⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp
  let x := xy.1
  let y := xy.2 + v₀
  let j (k : ℕ) := φ (ψ k)
  have hj : Tendsto j atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hx : Tendsto (fun k => X (j k) 0 (i (ψ k))) atTop (𝓝 x) := hlimxy.fst_nhds
  have hy : Tendsto (fun k => X (j k) (N (j k)) (z (ψ k))) atTop (𝓝 y) := by
    simpa only [Function.comp_def, pos, sub_add_cancel] using hlimxy.snd_nhds.add_const v₀
  have hσ' : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ
  obtain ⟨s, hslo, hshi, hdisp⟩ : ∃ s, 2 * r ≤ s ∧ s ≤ 6 * r ∧ y = x + v + σ * s := by
    have hx' : x ∈ Icc (-r) r := hxy.1
    have hy' : xy.2 ∈ Icc (-r) r := hxy.2
    rcases hσ' with hσ' | hσ'
    · refine ⟨y - x - v, ?_, ?_, ?_⟩ <;> dsimp [y, v₀] <;> rw [hσ'] <;>
        linarith only [hx'.1, hx'.2, hy'.1, hy'.2]
    · refine ⟨x + v - y, ?_, ?_, ?_⟩ <;> dsimp [y, v₀] <;> rw [hσ'] <;>
        linarith only [hx'.1, hx'.2, hy'.1, hy'.2]
  have hsr : 0 < s := (by positivity : 0 < 2 * r).trans_le hslo
  obtain ⟨hfin, hint, hcost⟩ := hmean x s hsr (hshi.trans hr₀')
  rw [← hdisp] at hfin hint hcost
  let δ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let G : Set intEpiSpace := {E | ∃ u ∈ Ioo (x - δ) (x + δ),
    ∃ v ∈ Ioo (y - δ) (y + δ), ∃ z, z < 1200 * C * r + γ * (v - u) ∧ intEpiReach E u v z}
  have hG : IsOpen G := int_isOpen_epiHit_below isOpen_Ioo isOpen_Ioo γ _
  have hGlim : ENNReal.ofReal (0.995 : ℝ) ≤ (ν : Measure intEpiSpace) G :=
    int_return_middle_hit (ν) γ x y C r δ hC hr hδ
      (hsupport.mono fun _ he l => he x y l) hfin hint
      (hcost.trans (by nlinarith only [mul_le_mul_of_nonneg_left hshi hC.le]))
  have hGdisc : ∀ᶠ k in atTop, ENNReal.ofReal (0.99 : ℝ) ≤ P (E (j k) ⁻¹' G) := by
    have hh := int_return_eventually_middle_hit (hν.comp hj) γ x y (1200 * C * r) δ hGlim
    filter_upwards [hh] with k hk'
    change _ ≤ (νj (j k) : Measure intEpiSpace) G at hk'
    rwa [hνMap, Measure.map_apply (hE (j k)) hG.measurableSet] at hk'
  have hxyclose : ∀ᶠ k in atTop,
      |X (j k) 0 (i (ψ k)) - x| < δ ∧ |X (j k) (N (j k)) (z (ψ k)) - y| < δ := by
    simpa only [Real.dist_eq] using
      ((Metric.tendsto_nhds.mp hx δ hδ).and (Metric.tendsto_nhds.mp hy δ hδ))
  have hgood : ∀ᶠ k in atTop, ENNReal.ofReal (0.97 : ℝ) ≤ P (U (j k) (i (ψ k)) (z (ψ k))) := by
    filter_upwards [hGdisc, hxyclose, hj.eventually hfree, hj.eventually hstrip,
      hj.eventually hsplit] with k hkG hclose hf hs hsp
    let J := j k
    let I := i (ψ k)
    let Z := z (ψ k)
    let Bad := (BadFree J (vtx 0 I) ∪ BadFree J (vtx (N J) Z)) ∪
      (BadStrip J 0 (a J) ∪ BadStrip J (c J) (N J))
    have hBad : P Bad ≤ ENNReal.ofReal (0.02 : ℝ) := by
      refine (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (hf _) (hf _)))
        ((measure_union_le _ _).trans (add_le_add hs.1 hs.2)) |>.trans ?_)
      norm_num [← ENNReal.ofReal_add]
    refine int_return_measure_of_cover P (B := Bad) ?_ (by norm_num) (by norm_num)
      (by convert hkG using 1; norm_num) hBad
    intro ω hω
    by_cases hbadω : ω ∈ Bad
    · exact Or.inr hbadω
    · left
      obtain ⟨u, hu, v', hv, l, hl, hreach⟩ := hω
      obtain ⟨i', z', hi', hz', hnon, hmid⟩ :=
        (int_gridEpi_reach_iff μ (t J) (b J) (q J) (w J) (hq J) (hw J) (a J) (c J) ω
          u v' l).mp hreach
      change u = X J (a J) i' at hi'
      change v' = X J (c J) z' at hz'
      have hdist₁ : |X J (a J) i' - X J 0 I| ≤ η := by
        rw [← hi']
        have hu' : |u - x| < δ := abs_lt.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
        have hd' := abs_sub_le u x (X J 0 I)
        rw [abs_sub_comm x] at hd'
        dsimp [δ] at hu'
        have hh := hclose.1
        dsimp [δ] at hh
        linarith only [hd', hu', hh, hη]
      have hdist₂ : |X J (N J) Z - X J (c J) z'| ≤ η := by
        rw [← hz']
        have hv' : |v' - y| < δ := abs_lt.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
        have hd' := abs_sub_le (X J (N J) Z) y v'
        rw [abs_sub_comm y] at hd'
        dsimp [δ] at hv'
        have hh := hclose.2
        dsimp [δ] at hh
        linarith only [hd', hv', hh, hη]
      have hemp := hbox J I Z (hmem (ψ k))
      have hI : |X J 0 I| ≤ B := by dsimp [B]; linarith only [hemp.1, abs_nonneg v₀, hη]
      have hZ' := abs_sub_abs_le_abs_sub (X J (N J) Z) v₀
      have hZ : |X J (N J) Z| ≤ B := by dsimp [B]; linarith only [hemp.2, hZ', hη]
      have hwi : |X J (a J) i'| ≤ B := by
        have hh := abs_sub_abs_le_abs_sub (X J (a J) i') (X J 0 I)
        dsimp [B]
        linarith only [hh, hdist₁, hemp.1, abs_nonneg v₀]
      have hwz : |X J (c J) z'| ≤ B := by
        have hh := abs_sub_abs_le_abs_sub (X J (c J) z') (X J (N J) Z)
        rw [abs_sub_comm (X J (c J) z')] at hh
        dsimp [B]
        linarith only [hh, hdist₂, hZ', hemp.2]
      have hdiff (l k i z : ℤ) (hd : |X J k z - X J l i| ≤ η) :
          |((z - i : ℤ) : ℝ) - t J * ((k - l : ℤ) : ℝ)| ≤ η * w J := by
        rw [← int_return_space_sub (t J) (w J) (hw J), abs_mul, abs_of_pos (hw J)]
        exact mul_le_mul_of_nonneg_right hd (hw J).le
      have hlen : (N J : ℤ) - c J = (m J : ℤ) := by
        rw [hc]
        have he : (N J : ℤ) = (a J : ℤ) + (n J : ℤ) + (m J : ℤ) := by exact_mod_cast hsp.1
        omega
      have hfl : intFreeCost μ (t J) (b J) (q J) (hq J) ω (vtx 0 I) (vtx (a J) i') ≤ T := by
        apply le_of_not_gt
        intro hlt
        apply hbadω
        refine Or.inl (Or.inl ⟨vtx (a J) (i' - I), hsp.2.1, ?_, Or.inl ?_⟩)
        · simpa only [vtx, sub_zero] using hdiff 0 (a J) I i' hdist₁
        · have he : vtx 0 I + vtx (a J) (i' - I) = vtx (a J) i' := by
            change vtx (0 + (a J : ℤ)) (I + (i' - I)) = _
            rw [zero_add, add_sub_cancel]
          exact he ▸ hlt
      have hfr : intFreeCost μ (t J) (b J) (q J) (hq J) ω (vtx (c J) z') (vtx (N J) Z) ≤ T := by
        apply le_of_not_gt
        intro hlt
        apply hbadω
        refine Or.inl (Or.inr ⟨vtx (m J) (Z - z'), hsp.2.2, ?_, Or.inr ?_⟩)
        · simpa only [vtx, hlen] using hdiff (c J) (N J) z' Z hdist₂
        · have he : vtx (N J) Z - vtx (m J) (Z - z') = vtx (c J) z' := by
            change vtx ((N J : ℤ) - (m J : ℤ)) (Z - (Z - z')) = _
            rw [sub_sub_cancel, show (N J : ℤ) - (m J : ℤ) = c J by omega]
          exact he ▸ hlt
      obtain ⟨hln, hls⟩ := int_return_cap_bound μ (t J) (b J) (q J) γ ε T η (hq J) hε.le hγ
        ω 0 (a J) I i' hdist₁ hfl
        (le_of_not_gt fun hlt => hbadω (Or.inr (Or.inl ⟨I, i', hI, hwi, hlt⟩)))
      obtain ⟨hrn, hrs⟩ := int_return_cap_bound μ (t J) (b J) (q J) γ ε T η (hq J) hε.le hγ
        ω (c J) (N J) z' Z hdist₂ hfr
        (le_of_not_gt fun hlt => hbadω (Or.inr (Or.inr ⟨z', Z, hwz, hZ, hlt⟩)))
      have hml : q J * l + scLinear μ (t J) (b J) (vtx (c J) z' - vtx (a J) i') ≤
          q J * (1200 * C * r) + scLinear μ (t J) (p J) (vtx (c J) z' - vtx (a J) i') := by
        rw [show p J = b J + γ / q J from rfl,
          int_return_secant_change μ (t J) (b J) (q J) γ (hq J)]
        dsimp only [X, w] at hi' hz'
        rw [← hi', ← hz']
        linarith only [mul_le_mul_of_nonneg_left hl.le (hq J).le]
      have hjn : c J ≤ (N J : ℤ) := by omega
      have hjoin := int_return_join_at_pin μ (N J) (t J) (p J) lam
        (q J * (T + ε + η)) (q J * (1200 * C * r)) (q J * (T + ε + η)) ω
        (a J) (c J) I i' z' Z (Int.natCast_nonneg _) (by rw [hc]; omega) hjn
        hln (hnon.trans hml) hrn hls (hmid.trans (ENNReal.ofReal_le_ofReal hml)) hrs
      exact hjoin.trans (EReal.coe_le_coe_iff.mpr (by
        dsimp [C₂]
        nlinarith only [mul_le_mul_of_nonneg_left hbudget (hq J).le, mul_pos hr (hq J)]))
  obtain ⟨k, hk⟩ := hgood.exists
  exact (hfail (ψ k)).not_ge hk

/-- The statement assumed as `h_int_free_connect` in `int_return_pin_profile_of_inputs`. -/
private abbrev IntFreeConnectInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v))

/-- The statement assumed as `h_int_tendsto_translated_strip_law` in
`int_return_pin_profile_of_inputs`. -/
private abbrev IntTendstoTranslatedStripLawInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (_hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
        (L : ProbabilityMeasure intEpiSpace) (Ldisc Lshift : ℕ → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
        (_hshift : ∀ j, (Lshift j : Measure intEpiSpace) =
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          P.map (intGridEpi μ (t j) (symmSecant μ (t j) (w / n j)) q w
            (hq j) (sq_pos_of_pos (hq j)) (a j) (a j + N j)))
        (_hlim : Tendsto Ldisc atTop (𝓝 L)),
        Tendsto Lshift atTop (𝓝 L)

/-- The statement assumed as `h_int_strip_compare_on_window` in
`int_return_pin_profile_of_inputs`. -/
private abbrev IntStripCompareOnWindowInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0)

/-- The statement assumed as `h_int_return_pin_lower_tail` in `int_return_pin_profile_of_inputs`.
-/
private abbrev IntReturnPinLowerTailInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
        (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
        (h : {h : ℚ // 0 < h}) (γ v₀ lam r : ℝ)
        (_hγ : |γ| ≤ 1) (_hlam : 0 < lam) (_hr : 0 < r)
        (_hs : ∀ᵐ E ∂(L h : Measure intEpiSpace),
          ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z),
        Tendsto (fun j =>
          let N := intDuration h.val (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          P {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ ∧
            powPinCost μ N (t j) p lam i a ω < ((-r * q : ℝ) : EReal)})
          atTop (𝓝 0)

/-- The conclusion of `int_return_pin_profile_of_inputs`. -/
private abbrev IntReturnPinProfileOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ) (γ v σ r₀ : ℝ) : Prop :=
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam →
    ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ →
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
      let h : ℚ := 1 + 2 * τ
      let v₀ := v + 4 * σ * r
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)}

private theorem int_return_pin_profile_of_inputs_core_part1 (P : Measure (Config (1 : ℕ)))
    (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (γ v σ C : ℝ) (_hC : (0 : ℝ) < C) :
    let C₂ : ℝ := (1200 : ℝ) * C + (3 : ℝ)
    ∀ (_hC₂ : (1 : ℝ) ≤ C₂) (lam : ℝ) (r : ℝ) (_hr : (0 : ℝ) < r),
    let q : ℕ → ℝ := fun (j : ℕ) ↦ scaleR μ (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ q j ^ (2 : ℕ)
    ∀ (τ : ℚ) (_hτ : (0 : ℝ) < (↑τ : ℝ)) (hτ₀ : (0 : ℚ) < τ),
    let h : { h : ℚ // (0 : ℚ) < h } := Subtype.mk ((1 : ℚ) + (2 : ℚ) * τ) (add_pos'
        (Mathlib.Meta.Positivity.pos_of_isNat (Mathlib.Meta.NormNum.isNat_ofNat ℚ (Eq.refl (1 :
        ℚ))) (Eq.refl (Nat.ble (1 : ℕ) (nat_lit 1)))) (mul_pos
        (Mathlib.Meta.Positivity.pos_of_isNat (Mathlib.Meta.NormNum.isNat_ofNat ℚ (Eq.refl (2 :
        ℚ))) (Eq.refl (Nat.ble (1 : ℕ) (nat_lit 2)))) hτ₀))
    let v₀ : ℝ := v + (4 : ℝ) * σ * r
    let N : ℕ → ℕ := fun (j : ℕ) ↦ intDuration (↑h : ℚ) (n j)
    let b : ℕ → ℝ := fun (j : ℕ) ↦ symmSecant μ (t j) (w j / (↑(n j) : ℝ))
    let p : ℕ → ℝ := fun (j : ℕ) ↦ b j + γ / q j
    let Fpin : ℕ → ℤ → ℤ → Config (1 : ℕ) → EReal := fun (j : ℕ) (i z : ℤ) (ω : Config (1 : ℕ)) ↦
        powPinCost μ (N j) (t j) (p j) lam i z ω
    let Box : ℕ → Set (ℤ × ℤ) := fun (j : ℕ) ↦ intPinBox (n j) (N j) μ (t j) r v₀
    let U : ℕ → ℤ → ℤ → Set (Config (1 : ℕ)) := fun (j : ℕ) (i z : ℤ) ↦ {ω : Config (1 : ℕ) | Fpin
        j i z ω ≤ (↑(C₂ * r * q j) : EReal)}
    let Below : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ∃ (i : ℤ) (z : ℤ),
        (i, z) ∈ Box j ∧ Fpin j i z ω < (↑(-r * q j) : EReal)}
    ∀ (j : ℕ)
      (_huj : ∀ (i z : ℤ), (i, z) ∈ Box j → ENNReal.ofReal (0.97 : ℝ) ≤ (P : Set (Config (1 : ℕ))
          → ℝ≥0∞) (U j i z))
      (_hbj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (Below j) < ENNReal.ofReal 2e-2),
    have h := (1 : ℚ) + (2 : ℚ) * τ;
        have v₀ := v + (4 : ℝ) * σ * r;
        have N := intDuration h (n j);
        have q := scaleR μ (↑(n j) : ℝ) (t j);
        have p := symmSecant μ (t j) (q ^ (2 : ℕ) / (↑(n j) : ℝ)) + γ / q;
        have Fpin := fun (i a : ℤ) (ω : Config (1 : ℕ)) ↦ powPinCost μ N (t j) p lam i a ω;
        ∀ (i a : ℤ), (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ → ENNReal.ofReal (0.95 : ℝ) ≤ (P :
        Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | Fpin i a ω ∈ Icc (↑(-(C₂ * r * q)) :
        EReal) (↑(C₂ * r * q) : EReal)} := by
  intro C₂ hC₂ lam r hr q w τ hτ hτ₀ h v₀ N b p Fpin Box U Below j huj hbj
  change ∀ i z : ℤ, (i, z) ∈ Box j → ENNReal.ofReal 0.95 ≤ P {ω | Fpin j i z ω ∈
    Icc ((-(C₂ * r * q j) : ℝ) : EReal) ((C₂ * r * q j : ℝ) : EReal)}
  intro i z hz
  refine int_return_measure_of_cover P (S := U j i z) (B := Below j) ?_ (by norm_num) (by norm_num)
    (by convert huj i z hz using 1; norm_num) hbj.le
  intro ω hω
  by_cases hbω : ω ∈ Below j
  · exact Or.inr hbω
  · left
    have hbound : ((-r * q j : ℝ) : EReal) ≤ Fpin j i z ω :=
      le_of_not_gt fun hh => hbω ⟨i, z, hz, hh⟩
    have hlo : -(C₂ * r * q j) ≤ -r * q j := by
      nlinarith only [mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hr.le (hq j).le)]
    exact ⟨(EReal.coe_le_coe_iff.mpr hlo).trans hbound, hω⟩

/-- The proof of `int_return_pin_profile_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem int_return_pin_profile_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_free_connect : IntFreeConnectInput Adm)
    (h_int_tendsto_translated_strip_law : IntTendstoTranslatedStripLawInput)
    (h_int_strip_compare_on_window : IntStripCompareOnWindowInput Adm)
    (h_int_return_pin_lower_tail : IntReturnPinLowerTailInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) (γ v σ C r₀ : ℝ) (hγ : |γ| ≤ 1)
    (hσ : |σ| = 1) (hC : 0 < C) (_hr₀ : 0 < r₀)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hmean : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      let y := x + v + σ * r
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧
      (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r) :
    IntReturnPinProfileOfInputsConclusion P μ n t γ v σ r₀ := by
  unfold IntReturnPinProfileOfInputsConclusion
  classical
  let C₂ := 1200 * C + 3
  have hC₂ : 1 ≤ C₂ := by dsimp [C₂]; linarith
  refine ⟨C₂, zero_lt_one.trans_le hC₂, ?_⟩
  intro lam hlam r hr _hr₁ hr₀'
  obtain ⟨D, θ, _hD, hθ, _hθ', hc⟩ := h_int_free_connect F hexp hatom P hP μ hμ K hK
  obtain ⟨k, _, hk, _, henv⟩ :=
    envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let w (j : ℕ) := q j ^ 2
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hn₁ := hn.eventually_ge_atTop 1
  have hscale : Tendsto q atTop atTop := by
    have hfloor : ∀ᶠ j in atTop, (k / K) * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ q j := by
      filter_upwards [hcmp, hn₁] with j hj hjn
      have hb := (henv (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl (by exact_mod_cast hjn)).1
      rw [one_pow, mul_one] at hb
      calc
        _ = (k * (n j : ℝ) ^ (1 / 10 : ℝ)) / K := by ring
        _ ≤ q j := (div_le_iff₀ (zero_lt_one.trans_le hK)).mpr
          (by simpa only [mul_comm (q j) K] using hb.trans hj)
    exact tendsto_atTop_mono' _ hfloor
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop
        (div_pos hk (zero_lt_one.trans_le hK)))
  have hwidth : Tendsto w atTop atTop := by
    simpa only [w, pow_two] using hscale.atTop_mul_atTop₀ hscale
  have hz : Tendsto (fun V : ℝ => D * Real.exp (-V)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul D
  obtain ⟨V, hV⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hz.eventually_lt_const (show (0 : ℝ) < 0.005 by norm_num))).exists
  have hτsmall : Tendsto (fun s : ℝ => D * s ^ (1 / 10 : ℝ) * V ^ 2 + θ * s)
      (𝓝 0) (𝓝 0) := by
    have hpow : Continuous (fun s : ℝ => s ^ (1 / 10 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have hcont : Continuous (fun s : ℝ => D * s ^ (1 / 10 : ℝ) * V ^ 2 + θ * s) :=
      ((hpow.const_mul D).mul_const (V ^ 2)).add (continuous_id.const_mul θ)
    have htend := hcont.tendsto (0 : ℝ)
    simpa only [Real.zero_rpow (by norm_num : (1 / 10 : ℝ) ≠ 0), mul_zero, zero_mul,
      zero_add] using htend
  obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.mp
    (hτsmall.eventually_lt_const (show 0 < r / 2 by positivity))
  obtain ⟨τ, hτ, hτd⟩ := exists_rat_btwn (show (0 : ℝ) < min d (1 / 4) by positivity)
  have hτ₀ : (0 : ℚ) < τ := by exact_mod_cast hτ
  have hτ₁ : τ < 1 / 4 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hτd.trans_le (min_le_right d (1 / 4))
  let T := D * (τ : ℝ) ^ (1 / 10 : ℝ) * V ^ 2
  let η := θ * (τ : ℝ)
  let ε := r / 2
  have hη : 0 < η := mul_pos hθ hτ
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbudget : T + ε + η ≤ r := by
    have hh := hds (show dist (τ : ℝ) 0 < d by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
      exact hτd.trans_le (min_le_left d _))
    dsimp [T, ε, η]
    linarith only [hh]
  obtain ⟨n₀, hn₀, hcap⟩ := hc (τ : ℝ) hτ (hτd.le.trans (by
    exact (min_le_right d (1 / 4)).trans (by norm_num)))
  -- Use the rounded left cap and give the remainder to the right cap.
  let h : {h : ℚ // 0 < h} := ⟨1 + 2 * τ, by positivity⟩
  let h₁ : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
  let v₀ := v + 4 * σ * r
  let N (j : ℕ) := intDuration h.val (n j)
  let a (j : ℕ) := intDuration τ (n j)
  let c (j : ℕ) : ℤ := (a j : ℤ) + (n j : ℤ)
  let m (j : ℕ) := N j - (a j + n j)
  let b (j : ℕ) := symmSecant μ (t j) (w j / n j)
  let p (j : ℕ) := b j + γ / q j
  let X (j : ℕ) (k i : ℤ) := intSpace (t j) (w j) (hw j) k i
  let Fpin (j : ℕ) := fun i z ω => powPinCost μ (N j) (t j) (p j) lam i z ω
  let Box (j : ℕ) := intPinBox (n j) (N j) μ (t j) r v₀
  let U (j : ℕ) (i z : ℤ) := {ω | Fpin j i z ω ≤ ((C₂ * r * q j : ℝ) : EReal)}
  have hsplit : ∀ᶠ j in atTop, N j = a j + n j + m j ∧
      (|(a j : ℝ) - (τ : ℝ) * n j| ≤ η * n j ∧
       |(m j : ℝ) - (τ : ℝ) * n j| ≤ η * n j) ∧
      ((τ : ℝ) / 2 * n j ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 2 * (τ : ℝ) * n j) ∧
      ((τ : ℝ) / 2 * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ 2 * (τ : ℝ) * n j) := by
    filter_upwards [(hnR.const_mul_atTop hτ).eventually_ge_atTop 2,
      (hnR.const_mul_atTop hη).eventually_ge_atTop 1] with j hj hj'
    obtain ⟨he, ⟨ha, hm⟩, hleft, hright⟩ := int_return_split τ hτ (n j) hj
    exact ⟨he, ⟨ha.trans hj', hm.trans hj'⟩, hleft, hright⟩
  have hbox (j : ℕ) (i z : ℤ) (hj : (i, z) ∈ Box j) :
      |X j 0 i| ≤ r ∧ |X j (N j) z - v₀| ≤ r := by
    change |(i : ℝ)| ≤ r * w j ∧ |(z : ℝ) - t j * N j - v₀ * w j| ≤ r * w j at hj
    constructor
    · simpa only [X, intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero,
        abs_div, abs_of_pos (hw j), div_le_iff₀ (hw j)] using hj.1
    · change |((z : ℝ) - t j * (N j : ℤ)) / w j - v₀| ≤ r
      rw [Int.cast_natCast, div_sub' (hw j).ne', abs_div, abs_of_pos (hw j),
        div_le_iff₀ (hw j)]
      simpa only [mul_comm (w j) v₀] using hj.2
  let B := |v₀| + r + η + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let E (j : ℕ) := intGridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) (a j) (c j)
  have hE (j : ℕ) : Measurable (E j) :=
    int_measurable_gridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) (a j) (c j)
  let νj (j : ℕ) : ProbabilityMeasure intEpiSpace :=
    ⟨P.map (E j), (Measure.isProbabilityMeasure_map_iff (hE j).aemeasurable).2 inferInstance⟩
  have hν : Tendsto νj atTop (𝓝 (L h₁)) := by
    apply h_int_tendsto_translated_strip_law F P hP μ n n t (fun j => (a j : ℤ)) hq hwidth
      (L h₁) (fun j => Ldisc j h₁) νj _ (fun j => rfl) (hlim h₁)
    intro j
    simpa only [h₁, int_return_middle_duration] using hmap j h₁
  let BadStrip (j : ℕ) (l k : ℤ) := {ω | ∃ i z : ℤ,
    |X j l i| ≤ B ∧ |X j k z| ≤ B ∧
    (passageTime ω (vtx l i) (vtx k z) : ℝ≥0∞) + ENNReal.ofReal (ε * q j) <
      stripTime l k ω (vtx l i) (vtx k z)}
  have hleft := h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq
    (fun _ => 0) a ((τ : ℝ) / 2) (2 * (τ : ℝ)) (by positivity)
    (hsplit.mono fun _ hj => hj.2.2.1) B ε hB hε
  have hright := h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq
    c m ((τ : ℝ) / 2) (2 * (τ : ℝ)) (by positivity)
    (hsplit.mono fun _ hj => hj.2.2.2) B ε hB hε
  have hstrip : ∀ᶠ j in atTop,
      P (BadStrip j 0 (a j)) ≤ ENNReal.ofReal 0.005 ∧
      P (BadStrip j (c j) (N j)) ≤ ENNReal.ofReal 0.005 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (0.005 : ℝ) := by norm_num
    filter_upwards [hleft.eventually_lt_const hpos, hright.eventually_lt_const hpos, hsplit]
      with j hl hh hs
    have he : c j + (m j : ℤ) = (N j : ℤ) := by
      change ((a j : ℤ) + (n j : ℤ)) + (m j : ℤ) = _
      exact_mod_cast hs.1.symm
    refine ⟨?_, ?_⟩
    · simpa only [BadStrip, zero_add] using hl.le
    · change P (BadStrip j (c j) (c j + (m j : ℤ))) < _ at hh
      rw [he] at hh
      exact hh.le
  let BadFree (j : ℕ) (x : Vertex 1) := {ω | ∃ d : Vertex 1,
    |(d.1 : ℝ) - (τ : ℝ) * n j| ≤ η * n j ∧
    |(d.2 0 : ℝ) - t j * d.1| ≤ η * w j ∧
    (T < intFreeCost μ (t j) (b j) (q j) (hq j) ω x (x + d) ∨
     T < intFreeCost μ (t j) (b j) (q j) (hq j) ω (x - d) x)}
  have hfree : ∀ᶠ j in atTop, ∀ x : Vertex 1, P (BadFree j x) ≤ ENNReal.ofReal 0.005 := by
    filter_upwards [hn.eventually_ge_atTop n₀, hcmp] with j hj hcj
    intro x
    have hn' : 1 ≤ (n j : ℝ) := by exact_mod_cast hn₀.trans hj
    have hqb : q j ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
      dsimp only [q]
      rw [← scaleRA_one μ (n j) (t j)]
      exact scaleRA_le_envelopeB μ (by norm_num) zero_lt_one hn' (t j)
    have hqK := hqb.trans (le_mul_of_one_le_left ((hq j).le.trans hqb) hK)
    have hspec := (scaleR_spec μ (zero_lt_one.trans_le hn') (t j)).2
    exact (hcap (t j) (ht j) (n j) hj (q j) (w j) (hq j) (hw j) le_rfl hqK hcj hspec x V hV.1).trans
      (ENNReal.ofReal_le_ofReal hV.2.le)
  have hu : ∀ᶠ j in atTop, ∀ i z : ℤ, (i, z) ∈ Box j →
      ENNReal.ofReal (0.97 : ℝ) ≤ P (U j i z) :=
    return_pin_upper P μ n N a m c t q b (fun _ => rfl) hq Box νj (L h₁) hr hr₀' hC hσ hγ hη hε
      hbudget (hsupport h₁) hmean hE (fun _ => rfl) hν hbox hfree hstrip
      (hsplit.mono fun _ hsplitj => ⟨hsplitj.1, hsplitj.2.1⟩)
  -- Subtract the lower-tail exceptional probability from the upper-bound event.
  let Below (j : ℕ) := {ω | ∃ i z : ℤ, (i, z) ∈ Box j ∧
    Fpin j i z ω < ((-r * q j : ℝ) : EReal)}
  have hbelow : Tendsto (fun j => P (Below j)) atTop (𝓝 0) :=
    h_int_return_pin_lower_tail F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim
      h γ v₀ lam r hγ hlam hr (hsupport h)
  refine ⟨τ, hτ₀, hτ₁, ?_⟩
  filter_upwards [hu, hbelow.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal 0.02 by
    norm_num)]
    with j huj hbj
  exact int_return_pin_profile_of_inputs_core_part1 P μ n t hq γ v σ C hC hC₂ lam r hr τ hτ hτ₀ j
    huj hbj

/-- The uniform return-pin estimate conditional on the published cap, strip, phase, and lower-tail
inputs.
-/
theorem int_return_pin_profile_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_free_connect :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_tendsto_translated_strip_law :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (_hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
        (L : ProbabilityMeasure intEpiSpace) (Ldisc Lshift : ℕ → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
        (_hshift : ∀ j, (Lshift j : Measure intEpiSpace) =
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          P.map (intGridEpi μ (t j) (symmSecant μ (t j) (w / n j)) q w
            (hq j) (sq_pos_of_pos (hq j)) (a j) (a j + N j)))
        (_hlim : Tendsto Ldisc atTop (𝓝 L)),
        Tendsto Lshift atTop (𝓝 L))
    (h_int_strip_compare_on_window :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (h_int_return_pin_lower_tail :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
        (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
        (h : {h : ℚ // 0 < h}) (γ v₀ lam r : ℝ)
        (_hγ : |γ| ≤ 1) (_hlam : 0 < lam) (_hr : 0 < r)
        (_hs : ∀ᵐ E ∂(L h : Measure intEpiSpace),
          ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z),
        Tendsto (fun j =>
          let N := intDuration h.val (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          P {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ ∧
            powPinCost μ N (t j) p lam i a ω < ((-r * q : ℝ) : EReal)})
          atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (γ v σ C r₀ : ℝ) (hγ : |γ| ≤ 1) (hσ : |σ| = 1) (hC : 0 < C) (_hr₀ : 0 < r₀)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hmean : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      let y := x + v + σ * r
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧
      (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam →
    ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ →
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
      let h : ℚ := 1 + 2 * τ
      let v₀ := v + 4 * σ * r
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)} :=
  int_return_pin_profile_of_inputs_core h_int_free_connect h_int_tendsto_translated_strip_law
    h_int_strip_compare_on_window h_int_return_pin_lower_tail F hexp hatom P hP μ hμ n t hn ht hq
    K hK hcmp L Ldisc hmap hlim γ v σ C r₀ hγ hσ hC _hr₀ hsupport hmean

end FPPLattice

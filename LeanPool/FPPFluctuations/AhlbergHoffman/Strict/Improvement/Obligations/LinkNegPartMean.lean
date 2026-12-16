/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Accounting
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Collection
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PhasesLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMeanAuxMain

/-!
# The negative part of the signed link has mean at most `C β` (`links:negative-moment`)

Source: Part V, Section 8.1: `E (X_{j,k})⁻ ≤ C β` for the signed link of walls `j, j+1` at row `k`
and a prescribed phase
`φ ∈ Φ = {a/q_s : 0 ≤ a < q_s}` (Part V, (5.1) and Section 5; `s = 8000 / q_s`, `q_s ≡ 1 mod 8000`,
so `σ = rowSpacing g = 1/q_s`).
Proof (Part V, Section 8.1): the whole band between the two walls, with its margins, lies in `z +
[-3K, 3K]²` for the unit cell
corner `z` of the row center at phase zero; every candidate crossing has exactly the cost
`access:center-cost` in its
two row-center labels; apply `accounting` to all candidates simultaneously (`(X)⁻ ≤ β (Y_z + U_{z,W}
+ U_{z,W'} + C_S)`),
`collection` (singleton case) for `E Y_z` and `wallBound` (`periodSlope_mean`) for the two
prescribed walls;
the phase `φ` and the row are translated to phase zero by `phasesLocality` "first for bounded
functions and then by
monotone convergence".

Form. `X⁻` is `(-X).toENNReal` (`⊥` has `⊤` as negative part, so the bound excludes `X = ⊥` with
positive probability; for
`X = ⊤` the negative part is `0`), integrated as a lower integral, so no integrability clause is
needed. The constant `C`
and the neighborhood `δ₀` are chosen before the geometry (the paper: "the perimeter period bound,
the same-road slope
estimate and the bounded number of exterior switches are uniform in small `s` and the initial
direction neighborhoods");
`s` itself is fixed by `q_s` (the uniformity in small `s` is not needed by the consumers and is not
claimed). The direction
hypothesis is `NearFaceEndpoints δ₀ g` (`Core/Swap.lean`: unnormalized, `v, w` themselves near `a,
b` or the swapped pair; the two
orientations of `oneCap`). The size threshold `N` and the
divisibility `q` ("n divisible enough", Part V, Section 5) come after `g`. The bound holds for every
pair `π` (no assumption on `β`),
every column `j` and row `k`.
Uniform over the initial direction neighborhoods (Part V, Section 8.1): `δ₀` precedes the cycle
`q_s`, `C` (which may depend on `s`) follows it and precedes the geometry.
Uses `accounting`, `collection`, `periodSlope_mean`, `phasesLocality`, all in their uniform form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The negative part of the signed link has mean at most `C β` (Part V, Section 8.1). -/
theorem link_negPart_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ C : ℝ, 0 < C ∧ ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        ∀ a : ℕ, a < q_s → ∀ j k : ℤ,
          letI := worldMeasurableSpace π.U (Bool × ℤ)
          ∫⁻ x, (-(link π ((a : ℝ) * rowSpacing g) j k x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) ≤
            ENNReal.ofReal (C * π.value) := by
  classical
  obtain ⟨δa, hδa, hacc⟩ := accounting P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δc, hδc, hcol⟩ := collection P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δs, hδs, C₃, hC₃, hslope⟩ := periodSlope_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨_, hloc⟩ := phasesLocality P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δa (min δc δs), lt_min hδa (lt_min hδc hδs), fun q_s hq => ?_⟩
  let s : ℚ := 8000 / (q_s : ℚ)
  obtain ⟨ra, hra⟩ := hacc s
  obtain ⟨rc, hrc⟩ := hcol s
  have hr₀a : ra ≤ max ra rc := le_max_left _ _
  have hr₀c : rc ≤ max ra rc := le_max_right _ _
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, r₀ = max ra rc := ⟨_, rfl⟩
  rw [← hr₀] at hr₀a hr₀c
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 20 * (4 * (5 + 2) + r₀ + 10) < K := ⟨_, Nat.lt_succ_self _⟩
  obtain ⟨rObs, hrObs⟩ : ∃ rObs : ℕ, rObs = 4 * K + 2 * r₀ + 10 := ⟨_, rfl⟩
  obtain ⟨S, hSe, hS⟩ : ∃ S : ℕ, Even S ∧ 100 * (rObs + r₀) < S :=
    ⟨2 * (100 * (rObs + r₀) + 1), even_two_mul _, by omega⟩
  let ap : AccessParams := ⟨S, rObs, K, 4 * (5 + 2), 5, 1⟩
  have hwallCount : 4 < ap.m := by
    change 4 < 5
    norm_num
  obtain ⟨Ca, hCa⟩ := hra r₀ hr₀a ap hwallCount rfl hK hrObs hSe hS
  obtain ⟨Cc, hCc0, hCc⟩ := hrc r₀ hr₀c ap hwallCount rfl hK hrObs hSe hS
  have hnn : 0 ≤ ((S : ℝ) + 9) * C₃ := mul_nonneg (by positivity) hC₃.le
  refine ⟨Cc + 2 * (((S : ℝ) + 9) * C₃) + max Ca 0 + 1, ?_, fun g hgs hnear => ?_⟩
  · have := le_max_right Ca 0
    linarith
  have hgs' : g.s = s := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [s, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hgs
  obtain ⟨q₁, N₁, h₁⟩ := hCa g hgs' (hnear.mono (min_le_left _ _))
  obtain ⟨q₂, N₂, h₂⟩ := hCc g hgs' (hnear.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨N₃, h₃⟩ := hslope g (hnear.mono ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨N₄, q₄, h₄⟩ := hloc g q_s hq hgs
  obtain ⟨m, hm⟩ := exists_nat_ge (4 * ‖(LinkLtTopAux.coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) ⟨m + 1, Nat.succ_pos m⟩), q₁ * q₂ * q₄,
    fun n hn hdvd π a ha j k => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    hn))
  have hn₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    hn))
  have hnm : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≤ n := (le_max_right _ _).trans ((le_max_right _
    _).trans hn)
  have hd : (q₁ : ℕ) * (q₂ : ℕ) * (q₄ : ℕ) ∣ (n : ℕ) := by simpa using hdvd
  have hd₁ : (q₁ : ℕ) ∣ (n : ℕ) := (Dvd.intro ((q₂ : ℕ) * (q₄ : ℕ)) (by ring)).trans hd
  have hd₂ : (q₂ : ℕ) ∣ (n : ℕ) := (Dvd.intro ((q₁ : ℕ) * (q₄ : ℕ)) (by ring)).trans hd
  have hd₄ : (q₄ : ℕ) ∣ (n : ℕ) := (Dvd.intro ((q₁ : ℕ) * (q₂ : ℕ)) (by ring)).trans hd
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by
    have h : m + 1 ≤ (n : ℕ) := hnm
    exact_mod_cast h
  have hr : LinkLocalityAux.roundErr g n ≤ 1 / 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    unfold LinkLocalityAux.roundErr
    rw [div_le_iff₀ hnpos]
    linarith
  let := worldMeasurableSpace π.U (Bool × ℤ)
  obtain ⟨hmeas, hlaw, -⟩ := h₄ n hn₄ hd₄ π
  have hβ := LinkNegPartMeanAux.value_pos P F hPF p hp hMoment hAtom μ hμ f π
  -- translate to phase zero, column zero and row `k'`
  set k' : ℤ := (k - 8000 * j - (a : ℤ)) % (q_s : ℤ) with hk'
  have hG : Measurable (fun e : EReal => (-e).toENNReal) := by
    have hanti : Antitone (fun e : EReal => (-e).toENNReal) := fun e₁ e₂ h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)
    exact hanti.measurable
  have hlaw' := hlaw (a : ℤ) j k (Int.natCast_nonneg a) (by exact_mod_cast ha)
  rw [Int.cast_natCast] at hlaw'
  have e1 : ∫⁻ x, (-(link π ((a : ℝ) * rowSpacing g) j k x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ))
    =
      ∫⁻ x, (-(link π 0 0 k' x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) := by
    rw [← lintegral_map hG (hmeas _ j k), ← lintegral_map hG (hmeas 0 0 k'), hlaw']
  rw [e1]
  -- the three inputs at phase zero for the cell of row `k'`
  have hacc' : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      LinkNegPartMeanAux.Accounted π k' K (accessField π S rObs (LinkNegPartMeanAux.cell g k') x +
        wallBound π S rObs (LinkNegPartMeanAux.cell g k') (true, 0) x +
        wallBound π S rObs (LinkNegPartMeanAux.cell g k') (true, 0 + 1) x + max Ca 0) x := by
    filter_upwards [h₁ n hd₁ hn₁ π (LinkNegPartMeanAux.cell g k')] with x hx
    intro a a' x₀ y₀ γ h1 h2 h3
    exact (hx (true, 0) (true, 0 + 1) a a' x₀ y₀ γ h1 h2 h3).trans
      (add_le_add le_rfl (le_max_left _ _))
  have hcol' : ∫⁻ x, ENNReal.ofReal (accessField π S rObs (LinkNegPartMeanAux.cell g k') x)
      ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal Cc := by
    have h := h₂ n hd₂ hn₂ π (LinkNegPartMeanAux.cell g k')
      (((LinkNegPartMeanAux.cell g k').1 : ℝ), ((LinkNegPartMeanAux.cell g k').2 : ℝ)) 0 le_rfl
    refine (lintegral_mono fun x => ?_).trans (h.trans_eq (by simp))
    refine le_iSup₂_of_le [LinkNegPartMeanAux.cell g k'] ⟨List.pairwise_singleton _ _, ?_⟩ (by simp
      [ap])
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    simp
  have hslope' : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ), ∫⁻ x, ENNReal.ofReal |periodSlope π c x i|
      ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C₃ * π.value) := fun c i => h₃ n hn₃ π c i
  refine (LinkNegPartMeanAux.lintegral_negPart_link_le P F hPF p hp hMoment hAtom μ hμ f g n π k' S
    rObs K
    (by omega) hr (max Ca 0) Cc C₃ (le_max_right _ _) hCc0 hC₃.le hacc' hcol' hslope').trans
    (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [hβ]

end AhlbergHoffman.Strict.Improvement

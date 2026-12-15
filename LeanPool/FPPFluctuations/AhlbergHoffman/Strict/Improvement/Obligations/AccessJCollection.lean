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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJCollectionAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Collection

/-!
# The collection assumption for the tail field `J_z`

Source: Part V, Section 8.3: "Proposition `access:collection` bounds the expected maximum of the
`Y`-sum on every chain tested in
`(probability:collection-assumption)` by `C_S (L+1)`. For `E'`, every chain in the square can be
visited by `O(L+1)` steps on the
index lattice from a fixed site near its lower left corner, since both coordinates increase. Values
up to one have sum
`O(L+1)`. Larger values have expected maximum sum `O(L+1)` by Corollary
`probability:integrated-tails` and the uniform `t^{-m_*}`
tail. Translation of the starting point gives the same estimate in every square. Taking the sum of
the two expected maxima proves
`(probability:collection-assumption)` for `J_z`." The tail field is `J_z = Y_z + c_S + 2 ∑_{|b-z|_∞
≤ 3K} E_b` as in `accessJ_iid`, `c_S ≥ 0` arbitrary; the list shape is that of `collection`: on a
translate `Λ_c = {z : S ∣ z - c}`, lists whose
successive increments are at least `2S` in both coordinates, inside a deterministic coordinate
square of side `L` (lower corner
`a`, any real, any `L ≥ 0`); the bound is `C (L+1)`, uniform in the scale, the pair, the translate
and the square, and (needed
by the order of choices of Part V, Section 8.3) in the geometry with `NearFaceEndpoints δ₀ g`.
Uniform over the initial direction neighborhoods (Part V, Section 7 and (8.11), convention U).
Proof: `collection` for the `Y`-part, `cutTail` (the tail `4 min(1, (C/t)^m)` with `m = 24`) and
`integrated_tails`
(in its `P(U > t) ≤ A t⁻³` form, applied on `q` independence classes of the translate: the same
classes as in
`accessJ_iid`) for the `E_b`-part; values below `1` are bounded by their number; a chain of
increments `≥ 2S` in a square of side `L`
has at most `L/(2S) + 1` sites and each site `z` carries `(6K+1)²` cut excesses (`E_b` is shared
between nearby sites, counted
with multiplicity at most `(6K+1)²`). Uses `collection`, `cutTail`, `integrated_tails`,
`accessJ_iid`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Expected maximum of `∑ J_z` over chains in a square is `O(L + 1)` (Part V, Section 8.3). -/
theorem accessJ_collection
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs K Hw m
      : ℕ, 4 < m → Hw = 4 * (m + 2) →
      20 * (Hw + r₀ + 10) < K → rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∀ cS : ℝ, 0 ≤ cS → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
        NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          let J : ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0∞ := fun z x =>
            ENNReal.ofReal (accessField π S rObs z x) + ENNReal.ofReal cS +
              2 * ∑ b ∈ Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ
                  Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3 * (K : ℤ)),
                cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x
          ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
              (_ : l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) ∧
                ∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
                  a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L),
              (l.map fun z => J z x).sum ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C * (L +
                1)) := by
  classical
  obtain ⟨δY, hδY, hY⟩ := collection P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δE, hδE, hE⟩ := cutTail P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δY δE, lt_min hδY hδE, fun q_s _hqs => ?_⟩
  let s : ℚ := 8000 / (q_s : ℚ)
  obtain ⟨rY, hrY⟩ := hY s
  obtain ⟨rE, hrE⟩ := hE s
  refine ⟨max rY rE, fun r₀ hr₀ S rObs K Hw m hm hHw hK hrObs hEven hS cS hcS => ?_⟩
  let ap₀ : AccessParams := ⟨S, rObs, K, Hw, m, 0⟩
  obtain ⟨CY, hCY, hCYbound⟩ := hrY r₀ ((le_max_left _ _).trans hr₀)
    ap₀ hm hHw hK hrObs hEven hS
  obtain ⟨CE, hCE, hCEbound⟩ := hrE r₀ ((le_max_right _ _).trans hr₀)
    S rObs K Hw m hm hHw hK hrObs hEven hS
  obtain ⟨D, hD, hDtail⟩ := AccessJCollectionAux.translated_excess_bound
    F hPF p hp hMoment hAtom hμ r₀ S rObs K Hw m hm hHw hK CE hCE
  let A : ℝ := 13 * (cS + 2 * (AccessJIidAux.neighbors K 0).card * (1 + D))
  have hA : 0 ≤ A := mul_nonneg (by norm_num)
    (add_nonneg hcS (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg zero_le_one hD)))
  refine ⟨CY + A, add_nonneg hCY hA, fun g hgs hnear => ?_⟩
  have hgs' : g.s = s := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [s, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hgs
  obtain ⟨qY, NY, hNY⟩ := hCYbound g hgs' (hnear.mono (min_le_left _ _))
  obtain ⟨qE, NE, hNE⟩ := hCEbound g hgs' (hnear.mono (min_le_right _ _))
  let Ng : ℕ+ := ⟨⌈2 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩
  refine ⟨qY * qE, max NY (max NE Ng), fun n hqn hn π c a L hL => ?_⟩
  have hqY : (qY : ℕ) ∣ (n : ℕ) :=
    dvd_trans (dvd_mul_right (qY : ℕ) (qE : ℕ)) hqn
  have hqE : (qE : ℕ) ∣ (n : ℕ) :=
    dvd_trans (dvd_mul_left (qE : ℕ) (qY : ℕ)) hqn
  have hnY : NY ≤ n := (le_max_left _ _).trans hn
  have hnE : NE ≤ n := (le_max_left NE Ng).trans ((le_max_right NY _).trans hn)
  have hng : Ng ≤ n := (le_max_right NE Ng).trans ((le_max_right NY _).trans hn)
  have hn' : 2 * latticeConstant g ≤ (n : ℝ) := by
    have hh : ((⌈2 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hng
    push_cast at hh
    linarith only [hh, Nat.le_ceil (2 * latticeConstant g)]
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let ap : AccessParams := ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩
  have ht := hNE n hqE hnE π
  have htails := hDtail π hn' ht
  have hfinite : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ z, cutExcess π ap z x ≠ ⊤ :=
    ae_all_iff.mpr fun z => CutExcessTailSumAux.ae_finite π ap z CE (ht z).1
  let V := AccessJCollectionAux.Chain S c a L
  let Y : World π.U (Bool × ℤ) → ℝ≥0∞ := fun x =>
    ⨆ (l : List (ℤ × ℤ)) (_ : V l),
      (l.map fun z => ENNReal.ofReal (accessField π S rObs z x)).sum
  change (∫⁻ x, ⨆ (l : List (ℤ × ℤ)) (_ : V l),
    (l.map fun z => AccessJIidAux.field π ap cS z x).sum ∂(worldLaw P π.U (Bool × ℤ))) ≤ _
  have hpoint : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      (⨆ (l : List (ℤ × ℤ)) (_ : V l), (l.map fun z => AccessJIidAux.field π ap cS z x).sum) ≤
        Y x + AccessJCollectionAux.correction π ap cS a L x := by
    filter_upwards [hfinite] with x hx
    refine iSup₂_le fun l hl => ?_
    exact (AccessJCollectionAux.field_chain_le π ap cS (by dsimp only [ap]; omega)
      a L c x hx l hl).trans
      (add_le_add (le_iSup₂ (f := fun (l : List (ℤ × ℤ)) (_ : V l) =>
        (l.map fun z => ENNReal.ofReal (accessField π S rObs z x)).sum) l hl) le_rfl)
  calc
    _ ≤ ∫⁻ x, Y x + AccessJCollectionAux.correction π ap cS a L x
        ∂(worldLaw P π.U (Bool × ℤ)) := lintegral_mono_ae hpoint
    _ = (∫⁻ x, Y x ∂(worldLaw P π.U (Bool × ℤ))) +
        ∫⁻ x, AccessJCollectionAux.correction π ap cS a L x ∂(worldLaw P π.U (Bool × ℤ)) :=
      lintegral_add_right _ (AccessJCollectionAux.measurable_correction π ap cS a L)
    _ ≤ ENNReal.ofReal (CY * (L + 1)) + ENNReal.ofReal (A * (L + 1)) :=
      add_le_add (hNY n hqY hnY π c a L hL)
        (AccessJCollectionAux.correction_bound π ap cS hcS D hD htails a L hL)
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hCY (by linarith only [hL]))
        (mul_nonneg hA (by linarith only [hL]))]
      congr 1
      ring

end AhlbergHoffman.Strict.Improvement

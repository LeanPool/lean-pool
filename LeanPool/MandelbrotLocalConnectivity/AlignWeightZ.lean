/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignWeightB
public import LeanPool.MandelbrotLocalConnectivity.AlignActualB

/-!
# The weights of `Align` for actual maps: the assembly of `Act.WeightH`

[Jas26a, Section 2.3 (a)–(c), Lemma 3.4 (b), Section 3.3, proof of Lemma 4.1]; [Kah06, 2.4–2.6],
proved.

`SegQ X t ℓ n` collects, for the `n`-th non-trivial time-`t` segment of the leaf `ℓ`, the data
that the weight `W t ℓ n` is read from:

* the universal cover `G : S r → U_N \ A_t` at the initial hole, with `F^N ∘ G` holomorphic, the
  lift `Θ` to the far hole, in normal form (`Lift`, `Cf`), its ideal interval
  `(lo, hi)`, and the uniformization `Ψ` of `Q(I, J)`, of width `a` (`QU`);
* for every homotopic segment of a kept leaf, a lift `w` of its piece over `tpiece`, from relative
  height `≤ δ₁` at `I` to relative height `≤ δ₂` at `J` (or back), with
  `δ₁ + δ₂ ≤ 1/25` (from `Act.small`: `δ = τ / h ≤ 1/50`);
* the width `a'` of the image pair `(I', J')` in `U \ 𝒦`, with `a ≤ κ a'`, and the listed arc of
  the canonical diagram if `a' > 2`.

`W t ℓ n + 2 = max a 2`. `weightH_of_segQ`: `SegQ` for every segment gives `Act.WeightH`.
Everything in this file is proved; `SegQ` itself is constructed from the
results of `MLC/SurfacePair.lean`, `MLC/WeightTest*.lean`, `MLC/WeightInj*.lean`,
`MLC/WeightWidth*.lean`, `MLC/AlignProj.lean`.
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.AlignActual
open MLC.Surf MLC.AmpFinal MLC.CanonProof MLC.Funnel MLC.AlignWeight

variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/-- **The data of the weight of one segment** (see the module docstring). -/
structure SegQ (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) where
  /-- The height of the strip used to measure the segment. -/
  r : ℝ
  /-- The height of the comparison strip. -/
  r' : ℝ
  /-- The lower endpoint of the vertical parameter interval. -/
  lo : ℝ
  /-- The upper endpoint of the vertical parameter interval. -/
  hi : ℝ
  /-- The length parameter of the quadrilateral. -/
  a : ℝ
  /-- The first boundary constant for the comparison of strips. -/
  cA : ℝ
  /-- The second boundary constant for the comparison of strips. -/
  cB : ℝ
  /-- The third boundary constant for the comparison of strips. -/
  cC : ℝ
  /-- The fourth boundary constant for the comparison of strips. -/
  cD : ℝ
  /-- The normalized distance allowance at the first end of a lift. -/
  δ₁ : ℝ
  /-- The normalized distance allowance at the second end of a lift. -/
  δ₂ : ℝ
  /-- The map from quadrilateral coordinates to the strip of height `r`. -/
  Φ : ℂ → ℂ
  /-- The inverse coordinate map on the quadrilateral. -/
  Ψ : ℂ → ℂ
  /-- The comparison map into the second strip. -/
  Θ : ℂ → ℂ
  /-- The inverse coordinate map for the strip comparison. -/
  Θ' : ℂ → ℂ
  /-- The map from the first strip into the domain of the return map. -/
  G : ℂ → ℂ
  /-- The covering projection corresponding to the strip of height `r`. -/
  Pa : ℂ → ℂ
  /-- The covering projection corresponding to the strip of height `r'`. -/
  Pb : ℂ → ℂ
  q : QU r lo hi a Φ Ψ
  cf : Cf r r' Θ cA cB cC cD
  L : Lift Pa Pb r r' Θ Θ'
  hJ : Jv r r' Θ = Ioo lo hi
  hP : DifferentiableOn ℂ (fun z => X.F^[8 * X.p] (G z)) (S r)
  hG : ContinuousOn G (S r)
  hGW : MapsTo G (S r) (X.F^[8 * X.p] ⁻¹' X.U)
  hδ : δ₁ + δ₂ ≤ 1 / 25
  lifts :
    ∀ ℓ' n',
      Hor X.B ℓ' →
        n' < X.tl t ℓ' →
          HomU (X.M.Fl t) (X.ts t ℓ' n') (X.ts t ℓ n) →
            ∃ (c d : ℝ) (w f v : ℝ → ℂ) (E : Set ℝ),
              c ≤ d ∧
                ContinuousOn w (Icc c d) ∧
                  (∀ y ∈ Icc c d, w y ∈ S r) ∧
                    (∀ y ∈ Icc c d, X.F^[8 * X.p] (G (w y)) = f y) ∧
                      (∀ y ∈ Ioo c d, HasDerivAt f (v y) y) ∧
                        E.Countable ∧
                          (∀ y ∈ Ioo c d \ E,
                              deriv (fun z => X.F^[8 * X.p] (G z)) (w y) ≠ 0) ∧
                            ((w c).im / r ≤ δ₁ ∧ (Θ (w d)).im / r' ≤ δ₂ ∨
                                (Θ (w c)).im / r' ≤ δ₂ ∧ (w d).im / r ≤ δ₁) ∧
                              ∀ ρ : ℂ → ℝ≥0∞,
                                ∫⁻ y in Ioo c d, ρ (G (w y)) * ENNReal.ofReal ‖v y‖ ≤
                                  X.B.flow.len ρ ℓ' (X.tp t ℓ' n')
  /-- The comparison length controlled by the model arc weights. -/
  a' : ℝ
  comp : a ≤ X.κ * a'
  listed :
    2 < a' →
      ∃ α, Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) ∧ a' ≤ X.B.X α + 2

namespace Act

/-- the segments that carry a weight -/
def Seg (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) : Prop := t ≤ 8 * X.p ∧ Hor X.B ℓ ∧ n < X.tl t ℓ

open scoped Classical in
/-- **The weight**: `W + 2 = max a 2`, `a` the width of `Q(I, J)`; `0` off the segments. -/
def wt (hQ : ∀ t ℓ n, X.Seg t ℓ n → Nonempty (SegQ X t ℓ n)) (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) : ℝ :=
  if h : X.Seg t ℓ n then max (hQ t ℓ n h).some.a 2 - 2 else 0

lemma wt_eq (hQ : ∀ t ℓ n, X.Seg t ℓ n → Nonempty (SegQ X t ℓ n)) {t : ℕ} {ℓ : X.B.Leaf}
    {n : ℕ} (h : X.Seg t ℓ n) : X.wt hQ t ℓ n = max (hQ t ℓ n h).some.a 2 - 2 := by
  classical
  rw [wt, dite_eq_left_of_eq_true (eq_true h)]

lemma wt_nonneg (hQ : ∀ t ℓ n, X.Seg t ℓ n → Nonempty (SegQ X t ℓ n)) (t : ℕ) (ℓ : X.B.Leaf)
    (n : ℕ) : 0 ≤ X.wt hQ t ℓ n := by
  classical
  unfold wt; split_ifs
  · linarith [le_max_right (Nonempty.some (hQ t ℓ n ‹_›)).a 2]
  · exact le_rfl

/-- the factor of the rescaling: `(1 - δ)⁻² ≤ 1.1` for `δ ≤ 1/25` -/
lemma scale_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : δ ≤ 1 / 25) : a / (1 - δ) ^ 2 ≤ 1.1 * a := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h2 : (24 / 25 : ℝ) ^ 2 ≤ (1 - δ) ^ 2 := by gcongr; linarith
  nlinarith

/--
**`Act.WeightH` from the data of the segments.** All of `W ≥ 0`, `test` and `proj` is proved here
from `SegQ`.
-/
theorem weightH_of_segQ (hQ : ∀ t ℓ n, X.Seg t ℓ n → Nonempty (SegQ X t ℓ n)) : X.WeightH :=
  by
  have hg : Differentiable ℝ X.F^[8 * X.p] :=
    (contDiff_iter X.hF _).differentiable (by simp)
  have hW : MeasurableSet (X.F^[8 * X.p] ⁻¹' X.U) :=
    (X.T.hU.preimage (contDiff_iter X.hF _).continuous).measurableSet
  refine
    ⟨X.wt hQ, X.wt_nonneg hQ, fun t ht ℓ hℓ n hn ε hε => ?_, fun t ht ℓ hℓ n hn hpos => ?_⟩
  · have hs : X.Seg t ℓ n := ⟨ht, hℓ, hn⟩
    set Q := (hQ t ℓ n hs).some
    obtain ⟨ρ, hρm, hρa, hρl⟩ :=
      test_surf (δ₁ := Q.δ₁) (δ₂ := Q.δ₂) Q.q Q.cf Q.L Q.hJ Q.hP Q.hG hg X.hdet hW Q.hGW
        (by linarith [Q.hδ])
    refine ⟨ρ, hρm, ?_, fun ℓ' n' hℓ' hn' e => ?_⟩
    · refine hρa.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [X.wt_eq hQ hs]
      have h1 := scale_le Q.q.pos.le (show Q.δ₁ + Q.δ₂ ≤ 1 / 25 from Q.hδ)
      rw [show 1 - Q.δ₁ - Q.δ₂ = 1 - (Q.δ₁ + Q.δ₂) by ring]
      have h2 := le_max_left Q.a 2
      nlinarith
    · obtain ⟨c, d, w, f, v, E, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ :=
        Q.lifts ℓ' n' hℓ' hn' e
      exact (hρl c d w f v E k1 k2 k3 k4 k5 k6 k7 k8).trans (k9 ρ)
  · have hs : X.Seg t ℓ n := ⟨ht, hℓ, hn⟩
    set Q := (hQ t ℓ n hs).some
    refine ⟨Q.a, Q.a', by rw [X.wt_eq hQ hs]; ring, Q.comp, ?_⟩
    by_cases h2 : 2 < Q.a'
    · obtain ⟨α, h3, h4⟩ := Q.listed h2
      exact .inl ⟨α, h3, by rw [max_eq_left h2.le]; exact h4⟩
    · exact .inr (by rw [max_eq_right (not_lt.1 h2)]; norm_num)

end Act
end MLC.AlignActual

/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step5
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Local form of the no-excess argument (`locexlem`)

Lemma `locexlem`, with `c_∘ = |B₁| / (2 · 16ⁿ)`.

* `Q` is a bounded open set, `w ∈ L¹(Q)`, and for every integer `j ≥ 1` the truncation `T_j w`
  lies in `W^{1,p}(Q)` with `∫_Q |DT_j w|ᵖ ≤ C_w j`; the hypothesis has the form of
  `locexlem.integer_truncations`.
* `w̃` is the function of Lemma `lem:finite` (local clause), defined and finite
  q.e. in `Q`. It is given as a real function `wt` (finite by construction) such that, for every
  integer `j ≥ 1`, `T_j w̃` is quasi continuous in `Q` and equal to `T_j w` a.e. in `Q`, that is,
  `T_j w̃` is the quasi continuous representative of `T_j w` in `Q` (
  `T_k w̃ = T_k (T_j w̃)` for real `0 < k ≤ j`). It is unique up to polar sets, and every such
  `wt` is allowed. Since the sinks do not charge polar sets, the choice is immaterial.
* `β^±` are finite nonnegative Borel measures on `Q`; `s_ℓ^±` (`ℓ ≥ 1`) are nonnegative Borel
  measures on `Q` with one bound on their masses, not charging polar Borel sets, and carried by
  `{w̃ ≥ ℓ}`, `{w̃ ≤ -ℓ}`: the outer measure of the complement vanishes.
* One pair `c_* ∈ (0, c_∘]`, `C₁` gives (a) and (b) for every integer `ℓ ≥ 1` and every ball
  `B_r(x₀) ⊆ Q`.

The conclusion is (i) a polar Borel `N ⊆ Q` with `β^±(Q ∖ N) = 0`, (ii) `β⁺ ⟂ β⁻`, and (iii)
`β^±(E) = 0` for every Borel `E ⊆ Q` such that every `x ∈ E` has `r_x > 0` with
`|{w = 0} ∩ B_s(x)| ≥ 16ⁿ c_* sⁿ` for `0 < s < r_x`. The sets `{w > ℓ}`, `{w < -ℓ}`, `{w = 0}`
are taken inside `Q`; their Lebesgue measures do not depend on the representative of `w`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `locexlem`: clauses (i)–(iii). -/
theorem locexlem {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (_hQ : Bornology.IsBounded (Q : Set (Fin n → ℝ)))
    (w : (Fin n → ℝ) → ℝ) (_hw : Integrable w (volume.restrict (Q : Set (Fin n → ℝ))))
    (Cw : ℝ)
    (_hT : ∀ (j : ℕ) (hj : (0 : ℝ) < j), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolev Q p (by linarith) (fun x => trunc j hj (w x)) G ∧
        ∫ x in (Q : Set (Fin n → ℝ)), len (G x) ^ p ≤ Cw * j)
    (wt : (Fin n → ℝ) → ℝ)
    (_hwt : ∀ (j : ℕ) (hj : (0 : ℝ) < j),
      IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (fun x => trunc j hj (wt x)) ∧
        (fun x => trunc j hj (wt x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
          fun x => trunc j hj (w x))
    (βp βm : Measure ↥(Q : Set (Fin n → ℝ))) [IsFiniteMeasure βp] [IsFiniteMeasure βm]
    (sp sm : ℕ → Measure ↥(Q : Set (Fin n → ℝ)))
    (_hsbound : ∃ S : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ →
      sp ℓ Set.univ ≤ ENNReal.ofReal S ∧ sm ℓ Set.univ ≤ ENNReal.ofReal S)
    (_hspolar : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ E : Set ↥(Q : Set (Fin n → ℝ)), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → sp ℓ E = 0 ∧ sm ℓ E = 0)
    (_hscarried : ∀ ℓ : ℕ, 1 ≤ ℓ →
      sp ℓ {x | wt (x : Fin n → ℝ) < ℓ} = 0 ∧ sm ℓ {x | -(ℓ : ℝ) < wt (x : Fin n → ℝ)} = 0)
    (cstar C₁ : ℝ) (_hcstar : 0 < cstar)
    (_hcstar' : cstar ≤ volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) /
      (2 * 16 ^ n))
    (_hab : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      -- (a)
      (cstar * r ^ n ≤ volume.real ((euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) \
          {x | (ℓ : ℝ) < w x}) →
        βp.real {x | (x : Fin n → ℝ) ∈ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))} ≤
          C₁ * ((sp ℓ).real {x | (x : Fin n → ℝ) ∈ (euclidBall x₀ r : Set (Fin n → ℝ))} +
            r ^ (((n : ℝ) - p) / p) *
              volume.real ({x | (ℓ : ℝ) < w x} ∩ (euclidBall x₀ r : Set (Fin n → ℝ))) ^
                (1 / conjExponent n p hp hpn))) ∧
      -- (b)
      (cstar * r ^ n ≤ volume.real ((euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) \
          {x | w x < -(ℓ : ℝ)}) →
        βm.real {x | (x : Fin n → ℝ) ∈ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))} ≤
          C₁ * ((sm ℓ).real {x | (x : Fin n → ℝ) ∈ (euclidBall x₀ r : Set (Fin n → ℝ))} +
            r ^ (((n : ℝ) - p) / p) *
              volume.real ({x | w x < -(ℓ : ℝ)} ∩ (euclidBall x₀ r : Set (Fin n → ℝ))) ^
                (1 / conjExponent n p hp hpn)))) :
    -- (i)
    (∃ N : Set ↥(Q : Set (Fin n → ℝ)), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      βp Nᶜ = 0 ∧ βm Nᶜ = 0) ∧
    -- (ii)
    βp ⟂ₘ βm ∧
    -- (iii)
    ∀ E : Set ↥(Q : Set (Fin n → ℝ)), MeasurableSet E →
      (∀ x ∈ E, ∃ rx : ℝ, 0 < rx ∧ ∀ s : ℝ, 0 < s → s < rx →
        16 ^ n * cstar * s ^ n ≤
          volume.real ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ w y = 0} ∩
            (euclidBall (x : Fin n → ℝ) s : Set (Fin n → ℝ)))) →
      βp E = 0 ∧ βm E = 0 := by
  choose! G hG hGe using _hT
  have ht : locexlem.Truncations p Q w wt G Cw :=
    ⟨hG, fun j hj => hGe j (by exact_mod_cast (show 0 < j by omega)), _hwt⟩
  let β : Bool → Measure Q := fun b => if b then βp else βm
  let s : Bool → ℕ → Measure Q := fun b => if b then sp else sm
  let d : locexlem.Data p Q := {
    hp := hp
    hpn := hpn
    bounded := _hQ
    w := w
    int := _hw
    wt := wt
    G := G
    Cw := Cw
    tr := ht
    β := β
    fin := by
      intro b
      cases b
      · exact inferInstanceAs (IsFiniteMeasure βm)
      · exact inferInstanceAs (IsFiniteMeasure βp)
    s := s
    bound := by
      obtain ⟨S, hS⟩ := _hsbound
      refine ⟨S, fun b l hl => ?_⟩
      cases b
      · exact (hS l hl).2
      · exact (hS l hl).1
    diffuse := by
      intro b l hl E hE he
      cases b
      · exact (_hspolar l hl E hE he).2
      · exact (_hspolar l hl E hE he).1
    carried := _hscarried
    c := cstar
    C := C₁
    hc := _hcstar
    hc' := _hcstar'
    ab := by
      intro b l hl x r hr hs hthin
      cases b
      · exact (_hab l hl x r hr hs).2 hthin
      · exact (_hab l hl x r hr hs).1 hthin
  }
  obtain ⟨N, μ, A, f, H⟩ := locexlem.step1 d
  obtain ⟨hN, hsing, hE⟩ := locexlem.step5 H
  exact ⟨⟨N, H.borel, H.polar, hN⟩, hsing, hE⟩

end PLaplace.Paper

end

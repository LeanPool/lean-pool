/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowConcentration
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux

/-!
# Row concentration for the observations of a world (`oneCap`)

Source: Part V, Lemma 6.4 and Section 6.3 (Lemma 6.4) and Part V, Section 8.4.

`row_concentration` is generic: it takes an independent family `ξ_j` with locations `loc j` and
observations
`W_{i,k}` measurable with respect to the inputs located within `l` of `(i d, k σ)`. For a world the
independent family is the
family of its sites (`iIndepFun_siteVal`), located by `siteLoc` and read in the `(u, y)`
coordinates. A bounded measurable
function that is almost surely unchanged by resampling outside a region (`link_locality`) has a
version that is
measurable for the sigma-field of the sites in the region (`exists_regionField_fun`), and the lemma
`rowConc_world`
applies `row_concentration` to these versions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OneCapAux

/-- Measurable structure on the sample space of the given private field. -/
local instance instMeasurableSpaceSample (U : PrivateField) : MeasurableSpace U.Sample :=
  U.sampleMeasurable

/-- A bounded measurable function that is almost surely unchanged by resampling outside `I` has a
bounded version
measurable for the sigma-field of the sites located in `I`. -/
theorem exists_regionField_fun (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) {Λ :
Type}
    (I : Set Plane) (G : World U Λ → ℝ) (B : ℝ) (hG : Measurable G) (hB : ∀ x, |G x| ≤ B)
    (hloc : ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G (mergeWorld I x y) = G x) :
    ∃ W : World U Λ → ℝ, Measurable[WorldLawIndep.regionField U Λ I, inferInstance] W ∧
      (∀ x, |W x| ≤ B) ∧ W =ᵐ[worldLaw P U Λ] G := by
  classical
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P U Λ
  have hmeas : MeasurableSet {p : World U Λ × World U Λ | G (mergeWorld I p.1 p.2) = G p.1} :=
    measurableSet_eq_fun (hG.comp (WorldLawIndep.measurable_mergeWorld I)) (hG.comp measurable_fst)
  have hae' := (Measure.ae_ae_comm (p := fun x y => G (mergeWorld I x y) = G x) hmeas).1 hloc
  obtain ⟨y₀, hy₀⟩ := hae'.exists
  exact ⟨fun x => G (mergeWorld I x y₀), hG.comp (WorldLawIndep.measurable_mergeWorld_left I y₀),
    fun x => hB _, hy₀⟩


/-- The `(u, y)` coordinates of the location of a site, in scaled space. -/
noncomputable def siteUY {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (U :
PrivateField)
    (Λ : Type) (c : WorldLawIndep.Site U Λ) : ℝ × ℝ :=
  (uyCoord g ((1 / (n : ℝ)) • WorldLawIndep.siteLoc U Λ c) 0,
    uyCoord g ((1 / (n : ℝ)) • WorldLawIndep.siteLoc U Λ c) 1)

/-- The square of the inputs read by the link `(i, k)`, of radius `l` in `(u, y)` coordinates. -/
def linkRegion {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (l : ℝ) (i k : ℤ) :
Set Plane :=
  {pt : Plane | |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (i : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ l ∧
    |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ l}

/-- Lemma 6.4 (`row_concentration`) for the observations of a world. -/
theorem rowConc_world {μ : PlaneNorm} {f : FlatFace μ} (P : Measure Config) [IsProbabilityMeasure P]
    (hP : iIndepFun (fun (e : Edge) (ω : Config) => ω e) P)
    (q : ℕ+) (B l σ d₀ d₁ : ℝ) (hB : 0 ≤ B) (hl : 0 ≤ l) (hσ : 0 < σ) (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ d₁)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ η₀ : ℝ, 0 < δ₀ ∧ 0 < η₀ ∧ ∃ N₀ : ℕ, ∀ (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n),
      rowSpacing g = σ → d₀ ≤ 1 - (g.s : ℝ) ^ 2 → 1 - (g.s : ℝ) ^ 2 ≤ d₁ →
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ Gf : ℤ → ℤ → World π.U (Bool × ℤ) → ℝ, (∀ i k, Measurable (Gf i k)) → (∀ i k x, |Gf i k x| ≤
      B) →
      (∀ i k, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
        Gf i k (mergeWorld (linkRegion g n l i k) x y) = Gf i k x) →
      ∀ mbar : ℝ, (∀ k i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℕ)),
          ∫ x, Gf i k x ∂(worldLaw P π.U (Bool × ℤ))) = (q : ℝ) * mbar) →
      ∃ W : ℤ → ℤ → World π.U (Bool × ℤ) → ℝ,
        (∀ i k, W i k =ᵐ[worldLaw P π.U (Bool × ℤ)] Gf i k) ∧
        ∀ N : ℕ, N₀ ≤ N →
          ∫⁻ x, ⨆ (k : ℕ → ℤ) (O : Finset ℕ) (_ : O ⊆ Finset.range N ∧
              ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ₀ * N ∧
              (O.card : ℝ) ≤ η₀ * N),
            ENNReal.ofReal |∑ i ∈ Finset.range N \ O, (W (i : ℤ) (k i) x - mbar)|
            ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (ε * N) := by
  classical
  obtain ⟨δ₀, η₀, hδ₀, hη₀, N₀, hRC⟩ := row_concentration.{0} q B l σ d₀ d₁ hB hl hσ hd₀ hd₁ ε hε
  refine ⟨δ₀, η₀, hδ₀, hη₀, N₀, fun g n π hσg hd₁' hd₂' => ?_⟩
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  intro Gf hGm hGb hGloc mbar hmean
  have hex : ∀ i k, ∃ W : World π.U (Bool × ℤ) → ℝ,
      Measurable[WorldLawIndep.regionField π.U (Bool × ℤ) (linkRegion g n l i k), inferInstance] W ∧
      (∀ x, |W x| ≤ B) ∧ W =ᵐ[worldLaw P π.U (Bool × ℤ)] Gf i k := fun i k =>
    exists_regionField_fun P π.U _ (Gf i k) B (hGm i k) (hGb i k) (hGloc i k)
  choose W hWm hWb hWae using hex
  refine ⟨W, hWae, fun N hN => ?_⟩
  have hξm : ∀ c : WorldLawIndep.Site π.U (Bool × ℤ),
      Measurable (fun x : World π.U (Bool × ℤ) => WorldLawIndep.siteVal π.U (Bool × ℤ) x c) :=
    fun c => WorldLawIndep.measurable_siteVal c
  have hset : ∀ i k : ℤ, {c : WorldLawIndep.Site π.U (Bool × ℤ) |
      max (|(siteUY g n π.U (Bool × ℤ) c).1 - (i : ℝ) * (1 - (g.s : ℝ) ^ 2)|)
        (|(siteUY g n π.U (Bool × ℤ) c).2 - (k : ℝ) * σ|) ≤ l} =
      {c | WorldLawIndep.siteLoc π.U (Bool × ℤ) c ∈ linkRegion g n l i k} := by
    intro i k
    ext c
    simp only [Set.mem_ofPred_eq, max_le_iff, linkRegion, siteUY, rowHeight, hσg]
  have := hRC (World π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) (WorldLawIndep.Site π.U (Bool × ℤ))
    (fun _ => WorldLawIndep.Val π.U) (fun c x => WorldLawIndep.siteVal π.U (Bool × ℤ) x c)
    (siteUY g n π.U (Bool × ℤ)) hξm (WorldLawIndep.iIndepFun_siteVal P hP π.U (Bool × ℤ))
    (1 - (g.s : ℝ) ^ 2) hd₁' hd₂' W ?_ (fun i k x => hWb i k x) mbar ?_ N hN
  · exact this
  · intro i k
    rw [hset i k]
    exact hWm i k
  · intro k i₀
    rw [← hmean k i₀]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (hWae i k)

end AhlbergHoffman.Strict.Improvement.OneCapAux

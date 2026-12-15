/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187UncutHeatRepresentative
public import LeanPool.C187.C187LabeledTerminalDensity
public import LeanPool.C187.C187BrownianL2Action

/-! The literal path formula represents the actual heat on the full real sector. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State
local notation "Labeled" => Lp ℝ 2 (volume : Measure Z)

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
private theorem physical_heat_rep_of_dense_test {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy g : ℝ) {t : ℝ} (ht : 0 < t) (H : State →L[ℝ] State)
    (hTest : ∀ {F : Z → ℝ}, Continuous F → (∃ a : ℝ, ∀ x, |F x| ≤ a) → Integrable F →
      SeparatelyAntisymmetric (fun x : X => F (labeledPositions x)) →
      ∀ u : State, ((u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
        (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F)
        =ᵐ[volume] (H u : X → ℝ)) :
    ∀ (u : State), (∀ p : SpeciesPermutations N M,
      (fun x => u (relabel p x)) =ᵐ[volume] fun x => permutationSign p * u x) →
      ∀ F : Z → ℝ, ((u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
        (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F)
        =ᵐ[volume] (H u : X → ℝ) := by
  let U := boundedCutoffPathTrap (N + M) ωx ωy
  let W (a : Z) := U a + g * pairPotential w a
  let R := particleAxisReindex (N + M)
  let M' := katoEuclideanEquiv (N + M)
  let e : X ≃ᵐ Z := R.toHomeomorph.toMeasurableEquiv.trans M'.symm
  have he : MeasurePreserving e :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp R.measurePreserving
  have hc (x : X) : e x = labeledPositions x := inverseKatoEuclidean_particleAxisReindex x
  have hExists := exists_continuous_brownianL2Action hw hKato
    (continuous_boundedCutoffPathTrap (N + M) ωx ωy)
    (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) g ht
  rcases hExists with ⟨P, hP, hPrep⟩
  let Q : State → Labeled := Lp.compMeasurePreserving e.symm he.symm
  let Q' : Labeled → State := Lp.compMeasurePreserving e he
  let D (u : State) : State := Q' (P (Q u))
  have hD : Continuous D :=
    (Lp.isometry_compMeasurePreserving he).continuous.comp
      (hP.comp (Lp.isometry_compMeasurePreserving he.symm).continuous)
  have hNative (u : State) (F : Z → ℝ)
      (hu : (u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) :
      (D u : X → ℝ) =ᵐ[volume] fun x =>
        continuousConfigBrownianFeynmanKacValue (labeledPositions x) t W F := by
    have hlabel : (Q u : Z → ℝ) =ᵐ[volume] F := by
      refine (Lp.coeFn_compMeasurePreserving u he.symm).trans ?_
      have hun := he.symm.quasiMeasurePreserving.ae_eq_comp hu
      filter_upwards [hun] with a ha
      change u (e.symm a) = F (labeledPositions (e.symm a)) at ha
      rw [← hc, e.apply_symm_apply] at ha
      exact ha
    have hstart := he.quasiMeasurePreserving.ae_eq_comp (hPrep (Q u))
    refine (Lp.coeFn_compMeasurePreserving (P (Q u)) he).trans ?_
    filter_upwards [hstart] with x hx
    change P (Q u) (e x) = continuousConfigBrownianFeynmanKacValue (e x) t W (Q u) at hx
    exact hx.trans ((continuousConfigBrownianFeynmanKacValue_congr_ae_terminal ht
        (e x) W hlabel).trans
      (congrArg (fun a => continuousConfigBrownianFeynmanKacValue a t W F) (hc x)))
  let s : Set State := {v | ∃ F : Z → ℝ, Continuous F ∧ (∃ a : ℝ, ∀ z, |F z| ≤ a) ∧
    Integrable F ∧ SeparatelyAntisymmetric (fun x : X => F (labeledPositions x)) ∧
    ((v : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))}
  have hAgree : Set.EqOn D H s := by
    rintro u ⟨F, hF, hb, h₁, hSign, hu⟩
    apply Lp.ext
    exact (hNative u F hu).trans (hTest hF hb h₁ hSign u hu)
  intro u hSector F hu
  have hDense : u ∈ closure s := mem_closure_labeledTerminalStates hSector
  have heq : D u = H u := hAgree.closure hD H.continuous hDense
  have hread := hNative u F hu
  rw [heq] at hread
  exact hread.symm

/-- On every state of the exact printed sector, the literal signed path value
is a representative of the physical positive-time heat in Eq. (9). -/
theorem exists_physical_uncut_heat_sector_ae {w : KatoPlane → ℝ}
    (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy g w s A ∧
      (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ (u : State), (∀ p : SpeciesPermutations N M,
        (fun x => u (relabel p x)) =ᵐ[volume] fun x => permutationSign p * u x) →
      ∀ F : Z → ℝ, ((u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      ∀ t : ℝ≥0, 0 < (t : ℝ) →
        (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
          (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F)
          =ᵐ[volume]
        (@physicalCompactHeat N M R hPos hCompact s t u : X → ℝ) := by
  have hExists := @exists_physical_uncut_heat_ae N M ωx ωy w hw heven hKato hx hy g
  rcases hExists with ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hPair⟩
  refine ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, ?_⟩
  intro u hSector F hu t ht
  let H := @physicalCompactHeat N M R hPos hCompact s t
  have hTest {G' : Z → ℝ} (hF : Continuous G') (hb : ∃ a : ℝ, ∀ x, |G' x| ≤ a)
      (h₁ : Integrable G') (hSign : SeparatelyAntisymmetric (fun x : X => G' (labeledPositions x)))
      (v : State) (hv : (v : X → ℝ) =ᵐ[volume] fun x => G' (labeledPositions x)) :
      (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
        (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) G')
        =ᵐ[volume] (H v : X → ℝ) :=
    hPair hF hb h₁ hSign v hv t ht
  exact physical_heat_rep_of_dense_test hw hKato ωx ωy g ht H hTest u hSector F hu

end C187.PassB

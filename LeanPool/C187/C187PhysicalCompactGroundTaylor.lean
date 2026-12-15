/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalGroundPath
public import LeanPool.C187.C187LabeledCompactPathTaylor

/-! The actual oriented ground branch has the compact expansion of Lemma 3. -/

@[expose] public section

open Filter MeasureTheory C187.Occupation
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "μP" => configBrownianMeasure (N + M)

private theorem quadraticExpansion_at_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {R : ℝ → C(K, ℝ)} {R₀ R₁ : C(K, ℝ)} (h : C187.HasQuadraticExpansion R R₀ R₁) :
    R 0 = R₀ := by
  unfold C187.HasQuadraticExpansion at h
  rcases h.exists_pos with ⟨C, _, hC⟩
  have hz : ‖R 0 - R₀‖ ≤ 0 := by simpa using hC.bound.self_of_nhds
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- The aligned physical ground states have one global continuous representative
with a shared first coefficient and the quadratic remainder on every compact. -/
theorem exists_physical_compact_ground_taylor {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∃ (u φ₁ : State) (φ : ℝ → State) (energy : ℝ → ℝ) (E₁ : ℝ)
      (rep : ℝ → X → ℝ) (drep : X → ℝ),
      ((u : X → ℝ) =ᵐ[volume] zeroCouplingWavefunction ωx ωy) ∧
      C187.HasQuadraticExpansion φ u φ₁ ∧
      C187.HasQuadraticExpansion energy (sectorFillingEnergy ωx ωy (groundFilling N)
          (groundFilling M)) E₁ ∧
      (∀ g, Continuous (rep g)) ∧
      (∀ᶠ g : ℝ in 𝓝 0, 0 < ⟪u, φ g⟫_ℝ ∧
        IsGappedPhysicalGroundState ωx ωy g w (energy g) (φ g) ∧
        rep g =ᵐ[volume] (φ g : X → ℝ)) ∧
      ∀ (K : Set X) (hK : IsCompact K),
        let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
          (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
          C187.HasQuadraticExpansion repK (repK 0) dK := by
  let v := hw.mk w
  let U := boundedCutoffPathTrap (N + M) ωx ωy
  have hwv : w =ᵐ[volume] v := hw.ae_eq_mk
  have hvEven := even_ae_of_pairRepresentative hwv heven
  have hKatoV : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hKato.congr fun s => planarKato_congr hwv s
  have hRel : PhysicalRelativePairBound N M v :=
    physicalRelativePairBound_of_kato hw.measurable_mk hKatoV
  have hy₀ : 0 < ωy := (mul_nonneg (Nat.cast_nonneg _) hx.le).trans_lt hy
  let E₀ := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
  have hBranch := exists_physicalKatoGroundRayBranch hw hKato hN hM hx hy
  rcases hBranch with ⟨u, φ₁, φ, energy, E₁, hu, hφ, hE, hNear⟩
  let Q := physicalLabeledL2 N M
  let P (p : KatoPlane → ℝ) (g : ℝ) (f : State) (x : X) :=
    continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
      (fun a => U a + g * pairPotential p a) (Q f)
  let rep (g : ℝ) (x : X) := Real.exp ((t : ℝ) * energy g) * P w g (φ g) x
  let coeff (x : X) :=
    ∫ ω, (Real.exp (-continuousConfigBrownianAction (labeledPositions x) t U ω) *
      (-continuousConfigBrownianAction (labeledPositions x) t (pairPotential v) ω)) *
        Q u (continuousConfigBrownian (labeledPositions x) (t : ℝ).toNNReal ω) ∂μP
  let drep (x : X) := Real.exp ((t : ℝ) * E₀) *
    (coeff x + P v 0 φ₁ x + ((t : ℝ) * E₁) * P v 0 u x)
  have hPV (g : ℝ) (f : State) (x : X) : P w g f x = P v g f x := by
    have hPot := (@labeledPairPotential_congr_ae N M w v hwv).mono fun a h =>
      congrArg (fun q : ℝ => U a + g * q) h
    exact continuousConfigBrownianFeynmanKacValue_congr_ae_potential
      (labeledPositions x) t hPot (Q f)
  have hDom := @physicalFormDomain_congr_ae N M w v hwv ωx ωy
  have hForm (g : ℝ) : @physicalForm N M ωx ωy g w = physicalForm ωx ωy g v :=
    funext fun z => funext fun z' => physicalForm_congr_ae hwv ωx ωy g z z'
  refine ⟨u, φ₁, φ, energy, E₁, rep, drep, hu, hφ, hE, ?_, ?_, ?_⟩
  · intro g
    exact continuous_const.mul (continuous_physical_uncut_path hw hKato ωx ωy g t ht
      (φ g) (ae_eq_physicalLabeledL2 (φ g)))
  · filter_upwards [hNear] with g hg
    refine ⟨hg.1, hg.2, ?_⟩
    have hGV : IsGappedPhysicalGroundState ωx ωy g v (energy g) (φ g) := by
      simpa only [IsGappedPhysicalGroundState, hDom, hForm g] using hg.2
    have hPath := ae_eq_physical_weak_ground_path hw.measurable_mk hvEven hKatoV hRel hx hy₀
      g (energy g) (φ g) hGV t ht
    have hRep : rep g =ᵐ[volume] fun x => Real.exp ((t : ℝ) * energy g) * P v g (φ g) x :=
      ae_of_all volume fun x => congrArg (Real.exp ((t : ℝ) * energy g) * ·) (hPV g (φ g) x)
    exact hRep.trans hPath
  · intro K hK
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let x : K → Z := fun k => labeledPositions k.val
    have hX : Continuous x := (continuous_labeledPositions (N := N)
        (M := M)).comp continuous_subtype_val
    have hOperators := exists_labeled_compact_path_taylor x hX hw.measurable_mk hKatoV
      (continuous_boundedCutoffPathTrap (N + M) ωx ωy)
      (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) (t : ℝ) ht (b := 1) (η := 1)
          zero_lt_one zero_lt_one
    rcases hOperators with ⟨S, S₁, hS, hS₁, hExpansion⟩
    let repK (g : ℝ) : C(K, ℝ) := Real.exp ((t : ℝ) * energy g) • S g (Q (φ g))
    let B₀ : C(K, ℝ) := Real.exp ((t : ℝ) * E₀) • S 0 (Q u)
    let B₁ : C(K, ℝ) := Real.exp ((t : ℝ) * E₀) •
      (S₁ (Q u) + S 0 (Q φ₁) + ((t : ℝ) * E₁) • S 0 (Q u))
    have hKexp : C187.HasQuadraticExpansion repK B₀ B₁ :=
      C187.compact_uniform_ground_branch_expansion t energy E₀ E₁ (fun g => Q (φ g)) (Q u) (Q φ₁)
        S (S 0) S₁ repK hE (quadraticExpansion_physicalLabeledL2 hφ) hExpansion
        (Eventually.of_forall fun _ => rfl)
    have h₀ := quadraticExpansion_at_zero hKexp
    refine ⟨repK, B₁, ?_, ?_, h₀.symm ▸ hKexp⟩
    · intro g k
      change Real.exp ((t : ℝ) * energy g) * S g (Q (φ g)) k = rep g k.val
      exact congrArg (Real.exp ((t : ℝ) * energy g) * ·) ((hS g _ k).trans (hPV g (φ g) k.val).symm)
    · intro k
      change Real.exp ((t : ℝ) * E₀) *
        (S₁ (Q u) k + S 0 (Q φ₁) k + ((t : ℝ) * E₁) * S 0 (Q u) k) = _
      rw [hS₁, hS, hS]

end C187.PassB

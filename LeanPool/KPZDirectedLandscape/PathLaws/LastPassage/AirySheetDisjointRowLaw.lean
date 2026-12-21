/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAffineRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceIndependence

/-! # Airy sheet disjoint row law -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

private theorem disjoint_block_independence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, AEMeasurable (B j) μ) (hind : iIndepFun B μ)
    (a b : ℕ) (s t c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    IndepFun (fun ω (i : Fin (a + 1)) => brownianAffinePath s c hc (B (-(i.val : ℤ)) ω))
      (fun ω (i : Fin (b + 1)) =>
        brownianAffinePath t d hd (B (-(a : ℤ) - 1 - i.val) ω)) μ := by
  classical
  -- Separate the original row labels before applying either affine map.
  let S : Finset ℤ := Finset.Icc (-(a : ℤ)) 0
  let T : Finset ℤ := Finset.Icc (-(a : ℤ) - 1 - b) (-(a : ℤ) - 1)
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [S, T, Finset.mem_Icc] at hx hy
    omega
  let ip : Fin (a + 1) → S := fun i => ⟨-(i.val : ℤ), by
    simp only [S, Finset.mem_Icc]
    have := i.isLt
    omega⟩
  let iq : Fin (b + 1) → T := fun i => ⟨-(a : ℤ) - 1 - i.val, by
    simp only [T, Finset.mem_Icc]
    have := i.isLt
    omega⟩
  -- Read each normalized vector measurably from its own finite restriction.
  let F : (S → C(ℝ, ℝ)) → (Fin (a + 1) → C(ℝ, ℝ)) :=
    fun v i => brownianAffinePath s c hc (v (ip i))
  let G : (T → C(ℝ, ℝ)) → (Fin (b + 1) → C(ℝ, ℝ)) :=
    fun v i => brownianAffinePath t d hd (v (iq i))
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_brownianAffinePath s c hc).measurable.comp (measurable_pi_apply (ip i))
  have hG : Measurable G := Measurable.of_eval fun i =>
    (continuous_brownianAffinePath t d hd).measurable.comp (measurable_pi_apply (iq i))
  exact (iIndepFun.indepFun_finset₀ S T hdis hind hB).comp hF hG

private theorem affine_restriction_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (n : ℕ) (s c : ℝ) (hc : 0 < c) (ell : ℤ) :
    μ.map (fun ω (i : Fin (n + 1)) =>
      brownianAffinePath s c hc (B (-(i.val : ℤ) + ell) ω)) =
    μ.map (fun ω (i : Fin (n + 1)) => B (-(i.val : ℤ)) ω) := by
  -- Restrict the integer-indexed affine law to descending labels.
  let F : (ℤ → C(ℝ, ℝ)) → (Fin (n + 1) → C(ℝ, ℝ)) := fun v i => v (-(i.val : ℤ))
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply _
  have hR : AEMeasurable (fun ω j => brownianAffinePath s c hc (B (j + ell) ω)) μ :=
    AEMeasurable.of_eval fun j => (continuous_brownianAffinePath s c
      hc).measurable.comp_aemeasurable
      ((hB (j + ell)).aemeasurable_and_zero_provider.1)
  have hS : AEMeasurable (fun ω j => B j ω) μ :=
    AEMeasurable.of_eval fun j => (hB j).aemeasurable_and_zero_provider.1
  -- Push the two joint row laws through the same restriction.
  change μ.map (F ∘ (fun ω j => brownianAffinePath s c hc (B (j + ell) ω))) =
    μ.map (F ∘ (fun ω j => B j ω))
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hS]
  exact congrArg (Measure.map F) (brownianAffineRows_joint_law μ B hB hind s c hc ell)

/-- The field rescaling in DOV Proposition 9.2. -/
noncomputable def scaleField (c : ℝ) (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  c ^ ((1 : ℝ) / 3) • f.comp ⟨fun p => (p.1 * c ^ (-(2 : ℝ) / 3),
    p.2 * c ^ (-(2 : ℝ) / 3)), by fun_prop⟩

private theorem measurable_scaleField (c : ℝ) : Measurable (scaleField c) := by
  exact (((ContinuousMap.continuous_precomp (Z := ℝ)
    ⟨fun p : ℝ × ℝ => (p.1 * c ^ (-(2 : ℝ) / 3), p.2 * c ^ (-(2 : ℝ) / 3)),
      by fun_prop⟩).const_smul (c ^ ((1 : ℝ) / 3)))).measurable

/-- DOV Proposition 9.2: the two disjoint Brownian row blocks yield independent
scaled preliminary fields with their respective original row laws, by
`brownianAffineRows_joint_law`; the field scales are those of
`disjoint_row_pair_affine`. -/
theorem disjoint_row_field_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (a b : ℕ) :
    let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
    let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
    let hθ : 0 < θ := by positivity
    let hρ : 0 < ρ := by positivity
    let rows := fun ω (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
    let L := fun ω i => brownianAffinePath 0 θ hθ
      (prefixRows (a := a) (b := b + 1) (rows ω) i)
    let R := fun ω i => brownianAffinePath θ ρ hρ
      (adjacentRowSuffix (a := a) (b := b) (rows ω) i)
    μ.map (fun ω => (scaleField θ (preliminaryAirySheet (L ω)),
      scaleField ρ (preliminaryAirySheet (R ω)))) =
      (μ.map (fun ω => scaleField θ (preliminaryAirySheet
        (fun i : Fin (a + 1) => B (-(i.val : ℤ)) ω)))).prod
      (μ.map (fun ω => scaleField ρ (preliminaryAirySheet
        (fun i : Fin (b + 1) => B (-(i.val : ℤ)) ω)))) := by
  dsimp only
  let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
  let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let L := fun ω (i : Fin (a + 1)) => brownianAffinePath 0 θ hθ (B (-(i.val : ℤ)) ω)
  let R := fun ω (i : Fin (b + 1)) =>
    brownianAffinePath θ ρ hρ (B (-(a : ℤ) - 1 - i.val) ω)
  let U := fun ω (i : Fin (a + 1)) => B (-(i.val : ℤ)) ω
  let V := fun ω (i : Fin (b + 1)) => B (-(i.val : ℤ)) ω
  let F := fun f : RowProfiles a => scaleField θ (preliminaryAirySheet f)
  let G := fun f : RowProfiles b => scaleField ρ (preliminaryAirySheet f)
  have hF : Measurable F := (measurable_scaleField θ).comp
    continuous_preliminaryAirySheet.measurable
  have hG : Measurable G := (measurable_scaleField ρ).comp
    continuous_preliminaryAirySheet.measurable
  have hm : ∀ j, AEMeasurable (B j) μ := fun j => (hB j).aemeasurable_and_zero_provider.1
  have hL : AEMeasurable L μ := AEMeasurable.of_eval fun i =>
    (continuous_brownianAffinePath 0 θ hθ).measurable.comp_aemeasurable (hm _)
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun i =>
    (continuous_brownianAffinePath θ ρ hρ).measurable.comp_aemeasurable (hm _)
  have hU : AEMeasurable U μ := AEMeasurable.of_eval fun i => hm _
  have hV : AEMeasurable V μ := AEMeasurable.of_eval fun i => hm _
  -- Disjoint original rows give independence; affine invariance gives each marginal.
  have hi : IndepFun L R μ := disjoint_block_independence μ B hm hind a b 0 θ θ ρ hθ hρ
  have hl : μ.map L = μ.map U := by
    simpa [L, U] using affine_restriction_law μ B hB hind a 0 θ hθ 0
  have hr : μ.map R = μ.map V := by
    simpa [R, V, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      affine_restriction_law μ B hB hind b θ ρ hρ (-(a : ℤ) - 1)
  -- Identify the literal prefix and suffix labels, then push the product law to fields.
  simp only [prefixRows, adjacentRowSuffix]
  have hidx (i : Fin (b + 1)) : -((a + 1 + i.val : ℕ) : ℤ) =
      -(a : ℤ) - 1 - i.val := by push_cast; omega
  simp only [hidx]
  change μ.map (fun ω => ((F ∘ L) ω, (G ∘ R) ω)) =
    (μ.map (F ∘ U)).prod (μ.map (G ∘ V))
  rw [(hi.comp hF hG).map_prod_eq_prod_map_map (hF.comp_aemeasurable hL)
    (hG.comp_aemeasurable hR)]
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hL,
    ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hR, hl, hr,
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hU,
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hV]

private theorem brownianAffinePath_apply (t L : ℝ) (hL : 0 < L)
    (v : C(ℝ, ℝ)) (u : ℝ) :
    brownianAffinePath t L hL v u = v (t + L * u) / Real.sqrt L -
      v t / Real.sqrt L := by
  simp only [brownianAffinePath, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.comp_apply, reanchorPath, ContinuousMap.coe_mk]
  rw [add_comm (L * u) t]
  simp only [div_eq_mul_inv]
  ring

/-- DOV Proposition 9.2: `disjoint_row_pair_affine` applied to the same
prefix and suffix field maps as `disjoint_row_field_joint_law`. -/
theorem disjoint_row_pair_affine_fields {a b : ℕ}
    (f : RowProfiles (a + (b + 1))) (x w z : ℝ)
    (hleft : 2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3))
    (hright : (a + 1 : ℝ) / (a + b + 2) + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)) :
    let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
    let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
    let hθ : 0 < θ := by positivity
    let hρ : 0 < ρ := by positivity
    let L := fun i => brownianAffinePath 0 θ hθ (prefixRows (a := a) (b := b + 1) f i)
    let R := fun i => brownianAffinePath θ ρ hρ (adjacentRowSuffix (a := a) (b := b) f i)
    (a + b + 2 : ℝ) ^ ((1 : ℝ) / 6) *
      (lastPassage (prefixRows (a := a) (b := b + 1) f)
        ⟨(2 * x * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3),
          θ + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)), hleft⟩ +
       lastPassage (adjacentRowSuffix (a := a) (b := b) f)
        ⟨(θ + 2 * w * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3),
          1 + 2 * z * (a + b + 2 : ℝ) ^ (-(1 : ℝ) / 3)), hright⟩ -
       2 * Real.sqrt (a + b + 2 : ℝ) -
       2 * (z - x) * (a + b + 2 : ℝ) ^ ((1 : ℝ) / 6)) =
      scaleField θ (preliminaryAirySheet L) (x, w) +
      scaleField ρ (preliminaryAirySheet R) (w, z) := by
  dsimp only
  -- Reanchoring subtracts one constant from each row of each block.
  have hg := fun i u => brownianAffinePath_apply 0
    ((a + 1 : ℝ) / (a + b + 2)) (by positivity)
    (prefixRows (a := a) (b := b + 1) f i) u
  have hh := fun i u => brownianAffinePath_apply
    ((a + 1 : ℝ) / (a + b + 2)) ((b + 1 : ℝ) / (a + b + 2))
    (by positivity) (adjacentRowSuffix (a := a) (b := b) f i) u
  -- Apply the two-block identity and evaluate the scaled field maps.
  have h := disjoint_row_pair_affine f _ _ x w z
    (fun i => prefixRows (a := a) (b := b + 1) f i 0 /
      Real.sqrt ((a + 1 : ℝ) / (a + b + 2)))
    (fun i => adjacentRowSuffix (a := a) (b := b) f i
      ((a + 1 : ℝ) / (a + b + 2)) / Real.sqrt ((b + 1 : ℝ) / (a + b + 2)))
    (by simpa only [zero_add] using hg) hh hleft hright
  simpa only [scaleField, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk] using h

end PathLaws.DL
end

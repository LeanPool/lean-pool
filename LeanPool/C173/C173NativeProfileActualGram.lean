/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePathTangentRank
public import LeanPool.C173.C173NativeSixReflectionJoin
public import LeanPool.C173.C173NativeCoordinateTaylor
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive regular Gram of the actual native B6 observed root jets -/
@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace C173.Call47
open Pathwise RootDensity StaticEq30
open Call45 (stiffnessShiftSize)
open Call38 (PairGraph Site)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A two-vector real Gram determinant is strictly positive when the
actual two directions have no nontrivial real dependence. -/
theorem native_two_gram_pos (x y : F)
    (h : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    0 < ⟪x, x⟫_ℝ*⟪y, y⟫_ℝ-⟪x, y⟫_ℝ ^ 2 := by
  have hx : x ≠ 0 := by
    intro h0
    have hh := h 1 0 (by simp [h0])
    exact one_ne_zero hh.1
  have hxx := real_inner_self_pos.mpr hx
  let c := ⟪x, y⟫_ℝ/⟪x, x⟫_ℝ
  let z := y-c • x
  have hz : z ≠ 0 := by
    intro h0
    have hs : (-c) • x + (1 : ℝ) • y = 0 := by
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, add_comm] using h0
    exact one_ne_zero (h (-c) 1 hs).2
  have hzz := real_inner_self_pos.mpr hz
  have he : ⟪x, x⟫_ℝ*⟪y, y⟫_ℝ-⟪x, y⟫_ℝ ^ 2 = ⟪x, x⟫_ℝ*⟪z, z⟫_ℝ := by
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y, c]
    field_simp [hxx.ne'];
    ring
  rw [he]
  exact mul_pos hxx hzz

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- For the frozen pair graph, the actual B6 extension has the exact first
Fréchet derivative. Its trap and quartic columns have independent
original signed initial tests, hence a strictly positive Gram
determinant on the original observed L² probability space. The only
physical premises are the seated clock rectangle and actual positive
perturbation targets. -/
theorem nativePairB6_actual_regularGram [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ T amin U ρmax δ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hρmax : 0 ≤ ρmax) (hρsmall : ρmax < α / 4) (hδ : 0 < δ)
    {H : ℝ≥0} (hH : 0 < H) (alo ahi klo khi : ℝ)
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) *
      ρmax + ρmax ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (hAxes : ∀ t ∈ Icc (0 : ℝ) δ,
      (α + t, κ, 0) ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U) ∧
      (α, κ, t) ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (target₂ : ∀ t : Icc (0 : ℝ) δ, GibbsQuarticPath P'
      (harmonicGraphMatrix (pairSimpleGraph G) (α + t.val) κ) 0 0 T)
    (target₄ : ∀ t : Icc (0 : ℝ) δ, GibbsQuarticPath P'
      (harmonicGraphMatrix (pairSimpleGraph G) α κ) (fun _ ↦ t.val) 0 T) :
    let Γ := pairSimpleGraph G
    let K₀ := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y else 0
    ∃ hJ : ∀ w θ, MemLp (J w θ) 2 ν,
      let b : NativeGraphParams := (α, κ, 0)
      let f θ := (hJ [] θ).toLp (J [] θ)
      let SA := (hJ [nativeGraphBasis 0] b).toLp (J [nativeGraphBasis 0] b)
      let SU := (hJ [nativeGraphBasis 2] b).toLp (J [nativeGraphBasis 2] b)
      ∃ D : NativeGraphParams →L[ℝ] Lp ℝ 2 ν,
        ContDiffAt ℝ 5 (nativeGraphSixReflection f) b ∧
        HasFDerivAt (nativeGraphSixReflection f) D b ∧
        D (nativeGraphBasis 0) = SA ∧ D (nativeGraphBasis 2) = SU ∧
        (∀ a b : ℝ, a • SA + b • SU = 0 → a = 0 ∧ b = 0) ∧
        0 < ⟪SA, SA⟫_ℝ*⟪SU, SU⟫_ℝ-⟪SA, SU⟫_ℝ ^ 2 := by
  classical
  let Γ := pairSimpleGraph G
  let K₀ : Site → Site → ℝ := harmonicGraphMatrix Γ α κ
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let t := nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, U)
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let b : NativeGraphParams := (α, κ, 0)
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y else 0
  have hb : b ∈ s := ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ⟨le_rfl, hU.le⟩⟩
  have hsk : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hJ, hC, hD⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ hT
    hmin hU.le hρmax hH hsk ⟨b, hb⟩ hBox hNear hMoment path hind
  let j (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
  let f := j []
  let p := nativeGraphCoordinateWordSeries j
  let SA := j [nativeGraphBasis 0] b
  let SU := j [nativeGraphBasis 2] b
  have hphys : HasFTaylorSeriesUpToOn 5 f p s :=
    hasFTaylorSeriesUpToOn_nativeGraphCoordinateWords j 5 hC
      (fun w i z q hq hLine u hu ↦ hD w z (nativeGraphBasis i) q hq hLine u hu)
  have hExt := nativeGraphSixReflection_hasFTaylorSeries alo ahi klo khi U hphys
  have ht : t ∈ 𝓝 b := prod_mem_nhds (Icc_mem_nhds hal hah)
    (prod_mem_nhds (Icc_mem_nhds hkl hkh)
      (Icc_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hU) (by positivity)) hU))
  have hb' : b ∈ t := mem_of_mem_nhds ht
  let D : NativeGraphParams →L[ℝ] Lp ℝ 2 ν := continuousMultilinearCurryFin1 ℝ
    NativeGraphParams _ (p b 1)
  have heq : nativeGraphSixReflectionSeries p b = p b := ite_eq_left (show 0 ≤ b.2.2 from le_rfl)
  have hF : HasFDerivAt (nativeGraphSixReflection f) D b := by
    have h := (hExt.hasFDerivWithinAt (by decide) hb').hasFDerivAt ht
    exact h.congr_fderiv (congrArg (fun q ↦ continuousMultilinearCurryFin1 ℝ
      NativeGraphParams _ (q 1)) heq)
  have hAt (i : Fin 3) : D (nativeGraphBasis i) = j [nativeGraphBasis i] b := by
    let A : Fin 1 → Fin 3 := fun _ ↦ i
    have hF : Fin.snoc 0 (nativeGraphBasis i) = fun q ↦ nativeGraphBasis (A q) := by
      funext q
      have hq : q = 0 := Fin.eq_zero q
      subst q
      rfl
    change continuousMultilinearCurryFin1 ℝ NativeGraphParams _ (p b 1) _ = _
    rw [continuousMultilinearCurryFin1_apply, hF]
    unfold p nativeGraphCoordinateWordSeries
    rw [nativeGraphAssemble_basis, List.ofFn_succ, List.ofFn_zero]
  have ha₂ (u : ℝ) : b + u • nativeGraphBasis 0 = (α + u, κ, 0) := by
    ext <;> simp [b, nativeGraphBasis]
  have ha₄ (u : ℝ) : b + u • nativeGraphBasis 2 = (α, κ, u) := by
    ext <;> simp [b, nativeGraphBasis]
  let q := Icc (0 : ℝ) δ
  have hq₀ : (0 : ℝ) ∈ q := left_mem_Icc.mpr hδ.le
  have hLine₂ (u : ℝ) (hu : u ∈ q) := (ha₂ u).symm ▸ (hAxes u hu).1
  have hLine₄ (u : ℝ) (hu : u ∈ q) := (ha₄ u).symm ▸ (hAxes u hu).2
  have hd₂ : HasDerivWithinAt (fun u ↦ f (α + u, κ, 0)) SA q 0 := by
    have h := hD [] b (nativeGraphBasis 0) q (convex_Icc _ _) hLine₂ 0 hq₀
    simpa only [j, f, SA, ha₂, add_zero] using h
  have hd₄ : HasDerivWithinAt (fun u ↦ f (α, κ, u)) SU q 0 := by
    have h := hD [] b (nativeGraphBasis 2) q (convex_Icc _ _) hLine₄ 0 hq₀
    simpa only [j, f, SU, ha₄] using h
  have hf (θ : NativeGraphParams) (hθ : θ ∈ s) : f θ =ᵐ[ν]
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T [] θ :=
    (hJ [] θ).coeFn_toLp.trans (Eventually.of_forall (fun _ ↦ ite_eq_left hθ))
  have hNear₂ (u : ℝ) (hu : u ∈ q) :
      stiffnessShiftSize (harmonicGraphMatrix Γ α κ) (harmonicGraphMatrix Γ (α + u) κ) < α/4 :=
    (hNear _ (hAxes u hu).1).trans_lt hρsmall
  have hRank := nativePairPathTangent_rank G hα hκ hT hδ hH hNear₂ path target₂ target₄
    (fun u ↦ f (α + u, κ, 0)) (fun u ↦ f (α, κ, u)) SA SU
    (fun u hu ↦ hf _ (hAxes u hu).1) (fun u hu ↦ hf _ (hAxes u hu).2) hd₂ hd₄
  exact ⟨hJ, D, hExt.contDiffOn.contDiffAt ht, hF, hAt 0, hAt 2, hRank, native_two_gram_pos
    SA SU hRank⟩

end C173.Call47

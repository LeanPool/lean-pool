/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Readout
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.JointLaw
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.MovingPoints

/-!
# Distribution functions of Brownian last passage values at moving grid points

Let `zₙ(j) → z(j)` be finitely many points with grid times and let `cₙ(j)` be convergent
thresholds. If the probabilities that `L_n(zₙ(j)) ≤ cₙ(j)` for all `j` converge to `ℓ`, then `ℓ` is
squeezed between values of the distribution function of `(L(z(j)))_j`, where `L` is the directed
landscape: `ℓ ≤ P(L(z(j)) ≤ c(j) ∀ j)` if `cₙ → c`, and `P(L(z(j)) ≤ c(j) ∀ j) ≤ ℓ` if
`cₙ → c' > c`. The proof uses the almost sure coupling behind DOV Theorem 11.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open KPZIdentification.BLPPLandscape
open scoped Topology

namespace KPZIdentification.Existence.Assembly

local notation "I" => StrictTimeRectangleIndex
local notation "KP" i => brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)

private local instance (i : I) : CompactSpace (KP i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- Fatou's lemma for events: if almost every point of `A` lies eventually in `B n`, then
`ρ(A) ≤ lim ρ(B n)`. -/
theorem measureReal_le_of_ae_eventually_mem {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] {A : Set X} {B : ℕ → Set X} {ℓ : ℝ}
    (h : ∀ᵐ x ∂ρ, x ∈ A → ∀ᶠ n in atTop, x ∈ B n)
    (hℓ : Tendsto (fun n => ρ.real (B n)) atTop (𝓝 ℓ)) : ρ.real A ≤ ℓ := by
  let C : ℕ → Set X := fun N => ⋂ n ≥ N, B n
  have hmono : Monotone C := by
    intro N M hNM x hx
    change x ∈ (⋂ n ≥ N, B n) at hx
    change x ∈ ⋂ n ≥ M, B n
    exact Set.mem_iInter₂.mpr fun n hn => Set.mem_iInter₂.mp hx n (hNM.trans hn)
  have hC : Tendsto (fun N => ρ.real (C N)) atTop (𝓝 (ρ.real (⋃ N, C N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  have hA : ρ.real A ≤ ρ.real (⋃ N, C N) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with x hx hxA
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hxA)
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr hN⟩
  refine hA.trans (le_of_tendsto_of_tendsto' hC hℓ fun N => measureReal_mono ?_)
  intro x hx
  change x ∈ (⋂ n ≥ N, B n) at hx
  exact Set.mem_iInter₂.mp hx N le_rfl

/-- **Coupling at moving grid points.** One probability space carries versions `V n` of the vectors
`(L_n(zₙ(j)))_j` (for all large `n`) and a version `Vlim` of `(L(z(j)))_j`, with
`V n → Vlim` a.s. -/
theorem exists_readout_coupling {Ω κ : Type*} [MeasurableSpace Ω] [Finite κ] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) (z : κ → DirectedLandscapeDomain)
    (zn : ℕ → κ → DirectedLandscapeDomain)
    (hz : ∀ j, Tendsto (fun n => zn n j) atTop (𝓝 (z j)))
    (hgrid : ∀ j, ∀ᶠ n : ℕ in atTop, ∃ p q : ℤ, (zn n j).val 2 = (p : ℝ) / n ∧
      (zn n j).val 3 = (q : ℝ) / n) :
    ∃ (X : Type) (_ : MeasurableSpace X) (ρ : Measure X) (_ : IsProbabilityMeasure ρ)
      (V : ℕ → X → κ → ℝ) (Vlim : X → κ → ℝ),
      (∀ n j, Measurable fun x => V n x j) ∧ (∀ j, Measurable fun x => Vlim x j) ∧
      (∀ᵐ x ∂ρ, ∀ j, Tendsto (fun n => V n x j) atTop (𝓝 (Vlim x j))) ∧
      (∀ᶠ n in atTop, ∀ c : κ → ℝ,
        μ.real {ω | ∀ j, blppLandscapeReadout W n (zn n j) ω ≤ c j} =
          ρ.real {x | ∀ j, V n x j ≤ c j}) ∧
      ∀ c : κ → ℝ, (P : Measure C(DirectedLandscapeDomain, ℝ)).real {g | ∀ j, g (z j) ≤ c j} =
        ρ.real {x | ∀ j, Vlim x j ≤ c j} := by
  classical
  obtain ⟨ρ, hρ, h0, hn, hconv⟩ := brownianLPP_interpolant_coupling μ W hW hind P hP
  choose i hi using fun j => liftedRectangle_interior_cover (z j)
  have hlift (j : κ) (u : DirectedLandscapeDomain)
      (hu : u ∈ interior (strictTimeLiftedRectangle (i j))) : u.val ∈ KP (i j) := by
    have h : u ∈ strictTimeLiftedRectangle (i j) := interior_subset hu
    exact h
  have hzK (j : κ) : (z j).val ∈ KP (i j) := hlift j _ (hi j)
  have hev (j : κ) : ∀ᶠ n in atTop, (zn n j).val ∈ KP (i j) :=
    ((hz j).eventually (isOpen_interior.mem_nhds (hi j))).mono fun n h => hlift j _ h
  let w : ℕ → (j : κ) → KP (i j) := fun n j =>
    if h : (zn n j).val ∈ KP (i j) then ⟨(zn n j).val, h⟩ else ⟨(z j).val, hzK j⟩
  have hw (j : κ) : Tendsto (fun n => w n j) atTop (𝓝 ⟨(z j).val, hzK j⟩) := by
    rw [tendsto_subtype_rng]
    refine ((continuous_subtypeVal.tendsto (z j)).comp (hz j)).congr' ?_
    filter_upwards [hev j] with n hn
    simp only [w, hn, dite_true, Function.comp_apply]
  have hpr (n : ℕ) : Measurable fun x : ℕ → ∀ i : I, C(KP i, ℝ) => x n := measurable_pi_apply n
  have hcls (u : (j : κ) → KP (i j)) (c : κ → ℝ) :
      MeasurableSet {f : ∀ i : I, C(KP i, ℝ) | ∀ j, f (i j) (u j) ≤ c j} := by
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le
      ((continuous_eval_const _).comp (continuous_apply _)) continuous_const).measurableSet
  refine ⟨_, inferInstance, ρ, hρ, fun n x j => x (n + 1) (i j) (w n j),
    fun x j => x 0 (i j) ⟨(z j).val, hzK j⟩, fun n j => ?_, fun j => ?_, ?_, ?_, fun c => ?_⟩
  · exact (continuous_eval_const (w n j)).measurable.comp
      ((measurable_pi_apply (i j)).comp (hpr (n + 1)))
  · exact (continuous_eval_const (⟨(z j).val, hzK j⟩ : KP (i j))).measurable.comp
      ((measurable_pi_apply (i j)).comp (hpr 0))
  · filter_upwards [hconv] with x hx j
    exact (continuous_eval.tendsto (x 0 (i j), (⟨(z j).val, hzK j⟩ : KP (i j)))).comp
      ((hx (i j)).prodMk_nhds (hw j))
  · have hall := (eventually_all.mpr hev).and ((eventually_all.mpr hgrid).and
      ((eventually_ge_atTop 1).and (eventually_all.mpr fun j => eventually_ge_atTop
        (brownianSequenceStart (R₀ (i j)) (a₀ (i j)) (b₀ (i j)) (c₀ (i j)) (d₀ (i j))
          (hR₀ (i j)) (hab₀ (i j)) (hbc₀ (i j)) (hcd₀ (i j))))))
    filter_upwards [hall] with n ⟨hmem, hg, hn1, hstart⟩ c
    have hset : {ω | ∀ j, blppLandscapeReadout W n (zn n j) ω ≤ c j} =
        (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n) ⁻¹'
          {f | ∀ j, f (i j) (w n j) ≤ c j} := by
      ext ω
      refine forall_congr' fun j => ?_
      obtain ⟨p, q, hp, hq⟩ := hg j
      rw [blppLandscapeReadout_eq_jointField_of_grid W (i j) n (hstart j) hn1 (zn n j) (hmem j)
        hp hq ω]
      simp only [w, hmem j, dite_true]
    have hmap : μ.map (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n) =
        ρ.map (fun x => x (n + 1)) := (hn n).symm
    rw [hset, measureReal_def, measureReal_def, ← Measure.map_apply_of_aemeasurable
      (aemeasurable_brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n)
      (hcls (w n) c), hmap, Measure.map_apply (hpr (n + 1)) (hcls (w n) c)]
    rfl
  · have hS := hcls (fun j => ⟨(z j).val, hzK j⟩) c
    have h1 := Measure.map_apply (μ := ρ) (hpr 0) hS
    rw [h0] at h1
    have h2 := Measure.map_apply
      (μ := (P : Measure C(DirectedLandscapeDomain, ℝ))) measurable_physicalRestrictions hS
    exact congrArg ENNReal.toReal (h2.symm.trans h1)

section Compare

variable {Ω κ : Type*} [MeasurableSpace Ω] [Finite κ] (μ : Measure Ω)
  [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
  (hind : iIndepFun W μ) (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
  (hP : IsDirectedLandscapeLaw P) (z : κ → DirectedLandscapeDomain)
  (zn : ℕ → κ → DirectedLandscapeDomain)
  (hz : ∀ j, Tendsto (fun n => zn n j) atTop (𝓝 (z j)))
  (hgrid : ∀ j, ∀ᶠ n : ℕ in atTop, ∃ p q : ℤ, (zn n j).val 2 = (p : ℝ) / n ∧
    (zn n j).val 3 = (q : ℝ) / n)
  (c c' : κ → ℝ) (cn : ℕ → κ → ℝ) {ℓ : ℝ}
  (hℓ : Tendsto (fun n => μ.real {ω | ∀ j, blppLandscapeReadout W n (zn n j) ω ≤ cn n j}) atTop
    (𝓝 ℓ))

include hW hind hP hz hgrid hℓ

/-- If `P(L_n(zₙ) ≤ cₙ) → ℓ` and `cₙ → c' > c`, then `P(L(z) ≤ c) ≤ ℓ`. -/
theorem measureReal_le_of_tendsto_readout
    (hcn : ∀ j, Tendsto (fun n => cn n j) atTop (𝓝 (c' j))) (hc : ∀ j, c j < c' j) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).real {g | ∀ j, g (z j) ≤ c j} ≤ ℓ := by
  obtain ⟨X, _, ρ, _, V, Vlim, -, -, hV, hev, hlim⟩ :=
    exists_readout_coupling μ W hW hind P hP z zn hz hgrid
  rw [hlim c]
  refine measureReal_le_of_ae_eventually_mem (B := fun n => {x | ∀ j, V n x j ≤ cn n j}) ?_
    (hℓ.congr' (hev.mono fun n h => h (cn n)))
  filter_upwards [hV] with x hx hxA
  exact eventually_all.mpr fun j =>
    ((hx j).eventually_lt (hcn j) ((hxA j).trans_lt (hc j))).mono fun n h => h.le

/-- If `P(L_n(zₙ) ≤ cₙ) → ℓ` and `cₙ → c`, then `ℓ ≤ P(L(z) ≤ c)`. -/
theorem le_measureReal_of_tendsto_readout
    (hcn : ∀ j, Tendsto (fun n => cn n j) atTop (𝓝 (c j))) :
    ℓ ≤ (P : Measure C(DirectedLandscapeDomain, ℝ)).real {g | ∀ j, g (z j) ≤ c j} := by
  obtain ⟨X, _, ρ, _, V, Vlim, hVm, hVm', hV, hev, hlim⟩ :=
    exists_readout_coupling μ W hW hind P hP z zn hz hgrid
  rw [hlim c]
  have hBm (n : ℕ) : MeasurableSet {x | ∀ j, V n x j ≤ cn n j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hVm n j) measurable_const
  have hAm : MeasurableSet {x | ∀ j, Vlim x j ≤ c j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hVm' j) measurable_const
  have hℓ' : Tendsto (fun n => ρ.real {x | ∀ j, V n x j ≤ cn n j}ᶜ) atTop (𝓝 (1 - ℓ)) := by
    simp only [probReal_compl_eq_one_sub (hBm _)]
    exact (hℓ.congr' (hev.mono fun n h => h (cn n))).const_sub 1
  have h := measureReal_le_of_ae_eventually_mem (A := {x | ∀ j, Vlim x j ≤ c j}ᶜ) ?_ hℓ'
  · rw [probReal_compl_eq_one_sub hAm] at h
    linarith
  · filter_upwards [hV] with x hx hxA
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hxA ⊢
    obtain ⟨j, hj⟩ := hxA
    exact ((hcn j).eventually_lt (hx j) hj).mono fun n h => ⟨j, h⟩

end Compare

end KPZIdentification.Existence.Assembly

end

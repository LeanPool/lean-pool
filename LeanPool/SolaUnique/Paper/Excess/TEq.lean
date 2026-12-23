/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Order.LiminfLimsup
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.BorelRepresentative
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Finite.Consistent

/-!
# The measures `m_k` under (T) (`eq:T-eq`)

In the setting of Section 7: `Ω` a bounded Lipschitz
domain, `2 < p < n`, `a` Carathéodory with (growth) and `a(x, 0) = 0`, no loads, zero trace;
admissible tests are `P.IsSmoothTest Ω`.

Assumption (T) is given in the form of `lem_trunc`, with its constant `M₀`:
`ū ∈ L¹(Ω)`, and for every `k > 0` some `w ∈ V` with value `T_k ū` a.e. satisfies
`|∫ a(x, Dw)·Dφ| ≤ M₀ sup_Ω |φ|` for all admissible `φ`.

The conclusion, in the manuscript's order:
* there exist finite signed measures `m_k` on `𝓜`, `k > 0`, with
  `∫_Ω a(x, DT_k ū)·Dφ = ∫_𝓜 φ dm_k` for all admissible `φ`, in the form of the hypothesis `_hm`
  of `lem_trunc` (for every class of `T_k ū`);
* the measures with this property are determined by it (density of the admissible functions);
  the remaining clauses are stated for every family `m` with this property, so that they apply to
  the `m` fixed in `lem_trunc`, `lem_level`, `no_excessp`: `|m_k|(𝓜) ≤ M₀`; `m_k` is an energy
  measure and every class of `T_k ū` lies in `V` and is an energy solution for `(a, m_k, 0)`;
  `m_k(closure Ω) = 0` in the Neumann problem; `|m_k|` does not charge polar sets; and
  `(eq:T-eq)`: `∫_Ω a(x, DT_k ū)·Dw = ∫_𝓜 w̃ dm_k` for all `w ∈ V ∩ L^∞(Ω)` and every quasi
  continuous representative `w̃` of `w` on `𝓜`, with both integrands integrable;
* `ū̃`, the function of Lemma `lem:finite`: extended-real valued (its finiteness
  q.e. is only proved in `lem:trunc` (ts1)), taken Borel (see
  `energylem-pieces#borel-representative`), with `(T_k ū)~ = T_k(ū̃)` q.e. on `𝓜`, i.e.
  `T_k(ū̃)` (the clip in `EReal`, read back in `ℝ`, as in `lem_finite`) is the quasi continuous
  representative on `𝓜` of every class of `T_k ū`. "Sets such as `{ū̃ > ℓ}` are defined up to
  polar sets" is a remark, not a separate clause.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Paper

section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace Ω p
local notation "μ" => volume.restrict (Ω : Set (Fin n → ℝ))

private theorem sobolev_eq_of_ae {v w : W} (h : v.value =ᵐ[μ] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem subset_carrier (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
  cases P
  · exact Set.Subset.rfl
  · exact subset_closure

/-- Smooth tests have Sobolev classes with their classical gradients. -/
private theorem exists_smooth_test_class (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ w : ↥(P.testSubmodule Ω p),
      (w : W).value =ᵐ[μ] φ ∧
      (fun x => WithLp.ofLp ((w : W).grad x)) =ᵐ[μ] fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  cases P
  · obtain ⟨w, hw, hv, hg⟩ :=
      exists_zeroTrace_of_smooth_compactSupport Ω p φ hφ.1 hφ.2.1 hφ.2.2
    exact ⟨⟨w, hw⟩, hv, hg⟩
  · obtain ⟨χ, hχ, hχc, -, -, G, hG, hΩG, -, hχG⟩ :=
      exists_smooth_cutoff_eq_one isOpen_univ hΩb.isCompact_closure (Set.subset_univ _)
    have hφs : ContDiff ℝ ∞ φ := hφ
    obtain ⟨w, hv, hg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p)
      (hχ.mul hφs) (hχc.mul_right (f' := φ))
    refine ⟨⟨w, Submodule.mem_top⟩, ?_, ?_⟩
    · filter_upwards [hv, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      simpa only [Pi.mul_apply, hχG x (hΩG (subset_closure hxΩ)), one_mul] using hx
    · filter_upwards [hg, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      have he : (fun y => χ y * φ y) =ᶠ[𝓝 x] φ := by
        filter_upwards [hG.mem_nhds (hΩG (subset_closure hxΩ))] with y hy
        simp [hχG y hy]
      rw [hx, he.fderiv_eq]

/-- Every admissible test restricts to an element of the smooth submodule of `C₀`. -/
private theorem exists_smooth_test_restriction (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ g : smoothTestSubmodule P Ω hΩb, ∀ x : P.carrier Ω, (g : C₀(P.carrier Ω, ℝ)) x = φ x := by
  cases P
  · have hs : HasCompactSupport (fun x : Problem.dirichlet.carrier Ω => φ x) := by
      have hK : IsCompact (Subtype.val ⁻¹' tsupport φ : Set (Problem.dirichlet.carrier Ω)) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
        convert hφ.2.1.isCompact using 1
        exact Set.inter_eq_right.2 hφ.2.2
      exact hK.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage φ continuous_subtype_val)
    let g : C₀(Problem.dirichlet.carrier Ω, ℝ) :=
      ⟨⟨fun x => φ x, hφ.1.continuous.comp continuous_subtype_val⟩, hs.is_zero_at_infty⟩
    exact ⟨⟨g, Submodule.subset_span ⟨φ, hφ, fun _ => rfl⟩⟩, fun _ => rfl⟩
  · have := M5_compactSpace_neumann_carrier Ω hΩb
    have hc : ContDiff ℝ ∞ φ := hφ
    let g : C₀(Problem.neumann.carrier Ω, ℝ) :=
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
        ⟨fun x => φ x, hc.continuous.comp continuous_subtype_val⟩
    exact ⟨⟨g, Submodule.subset_span ⟨φ, hφ, fun _ => rfl⟩⟩, fun _ => rfl⟩

/-- The flux of a Sobolev class acts continuously on the full Sobolev space. -/
private theorem exists_flux_functional
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) (U : W) :
    ∃ L : W →L[ℝ] ℝ, ∀ w : W,
      let f := fun x => dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (w.grad x))
      Integrable f μ ∧ ∫ x, f x ∂μ = L w := by
  let E := EuclideanSpace ℝ (Fin n)
  let r := ENNReal.ofReal p
  let q := ENNReal.ofReal (p / (p - 1))
  have hp₁ : 1 < p := one_lt_two.trans hp
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div (sub_pos.mpr hp₁)).2 (by linarith))⟩
  let : ENNReal.HolderConjugate q r := (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let grad : W →L[ℝ] Lp E r μ :=
    (WithLp.sndL r ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  let A : (Fin n → ℝ) → E := fun x => WithLp.toLp 2 (a x (WithLp.ofLp (U.grad x)))
  have hgrow : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z z z).1
  have hA : MemLp A q μ :=
    memLp_flux hp₁ ha.1 ha.2 (memLp_const (1 : ℝ)) hgrow (Lp.memLp U.grad)
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hip (x y : E) : ip x y = dot (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [show ip x y = inner ℝ x y from rfl, PiLp.inner_apply]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  refine ⟨(ip.lpPairing μ q r (hA.toLp A)).comp grad, fun w => ?_⟩
  change Integrable _ μ ∧ _ = ip.lpPairing μ q r (hA.toLp A) (grad w)
  constructor
  · have hi := memLp_one_iff_integrable.1 (ip.memLp_of_bilin 1 hA (Lp.memLp (grad w)))
    exact hi.congr (Eventually.of_forall fun x => hip (A x) (grad w x))
  · rw [ip.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with x hx
    change _ = ip (hA.toLp A x) (grad w x)
    rw [hx, hip]
    rfl

/-- On the smooth submodule, taking the Sobolev class is a linear map. -/
private theorem exists_smooth_test_linear_map (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    ∃ J : smoothTestSubmodule P Ω hΩb →ₗ[ℝ] W,
      ∀ (g : smoothTestSubmodule P Ω hΩb) (w : W) (φ : (Fin n → ℝ) → ℝ),
        (∀ x : P.carrier Ω, (g : C₀(P.carrier Ω, ℝ)) x = φ x) →
        w.value =ᵐ[μ] φ → J g = w := by
  classical
  let restrictTest (g : smoothTestSubmodule P Ω hΩb) (x : Fin n → ℝ) : ℝ :=
    if hx : x ∈ P.carrier Ω then (g : C₀(P.carrier Ω, ℝ)) ⟨x, hx⟩ else 0
  have hclass (g : smoothTestSubmodule P Ω hΩb) : ∃ w : W, w.value =ᵐ[μ] restrictTest g := by
    obtain ⟨φ, hφ, hfg⟩ := M4_exists_of_mem P Ω hΩb g.property
    obtain ⟨w, hv, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
    refine ⟨w, ?_⟩
    filter_upwards [hv, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    have hxC := subset_carrier P Ω hxΩ
    simpa only [restrictTest, dite_eq_left hxC, hfg ⟨x, hxC⟩] using hx
  choose J hJ using hclass
  refine ⟨{ toFun := J, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro g f
    apply sobolev_eq_of_ae
    rw [sobolev_value_add]
    filter_upwards [hJ (g + f), hJ g, hJ f, Lp.coeFn_add (J g).value (J f).value,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hgf hg hf hs hx
    change (J (g + f)).value x = ((J g).value + (J f).value) x
    rw [hgf, hs]
    change restrictTest (g + f) x = (J g).value x + (J f).value x
    rw [hg, hf]
    simp [restrictTest, subset_carrier P Ω hx]
  · intro c g
    apply sobolev_eq_of_ae
    rw [sobolev_value_smul]
    filter_upwards [hJ (c • g), hJ g, Lp.coeFn_smul c (J g).value,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hcg hg hs hx
    change (J (c • g)).value x = (c • (J g).value) x
    rw [hcg, hs]
    change restrictTest (c • g) x = c * (J g).value x
    rw [hg]
    simp [restrictTest, subset_carrier P Ω hx]
  · intro g w φ hg hw
    apply sobolev_eq_of_ae
    filter_upwards [hJ g, hw, ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
    have hxC := subset_carrier P Ω hx
    simpa [h1, h2, restrictTest, hxC] using hg ⟨x, hxC⟩

/-- Riesz representation of one flux and the variation bound for every representing measure. -/
private theorem exists_flux_measure (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (L : W →L[ℝ] ℝ) (M₀ : ℝ)
    (hL : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      ∀ w : W, w.value =ᵐ[μ] φ → |L w| ≤ M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) :
    let Represents := fun σ : SignedMeasure ↥(P.carrier Ω) =>
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        σ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        ∀ w : W, w.value =ᵐ[μ] φ → L w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ
    (∃ σ, Represents σ) ∧ ∀ σ, Represents σ → σ.totalVariation Set.univ ≤ ENNReal.ofReal M₀ := by
  classical
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨J, hJ⟩ := exists_smooth_test_linear_map P hΩb (p := p)
  let T := L.toLinearMap.comp J
  have hT (g : smoothTestSubmodule P Ω hΩb) :
      |T g| ≤ (M₀.toNNReal : ℝ) * ‖(g : C₀(P.carrier Ω, ℝ))‖ := by
    obtain ⟨φ, hφ, hgφ⟩ := M4_exists_of_mem P Ω hΩb g.property
    obtain ⟨w, hv, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
    have hpoint (x : ↥(Ω : Set (Fin n → ℝ))) : |φ x| ≤ ‖(g : C₀(P.carrier Ω, ℝ))‖ := by
      rw [← hgφ ⟨x, subset_carrier P Ω x.2⟩, ← Real.norm_eq_abs]
      simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          ZeroAtInftyContinuousMap.toBCF_apply] using
        BoundedContinuousFunction.norm_coe_le_norm ((g : C₀(P.carrier Ω, ℝ)).toBCF)
          ⟨x, subset_carrier P Ω x.2⟩
    have ⟨hsup₀, hsup⟩ :
        0 ≤ (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|) ∧
        (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|) ≤ ‖(g : C₀(P.carrier Ω, ℝ))‖ := by
      by_cases h : Nonempty ↥(Ω : Set (Fin n → ℝ))
      · obtain ⟨x⟩ := h
        have : Nonempty ↥(Ω : Set (Fin n → ℝ)) := ⟨x⟩
        have hb : BddAbove (Set.range fun x : ↥(Ω : Set (Fin n → ℝ)) => |φ x|) :=
          ⟨_, Set.forall_mem_range.2 hpoint⟩
        exact ⟨(abs_nonneg _).trans (le_ciSup hb x), ciSup_le hpoint⟩
      · let : IsEmpty ↥(Ω : Set (Fin n → ℝ)) := not_nonempty_iff.mp h
        simp [iSup_of_empty']
    change |L (J g)| ≤ _
    rw [hJ g w φ hgφ hv]
    exact (hL φ hφ w hv).trans
      ((mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) hsup₀).trans
        (mul_le_mul_of_nonneg_left hsup M₀.toNNReal.coe_nonneg))
  obtain ⟨σ, hσ, hmass, huniq⟩ :=
    Radon.existsUnique_of_dense_tests _ (dense_smooth_testSpace P Ω hΩb) T M₀.toNNReal hT
  constructor
  · refine ⟨σ, fun φ hφ => ?_⟩
    obtain ⟨g, hg⟩ := exists_smooth_test_restriction P hΩb hφ
    have he : (fun x : P.carrier Ω => φ (x : Fin n → ℝ)) =
        fun x => (g : C₀(P.carrier Ω, ℝ)) x := funext fun x => (hg x).symm
    rw [he]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact (g : C₀(P.carrier Ω, ℝ)).toBCF.integrable σ.totalVariation
    · rw [hσ g]
      change L w = L (J g)
      rw [hJ g w φ hg hw]
  · intro τ hτ
    have he : τ = σ := huniq τ fun g => by
      obtain ⟨φ, hφ, hg⟩ := M4_exists_of_mem P Ω hΩb g.property
      obtain ⟨w, hv, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
      change _ = L (J g)
      rw [show (fun x => (g : C₀(P.carrier Ω, ℝ)) x) =
        (fun x : P.carrier Ω => φ (x : Fin n → ℝ)) from funext hg, hJ g w φ hg hv]
      exact ((hτ φ hφ).2 w hv).symm
    rw [he]
    have hfinite : σ.totalVariation Set.univ ≠ ⊤ := measure_ne_top _ _
    simpa only [measureReal_def, ENNReal.ofReal_toReal hfinite, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofNNReal_toNNReal]
      using ENNReal.ofReal_le_ofReal hmass


/-- Two nested clips act as the clip at the smaller height. -/
private theorem clip_clip {k m : ℝ} (hk : 0 < k) (hkm : k ≤ m) (t : EReal) :
    max ((-k : ℝ) : EReal) (min (k : EReal)
      (max ((-m : ℝ) : EReal) (min (m : EReal) t))) =
      max ((-k : ℝ) : EReal) (min (k : EReal) t) := by
  have h₁ : ((-m : ℝ) : EReal) ≤ ((-k : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (neg_le_neg hkm)
  have h₂ : (k : EReal) ≤ (m : EReal) := EReal.coe_le_coe_iff.2 hkm
  have h₃ : ((-k : ℝ) : EReal) ≤ (k : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
  change ((-k : ℝ) : EReal) ⊔ ((k : EReal) ⊓
    (((-m : ℝ) : EReal) ⊔ ((m : EReal) ⊓ t))) = ((-k : ℝ) : EReal) ⊔ ((k : EReal) ⊓ t)
  rw [inf_sup_left, inf_eq_right.mpr (h₁.trans h₃), ← sup_assoc, sup_eq_left.mpr h₁,
    ← inf_assoc, inf_eq_left.mpr h₂]

/-- Passing from the consistent representative to a Borel version on one polar complement. -/
private theorem exists_borel_truncation_rep (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    (u : (Fin n → ℝ) → ℝ) (hu : Integrable u μ)
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : W, w.value =ᵐ[μ] fun x => trunc k hk (u x)) :
    ∃ ut : (Fin n → ℝ) → EReal, Measurable ut ∧
      ∀ (k : ℝ) (hk : 0 < k) (w : W), w.value =ᵐ[μ] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) := by
  classical
  have hp₁ : 1 < p := one_lt_two.trans hp
  obtain ⟨v, hv⟩ := lem_finite.consistent p hp hpn Ω hΩb hΩc hΩL u hu hT
  let height (j : ℕ) : ℝ := (j : ℝ) + 1
  have hpos (j : ℕ) : 0 < height j := Nat.cast_add_one_pos j
  let clip (k : ℝ) (t : EReal) : EReal := max ((-k : ℝ) : EReal) (min (k : EReal) t)
  have hqc (j : ℕ) :
      IsQuasiContinuousOn p (closure (Ω : Set (Fin n → ℝ)))
        (fun x => (clip (height j) (v x)).toReal) := by
    obtain ⟨w, hw⟩ := hT (height j) (hpos j)
    exact (hv _ _ w hw).1
  choose E hEm hEp g hgm hge _ using fun j =>
    energylem_pieces.borel_representative p hp hpn _ isClosed_closure.measurableSet _ (hqc j)
  let N := ⋃ j, E j
  have hNp : IsPolar p N := isPolar_iUnion hp₁ hEp
  let ut (x : Fin n → ℝ) : EReal := limsup (fun j => (g j x : EReal)) atTop
  have hagree (k : ℝ) (hk : 0 < k) {x : Fin n → ℝ}
      (hx : x ∈ closure (Ω : Set (Fin n → ℝ))) (hxN : x ∉ N) :
      clip k (ut x) = clip k (v x) := by
    have hmono : Monotone (clip k) :=
      fun _ _ hab => max_le_max le_rfl (min_le_min le_rfl hab)
    have hcont : Continuous (clip k) :=
      continuous_const.max (continuous_const.min continuous_id)
    change clip k (limsup (fun j => (g j x : EReal)) atTop) = _
    rw [hmono.map_limsup_of_continuousAt _ hcont.continuousAt]
    obtain ⟨j, hj⟩ := exists_nat_gt k
    have he : (clip k ∘ (fun i => (g i x : EReal))) =ᶠ[atTop]
        fun _ => clip k (v x) := by
      filter_upwards [eventually_ge_atTop j] with i hi
      have hki : k ≤ height i := by
        have hji : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        dsimp [height]
        linarith
      have hxEi : x ∉ E i := fun h => hxN (Set.mem_iUnion.2 ⟨i, h⟩)
      change clip k (g i x : EReal) = _
      rw [← hge i x hx hxEi]
      have htop : clip (height i) (v x) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top (height i))
          (max_le (EReal.coe_le_coe_iff.2 (by linarith [hpos i])) (min_le_left _ _))
      have hbot : clip (height i) (v x) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-height i)) (le_max_left _ _)
      rw [EReal.coe_toReal htop hbot]
      exact clip_clip hk hki (v x)
    rw [Filter.limsup_congr he, limsup_const]
  refine ⟨ut, Measurable.limsup (fun j => (hgm j).coe_real_ereal), ?_⟩
  intro k hk w hw
  obtain ⟨hqc, hae, hqe⟩ := hv k hk w hw
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact Set.Subset.rfl
  change IsQuasiRepOn p P Ω hΩb hΩL w (fun x => (clip k (ut x)).toReal)
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨G, _, hG, hcont⟩ := hqc ε hε
    have hsmall := (capacity_union_polar_le hp₁ G hNp).trans_lt hG
    rw [Capacity.wholeCap_eq_iInf_open hp₁] at hsmall
    obtain ⟨H, hH⟩ := iInf_lt_iff.1 hsmall
    obtain ⟨hHo, hH⟩ := iInf_lt_iff.1 hH
    obtain ⟨hGH, hHc⟩ := iInf_lt_iff.1 hH
    refine ⟨H, hHo, hHc, (hcont.mono ?_).congr ?_⟩
    · exact fun x hx => ⟨hsub hx.1, fun h => hx.2 (hGH (Or.inl h))⟩
    · intro x hx
      exact congrArg EReal.toReal (hagree k hk (hsub hx.1)
        (fun h => hx.2 (hGH (Or.inr h))))
  · have hnull : volume N = 0 :=
      le_antisymm ((Capacity.volume_le_wholeCap hp₁ N).trans (le_of_eq hNp)) zero_le
    have hn' : ∀ᵐ x ∂μ, x ∉ N :=
      ae_mono Measure.restrict_le_self (ae_iff.2 (by
        simp only [not_not]
        change volume N = 0
        exact hnull))
    filter_upwards [hae, hn', ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxN hxΩ
    exact (congrArg EReal.toReal (hagree k hk (subset_closure hxΩ) hxN)).trans hx
  · intro ŵ F hŵ hF
    refine isPolar_mono ?_ (isPolar_union hp₁ hNp (hqe ŵ F hŵ hF))
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr ⟨hsub hx.1, fun he =>
        hx.2 ((congrArg EReal.toReal (hagree k hk (hsub hx.1) hxN)).trans he)⟩

end

/-- `eq:T-eq`: the measures `m_k` of Assumption (T), `(eq:T-eq)`, and the
representative `ū̃`. -/
theorem eq_T_eq {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) :
    -- the measures `m_k` exist
    (∃ m : ℝ → SignedMeasure ↥(P.carrier Ω),
      ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
        (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        ∀ w : SobolevSpace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) ∧
    -- their properties, for every family with the representing property
    (∀ m : ℝ → SignedMeasure ↥(P.carrier Ω),
      (∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
        (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        ∀ w : SobolevSpace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) →
      ∀ (k : ℝ) (hk : 0 < k),
        -- `|m_k|(𝓜) ≤ M₀`
        (m k).totalVariation Set.univ ≤ ENNReal.ofReal M₀ ∧
        -- `m_k` is an energy measure and `T_k ū` an energy solution for `(a, m_k, 0)`
        IsEnergyMeasure P Ω hΩb p (m k) ∧
        (∀ w : SobolevSpace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          w ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a (m k) 0 w) ∧
        -- `m_k(closure Ω) = 0` in the Neumann problem
        (P = Problem.neumann → m k Set.univ = 0) ∧
        -- `|m_k|` does not charge polar sets
        (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
          (m k).totalVariation E = 0) ∧
        -- (eq:T-eq)
        ∀ W : SobolevSpace Ω p,
          W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          ∀ w : ↥(P.testSubmodule Ω p),
            MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
            ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL (w : SobolevSpace Ω p) f →
              Integrable (fun x => dot (a x (WithLp.ofLp (W.grad x)))
                  (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
              (m k).Integrable (fun x => f (x : Fin n → ℝ)) ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (W.grad x)))
                  (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
                ∫ᵛ x, f (x : Fin n → ℝ) ∂<•(m k)) ∧
    -- `ū̃`: a Borel extended-real function with `(T_k ū)~ = T_k(ū̃)` q.e. on `𝓜`
    ∃ ut : (Fin n → ℝ) → EReal, Measurable ut ∧
      ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) := by

  classical
  choose U hU hUT using _hT
  have hclass (k : ℝ) (hk : 0 < k) (W : SobolevSpace Ω p)
      (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
      W = (U k hk : SobolevSpace Ω p) :=
    sobolev_eq_of_ae (hW.trans (hU k hk).symm)
  choose L hL using fun k hk =>
    exists_flux_functional hΩb hp hpn hν hνΛ _ha _hgrowth (U k hk : SobolevSpace Ω p)
  have hSmooth (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ)
      (w : SobolevSpace Ω p)
      (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
      L k hk w = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((U k hk : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    obtain ⟨v, hv, hg⟩ := exists_smooth_test_class P hΩb hφ (p := p)
    rw [sobolev_eq_of_ae (hw.trans hv.symm), ← (hL k hk v).2]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  have hR (k : ℝ) (hk : 0 < k) :=
    exists_flux_measure P hΩb (L k hk) M₀ fun φ hφ w hw => by
      rw [hSmooth k hk φ hφ w hw]
      exact (hUT k hk φ hφ).2
  choose s hs using fun k hk => (hR k hk).1
  refine ⟨?_, ?_, exists_borel_truncation_rep P hΩb _hΩc hΩL hp hpn u _hu
    (fun k hk => ⟨U k hk, hU k hk⟩)⟩
  · let m (k : ℝ) := if hk : 0 < k then s k hk else 0
    refine ⟨m, fun k hk φ hφ => ?_⟩
    obtain ⟨w, hw, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
    simp only [m, dite_eq_left hk]
    refine ⟨(hs k hk φ hφ).1, fun W hW => ?_⟩
    rw [hclass k hk W hW, ← hSmooth k hk φ hφ w hw]
    exact (hs k hk φ hφ).2 w hw
  · intro m hm k hk
    have hrep (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
        (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧ ∀ w : SobolevSpace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
          L k hk w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k) := by
      refine ⟨(hm k hk φ hφ).1, fun w hw => ?_⟩
      rw [hSmooth k hk φ hφ w hw]
      exact (hm k hk φ hφ).2 _ (hU k hk)
    have hmass := (hR k hk).2 (m k) hrep
    have henergy : IsEnergyMeasure P Ω hΩb p (m k) := by
      refine ⟨‖L k hk‖, fun φ hφ => ?_⟩
      obtain ⟨w, hw, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
      refine ⟨w, hw, (hrep φ hφ).1, ?_⟩
      rw [← (hrep φ hφ).2 w hw, ← Real.norm_eq_abs]
      exact (L k hk).le_opNorm w
    let B := (L k hk).comp (P.testSubmodule Ω p).subtypeL
    have hpair : IsEnergyPairing P Ω hΩb hΩL p (m k) B := by
      intro φ hφ
      obtain ⟨w, hw, -⟩ := exists_smooth_test_class P hΩb hφ (p := p)
      exact ⟨w, hw, (hrep φ hφ).1, (hrep φ hφ).2 w hw⟩
    obtain ⟨hdiffuse, -, hid⟩ := (energylem_measure Ω hΩb _hΩc hΩL p hp hpn).1 P (m k) henergy
    refine ⟨hmass, henergy, ?_, ?_, hdiffuse, ?_⟩
    · intro W hW
      rw [hclass k hk W hW]
      refine ⟨(U k hk).property, B, hpair, fun w => ?_⟩
      simpa only [B, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, zero_apply, add_zero]
        using hL k hk w
    · intro hP
      subst P
      have h₁ : Problem.neumann.IsSmoothTest Ω (fun _ => 1) :=
        (M4_isSmoothTest_neumann Ω _).2 contDiff_const
      have hid := (hm k hk (fun _ => 1) h₁).2 (U k hk) (hU k hk)
      simpa [fderiv_const, dot, M5_integral_one] using hid.symm
    · intro W hW w hw f hf
      rw [hclass k hk W hW]
      exact ⟨(hL k hk w).1, (hid B hpair w hw f hf).1,
        (hL k hk w).2.trans (hid B hpair w hw f hf).2⟩

end PLaplace.Paper

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorIncrement.LagIntegral
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Radius
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorMove
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Second moments of linear-tilt corridor increments, from the lag-integrated shift charge
(corridors.tex, lines 548–556), and the reflected version (power.tex, lines 201–207). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corIncrement_tilt_lipschitz {q v : ℝ} (hq : |q| ≤ v) (i : ℤ)
    (x y : ℤ) :
    |-(q * ((x : ℝ) - i)) - -(q * ((y : ℝ) - i))| ≤ v * |(x : ℝ) - y| := by
  rw [show -(q * ((x : ℝ) - i)) - -(q * ((y : ℝ) - i)) =
    -(q * ((x : ℝ) - y)) by ring, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private theorem measurable_corIncrement_exit (k N : ℤ) (q : ℝ) (i : ℤ) :
    Measurable (corLinearExit k N q i) :=
  measurable_corExit k N (fun t => -(q * ((t : ℝ) - i))) (corVtx k 0 i)

private theorem corIncrement_family_singleton (k N i : ℤ) (q c : ℝ) (ω : Config 1) :
    corFamilyBest k N (↑({i} : Finset ℤ)) (fun s => q * (s : ℝ))
      (fun t => -(q * (t : ℝ))) c ω = corLinearExit k N q i ω + (c : EReal) := by
  rw [corFamilyBest_add_lag]
  congr 1
  unfold corFamilyBest corLinearExit corExit
  have hterm (t : ℤ) :
      ((q * (i : ℝ) + 0 : ℝ) : EReal) +
        (corTime k 0 N ω (corVtx k 0 i) (corVtx k N t) : EReal) +
        ((-(q * (t : ℝ)) : ℝ) : EReal) =
      (corTime k 0 N ω (corVtx k 0 i) (corVtx k N t) : EReal) +
        ((-(q * ((t : ℝ) - i)) : ℝ) : EReal) := by
    rw [add_comm ((q * (i : ℝ) + 0 : ℝ) : EReal), add_assoc, ← EReal.coe_add]
    congr 2
    ring
  refine le_antisymm ?_ (le_iInf fun a => ?_)
  · refine (iInf_le _ ⟨i, by simp⟩).trans_eq ?_
    exact iInf_congr hterm
  · have ha : (a : ℤ) = i := by simpa using a.property
    simp_rw [ha, hterm]
    exact le_rfl

private theorem corIncrement_best_singletons (k N i j : ℤ) (hN : 0 ≤ N)
    (q c : ℝ) (ω : Config 1)
    (hexit : ∀ x : Vertex 1, corInStrip k 0 N x → corExit k N (fun t => -(q * (t : ℝ))) ω x ≠ ⊥) :
    corBest k N (↑({i} : Finset ℤ)) (↑({j} : Finset ℤ))
      (fun s => q * (s : ℝ)) (fun s => q * (s : ℝ)) (fun t => -(q * (t : ℝ))) c ω =
      min (corLinearExit k N q i ω) (corLinearExit k N q j ω + (c : EReal)) := by
  rw [corBest_eq_min_familyBest k N hN _ _ _ _ _ c ω hexit,
    corIncrement_family_singleton, corIncrement_family_singleton, EReal.coe_zero, add_zero]

private theorem corIncrement_image_singleton (i : ℤ) :
    (fun s : ℤ => s + 1) '' (↑({i} : Finset ℤ) : Set ℤ) = ↑({i + 1} : Finset ℤ) := by
  simp only [Finset.coe_singleton, image_singleton]

private theorem corIncrement_sq_integrable {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun x => f x ^ 2) P) (hgi : Integrable (fun x => g x ^ 2) P) :
    Integrable (fun x => (f x - g x) ^ 2) P :=
  (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mp
    (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi).sub
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgi))

private theorem corIncrement_min_coe (x y : ℝ) :
    min (x : EReal) (y : EReal) = ((min x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [min_eq_left (EReal.coe_le_coe_iff.mpr h), min_eq_left h]
  · rw [min_eq_right (EReal.coe_le_coe_iff.mpr h), min_eq_right h]

private theorem corIncrement_le_charge {u v : ℝ} {a : ℝ≥0∞}
    (h : (u : EReal) ≤ (v : EReal) + (a : EReal)) : ENNReal.ofReal (u - v) ≤ a := by
  have hsub : (↑(u - v) : EReal) ≤ (a : EReal) := by
    rw [EReal.coe_sub]
    exact EReal.sub_le_of_le_add' h
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (by
    rw [← EReal.real_coe_toENNReal, EReal.coe_toENNReal_eq_max]
    exact max_le (EReal.coe_ennreal_nonneg a) hsub)

private theorem corIncrement_expectation_le_charge {α : Type*} [MeasurableSpace α]
    {P : Measure α} {Q : Measure (α × α)}
    (hfst : Measure.map Prod.fst Q = P) (hsnd : Measure.map Prod.snd Q = P)
    {u v : α → ℝ} (hu : Integrable u P) (hv : Integrable v P)
    {a : α → ℝ≥0∞} (ha : Measurable a)
    (h : ∀ᵐ z ∂Q, ENNReal.ofReal (u z.2 - v z.1) ≤ a z.1) :
    ENNReal.ofReal ((∫ x, u x ∂P) - ∫ x, v x ∂P) ≤ ∫⁻ x, a x ∂P := by
  have hf : MeasurePreserving Prod.fst Q P := ⟨measurable_fst, hfst⟩
  have hs : MeasurePreserving Prod.snd Q P := ⟨measurable_snd, hsnd⟩
  have huv := (hs.integrable_comp_of_integrable hu).sub (hf.integrable_comp_of_integrable hv)
  have hc := corLag_ofReal_integral_le huv h
  have hu' := integral_map (φ := Prod.snd) (μ := Q) hs.aemeasurable
    (f := u) (by rw [hsnd]; exact hu.aestronglyMeasurable)
  have hv' := integral_map (φ := Prod.fst) (μ := Q) hf.aemeasurable
    (f := v) (by rw [hfst]; exact hv.aestronglyMeasurable)
  rw [hsnd] at hu'
  rw [hfst] at hv'
  rw [integral_sub' (hs.integrable_comp_of_integrable hu) (hf.integrable_comp_of_integrable hv)]
    at hc
  change ENNReal.ofReal ((∫ z, u z.2 ∂Q) - ∫ z, v z.1 ∂Q) ≤ ∫⁻ z, a z.1 ∂Q at hc
  rw [← hu', ← hv', ← lintegral_map ha hf.measurable, hfst] at hc
  exact hc

private theorem corIncrement_measurable_localWeight (k N : ℤ) (p : Vertex 1) :
    Measurable (fun ω : Config 1 => corLocalWeight k N ω p) := by
  let I := {e : Edge 1 // e ∈ corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)}
  have hs : Measurable (fun ω : Config 1 => ∑' e : I, ω e.val) :=
    Measurable.tsum (fun e : I => measurable_pi_apply (e.val : Edge 1))
  exact (measurable_const (a := (1 : ℝ≥0))).add hs

private theorem corIncrement_measurableSet_contact (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (c : ℝ) (p : Vertex 1) :
    MeasurableSet {ω : Config 1 | corContact k N S T G H f (corLocalWeight k N ω p : ℝ) c ω p} := by
  let V (ω : Config 1) : ℝ × (ℝ × Config 1) := (corLocalWeight k N ω p, c, ω)
  have hw : Measurable (fun ω : Config 1 => (corLocalWeight k N ω p : ℝ)) :=
    (corIncrement_measurable_localWeight k N p).coe_nnreal_real
  have hp : Measurable (fun ω : Config 1 => (c, ω)) :=
    (measurable_const (a := c)).prodMk measurable_id
  have hV : Measurable V := hw.prodMk hp
  change MeasurableSet (V ⁻¹'
    {z : ℝ × (ℝ × Config 1) | corContact k N S T G H f z.1 z.2.1 z.2.2 p})
  exact (measurableSet_corContact k N S T G H f p).preimage hV

private theorem corIncrement_measurable_charge (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (c : ℝ) : Measurable (corShiftCharge k N S T G H f c) := by
  classical
  have hs (p : Vertex 1) :
      Measurable (fun ω : Config 1 =>
        if corContact k N S T G H f (corLocalWeight k N ω p : ℝ) c ω p
        then (corLocalWeight k N ω p : ℝ≥0∞) else 0) :=
    Measurable.ite (corIncrement_measurableSet_contact k N S T G H f c p)
      (corIncrement_measurable_localWeight k N p).coe_nnreal_ennreal measurable_const
  exact Measurable.tsum hs

private theorem corIncrement_ae_min (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (q : ℝ) (hq : |q| ≤ corVertical μ k - κ)
    (hfinite : ∀ᵐ ω ∂P, ∀ i, ∃ u : ℝ, corLinearExit k N q i ω = (u : EReal)) :
    ∀ᵐ ω ∂P, ∀ (i j : ℤ) (c : ℝ),
      corBest k N (↑({i} : Finset ℤ)) (↑({j} : Finset ℤ))
        (fun s => q * (s : ℝ)) (fun s => q * (s : ℝ)) (fun t => -(q * (t : ℝ))) c ω =
        ((min (corLinearExit k N q i ω).toReal ((corLinearExit k N q j ω).toReal + c) : ℝ) :
          EReal) := by
  have hf : ∀ x y : ℤ, |-(q * (x : ℝ)) - -(q * (y : ℝ))| ≤
      (corVertical μ k - κ) * |(x : ℝ) - y| := by
    simpa only [Int.cast_zero, sub_zero] using corIncrement_tilt_lipschitz hq 0
  filter_upwards [hfinite, ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN _ hf]
    with ω hω hex i j c
  rw [corIncrement_best_singletons k N i j (by omega) q c ω (fun x hx => by
    obtain ⟨_, _, _, _, he⟩ := hex x hx
    rw [he]
    exact EReal.coe_ne_bot _)]
  obtain ⟨u, hu⟩ := hω i
  obtain ⟨v, hv⟩ := hω j
  rw [hu, hv, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe, corIncrement_min_coe]

/-- The exit increment grows at most linearly in the distance between two starts. -/
theorem integral_sq_sub_corLinearExit_le_of_inputs
    (h_exists_cor_shift_donor_coupling : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (k N σ : ℤ) (_hk : |k| ≤ 1) (_hN : 2 ≤ N) (_hσ : |σ| = 1)
      (S T : Finset ℤ) (G H : ℤ → ℝ) (c : ℝ),
      ∃ Q : Measure (Config 1 × Config 1),
        Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
        ∀ᵐ ω ∂Q,
          (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
            corArrival k N (↑S) G 0 ω.1 x ≠ corArrival k N (↑T) H c ω.1 y) →
          ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
            let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω.1 d) d
            dst e' = dst e ∧ ω.2 (dst e) = ω.1 e')
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h_corShiftCharge_lintegral_le : ∀ (κ : ℝ) (_hκ : 0 < κ),
      ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
  obtain ⟨C, hC, hcharge⟩ := h_corShiftCharge_lintegral_le κ hκ
  refine ⟨2 * C, by positivity, ?_⟩
  intro k N hk hN q hq
  let Z (i : ℤ) (ω : Config 1) := (corLinearExit k N q i ω).toReal
  have hZ (i : ℤ) : Measurable (Z i) := (measurable_corIncrement_exit k N q i).ereal_toReal
  have hmoment (i : ℤ) := ae_corExit_eq_min_and_integrable_pow F hexp hzero P hP μ hμ κ hκ
    k N hk hN _ (corIncrement_tilt_lipschitz hq i) (corVtx k 0 i)
    (cor_contact_inStrip_left (by omega) i)
  have hfinite : ∀ᵐ ω ∂P, ∀ i, ∃ u : ℝ, corLinearExit k N q i ω = (u : EReal) :=
    ae_all_iff.mpr fun i => (hmoment i).1.mono fun ω ⟨t, γ, _, _, hval⟩ =>
      ⟨(walkCost ω γ : ℝ) + -(q * ((t : ℝ) - i)), hval⟩
  have hint (i : ℤ) : Integrable (Z i) P :=
    ((hmoment i).2 1).mono' (hZ i).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp only [pow_one, Real.norm_eq_abs]; exact le_rfl)
  have hsq (i j : ℤ) : Integrable (fun ω => (Z i ω - Z j ω) ^ 2) P :=
    corIncrement_sq_integrable (hZ i) (hZ j)
      (by simpa only [Z, corLinearExit, sq_abs] using (hmoment i).2 2)
      (by simpa only [Z, corLinearExit, sq_abs] using (hmoment j).2 2)
  have hstationary (i : ℤ) : (∫ ω, Z i ω ∂P) = ∫ ω, Z (i + 1) ω ∂P := by
    have hm := IsIIDWeights.measurePreserving_translate hP (corVtx k 0 1)
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable (hZ i).aestronglyMeasurable,
      hm.map_eq]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      congrArg EReal.toReal (corLinearExit_translate_height k N 1 q i ω))
  let G (s : ℤ) := q * (s : ℝ)
  let f (t : ℤ) := -(q * (t : ℝ))
  have hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y| := by
    simpa only [f, Int.cast_zero, sub_zero] using corIncrement_tilt_lipschitz hq 0
  have hbest := corIncrement_ae_min F hexp hzero P hP μ hμ κ hκ k N hk hN q hq hfinite
  let D (i j : ℤ) := ∫ ω, (Z i ω - Z j ω) ^ 2 ∂P
  have hstep (i j : ℤ) (hij : i < j) : D i j ≤ D (i + 1) j + 2 * C := by
    let S : Finset ℤ := {i}
    let T : Finset ℤ := {j}
    have hST : corOrderedOffers S T G G (corVertical μ k - κ) :=
      Or.inr ⟨i, j, hij, rfl, rfl⟩
    refine corLag_sq_sub_le_of_integrated_min (hZ i) (hZ (i + 1)) (hZ j)
      (hint i) (hint (i + 1)) (hint j) (hsq i j) (hsq (i + 1) j)
      (hstationary i) C hC.le (hcharge k N hk hN S T G G f hST hf) ?_
    have hσ : |(1 : ℤ)| = 1 := abs_one
    have hmove := exists_coupling_corBest_le_add_corShiftCharge_of_shift_coupling
      F hexp hzero P hP μ hμ κ hκ k N 1 hk hN hσ S T G G f hST hf
      (h_exists_cor_shift_donor_coupling F hexp hzero P hP k N 1 hk hN hσ S T G G)
    have hroute := ae_corBest_eq_route_min F hexp hzero P hP μ hμ κ hκ
      k N hk hN S T (Or.inl (Finset.singleton_nonempty i)) G G f hf
    filter_upwards [hmove] with c hc
    obtain ⟨Q, hfst, hsnd, hc⟩ := hc
    apply corIncrement_expectation_le_charge hfst hsnd
      (corLag_integrable_min (hZ (i + 1)) (hZ j) (hint (i + 1)) (hint j) c)
      (corLag_integrable_min (hZ i) (hZ j) (hint i) (hint j) c)
      (corIncrement_measurable_charge k N S T G G f c)
    have hfmap : MeasurePreserving Prod.fst Q P := ⟨measurable_fst, hfst⟩
    have hsmap : MeasurePreserving Prod.snd Q P := ⟨measurable_snd, hsnd⟩
    filter_upwards [hc, hfmap.quasiMeasurePreserving.ae hroute, hfmap.quasiMeasurePreserving.ae
      hbest, hsmap.quasiMeasurePreserving.ae hbest] with ω hm hr hb₁ hb₂
    obtain ⟨a, s, t, p, ha, hp, hstrip, hmin⟩ := hr c
    have he : (if a then G (s + 1) - G s + f (t + 1) - f t else 0) = 0 := by
      cases a
      · rfl
      · simp only [ite_true, G, f, Int.cast_add, Int.cast_one]
        ring
    have h := hm a s t p ha hp hstrip hmin.symm
    rw [he, EReal.coe_zero, add_zero, corIncrement_image_singleton i, hb₁ i j c,
      hb₂ (i + 1) j c] at h
    exact corIncrement_le_charge h
  have hordered (i j : ℤ) (hij : i ≤ j) : D i j ≤ (2 * C) * ((j : ℝ) - i) := by
    refine Int.leInductionDown (m := j) (motive := fun i _ =>
      D i j ≤ (2 * C) * ((j : ℝ) - i)) ?_ ?_ i hij
    · simp [D]
    · intro t ht ih
      have hh := hstep (t - 1) j (by omega)
      rw [sub_add_cancel] at hh
      push_cast
      linarith only [hh, ih]
  intro i j
  refine ⟨hfinite.mono (fun ω h => by
    obtain ⟨u, hu⟩ := h i
    obtain ⟨v, hv⟩ := h j
    exact ⟨u, v, hu, hv⟩), hsq i j, ?_⟩
  change D i j ≤ (2 * C) * |(i : ℝ) - j|
  rcases le_total i j with hij | hji
  · have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hh)]
    exact hordered i j hij
  · have hh : (j : ℝ) ≤ i := by exact_mod_cast hji
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have hsym : D i j = D j i := by
      unfold D
      congr 1
      funext ω
      ring
    rw [hsym]
    exact hordered j i hji

/-- The entry increment follows by reflecting both faces and reversing each walk. -/
theorem integral_sq_sub_corLinearEntry_le_of_inputs
    (h_exists_cor_shift_donor_coupling : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (k N σ : ℤ) (_hk : |k| ≤ 1) (_hN : 2 ≤ N) (_hσ : |σ| = 1)
      (S T : Finset ℤ) (G H : ℤ → ℝ) (c : ℝ),
      ∃ Q : Measure (Config 1 × Config 1),
        Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
        ∀ᵐ ω ∂Q,
          (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
            corArrival k N (↑S) G 0 ω.1 x ≠ corArrival k N (↑T) H c ω.1 y) →
          ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
            let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω.1 d) d
            dst e' = dst e ∧ ω.2 (dst e) = ω.1 e')
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h_corShiftCharge_lintegral_le : ∀ (κ : ℝ) (_hκ : 0 < κ),
      ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearEntry k N q i ω = (u : EReal) ∧ corLinearEntry k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
  obtain ⟨C, hC, hbound⟩ := integral_sq_sub_corLinearExit_le_of_inputs
    h_exists_cor_shift_donor_coupling F hexp hzero P hP μ hμ
      h_corShiftCharge_lintegral_le κ hκ
  refine ⟨C, hC, ?_⟩
  intro k N hk hN q hq i j
  obtain ⟨R, hR, hEq⟩ := exists_measurePreserving_corLinearEntry_eq_corLinearExit hP k N
  obtain ⟨hfinite, hi, hle⟩ := hbound k N hk hN q hq (-i) (-j)
  have hm (r : ℤ) : Measurable (corLinearEntry k N q r) := by
    unfold corLinearEntry
    exact Measurable.iInf fun t =>
      (measurable_corTimeIn (corStripEdges k 0 N) (corVtx k 0 t) (corVtx k N
        r)).coe_ereal_ennreal.add
        measurable_const
  have hfin : MeasurableSet {ω | ∃ u v : ℝ, corLinearEntry k N q i ω = (u : EReal) ∧
      corLinearEntry k N q j ω = (v : EReal)} := by
    have h (r : ℤ) :
        {ω | ∃ u : ℝ, corLinearEntry k N q r ω = (u : EReal)} =
          {ω | corLinearEntry k N q r ω ≠ ⊤ ∧ corLinearEntry k N q r ω ≠ ⊥} := by
      ext ω
      constructor
      · rintro ⟨u, hu⟩
        rw [mem_ofPred_eq, hu]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      · intro hw
        exact ⟨_, (EReal.coe_toReal hw.1 hw.2).symm⟩
    rw [show {ω | ∃ u v : ℝ, corLinearEntry k N q i ω = (u : EReal) ∧
        corLinearEntry k N q j ω = (v : EReal)} =
        {ω | ∃ u : ℝ, corLinearEntry k N q i ω = (u : EReal)} ∩
        {ω | ∃ v : ℝ, corLinearEntry k N q j ω = (v : EReal)} by ext ω; simp]
    rw [h i, h j]
    exact (((measurableSet_singleton ⊤).preimage (hm i)).compl.inter
      ((measurableSet_singleton ⊥).preimage (hm i)).compl).inter
        (((measurableSet_singleton ⊤).preimage (hm j)).compl.inter
          ((measurableSet_singleton ⊥).preimage (hm j)).compl)
  have hme : Measurable (fun ω => ((corLinearEntry k N q i ω).toReal -
      (corLinearEntry k N q j ω).toReal) ^ 2) :=
    ((hm i).ereal_toReal.sub (hm j).ereal_toReal).pow_const 2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hR.map_eq, ae_map_iff hR.measurable.aemeasurable hfin]
    simpa only [hEq] using hfinite
  · apply (hR.integrable_comp hme.aestronglyMeasurable).mp
    simpa only [Function.comp_def, hEq] using hi
  · conv_lhs => rw [← hR.map_eq]
    rw [integral_map hR.aemeasurable hme.aestronglyMeasurable]
    simpa only [hEq, Int.cast_neg, neg_sub_neg, abs_sub_comm] using hle

end FPPLattice

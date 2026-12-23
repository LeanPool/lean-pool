/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-! # Tail: Energy -/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

private theorem local_jet {r : ℝ} {hr : 1 ≤ r} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω r hr u G) :
    MemSobolevLoc Ω r hr u G :=
  ⟨fun _ _ hV => hu.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => hu.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    hu.2.2⟩

private theorem lintegral_dyadic {X : Type*} [MeasurableSpace X] {m : Measure X}
    (f : X → ENNReal) (a : X → ℝ) (ha : AEMeasurable a m)
    (hlevel : ∀ t : ℝ, ∀ᵐ x ∂m, a x = t → f x = 0)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbase : ∫⁻ x in {x | a x < 1}, f x ∂m ≤ ENNReal.ofReal A)
    (hband : ∀ N : ℝ, 1 ≤ N →
      ∫⁻ x in {x | N < a x ∧ a x < 2 * N}, f x ∂m ≤ ENNReal.ofReal (D * N)) :
    ∀ t : ℝ, 0 < t →
      ∫⁻ x in {x | a x < t}, f x ∂m ≤ ENNReal.ofReal ((A + 2 * D) * (1 + t)) := by
  let F (t : ℝ) := ∫⁻ x in {x | a x < t}, f x ∂m
  have hmono : Monotone F := fun _ _ h => lintegral_mono' (Measure.restrict_mono
    (fun _ hx => lt_of_lt_of_le hx h) le_rfl) le_rfl
  have hstep (N : ℝ) (hN : 1 ≤ N) : F (2 * N) ≤ F N + ENNReal.ofReal (D * N) := by
    have hsplit : {x | a x < 2 * N} ⊆
        ({x | a x < N} ∪ {x | a x = N}) ∪ {x | N < a x ∧ a x < 2 * N} := by
      intro x hx
      rcases lt_trichotomy (a x) N with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, hx⟩
    have hz : ∫⁻ x in {x | a x = N}, f x ∂m = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      exact (ae_restrict_iff'₀ (nullMeasurableSet_eq_fun ha aemeasurable_const)).2 (hlevel N)
    calc
      F (2 * N) ≤ ∫⁻ x in ({x | a x < N} ∪ {x | a x = N}) ∪
          {x | N < a x ∧ a x < 2 * N}, f x ∂m :=
        lintegral_mono' (Measure.restrict_mono hsplit le_rfl) le_rfl
      _ ≤ F N + ENNReal.ofReal (D * N) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ (hband N hN))
        exact (lintegral_union_le _ _ _).trans (by rw [hz, add_zero])
  have hpow (j : ℕ) : F (2 ^ j) ≤ ENNReal.ofReal (A + D * 2 ^ j) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact hbase.trans (ENNReal.ofReal_le_ofReal (by linarith))
    | succ j ih =>
      rw [pow_succ, mul_comm (2 ^ j : ℝ) 2]
      refine (hstep _ (one_le_pow₀ (by norm_num))).trans ((add_le_add_left ih _).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  intro t ht
  change F t ≤ _
  by_cases ht₁ : t < 1
  · exact (hmono ht₁.le).trans (hbase.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (not_lt.mp ht₁) (by norm_num : (1 : ℝ) < 2)
    refine (hmono hj'.le).trans ((hpow _).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hj hD]

/-- `lem:tail#energy`: the uniform band and sublevel
energy bounds, and the structural bound on the negative part of the band energy. -/
theorem lem_tail.energy (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hu : match P, μ, ℒ with
      | .dirichlet, μ, ℒ => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ ℒ g u
      | .neumann, μ, ℒ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ u) :
    (∃ Cu : ℝ, ∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
      (∀ N : ℝ, 1 ≤ N →
        ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * N)) ∧
      ∀ t : ℝ, 0 < t →
        ∫⁻ x in {x | |u x| < t}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * (1 + t))) ∧
    (∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
      ∀ C₀ : ℝ, (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
          ν / 2 * len z ^ p - C₀ ≤ dot (B x z) z) →
      ∀ N : ℝ, 0 < N →
        ENNReal.ofReal N⁻¹ *
            ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (-dot (B x (G x)) (G x))
              ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N)) := by
  classical
  have hsolution : SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn B μ ℒ u := by
    cases P
    · obtain ⟨_, hg⟩ := hu
      exact hg.1
    · exact hu
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hm : m univ = volume (Ω : Set (Fin n → ℝ)) := by simp [m]
  have hmfin : m univ ≠ ⊤ := by rw [hm]; exact hΩb.measure_lt_top.ne
  let : IsFiniteMeasure m := ⟨lt_top_iff_ne_top.mpr hmfin⟩
  have hc : 0 < ν / 2 := by positivity
  constructor
  · obtain ⟨humeas, G, _, _, μp, μm, _, hs, hk, _, _, hplus, hminus⟩ := hsolution
    have hG := hs 1 le_rfl ((show (1 : ℝ) < p - 1 by linarith).trans (sStar_spec n p hp hpn).1)
    have hGloc := local_jet hG
    let a (x : Fin n → ℝ) := |u x|
    let f (x : Fin n → ℝ) := len (G x) ^ p
    have hf (x : Fin n → ℝ) : 0 ≤ f x := Real.rpow_nonneg (len_nonneg _) _
    have ha : AEMeasurable a m := continuous_abs.measurable.comp_aemeasurable humeas
    let S (t : ℝ) := {x | a x < t}
    let A (t : ℝ) := {x | t < a x ∧ a x < 2 * t}
    have hsm (t : ℝ) : NullMeasurableSet (S t) m := nullMeasurableSet_lt ha aemeasurable_const
    have hsub (t : ℝ) (ht : 0 < t) : IntegrableOn f (S t) m := by
      obtain ⟨w, hw⟩ := hk t ht
      have hwloc := memSobolevLoc_of_sobolevSpace Fact.out w
      have hwtrunc : MemSobolevLoc Ω p Fact.out (fun x => trunc t ht (u x))
          (fun x => WithLp.ofLp (w.grad x)) :=
        ⟨fun V hV hVΩ => (hwloc.1 V hV hVΩ).ae_eq
          (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hw),
          hwloc.2.1, hasWeakGradient_congr_ae hwloc.2.2 hw (EventuallyEq.refl _ _)⟩
      have hd := weakGradient_ae_eq_of_memLpLoc hwtrunc
        (((lem_chain Ω p hp hpn).2.1 u G hGloc).2 t ht)
      refine (integrable_norm_rpow w.grad).restrict.congr ?_
      filter_upwards [ae_mono (Measure.restrict_le_self (s := S t)) hd,
        ae_restrict_mem₀ (hsm t)] with x hx hxt
      rw [norm_ofLp_eq_len, hx, ite_eq_left (show |u x| < t from hxt)]
    have ham (t : ℝ) : NullMeasurableSet (A t) m :=
      (nullMeasurableSet_lt aemeasurable_const ha).inter (hsm (2 * t))
    let e (x : Fin n → ℝ) := dot (B x (G x)) (G x)
    let ePlus (N : ℝ) := {x | N < u x ∧ u x < 2 * N}.indicator e
    let eMinus (N : ℝ) := {x | N < -u x ∧ -u x < 2 * N}.indicator e
    have hmcar : ∀ᵐ x ∂m, x ∈ P.carrier Ω := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      cases P
      · exact hx
      · exact subset_closure hx
    have hband (N : ℝ) (hN : 0 < N) : (A N).indicator e = ePlus N + eMinus N := by
      funext x
      by_cases hx : 0 ≤ u x
      · simp [A, a, ePlus, eMinus, abs_of_nonneg hx, show ¬ N < -u x by linarith,
          Set.indicator, Pi.add_apply]
      · simp [A, a, ePlus, eMinus, abs_of_neg (lt_of_not_ge hx),
          show ¬ N < u x by linarith, Set.indicator, Pi.add_apply]
    have hRplus := hplus 1
    have hRminus := hminus 1
    have hremove (g : (Fin n → ℝ) → ℝ) :
        (fun x => g x * (if hx : x ∈ P.carrier Ω then (1 : ↥(P.carrier Ω) →ᵇ ℝ) ⟨x, hx⟩ else 0))
          =ᵐ[m] g := by
      filter_upwards [hmcar] with x hx
      simp [hx]
    have hEi (N : ℝ) (hN : 0 < N) : Integrable (ePlus N + eMinus N) m :=
      ((hRplus.1 N hN).congr (hremove _)).add ((hRminus.1 N hN).congr (hremove _))
    let K := (∫ y, (1 : ↥(P.carrier Ω) →ᵇ ℝ) y ∂(μp : Measure _)) +
      (∫ y, (1 : ↥(P.carrier Ω) →ᵇ ℝ) y ∂(μm : Measure _)) + 1
    have hlim := hRplus.2.add hRminus.2
    have hbounded := hlim.eventually (gt_mem_nhds (show _ < K by dsimp [K]; linarith))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbounded
    obtain ⟨C₀, hC₀, hCoercive⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
    have hco := hCoercive hpn Ω B hB hgrowth
    let M := max N₀ 1
    have hlarge (N : ℝ) (hN : M ≤ N) :
        ∫⁻ x in A N, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal
          ((max K 0 + C₀ * (m univ).toReal) / (ν / 2) * N) := by
      have hN₁ : 1 ≤ N := (le_max_right _ _).trans hN
      have hNpos : 0 < N := zero_lt_one.trans_le hN₁
      have hbound := hN₀ N ((le_max_left _ _).trans hN)
      rw [integral_congr_ae (hremove (ePlus N)), integral_congr_ae (hremove (eMinus N)),
        ← mul_add, ← integral_add ((hRplus.1 N hNpos).congr (hremove _))
          ((hRminus.1 N hNpos).congr (hremove _))] at hbound
      change N⁻¹ * (∫ x, (ePlus N + eMinus N) x ∂m) < K at hbound
      rw [← hband N hNpos, integral_indicator₀ (ham N)] at hbound
      have hev : IntegrableOn e (A N) m := by
        have hi := hEi N hNpos
        rw [← hband N hNpos] at hi
        exact (integrable_indicator_iff₀ (ham N)).mp hi
      have hfv : IntegrableOn f (A N) m :=
        (hsub (2 * N) (by positivity)).mono_set (fun _ hx => hx.2)
      have hineq : ν / 2 * (∫ x in A N, f x ∂m) - C₀ * (m (A N)).toReal
          ≤ ∫ x in A N, e x ∂m := by
        have hco' : ∀ᵐ x ∂m.restrict (A N), ∀ z : Fin n → ℝ,
            ν / 2 * len z ^ p - C₀ ≤ dot (B x z) z :=
          ae_mono Measure.restrict_le_self hco
        have h := integral_mono_ae ((hfv.const_mul (ν / 2)).sub (integrable_const C₀)) hev
          (hco'.mono fun x hx => hx (G x))
        change (∫ x in A N, (ν / 2 * f x - C₀) ∂m) ≤ _ at h
        rw [integral_sub (hfv.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm _
              C₀] at h
        exact h
      have hmass := ENNReal.toReal_mono hmfin (measure_mono (subset_univ (A N)) : m (A N) ≤ m univ)
      rw [← ofReal_integral_eq_lintegral_ofReal hfv (Eventually.of_forall hf)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).2
      have hb : (∫ x in A N, e x ∂m) ≤ max K 0 * N := by
        apply (div_le_iff₀ hNpos).1
        rw [div_eq_inv_mul]
        exact (le_of_lt hbound).trans (le_max_left K 0)
      nlinarith only [hineq, hb, mul_le_mul_of_nonneg_left hmass (show 0 ≤ C₀ by linarith),
        mul_le_mul_of_nonneg_left hN₁ (show 0 ≤ C₀ * (m univ).toReal by positivity)]
    let Dlarge := (max K 0 + C₀ * (m univ).toReal) / (ν / 2)
    let Dsmall := ∫ x in S (2 * M), f x ∂m
    let D := Dlarge + Dsmall
    have hMl : 1 ≤ M := le_max_right _ _
    have hD₁ : 0 ≤ Dlarge := by
      have : 0 ≤ C₀ := zero_le_one.trans hC₀
      positivity
    have hD₂ : 0 ≤ Dsmall := integral_nonneg_of_ae (Eventually.of_forall hf)
    have hD : 0 ≤ D := add_nonneg hD₁ hD₂
    have hBnd (N : ℝ) (hN : 1 ≤ N) :
        ∫⁻ x in A N, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal (D * N) := by
      by_cases hMN : M ≤ N
      · exact (hlarge N hMN).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₂) (zero_le_one.trans hN)))
      · have hS : A N ⊆ S (2 * M) := fun _ hx => lt_of_lt_of_le hx.2 (by linarith [lt_of_not_ge
          hMN])
        refine (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hsub _ (by positivity)) (Eventually.of_forall
            hf)]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_add_of_nonneg_left hD₁)
          (le_mul_of_one_le_right hD hN))
    let A₁ := ∫ x in S 1, f x ∂m
    have hA₁ : 0 ≤ A₁ := integral_nonneg_of_ae (Eventually.of_forall hf)
    have hbase : ∫⁻ x in S 1, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal A₁ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hsub 1 one_pos) (Eventually.of_forall hf)]
    have hzero (t : ℝ) : ∀ᵐ x ∂m, a x = t → ENNReal.ofReal (f x) = 0 := by
      have hnull : volume ({t, -t} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
      filter_upwards [(lem_chain Ω p hp hpn).1 u G hGloc _ hnull] with x hx ht
      have ht₀ : 0 ≤ t := ht ▸ abs_nonneg _
      rcases (abs_eq ht₀).1 ht with h | h
      · simp [f, hx (Or.inl h), len_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      · simp [f, hx (Or.inr h), len_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    have hsubBnd := lintegral_dyadic (fun x => ENNReal.ofReal (f x)) a ha hzero A₁ D hA₁ hD
        hbase hBnd
    refine ⟨A₁ + 2 * D, fun G' hG' => ?_⟩
    have heq := weakGradient_ae_eq_of_memLpLoc (local_jet hG') hGloc
    have hfEq (T : Set (Fin n → ℝ)) :
        ∫⁻ x in T, ENNReal.ofReal (len (G' x) ^ p) ∂m = ∫⁻ x in T, ENNReal.ofReal (f x) ∂m :=
      by
        have hEqT : G' =ᵐ[m.restrict T] G := ae_mono Measure.restrict_le_self heq
        exact lintegral_congr_ae (hEqT.mono fun x hx => by dsimp [f]; rw [hx])
    have hDle : D ≤ A₁ + 2 * D := by linarith only [hA₁, hD]
    constructor
    · intro N hN
      rw [hfEq]
      exact (hBnd N hN).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hDle (zero_le_one.trans hN)))
    · intro t ht
      rw [hfEq]
      exact hsubBnd t ht
  · intro G _ C₀ hC₀ N hN
    rw [← hm, div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hN).le,
      mul_comm C₀ (m univ).toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hmfin, mul_comm (m univ) (ENNReal.ofReal C₀)]
    apply mul_le_mul_right
    calc
      ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N},
          ENNReal.ofReal (-dot (B x (G x)) (G x)) ∂m
        ≤ ∫⁻ _ in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal C₀ ∂m := by
          have hco' : ∀ᵐ x ∂m.restrict {x | N < |u x| ∧ |u x| < 2 * N},
              ∀ z : Fin n → ℝ, ν / 2 * len z ^ p - C₀ ≤ dot (B x z) z :=
            ae_mono Measure.restrict_le_self hC₀
          refine lintegral_mono_ae (hco'.mono fun x hx => ?_)
          exact ENNReal.ofReal_le_ofReal (by
            have h := hx (G x)
            have hnon := mul_nonneg hc.le (Real.rpow_nonneg (len_nonneg (G x)) p)
            linarith only [h, hnon])
      _ ≤ ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal C₀ ∂m :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_const _

end PLaplace.Paper

end

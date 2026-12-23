/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Coercive.FluxContinuity
import LeanPool.SolaUnique.Paper.Prelim.DefDMOP.SobolevConsequence
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments

/-! # Shifted: Field Limits -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

local notation "vol[" Ω "]" => volume.restrict (Ω : Set (Fin _ → ℝ))

private theorem shifted_components_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} [Fact (1 ≤ s)] (u w : SobolevSpace Ω s) :
    (u + w).value =ᵐ[vol[Ω]] (fun x => u.value x + w.value x) ∧
    (fun x => WithLp.ofLp ((u + w).grad x)) =ᵐ[vol[Ω]]
      (fun x => WithLp.ofLp (u.grad x) + WithLp.ofLp (w.grad x)) := by
  have hval : (u + w).value = u.value + w.value := rfl
  have hgrad : (u + w).grad = u.grad + w.grad := rfl
  constructor
  · rw [hval]
    exact Lp.coeFn_add u.value w.value
  · rw [hgrad]
    filter_upwards [Lp.coeFn_add u.grad w.grad] with x hx
    rw [hx, Pi.add_apply, WithLp.ofLp_add]

private theorem shifted_sobolev_convergence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ T ∈ zeroTraceSubspace Ω p,
      T.value =ᵐ[vol[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (T.grad x)) =ᵐ[vol[Ω]] {x | |v x| < k}.indicator G)
    (u₀ : SobolevSpace Ω p) (Us : ℕ → SobolevSpace Ω p)
    (hUs : ∀ (m : ℕ) (hm : 0 < m), (Us m).value =ᵐ[vol[Ω]]
      fun x => u₀.value x + trunc (m : ℝ) (Nat.cast_pos.mpr hm) (v x))
    (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
    let u := fun x => u₀.value x + v x
    let H := fun x => WithLp.ofLp (u₀.grad x) + G x
    MemSobolev Ω s hs u H ∧
      MemLp (fun x => WithLp.toLp 2 (H x)) (ENNReal.ofReal s) vol[Ω] ∧
      Tendsto (fun m => eLpNorm (fun x => (Us m).value x - u x) (ENNReal.ofReal s) vol[Ω])
        atTop (𝓝 0) ∧
      Tendsto (fun m => eLpNorm (fun x => (Us m).grad x - WithLp.toLp 2 (H x))
        (ENNReal.ofReal s) vol[Ω]) atTop (𝓝 0) := by
  let : Fact (1 ≤ s) := ⟨hs⟩
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hΩb.measure_lt_top
  have hsp : s ≤ p := (hss.trans (sStar_spec n p hp hpn).2).le
  obtain ⟨w, hwv, -, htrunc, hwlim⟩ :=
    def_DMOP.sobolev_consequence Ω hΩb hΩc hΩL p hp hpn a₀ μ v hv G htr s hss
  have hZexists (k : ℝ) : ∃ Z : zeroTraceSubspace Ω s, ∀ hk : 0 < k,
      IsTruncationOf k hk (w : SobolevSpace Ω s) (Z : SobolevSpace Ω s) := by
    by_cases hk : 0 < k
    · obtain ⟨Z, hZ⟩ := htrunc k hk
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose Z hZ using hZexists
  have hZv (k : ℝ) (hk : 0 < k) : (Z k : SobolevSpace Ω s).value =ᵐ[vol[Ω]]
      (fun x => trunc k hk (v x)) :=
    (hZ k hk).1.trans (hwv.mono fun _ hx => congrArg (trunc k hk) hx)
  have hZg (k : ℝ) (hk : 0 < k) :
      (fun x => WithLp.ofLp ((Z k : SobolevSpace Ω s).grad x)) =ᵐ[vol[Ω]]
        {x | |v x| < k}.indicator G := by
    obtain ⟨T, hT, hTv, hTg⟩ := htr k hk
    obtain ⟨T', -, hT'v, hT'g⟩ := DMOP.DE1_zeroTrace_lower hΩb hsp T hT
    have hT'g' : (fun x => WithLp.ofLp (T'.grad x)) =ᵐ[vol[Ω]]
        (fun x => WithLp.ofLp (T.grad x)) := hT'g.mono fun _ hx => congrArg (WithLp.ofLp (p :=
            2)) hx
    exact (sobolev_ofLp_grad_ae_eq ((hZv k hk).trans (hT'v.trans hTv).symm)).trans
      (hT'g'.trans hTg)
  have hwg : (fun x => WithLp.ofLp ((w : SobolevSpace Ω s).grad x)) =ᵐ[vol[Ω]] G := by
    have hpos (j : ℕ) : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
    filter_upwards [hwv, ae_all_iff.2 (fun (j : ℕ) => hZg ((j : ℝ) + 1) (hpos j)),
      ae_all_iff.2 (fun (j : ℕ) => (hZ ((j : ℝ) + 1) (hpos j)).2)] with x hx h1 h2
    obtain ⟨j, hj⟩ := exists_nat_gt |v x|
    have hj' : |v x| < (j : ℝ) + 1 := by linarith
    have hz := h2 j
    change (Z ((j : ℝ) + 1) : SobolevSpace Ω s).grad x =
      (if |(w : SobolevSpace Ω s).value x| < (j : ℝ) + 1 then
        (w : SobolevSpace Ω s).grad x else 0) at hz
    rw [hx, ite_eq_left hj'] at hz
    simpa only [hz, Set.indicator_of_mem (show x ∈ {y | |v y| < (j : ℝ) + 1} from hj')] using h1 j
  have hlower (U : SobolevSpace Ω p) : ∃ U' : SobolevSpace Ω s,
      U'.value =ᵐ[vol[Ω]] U.value ∧ (fun x => WithLp.ofLp (U'.grad x)) =ᵐ[vol[Ω]]
        (fun x => WithLp.ofLp (U.grad x)) := by
    have hU := memSobolev_of_sobolevSpace U
    have hle := ENNReal.ofReal_le_ofReal hsp
    exact exists_sobolev_of_memSobolev hs
      ⟨hU.1.mono_exponent hle, hU.2.1.mono_exponent hle, hU.2.2⟩
  choose lower hlowerv hlowerg using hlower
  let U : SobolevSpace Ω s := lower u₀ + (w : SobolevSpace Ω s)
  let H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => WithLp.ofLp (u₀.grad x) + G x
  have hUv : U.value =ᵐ[vol[Ω]] (fun x => u₀.value x + v x) :=
    (shifted_components_add _ _).1.trans ((hlowerv u₀).add hwv)
  have hUg : (fun x => WithLp.ofLp (U.grad x)) =ᵐ[vol[Ω]] H :=
    (shifted_components_add _ _).2.trans ((hlowerg u₀).add hwg)
  have hUge : U.grad =ᵐ[vol[Ω]] (fun x => WithLp.toLp 2 (H x)) :=
    hUg.mono fun _ hx => (WithLp.ofLp_injective 2) (by rwa [WithLp.ofLp_toLp])
  have hlim : Tendsto (fun m => lower (Us m)) atTop (𝓝 U) := by
    have hZm := ((continuous_subtype_val.tendsto w).comp (hwlim Z hZ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (tendsto_const_nhds.add hZm).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hvEq : (lower (Us m)).value =ᵐ[vol[Ω]]
        (lower u₀ + (Z (m : ℝ) : SobolevSpace Ω s)).value :=
      ((hlowerv (Us m)).trans (hUs m hm)).trans
        (((shifted_components_add _ _).1.trans ((hlowerv u₀).add
          (hZv _ (Nat.cast_pos.mpr hm)))).symm)
    exact (Subtype.ext (WithLp.ofLp_injective _ (Prod.ext (Lp.ext hvEq)
      (Lp.ext (sobolev_grad_ae_eq hvEq))))).symm
  have hvlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ U.value).mp
    ((continuous_sobolev_value.tendsto U).comp hlim)
  have hglim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ U.grad).mp
    ((continuous_sobolev_grad.tendsto U).comp hlim)
  have hUmem := memSobolev_of_sobolevSpace U
  refine ⟨⟨hUmem.1.ae_eq hUv, hUmem.2.1.ae_eq hUg,
      hasWeakGradient_congr_ae hUmem.2.2 hUv hUg⟩,
    (Lp.memLp U.grad).ae_eq hUge, ?_, ?_⟩
  · exact hvlim.congr fun m => eLpNorm_congr_ae ((hlowerv (Us m)).sub hUv)
  · refine hglim.congr fun m => ?_
    have hlg : (lower (Us m)).grad =ᵐ[vol[Ω]] (Us m).grad :=
      (hlowerg (Us m)).mono fun _ hx => WithLp.ofLp_injective 2 hx
    exact eLpNorm_congr_ae (hlg.sub hUge)

private theorem shifted_eLpNorm_coordinates {n : ℕ} {ρ : Measure (Fin n → ℝ)} {r : ENNReal}
    {f : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ j, AEStronglyMeasurable (f j) ρ)
    (hlim : Tendsto (fun j => eLpNorm (f j) r ρ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp (f j x)) r ρ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun j => ?_
  refine eLpNorm_mono ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (hf j)) fun x => ?_
  calc
    ‖WithLp.ofLp (f j x)‖ = dist (WithLp.ofLp (f j x)) (WithLp.ofLp 0) := by simp
    _ ≤ (↑(1 : NNReal) : ℝ) * dist (f j x) 0 :=
      (PiLp.lipschitzWith_ofLp 2 _).dist_le_mul _ _
    _ = ‖f j x‖ := by simp

/-- `lem:shifted#field-limits`. Adding the lift preserves
strong subcritical Sobolev convergence and almost-everywhere gradient convergence. The fluxes
of the original field converge strongly at every subcritical flux exponent. -/
theorem lem_shifted.field_limits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (vt : (Fin n → ℝ) → EReal)
    (hrep : DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) v G vt)
    (u₀ : SobolevSpace Ω p) (_hshift : IsEnergyLiftShift a u₀ a₀)
    (Us : ℕ → SobolevSpace Ω p)
    (hUs : ∀ (m : ℕ) (hm : 0 < m), (Us m).value =ᵐ[vol[Ω]]
      fun x => u₀.value x + trunc (m : ℝ) (Nat.cast_pos.mpr hm) (v x)) :
    (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
        MemSobolev Ω s hs (fun x => u₀.value x + v x) (fun x => WithLp.ofLp (u₀.grad x) + G x) ∧
        Tendsto (fun m => eLpNorm (fun x => (Us m).value x - (u₀.value x + v x))
          (ENNReal.ofReal s) vol[Ω]) atTop (𝓝 0) ∧
        Tendsto (fun m => eLpNorm
          (fun x => WithLp.ofLp ((Us m).grad x) - (WithLp.ofLp (u₀.grad x) + G x))
          (ENNReal.ofReal s) vol[Ω]) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂vol[Ω], Tendsto (fun m => WithLp.ofLp ((Us m).grad x)) atTop
        (𝓝 (WithLp.ofLp (u₀.grad x) + G x))) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (∀ m, MemLp (fun x => a x (WithLp.ofLp ((Us m).grad x))) (ENNReal.ofReal q) vol[Ω]) ∧
        MemLp (fun x => a x (WithLp.ofLp (u₀.grad x) + G x)) (ENNReal.ofReal q) vol[Ω] ∧
        Tendsto (fun m => eLpNorm
          (fun x => a x (WithLp.ofLp ((Us m).grad x)) - a x (WithLp.ofLp (u₀.grad x) + G x))
          (ENNReal.ofReal q) vol[Ω]) atTop (𝓝 0) := by
  let D : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun m x => WithLp.ofLp ((Us m).grad x)
  let H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => WithLp.ofLp (u₀.grad x) + G x
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hΩb.measure_lt_top
  have htr (k : ℝ) (hk : 0 < k) := hrep.2.2.2.2 k hk
  have hSob := shifted_sobolev_convergence Ω hΩb hΩc hΩL p hp hpn a₀ μ v hv G
    (fun k hk => by
      obtain ⟨T, hT, hTv, hTg, -⟩ := htr k hk
      exact ⟨T, hT, hTv, hTg⟩) u₀ Us hUs
  have hae (m : ℕ) (hm : 0 < m) : D m =ᵐ[vol[Ω]]
      fun x => WithLp.ofLp (u₀.grad x) + {x | |v x| < (m : ℝ)}.indicator G x := by
    obtain ⟨T, -, hTv, hTg, -⟩ := htr (m : ℝ) (Nat.cast_pos.mpr hm)
    have hval : (Us m).value =ᵐ[vol[Ω]] (u₀ + T).value :=
      (hUs m hm).trans (((shifted_components_add _ _).1.trans
        (EventuallyEq.rfl.add hTv)).symm)
    exact (sobolev_ofLp_grad_ae_eq hval).trans
      ((shifted_components_add _ _).2.trans (EventuallyEq.rfl.add hTg))
  refine ⟨fun s hs hss => ?_, ?_, fun q hq hqn => ?_⟩
  · obtain ⟨hu, hH, hvlim, hglim⟩ := hSob s hs hss
    refine ⟨hu, hvlim, ?_⟩
    simpa only [Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, H] using
      shifted_eLpNorm_coordinates (fun m => (Lp.aestronglyMeasurable (Us m).grad).sub
        hH.aestronglyMeasurable) hglim
  · filter_upwards [ae_all_iff.2 (fun (m : ℕ) => hae (m + 1) (Nat.succ_pos m))] with x hx
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop |v x|)]
      with m hm
    change |v x| < (m : ℝ) at hm
    have hmem : x ∈ {y | |v y| < ((m + 1 : ℕ) : ℝ)} := by
      change |v x| < ((m + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    simpa only [Set.indicator_of_mem hmem, H] using (hx m).symm
  · let r : ℝ := (p - 1) * q
    have hpp : 0 < p - 1 := by linarith
    have hpr : p - 1 ≤ r := le_mul_of_one_le_right hpp.le hq
    have hr : r < sStar n p hp hpn := by
      have h := mul_lt_mul_of_pos_left hqn hpp
      simpa only [r, sStar, mul_div_assoc', mul_comm (p - 1) (n : ℝ)] using h
    obtain ⟨-, hH, -, hlim⟩ := hSob r (by linarith) hr
    have hj (m : ℕ) : MemLp (fun x => WithLp.toLp 2 (D m x)) (ENNReal.ofReal r) vol[Ω] := by
      simpa only [D, WithLp.toLp_ofLp] using (Lp.memLp (Us m).grad).mono_exponent
        (ENNReal.ofReal_le_ofReal (hr.trans (sStar_spec n p hp hpn).2).le)
    have hconv : Tendsto (fun m => eLpNorm
        ((fun x => WithLp.toLp 2 (D m x)) - fun x => WithLp.toLp 2 (H x))
        (ENNReal.ofReal r) vol[Ω]) atTop (𝓝 0) := by
      refine hlim.congr fun m => ?_
      congr 1
    have hf := lem_coercive.flux_continuity p hp hpn ν Λ hν hνΛ Ω a ha hgrowth r hpr
      (Ω : Set (Fin n → ℝ)) Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet
      (hΩb.measure_lt_top (μ := volume)) D H hj hH hconv
    have hqeq : r / (p - 1) = q := by dsimp [r]; rw [mul_comm, mul_div_cancel_right₀ _ hpp.ne']
    dsimp only at hf
    obtain ⟨hFj, hF, hFlim⟩ := hf
    simp only [hqeq] at hFj hF hFlim
    let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    refine ⟨fun m => ?_, ?_, ?_⟩
    · exact e.comp_memLp' (hFj m)
    · exact e.comp_memLp' hF
    · simpa only [D, H, Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp] using
        shifted_eLpNorm_coordinates (fun m => (hFj m).aestronglyMeasurable.sub
            hF.aestronglyMeasurable)
          hFlim

end PLaplace.Paper

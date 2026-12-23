/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Paper.Prelim.ThmDMOP.Exists
import LeanPool.SolaUnique.Paper.Prelim.ThmDMOP.Energy
import LeanPool.SolaUnique.Paper.Prelim.ThmDMOP.FixedHeight

/-!
# DMOP existence, estimate and level measures (`thm:DMOP`)

In Subsection `ssec:DMOP` the field `a₀` is Carathéodory and satisfies
(DMOP-structure) with fixed constants `0 < ν₀ ≤ Λ₀` and a nonnegative
`κ₀ ∈ L^{p'}(Ω)`; these are arguments, with the hypotheses in the form of the frozen predicate
`IsDMOPRenormalizedSolution`. The datum `μ` is a finite signed measure on `Ω` with its capacitary
decomposition `μ = μ_d + μ_c⁺ - μ_c⁻`, also an argument. `Ω` is the standing bounded
connected Lipschitz domain, as in `thm_DMOP.fixed_height`.

* (D-a): a renormalized solution exists.
* (D-b): every renormalized solution `v` satisfies `ν₀ ∫_Ω |DT_k v|^p ≤ k |μ|(Ω)` for every
  `k > 0`, for every weak gradient of `T_k v` on `Ω`; and the function `ṽ` of Lemma `lem:finite`
  is finite quasi everywhere in `Ω`. `ṽ` is not a project definition; it is any `U : ℝⁿ → [-∞,∞]`
  with `ṽ_k = T_k U` quasi everywhere in `Ω` for every `k > 0` and every quasi continuous
  representative `ṽ_k` of `T_k v` on `Ω` (the defining property), and the clause
  holds for every such `U`.
* (D-c): for every renormalized solution `v` there are level families `β_k^±`, `k > 0` real, chosen
  before the representatives and the tests, that obey `DMOP.LevelLaws` (not charging polar sets,
  carried by `{ṽ = ±k}`, narrow convergence to `μ_c^±`, and (DMOP-levels) for every bounded
  `w ∈ W^{1,p}_0(Ω)` and every quasi continuous representative of `w`) for every pair of
  truncation representatives `Dv`, `ṽ` (`DMOP.TruncationRep`). The heights are all real `k > 0`,
  as the map's note asks.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- Restriction of a signed measure respects equality of the sets almost everywhere
for its total variation. -/
private theorem signed_restrict_congr {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A =ᵐ[μ.totalVariation] B) :
    μ.restrict A = μ.restrict B := by
  let j := μ.toJordanDecomposition
  have hj : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  have hp : j.posPart.restrict A = j.posPart.restrict B :=
    Measure.restrict_congr_set (hAB.filter_mono (ae_mono (show j.posPart ≤ μ.totalVariation from
      Measure.le_add_right (le_refl j.posPart))))
  have hm : j.negPart.restrict A = j.negPart.restrict B :=
    Measure.restrict_congr_set (hAB.filter_mono (ae_mono (show j.negPart ≤ μ.totalVariation from
      Measure.le_add_left (le_refl j.negPart))))
  rw [hj, VectorMeasure.restrict_sub, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hA, VectorMeasure.restrict_toSignedMeasure hA,
    VectorMeasure.restrict_toSignedMeasure hB, VectorMeasure.restrict_toSignedMeasure hB,
    Measure.toSignedMeasure_congr hp, Measure.toSignedMeasure_congr hm]

/-- The level measures and identities are invariant under the allowed changes of representatives. -/
private theorem levelLaws_congr_representatives {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    {v : (Fin n → ℝ) → ℝ} {G₀ G : (Fin n → ℝ) → (Fin n → ℝ)} {U₀ U : (Fin n → ℝ) → EReal}
    {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hG : G₀ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G)
    (hU : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U₀ x = U x))
    (hUm : Measurable U)
    (hlaws : DMOP.LevelLaws hn Ω hΩb p hp a μd μp μm v G₀ U₀ βp βm) :
    DMOP.LevelLaws hn Ω hΩb p hp a μd μp μm v G U βp βm := by
  let S := Problem.dirichlet.carrier Ω
  have hS : MeasurableSet S := Ω.isOpen.measurableSet
  have hU₀m := hlaws.1
  have hU₁m : Measurable (fun x : S => U x) := hUm.comp measurable_subtype_coe
  have hae {m : Measure S}
      (hm : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) → m E = 0) :
      ∀ᵐ x : S ∂m, U₀ x = U x := by
    refine Capacity.ae_of_qe_of_diffuse hp S hS hm (isPolar_mono ?_ hU)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  have hnull {m : Measure S} (ha : ∀ᵐ x : S ∂m, U₀ x = U x) (t : EReal) :
      m {x : S | U x ≠ t} = m {x : S | U₀ x ≠ t} :=
    measure_congr (ha.mono fun _ hx => by simp only [Set.mem_ofPred_eq, hx])
  obtain ⟨-, hlevels, hlimp, hlimm, hid⟩ := hlaws
  refine ⟨hU₁m, ?_, hlimp, hlimm, ?_⟩
  · intro k hk
    obtain ⟨hdiffβ, hpβ, hmβ⟩ := hlevels k hk
    exact ⟨hdiffβ, (hnull (hae fun E hE hEp => (hdiffβ E hE hEp).1) _).trans hpβ,
      (hnull (hae fun E hE hEp => (hdiffβ E hE hEp).2) _).trans hmβ⟩
  · intro k hk w hw hwb wt hwt hwte
    have hr : μd.restrict {x : S | ((-k : ℝ) : EReal) < U₀ x ∧ U₀ x < (k : EReal)} =
        μd.restrict {x : S | ((-k : ℝ) : EReal) < U x ∧ U x < (k : EReal)} :=
      signed_restrict_congr μd
        ((measurableSet_lt measurable_const hU₀m).inter (measurableSet_lt hU₀m measurable_const))
        ((measurableSet_lt measurable_const hU₁m).inter (measurableSet_lt hU₁m measurable_const))
        ((hae hdiff).mono fun x hx => by
          change (((-k : ℝ) : EReal) < U₀ x ∧ U₀ x < (k : EReal)) =
            (((-k : ℝ) : EReal) < U x ∧ U x < (k : EReal))
          rw [hx])
    have hflux : {x | |v x| < k}.indicator (fun x => dot (a x (G₀ x)) (WithLp.ofLp (w.grad x)))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |v x| < k}.indicator (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) := by
      filter_upwards [hG] with x hx
      by_cases h : x ∈ {y | |v y| < k}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    obtain ⟨hi, hd, hip, him, heq⟩ := hid k hk w hw hwb wt hwt hwte
    rw [hr] at hd heq
    exact ⟨hi.congr hflux, hd, hip, him, (integral_congr_ae hflux).symm.trans heq⟩

/-- `thm:DMOP`: for `a₀` satisfying (DMOP-structure) and a finite signed
`μ` with capacitary decomposition `(μd, μp, μm)`, (D-a) a renormalized solution exists, (D-b)
every renormalized solution satisfies the energy bound and has a quasi everywhere finite
`ṽ`, and (D-c) it has level measures at every real height. -/
theorem thm_DMOP {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₀ Λ₀ : ℝ) (κ₀ : (Fin n → ℝ) → ℝ)
    (ha₀ : IsCaratheodory Ω a₀) (hν₀ : 0 < ν₀) (hν₀Λ₀ : ν₀ ≤ Λ₀)
    (hκ₀ : MemLp κ₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstruct : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ κ₀ x ∧
      (∀ z : Fin n → ℝ, ν₀ * len z ^ p ≤ dot (a₀ x z) z ∧
        len (a₀ x z) ≤ Λ₀ * (κ₀ x + len z ^ (p - 1))) ∧
      (∀ z₁ z₂ : Fin n → ℝ, z₁ ≠ z₂ → 0 < dot (a₀ x z₁ - a₀ x z₂) (z₁ - z₂)))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμ : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm) :
    -- (D-a)
    (∃ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v) ∧
    -- (D-b)
    (∀ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v →
      (∀ (k : ℝ) (hk : 0 < k) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev Ω p (by linarith) (fun x => trunc k hk (v x)) H →
        ν₀ * ∫ x in (Ω : Set (Fin n → ℝ)), len (H x) ^ p ≤
          k * μ.totalVariation.real Set.univ) ∧
      ∀ U : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k) (wt : (Fin n → ℝ) → ℝ),
          IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
          QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
            (fun x => wt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) →
        QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x ≠ ⊤ ∧ U x ≠ ⊥)) ∧
    -- (D-c)
    (∀ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v →
      ∃ βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        ∀ (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
          DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
            Ω hΩb p (by linarith) v G U →
          DMOP.LevelLaws (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
            Ω hΩb p (by linarith) a₀ μd μp μm v G U βp βm) := by
  have hfield : SatisfiesDMOPStructure Ω p hp hpn a₀ ν₀ Λ₀ κ₀ :=
    ⟨ha₀, hν₀, hν₀Λ₀, hκ₀, hstruct⟩
  refine ⟨thm_DMOP.exists Ω hΩb _hΩc hΩL p hp hpn a₀ ν₀ Λ₀ κ₀ hfield μ,
    thm_DMOP.energy Ω hΩb _hΩc hΩL p hp hpn a₀ ν₀ Λ₀ κ₀ hfield μ, ?_⟩
  intro v hv
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₁ : 1 < p := by linarith
  obtain ⟨G₀, U₀, μd', μp', μm', hμ', hrep₀, βp, βm, hlaws⟩ :=
    thm_DMOP.fixed_height Ω hΩb _hΩc hΩL p hp hpn a₀ μ v hv
  obtain ⟨d, -, huniq⟩ := DMOP.existsUnique_capSplit hn Ω hΩb p hp₁ μ
  have heq : (μd', μp', μm') = (μd, μp, μm) := (huniq _ hμ').trans (huniq _ hμ).symm
  rw [Prod.ext_iff, Prod.ext_iff] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have htr (k : ℝ) (hk : 0 < k) : ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) := by
    obtain ⟨w, hw, hwv, -, -⟩ := hrep₀.2.2.2.2 k hk
    exact ⟨w, hw, hwv⟩
  obtain ⟨G', U', -, huniqRep⟩ := DMOP.exists_truncationRep hn Ω hΩb p hp₁ v hrep₀.1 htr
  obtain ⟨hG₀, hU₀⟩ := huniqRep G₀ U₀ hrep₀
  refine ⟨βp, βm, fun G U hrep => ?_⟩
  obtain ⟨hG, hU⟩ := huniqRep G U hrep
  refine levelLaws_congr_representatives hn Ω hΩb p hp₁ hμ.2.1 (hG₀.symm.trans hG)
    ?_ hrep.2.2.1 hlaws
  refine isPolar_mono ?_ (isPolar_union hp₁ hU₀ hU)
  rintro x ⟨hx, hne⟩
  by_cases he : U' x = U₀ x
  · exact Or.inr ⟨hx, fun he' => hne (he.symm.trans he')⟩
  · exact Or.inl ⟨hx, he⟩

end PLaplace.Paper

end

/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution

public import LeanPool.SolaUnique.Paper.Existence.Lift.Step1
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step2
public import LeanPool.SolaUnique.Paper.Existence.Lift.LevelWeight
public import LeanPool.SolaUnique.Paper.Existence.Lift.WeightedLevelCompactness
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step8
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step3
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step4
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step5
public import LeanPool.SolaUnique.Paper.Existence.Lift.BoundaryFlux
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step6
public import LeanPool.SolaUnique.Paper.Existence.Lift.Step7
public import LeanPool.SolaUnique.Paper.Existence.Shifted
public import LeanPool.SolaUnique.Paper.Prelim.ThmDMOP.FixedHeight
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension

/-!
# Lifted solutions are absolute renormalized solutions (`prop:lift`)

In the Dirichlet setting of Subsection
`dirichletsec`: "Let `a` satisfy (growth), and let `g`, `ℒ`, `μ`, `u₀`, `a₀` be
as above. Let `v` be a renormalized solution of (eq:shifted) in the sense of Definition `def:DMOP`,
and `u := u₀ + v`. Then `u` is an absolute renormalized solution for `(a, μ, ℒ)` with trace `g`,
in the sense of Definition `defsol`, and `ũ = ũ₀ + ṽ` holds quasi everywhere in `Ω`. In
particular, by Lemma `lem:shifted`, for all data `(μ, g, ℒ)` there exists an absolute renormalized
solution for `(a, μ, ℒ)` with trace `g`."

* `a` is Carathéodory with (growth); `g ∈ T_g`, `ℒ ∈ W^{-1,p'}`, `μ` a finite
  signed measure on `Ω`.
* The "in particular" clause concerns only the data, so it is stated first, without `u₀`, `a₀`, `v`.
* `u₀` and `a₀` are arguments with the defining properties of `lift2`: trace `g`, the energy
  equation of (lift2), and the shift `IsEnergyLiftShift`.
* `ũ` is the function of (R2) for `u`: any real function whose truncations `T_k ũ` are the quasi
  continuous representatives on `Ω` of the classes of `T_k u`, for every `k > 0`. `ṽ` is the
  function of Lemma `lem:finite` for `v` (used in (D-b)), characterized in the same way by the
  truncations `T_k v`; `ũ₀` is a quasi continuous representative of `u₀` on `Ω`. Each is unique up
  to polar sets, and the identity is stated for every choice.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

open Filter Topology
open scoped BoundedContinuousFunction

namespace prop_lift

private theorem borel_rep {n : ℕ} (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (φ : SobolevSpace Ω p) :
    ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL φ f := by
  obtain ⟨E, _, -, hE⟩ := exists_reflection_extension Ω hΩb hΩL p
  obtain ⟨f, hfm, hf, -⟩ := Capacity.exists_preciseRep hn hp (E φ)
  have hfΩ := DMOP.DR1_qc_mono hf.1 (Set.subset_univ (Ω : Set (Fin n → ℝ)))
  have hfφ : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ.value :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hf.2) (hE φ).1
  refine ⟨f, hfm, hfΩ, hfφ, ?_⟩
  intro w F hw hF
  have hFφ : F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ.value :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hF.2) hw
  exact Capacity.qe_eq_of_ae_eq hp Ω hfΩ
    (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
    (hfφ.trans hFφ.symm)

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

variable {hn : 2 ≤ n} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {hp1 : 1 < p}
  {a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
  {V : (Fin n → ℝ) → EReal}
  {μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
  {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {u₀ : SobolevSpace Ω p} {u₀t ut : (Fin n → ℝ) → ℝ}


private theorem finite_rep
    {ν : ℝ} (hν : 0 < ν)
    (hco : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, ν * len z ^ p ≤ dot (a₀ x z) z)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hT : DMOP.TruncationRep hn Ω hΩb p hp1 v G V)
    (hLL : DMOP.LevelLaws hn Ω hΩb p hp1 a₀ μd μp μm v G V βp βm) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => V x ≠ ⊤ ∧ V x ≠ ⊥) := by
  have hd' := hd.2.1
  rw [SignedMeasure.totalVariation_eq_variation] at hd'
  have ht := DMOP.DR1_isPolar_infinite hp1 hν hT hLL hco hd' (s := ⊤) (.inl rfl)
  have hb := DMOP.DR1_isPolar_infinite hp1 hν hT hLL hco hd' (s := ⊥) (.inr rfl)
  refine isPolar_of_subset (isPolar_union hp1 ht hb) ?_
  rintro x ⟨hx, h⟩
  by_cases hxt : V x = ⊤
  · exact Or.inl ⟨hx, hxt⟩
  · exact Or.inr ⟨hx, by by_contra hb'; exact h ⟨hxt, hb'⟩⟩

private theorem toReal_rep (hT : DMOP.TruncationRep hn Ω hΩb p hp1 v G V)
    (hfin : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => V x ≠ ⊤ ∧ V x ≠ ⊥))
    (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x))) :
    IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (V x).toReal) := by
  have hq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => trunc k hk (V x).toReal) := by
    refine DMOP.DR1_qc_congr hp1 (DMOP.DR1_tau_qc hp1 hT k hk) (isPolar_of_subset hfin ?_)
    rintro x ⟨hx, he⟩
    refine ⟨hx, fun h => he ?_⟩
    exact (congrArg (fun t => (max ((-k : ℝ) : EReal) (min (k : EReal) t)).toReal)
      (EReal.coe_toReal h.1 h.2).symm).trans (DMOP.DR1_clamp_coe k hk (V x).toReal)
  have hv : (fun x => trunc k hk (V x).toReal) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      w.value := by
    filter_upwards [hT.2.2.2.1, hw] with x hx hy
    rw [hx, EReal.toReal_coe, hy]
  refine ⟨hq, hv, ?_⟩
  intro W F hW hF
  exact Capacity.qe_eq_of_ae_eq hp1 Ω hq (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
    (hv.trans (hW.symm.trans (hF.2.symm.filter_mono ae_restrict_le)))

private theorem strip_cover
    (hd : IsCapacitaryDecomposition p .dirichlet Ω hΩb μ μd μp μm)
    (hp1 : 1 < p)
    (hfin : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => V x ≠ ⊤ ∧ V x ≠ ⊥))
    {Ut : ℕ → (Fin n → ℝ) → ℝ}
    (hU : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ∀ j : ℕ, ∀ hj : 0 < j,
      Ut j x = u₀t x + trunc j (Nat.cast_pos.mpr hj) (V x).toReal))
    (hu : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ut x = u₀t x + (V x).toReal)) :
    ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, ∀ᶠ j : ℕ in atTop,
      (((-(j : ℝ) : ℝ) : EReal) < V x ∧ V x < ((j : ℝ) : EReal)) ∧ Ut j x = ut x := by
  have hd' := hd.2.1
  rw [SignedMeasure.totalVariation_eq_variation] at hd'
  filter_upwards [DMOP.DR1_ae_of_qe hp1 hd' hfin, DMOP.DR1_ae_of_qe hp1 hd' hU,
    DMOP.DR1_ae_of_qe hp1 hd' hu] with x hx h1 h2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop |(V x).toReal|), eventually_gt_atTop 0] with j hj hj'
  obtain ⟨hl, hr⟩ := abs_lt.mp hj
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (EReal.coe_lt_coe_iff.mpr hl).trans_eq (EReal.coe_toReal hx.1 hx.2)
  · exact (EReal.coe_toReal hx.1 hx.2).symm.trans_lt (EReal.coe_lt_coe_iff.mpr hr)
  · rw [h1 j hj', h2, trunc, min_eq_left hr.le, max_eq_right hl.le]

end prop_lift

open prop_lift

/-- `prop:lift`: every lifted solution `u = u₀ + v` is an absolute
renormalized solution with trace `g`, with `ũ = ũ₀ + ṽ` quasi everywhere in `Ω`; in particular an
absolute renormalized solution exists for all Dirichlet data. -/
theorem prop_lift {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha : IsCaratheodory Ω a)
    (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    -- In particular: existence for the data `(μ, g, ℒ)`
    (∃ u : (Fin n → ℝ) → ℝ, IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u) ∧
    -- Every lifted solution is an absolute renormalized solution, with `ũ = ũ₀ + ṽ` q.e.
    ∀ (u₀ : SobolevSpace Ω p), Submodule.Quotient.mk u₀ = g →
      (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ) →
    ∀ (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), IsEnergyLiftShift a u₀ a₀ →
    ∀ (v : (Fin n → ℝ) → ℝ), IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v →
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g
          (fun x => u₀.value x + v x) ∧
        ∀ (ut u₀t vt : (Fin n → ℝ) → ℝ),
          (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              (fun x => trunc k hk (u₀.value x + v x)) →
            IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
          IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t →
          (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
            IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w (fun x => trunc k hk (vt x))) →
          QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ut x = u₀t x + vt x) := by
  classical
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp1 : 1 < p := one_lt_two.trans hp
  obtain ⟨Λ₀, hsh⟩ := lem_shifted p hp Λ
  specialize hsh Ω hΩb _hΩc hΩL hpn ν hν hνΛ a _ha _hgrowth g ℒ μ
  have both : ∀ {P Q : Prop}, (Q → P) → Q → P ∧ Q := fun f h => ⟨f h, h⟩
  refine both ?_ ?_
  · intro hall
    obtain ⟨u₀, ⟨htr, h₀, a₀, hshift⟩, -⟩ := (exists_dirichletEnergyLiftShift Ω hΩb
      _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth g ℒ μ).2
    obtain ⟨v, hv⟩ := (hsh u₀ htr h₀ a₀ hshift).2.2.1
    exact ⟨_, (hall u₀ htr h₀ a₀ hshift v hv).1⟩
  intro u₀ htr₀ h₀ a₀ hshift v hv
  obtain ⟨hstruct, hzero, -, hshv⟩ := hsh u₀ htr₀ h₀ a₀ hshift
  obtain ⟨G, V, μd, μp, μm, hd, hT, βp, βm, hLL⟩ :=
    thm_DMOP.fixed_height Ω hΩb _hΩc hΩL p hp hpn a₀ μ v hv
  let S := fun j : ℕ => {x : ↥(Problem.dirichlet.carrier Ω) |
    ((-(j : ℝ) : ℝ) : EReal) < V x ∧ V x < ((j : ℝ) : EReal)}
  have hS : ∀ j, MeasurableSet (S j) := fun j =>
    (measurableSet_lt measurable_const hLL.1).inter (measurableSet_lt hLL.1 measurable_const)
  let α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω) := fun j : ℕ => μd.restrict (S j) +
    (βp j : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
    (βm j : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure
  have htv : ∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < k}.indicator G := by
    intro k hk
    obtain ⟨w, hw, he, hg, -⟩ := hT.2.2.2.2 k hk
    exact ⟨w, hw, he, hg⟩
  have hvt : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (v x) := by
    intro k hk
    obtain ⟨w, -, he, -⟩ := htv k hk
    exact ⟨w, he⟩
  choose! w hw using fun k hk => hvt k hk
  let U := fun j : ℕ => u₀ + w (j : ℝ)
  have hu : ∀ (j : ℕ) (hj : 0 < j), (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u₀.value x + trunc j (Nat.cast_pos.mpr hj) (v x) := by
    intro j hj
    change ⇑(u₀.value + (w j).value) =ᵐ[_] _
    filter_upwards [Lp.coeFn_add u₀.value (w j).value, hw _ (Nat.cast_pos.mpr hj)] with x hx hy
    rw [hx, Pi.add_apply, hy]
  obtain ⟨hU, ⟨hstrict, htight⟩, hs, -, hq⟩ :=
    hshv v hv G V μd μp μm hd hT βp βm hLL α (fun _ => rfl) U hu
  have hM : BddAbove (Set.range fun j => (α j).totalVariation.real Set.univ) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ.totalVariation Set.univ)).comp
      hstrict.2).bddAbove_range
  let u := fun x => u₀.value x + v x
  let D := fun x => WithLp.ofLp (u₀.grad x) + G x
  obtain ⟨⟨C, hC, hlim⟩, htraces, huMeas, hR1, ⟨ut, hut⟩, hgrad⟩ :=
    step1 hΩb _hΩc hΩL hp hpn ν Λ hν hνΛ a _ha _hgrowth ℒ u₀ h₀ g htr₀ v G
      htv α hM U hu hU (fun s hs' hs'' => (hs s hs' hs'').1)
  have htu : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x) := by
    intro k hk
    obtain ⟨z, he, -⟩ := (hlim k hk).2
    exact ⟨z, he⟩
  refine ⟨⟨⟨huMeas, D, ut, μd, μp, μm, hd, hR1, htu, hut, ?_⟩, htraces⟩, ?_⟩
  swap
  · intro f f₀ f' hf hf₀ hf'
    exact (step2 hp1 hΩb hΩL u₀ v htu hvt f f₀ f' hf hf₀ hf').2
  have hfin := finite_rep hν (hstruct.2.2.2.2.mono fun _ hx z => (hx.2.1 z).1) hd hT hLL
  obtain ⟨u₀t, hm₀, h₀t⟩ := borel_rep (by omega) Ω hΩb hΩL hp1 u₀
  choose Ut hmU hUt using fun j => borel_rep (by omega) Ω hΩb hΩL hp1 (U j)
  obtain ⟨hUeq, hueq⟩ := step2 hp1 hΩb hΩL u₀ v htu hvt ut u₀t (fun x => (V x).toReal)
    hut h₀t (toReal_rep hT hfin)
  specialize hUeq U Ut hu (fun j _ => hUt j)
  obtain ⟨-, -, hgood, hlp, hlm⟩ :=
    step3 hp hpn hstruct hzero hd hT hLL h₀t hm₀ Ut hUeq hueq
  let good := fun (σ : ℝ) (j : ℕ) => {x : ↥(Problem.dirichlet.carrier Ω) |
    V x = ((σ * j : ℝ) : EReal) ∧ |u₀t x| < (j : ℝ) / 2}
  have hgoodM (σ : ℝ) (j : ℕ) : MeasurableSet (good σ j) :=
    (hLL.1 (measurableSet_singleton _)).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hm₀.comp measurable_subtype_coe))
          measurable_const)
  have hgp (j : ℕ) (hj : 0 < j) : ∀ᵐ x ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω)),
      x ∈ good 1 j → (j : ℝ) / 2 < ut x ∧ (j : ℝ) / 2 < Ut j x := by
    filter_upwards [DMOP.DR1_ae_of_qe hp1
      (fun E hE hs => ((hLL.2.1 _ (Nat.cast_pos.mpr hj)).1 E hE hs).1)
      (hgood 1 (.inl rfl) j hj)] with x hx h
    obtain ⟨he, -, hl⟩ := hx h.1 h.2
    rw [one_mul] at hl
    exact ⟨hl, he.symm ▸ hl⟩
  have hgm (j : ℕ) (hj : 0 < j) : ∀ᵐ x ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω)),
      x ∈ good (-1) j → (j : ℝ) / 2 < -ut x ∧ (j : ℝ) / 2 < -Ut j x := by
    filter_upwards [DMOP.DR1_ae_of_qe hp1
      (fun E hE hs => ((hLL.2.1 _ (Nat.cast_pos.mpr hj)).1 E hE hs).2)
      (hgood (-1) (.inr rfl) j hj)] with x hx h
    obtain ⟨he, -, hl⟩ := hx h.1 h.2
    rw [neg_one_mul] at hl
    exact ⟨hl, he.symm ▸ hl⟩
  have hflux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => a x (D x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun q hq' hq'' => (hq q hq' hq'').2.1
  have hbound : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      ((fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ C * (1 + k) := by
    intro k hk
    obtain ⟨z, he, hz, -, hi⟩ := (hlim k hk).2
    exact ⟨z, he, hz, hi⟩
  have htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D := by
    intro k hk
    obtain ⟨z, he, hz, -⟩ := hbound k hk
    exact ⟨z, he, hz⟩
  have htail := step4 hp hpn _ha _hgrowth h₀ hshift hd hLL hfin (D := D) rfl hflux htr hut
    (good 1) (good (-1)) (hgoodM _) (hgoodM _) hlp hlm
    (fun j hj => (hgp j hj).mono fun _ hx h => (hx h).1)
    (fun j hj => (hgm j hj).mono fun _ hx h => (hx h).1)
  have hA : Integrable (fun x => a x (D x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := hflux 1 le_rfl (by rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]; linarith)
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
  obtain ⟨hR4, hσ5⟩ := step5 hΩb hp hpn _ha _hgrowth huMeas hA hC hbound hut htail
  refine ⟨hR4, ?_⟩
  have happ : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (|v x| < (j : ℝ) → (U j).value x = u x ∧ WithLp.ofLp ((U j).grad x) = D x) ∧
      (¬ |v x| < (j : ℝ) → WithLp.ofLp ((U j).grad x) = WithLp.ofLp (u₀.grad x)) := by
    intro j hj
    filter_upwards [hu j hj, hgrad j hj] with x hx hy
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
    · rw [hx, trunc, min_eq_left (abs_lt.mp h).2.le, max_eq_right (abs_lt.mp h).1.le]
    · rw [hy, ite_eq_left h]
    · rw [hy, ite_eq_right h, add_zero]
  have hM' : ∃ M : ENNReal, M < ⊤ ∧ ∀ j : ℕ, 0 < j → (α j).totalVariation Set.univ ≤ M := by
    obtain ⟨M, hM⟩ := hM
    refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun j _ => ?_⟩
    have h := ENNReal.ofReal_le_ofReal (hM (Set.mem_range_self j))
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  let Gℒ := fun x => a x (WithLp.ofLp (u₀.grad x))
  have hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
    have hgrow : ∀ᵐ x ∂m, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
      _hgrowth.mono fun _ hx z => (hx z z z).1
    have h := memLp_flux hp1 _ha.1 _ha.2 (memLp_const (μ := m) (1 : ℝ)) hgrow (Lp.memLp u₀.grad)
    exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' h
  have hGℒeq := fun φ => (h₀ φ).2.symm
  obtain ⟨C₀, hC₀, hlow⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  have hR5 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ) :
      let B := fun N : ℝ => {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator
        (fun y => dot (a y (D y)) (D y))
      let f := fun x => if hx : x ∈ Problem.dirichlet.carrier Ω then φ ⟨x, hx⟩ else 0
      (∀ N : ℝ, 0 < N → Integrable (fun x => B N x * f x)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      Tendsto (fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), B N x * f x) atTop
        (𝓝 (∫ x, φ x ∂((if σ = 1 then μp else μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
            : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    obtain ⟨hB, -, ⟨R, hR, -, -, -, ht⟩, hcc, hLip, hW⟩ := hσ5 σ hσ
    obtain ⟨R₀, hr, ht₀⟩ := hW u₀
    choose W hW' using fun j => hW (U j)
    obtain ⟨d, hd', hs'⟩ := step6 hΩb _hΩc hΩL hp hpn ν Λ hν hνΛ a _ha _hgrowth ℒ
      Gℒ hGℒ hGℒeq g α hM' htight U hU u₀ σ hσ R₀
      (fun t h => (hr t h).1) (fun t h => (hr t h).2.1) ht₀
    have h7 := step7 hΩb _hΩc hΩL hp hpn ν Λ hν hνΛ a _ha _hgrowth ℒ Gℒ hGℒ hGℒeq
      g μd μp μm βp βm hLL.2.2.1 hLL.2.2.2.1 α S hS (fun _ => rfl) Ut ut
      (fun j _ => ⟨((hmU j).comp measurable_subtype_coe).aemeasurable,
        ((hmU j).comp measurable_subtype_coe).aemeasurable,
        ((hmU j).comp measurable_subtype_coe).aemeasurable⟩)
      (strip_cover hd hp1 hfin hUeq hueq)
      (good 1) (good (-1)) (hgoodM _) (hgoodM _) hlp hlm
      (fun j hj => (hgp j hj).mono fun _ hx h => (hx h).2)
      (fun j hj => (hgm j hj).mono fun _ hx h => (hx h).2)
      u₀ v U happ hU htr₀ (fun j _ => hUt j) σ hσ hLip R hR ht W (fun j => (hW' j).1)
      R₀ (fun t h => (hr t h).1) (fun t h => (hr t h).2.1) d hd' hs' hB
    have h8 := step8 Ω hΩb p (ν / 2) C₀ (by positivity) (zero_le_one.trans hC₀) a
      (hlow hpn Ω a _ha _hgrowth) (fun x => σ * u x) D (if σ = 1 then μp else μm)
      hB hcc h7.2.2.2
    exact (h8.2.2.2 φ).2
  constructor
  · intro φ
    simpa only [one_mul, ite_true] using hR5 1 (.inl rfl) φ
  · intro φ
    simpa only [neg_one_mul, ite_eq_right (show (-1 : ℝ) ≠ 1 by norm_num)] using hR5 (-1) (.inr
        rfl) φ

end PLaplace.Paper

end

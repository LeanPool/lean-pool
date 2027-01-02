/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.Predictable

/-!
# The inverse of an adapted map is adapted, when the map has an independent future

Let `U : Ω → Ω` be adapted to a filtration and have an almost sure two-sided inverse `V`.
Assume both maps are nonsingular under `P`, and the past and future σ-fields together
generate the full σ-field up to null sets. Then `V` is adapted up to null sets if the
future of `U` after `t` is independent of `𝓕_t` under a probability `Q` equivalent to `P`.
An equivalent law supplied by Girsanov's theorem can provide this independence.

Measurability up to null sets is Mathlib's `eventuallyMeasurableSpace m (ae P)`: the sets that are
`P`-almost everywhere equal to a set of `m`.

## Main results

* `measurableSet_eventually_of_indep`: let `S` belong to `m ⊔ m'` up to null sets, with `m'`
  independent of `m ⊔ σ(S)`. Then `S` belongs to `m` up to null sets.
* `measurable_eventually_of_ae_inverse`: let `V` be an almost sure two-sided inverse of `U`, let
  `m ⊔ m'` be everything up to null sets, `U⁻¹ m ⊆ m` up to null sets, and let `U⁻¹ m'` be
  independent of `m` under a probability equivalent to `P`. Then `V⁻¹ m ⊆ m` up to null sets.
* `exists_predictable_comp_ae_eq`: if `V⁻¹ 𝓕_t ⊆ 𝓕_t` up to null sets for every `t`, then for
  every predictable `X` the process `(s, ω) ↦ X (s, V ω)` has a predictable version `Z`, with
  `Z (·, ω) = X (·, V ω)` on all times outside one null set. The filtration is not completed.

## References

* A. S. Üstünel, *Entropy, invertibility and variational calculus of adapted shifts on Wiener
  space*, J. Funct. Anal. 257 (2009), 3655–3689, doi:10.1016/j.jfa.2009.03.015, Proposition 1 (the
  inverse of an adapted shift on Wiener space is adapted). The statements here are measure-theoretic
  and have no Wiener space in them.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω}

/-! ### Dropping an independent σ-algebra -/

/-- Let `S` belong to `m ⊔ m'` up to null sets, and let `m'` be independent of `m ⊔ σ(S)`, in the
form `R(S ∩ a ∩ b) = R(S ∩ a) R(b)`, `R(a ∩ b) = R(a) R(b)` for `a ∈ m`, `b ∈ m'`. Then `S` belongs
to `m` up to null sets: the conditional expectation `g` of `1_S` given `m` has the integrals of
`1_S` on the π-system of the sets `a ∩ b`, hence on `m ⊔ m'`, so `g = 1_S` almost everywhere. -/
theorem measurableSet_eventually_of_indep {R : Measure Ω} [IsProbabilityMeasure R]
    (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) {S : Set Ω} (hS : MeasurableSet S)
    (hSm : MeasurableSet[eventuallyMeasurableSpace (m ⊔ m') (ae R)] S) (hind : Indep m m' R)
    (hindS : ∀ a b, MeasurableSet[m] a → MeasurableSet[m'] b →
      R (S ∩ (a ∩ b)) = R (S ∩ a) * R b) :
    MeasurableSet[eventuallyMeasurableSpace m (ae R)] S := by
  classical
  set f : Ω → ℝ := S.indicator fun _ => (1 : ℝ) with hf
  have hfi : Integrable f R := (integrable_const (1 : ℝ)).indicator hS
  set g : Ω → ℝ := R[f | m] with hg
  have hgm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hgi : Integrable g R := integrable_condExp
  have hsup : m ⊔ m' ≤ mΩ := sup_le hm hm'
  have hfint : ∀ A, MeasurableSet A → ∫ ω in A, f ω ∂R = R.real (S ∩ A) := fun A hA => by
    rw [hf, integral_indicator hS, Measure.restrict_restrict hS]
    simp
  -- the integrals agree on the π-system
  have hbase : ∀ a b, MeasurableSet[m] a → MeasurableSet[m'] b →
      ∫ ω in a ∩ b, g ω ∂R = ∫ ω in a ∩ b, f ω ∂R := fun a b ha hb => by
    have hind' : Indep (MeasurableSpace.comap (a.indicator g) inferInstance)
        (MeasurableSpace.comap (b.indicator fun _ => (1 : ℝ)) inferInstance) R :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right hind
        ((measurable_const.indicator hb).comap_le)) ((hgm.measurable.indicator ha).comap_le)
    have hmul : ∫ ω, a.indicator g ω * b.indicator (fun _ => (1 : ℝ)) ω ∂R =
        (∫ ω, a.indicator g ω ∂R) * ∫ ω, b.indicator (fun _ => (1 : ℝ)) ω ∂R :=
      IndepFun.integral_fun_mul_eq_mul_integral ((IndepFun_iff_Indep _ _ _).2 hind')
        ((hgi.indicator (hm _ ha)).aestronglyMeasurable)
        ((measurable_const.indicator (hm' _ hb)).aestronglyMeasurable)
    have he : (fun ω => a.indicator g ω * b.indicator (fun _ => (1 : ℝ)) ω) =
        (a ∩ b).indicator g := by
      funext ω
      by_cases h1 : ω ∈ a <;> by_cases h2 : ω ∈ b <;> simp [h1, h2]
    rw [he, integral_indicator ((hm _ ha).inter (hm' _ hb)), integral_indicator (hm _ ha),
      integral_indicator (hm' _ hb), hg, setIntegral_condExp hm hfi ha, hfint a (hm _ ha)] at hmul
    rw [hmul, hfint _ ((hm _ ha).inter (hm' _ hb)), measureReal_def, measureReal_def,
      hindS a b ha hb, ENNReal.toReal_mul]
    simp [measureReal_def]
  -- hence on `m ⊔ m'`
  have hall : ∀ A, MeasurableSet[m ⊔ m'] A → ∫ ω in A, g ω ∂R = ∫ ω in A, f ω ∂R := by
    have hgen : m ⊔ m' = MeasurableSpace.generateFrom
        {A | ∃ a b, MeasurableSet[m] a ∧ MeasurableSet[m'] b ∧ A = a ∩ b} := by
      refine le_antisymm (sup_le (fun a ha => ?_) fun b hb => ?_)
        (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨a, univ, ha, .univ, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, b, .univ, hb, by simp⟩
      · rintro _ ⟨a, b, ha, hb, rfl⟩
        exact MeasurableSet.inter (le_sup_left (a := m) (b := m') _ ha)
          (le_sup_right (a := m) (b := m') _ hb)
    have hpi : IsPiSystem {A | ∃ a b, MeasurableSet[m] a ∧ MeasurableSet[m'] b ∧ A = a ∩ b} := by
      rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ -
      exact ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', inter_inter_inter_comm _ _ _ _⟩
    have huniv : ∫ ω, g ω ∂R = ∫ ω, f ω ∂R := integral_condExp hm
    intro A hA
    induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic A hA =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hA
      exact hbase a b ha hb
    | compl A hA ih =>
      rw [setIntegral_compl (hsup _ hA) hgi, setIntegral_compl (hsup _ hA) hfi, ih, huniv]
    | iUnion A hd hA ih =>
      rw [integral_iUnion (fun i => hsup _ (hA i)) hd hgi.integrableOn,
        integral_iUnion (fun i => hsup _ (hA i)) hd hfi.integrableOn]
      exact tsum_congr ih
  obtain ⟨S', hS', hSS'⟩ := hSm
  have hfm : AEStronglyMeasurable[m ⊔ m'] f R :=
    ⟨S'.indicator fun _ => (1 : ℝ), stronglyMeasurable_const.indicator hS',
      indicator_ae_eq_of_ae_eq_set hSS'⟩
  have hgf : g =ᵐ[R] f :=
    (ae_eq_condExp_of_forall_setIntegral_eq hsup hfi (fun _ _ _ => hgi.integrableOn)
      (fun A hA _ => hall A hA)
      (hgm.mono (le_sup_left (a := m) (b := m'))).aestronglyMeasurable).trans
      (condExp_of_aestronglyMeasurable' hsup hfm hfi)
  refine ⟨{ω | 1 ≤ g ω}, hgm.measurable measurableSet_Ici, ?_⟩
  refine Filter.eventuallyEqSet_iff.2 (hgf.mono fun ω hω => ?_)
  change ω ∈ S ↔ 1 ≤ g ω
  rw [hω, hf]
  by_cases h : ω ∈ S <;> simp [h]

/-! ### The inverse is adapted -/

/-- **The inverse of an adapted map with an independent future is adapted, up to null sets.** Let
`V` be an almost sure two-sided inverse of `U`, both nonsingular for `P`, and let `m`, `m'` be
σ-algebras (the past and the future of the space) that generate everything up to null sets. If
`U⁻¹ m ⊆ m` up to null sets and the future `U⁻¹ m'` of `U` is independent of `m` under a
probability `Q` equivalent to `P`, then `V⁻¹ m ⊆ m` up to null sets. -/
theorem measurable_eventually_of_ae_inverse {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) {U V : Ω → Ω} (hU : Measurable U) (hV : Measurable V)
    (hUP : P.map U ≪ P) (hVP : P.map V ≪ P) (hUV : ∀ᵐ ω ∂P, U (V ω) = ω)
    (hVU : ∀ᵐ ω ∂P, V (U ω) = ω) (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    (hgen : mΩ ≤ eventuallyMeasurableSpace (m ⊔ m') (ae P))
    (hUm : Measurable[eventuallyMeasurableSpace m (ae P), m] U)
    (hind : Indep m (m'.comap U) Q) :
    Measurable[eventuallyMeasurableSpace m (ae P), m] V := by
  intro S hS
  set R := Q.map U with hR
  have : IsProbabilityMeasure R := inferInstance
  have hRP : R ≪ P := (hQP.map hU).trans hUP
  have hPR : P ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
    rw [hR, Measure.map_apply hU hA] at h
    have h1 : P (U ⁻¹' A) = 0 := hPQ h
    have h2 : P (V ⁻¹' (U ⁻¹' A)) = 0 := by
      rw [← Measure.map_apply hV (hU hA)]
      exact hVP h1
    rw [← h2]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (hUV.mono fun ω hω => ?_))
    simp [mem_preimage, hω]
  have hSm : MeasurableSet S := hm _ hS
  have hVU' : ∀ᵐ ω ∂Q, V (U ω) = ω := hQP.ae_le hVU
  -- the past of `U` lies in `m` up to null sets
  have hpast : ∀ a b, MeasurableSet[m] a → MeasurableSet[m'] b → ∀ T, MeasurableSet[m] T →
      Q (T ∩ (U ⁻¹' a ∩ U ⁻¹' b)) = Q (T ∩ U ⁻¹' a) * Q (U ⁻¹' b) := fun a b ha hb T hT => by
    obtain ⟨c, hc, hac⟩ := hUm ha
    have hac' : U ⁻¹' a =ᵐ[Q] c := hQP.ae_le hac
    have h := (Indep_iff _ _ _).1 hind (T ∩ c) (U ⁻¹' b) (hT.inter hc) ⟨b, hb, rfl⟩
    have e1 : (T ∩ (U ⁻¹' a ∩ U ⁻¹' b) : Set Ω) =ᵐ[Q] (T ∩ c) ∩ U ⁻¹' b := by
      rw [← inter_assoc]
      exact .inter (.inter .rfl hac') .rfl
    rw [measure_congr e1, h, measure_congr (.inter .rfl hac' : (T ∩ U ⁻¹' a : Set Ω) =ᵐ[Q] T ∩ c)]
  have hind' : Indep m m' R := (Indep_iff _ _ _).2 fun a b ha hb => by
    have h := hpast a b ha hb univ .univ
    rw [univ_inter, univ_inter] at h
    rw [hR, Measure.map_apply hU ((hm _ ha).inter (hm' _ hb)), Measure.map_apply hU (hm _ ha),
      Measure.map_apply hU (hm' _ hb), preimage_inter, h]
  have hSU : (U ⁻¹' (V ⁻¹' S) : Set Ω) =ᵐ[Q] S :=
    Filter.eventuallyEqSet_iff.2 (hVU'.mono fun ω hω => by simp [mem_preimage, hω])
  have hindS : ∀ a b, MeasurableSet[m] a → MeasurableSet[m'] b →
      R (V ⁻¹' S ∩ (a ∩ b)) = R (V ⁻¹' S ∩ a) * R b := fun a b ha hb => by
    rw [hR, Measure.map_apply hU ((hV hSm).inter ((hm _ ha).inter (hm' _ hb))),
      Measure.map_apply hU ((hV hSm).inter (hm _ ha)), Measure.map_apply hU (hm' _ hb),
      preimage_inter, preimage_inter, preimage_inter, measure_congr (hSU.inter .rfl),
      measure_congr (hSU.inter .rfl), hpast a b ha hb S hS]
  obtain ⟨S', hS', hSS'⟩ := hgen _ (hV hSm)
  obtain ⟨c, hc, hSc⟩ := measurableSet_eventually_of_indep hm hm' (hV hSm)
    ⟨S', hS', hRP.ae_le hSS'⟩ hind' hindS
  exact ⟨c, hc, hPR.ae_le hSc⟩

/-! ### Predictable versions -/

/-- A real function whose preimages lie in `m` up to a σ-filter `l` is `l`-eventually equal to an
`m`-measurable function. -/
theorem exists_measurable_eventuallyEq_of_eventuallyMeasurable {α : Type*} {m : MeasurableSpace α}
    {l : Filter α} [CountableInterFilter l] {f : α → ℝ} (hf : EventuallyMeasurable m l f) :
    ∃ g : α → ℝ, Measurable g ∧ g =ᶠ[l] f := by
  classical
  obtain ⟨e, he, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  have hemb : MeasurableEmbedding e := he.measurableEmbedding hinj
  obtain ⟨r, hr, hre⟩ := hemb.exists_measurable_extend measurable_id fun _ => ⟨(0 : ℝ)⟩
  have h : ∀ n, ∃ A, MeasurableSet A ∧ {a | e (f a) n = true} =ᶠ[l] A := fun n =>
    hf (((measurable_pi_apply n).comp he) (measurableSet_singleton true))
  choose A hA hfA using h
  refine ⟨fun a => r fun n => if a ∈ A n then true else false, hr.comp (measurable_pi_iff.2 fun n =>
    Measurable.ite (hA n) measurable_const measurable_const), ?_⟩
  filter_upwards [eventually_countable_forall.2 fun n => Filter.eventuallyEqSet_iff.1 (hfA n)]
    with a ha
  have : (fun n => if a ∈ A n then true else false) = e (f a) := by
    funext n
    have h := ha n
    rw [mem_ofPred_eq] at h
    by_cases hn : a ∈ A n
    · simp [hn, h.2 hn]
    · simp [hn, Bool.eq_false_iff.2 fun h' => hn (h.1 h')]
  rw [this]
  exact congrFun hre (f a)

/-- **A predictable process read along an adapted map has a predictable version.** If
`V⁻¹ 𝓕_t ⊆ 𝓕_t` up to null sets for every `t`, and `X` is predictable, there is a predictable `Z`
with `Z (s, ω) = X (s, V ω)` for all `s`, outside one null set of `ω`. The filtration need not be
complete. -/
theorem exists_predictable_comp_ae_eq {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {V : Ω → Ω}
    (hV : ∀ t, Measurable[eventuallyMeasurableSpace (ℱ t) (ae P), ℱ t] V) {X : ℝ≥0 × Ω → ℝ}
    (hX : Measurable[ℱ.predictable] X) :
    ∃ Z : ℝ≥0 × Ω → ℝ, Measurable[ℱ.predictable] Z ∧
      ∀ᵐ ω ∂P, ∀ s, Z (s, ω) = X (s, V ω) := by
  set l : Filter (ℝ≥0 × Ω) := (ae P).comap Prod.snd with hl
  have hlift : ∀ {A B : Set Ω}, A =ᵐ[P] B → ∀ I : Set ℝ≥0, (I ×ˢ A : Set (ℝ≥0 × Ω)) =ᶠ[l] I ×ˢ B :=
    fun {A B} h I => by
      refine Filter.eventuallyEqSet_iff.2 (Filter.eventually_comap.2 ?_)
      filter_upwards [Filter.eventuallyEqSet_iff.1 h] with ω hω p hp
      subst hp
      simp [hω]
  have hpair : Measurable[eventuallyMeasurableSpace ℱ.predictable l, ℱ.predictable]
      fun p : ℝ≥0 × Ω => (p.1, V p.2) := by
    refine @measurable_generateFrom _ _ (eventuallyMeasurableSpace ℱ.predictable l) _ _
      fun S hS => ?_
    rcases hS with ⟨B, hB, rfl⟩ | ⟨i, B, hB, rfl⟩
    · obtain ⟨B', hB', hBB'⟩ := hV ⊥ hB
      exact ⟨_, measurableSet_predictable_singleton_bot_prod hB', hlift hBB' _⟩
    · obtain ⟨B', hB', hBB'⟩ := hV i hB
      exact ⟨_, measurableSet_predictable_Ioi_prod hB', hlift hBB' _⟩
  obtain ⟨Z, hZ, hZX⟩ := exists_measurable_eventuallyEq_of_eventuallyMeasurable
    (m := ℱ.predictable) (l := l) (f := fun p : ℝ≥0 × Ω => X (p.1, V p.2)) (hX.comp hpair)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [Filter.eventually_comap.1 hZX] with ω hω s
  exact hω (s, ω) rfl

end MeasureTheory

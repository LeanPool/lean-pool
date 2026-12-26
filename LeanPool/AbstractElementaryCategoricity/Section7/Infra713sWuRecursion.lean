/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuPacked
public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the recursion of the common objects `N_i` along `j ≤ δ` and the final common ambient
- excerpt: aec.tex 3056-3058 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into
  N_i, agreeing on A and identifying all marks already processed. At a successor, ... Retain the
  old common object throughout. At limits, coherent unions give the required arrows. The final
  common ambient identifies every mark."
- note: piece of `infra_713s_wu_short` and `infra_713s_wu_long`; general-scheme port of
  `infra_712u_good2` (which subsumes `infra_712u_good`): the `ChainEngine` recursion with the
  successor operator `infra_713s_wu_succ_R` (kept state `infra_713s_wu_trivial_R` at trivial
  indices) and the limit operator `infra_713s_wu_stable_R` / `infra_713s_wu_cof_R`. Any length
  of chain: a list of total size `< µ` has at most `µ` nontrivial indices
  (`infra_713s_wu_nontriv_card`). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
  (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
  (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))
  (Hs : infra713sWuSuccHyp W μ hμ) (hap : General.AmalgamationAt W hμ)
  (hW : IsWorkingPackage W) (hsz : #(Σ i, L.indexAt i) < μ)
  (hone : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _))

omit [LinearOrder L'.δ] in
theorem infra_713s_wu_succ_unique {β k₁ k₂ : WithTop L.δ} (h₁ : β ⋖ k₁) (h₂ : β ⋖ k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd hlt (h₂.2 h₁.lt)
  · exact heq
  · exact absurd hgt (h₁.2 h₂.lt)

open Classical in
/-- Successor operator: keep the state at trivial indices, else the free-lift step. -/
def infra713sWuSop (β : WithTop L.δ) (s : infra713sWuState W μ hμ) :
    infra713sWuState W μ hμ × (infra713sWuU W μ hμ → infra713sWuU W μ hμ) :=
  if H : infra713sWuTriv C C' e β ∧ ∃ k, β ⋖ k ∧ infra713sWuOK C C' e ei β s then
    Classical.choose (infra_713s_wu_trivial_R C C' e ei β H.2.choose H.2.choose_spec.1 s
      H.2.choose_spec.2 H.1)
  else if H : ∃ k, β ⋖ k ∧ infra713sWuOK C C' e ei β s then
    Classical.choose (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β H.choose
      H.choose_spec.1 s H.choose_spec.2)
  else (s, id)

theorem infra_713s_wu_sop_spec {β k : WithTop L.δ} (hβ : β ⋖ k) (s : infra713sWuState W μ hμ)
    (hs : infra713sWuOK C C' e ei β s) :
    infra713sWuSuccSpec C C' e ei β k s (infra713sWuSop C C' e ei Hs hap hW hsz hone β s) ∧
      (infra713sWuTriv C C' e β →
        (infra713sWuSop C C' e ei Hs hap hW hsz hone β s).1.1 = s.1 ∧
        (infra713sWuSop C C' e ei Hs hap hW hsz hone β s).2 = id) := by
  classical
  by_cases hT : infra713sWuTriv C C' e β
  · have H : infra713sWuTriv C C' e β ∧ ∃ k, β ⋖ k ∧ infra713sWuOK C C' e ei β s :=
      ⟨hT, k, hβ, hs⟩
    have hck : H.2.choose = k := infra_713s_wu_succ_unique H.2.choose_spec.1 hβ
    have hdef : infra713sWuSop C C' e ei Hs hap hW hsz hone β s = Classical.choose
        (infra_713s_wu_trivial_R C C' e ei β H.2.choose H.2.choose_spec.1 s H.2.choose_spec.2
          H.1) :=
      dite_eq_left H
    have spec := Classical.choose_spec (infra_713s_wu_trivial_R C C' e ei β H.2.choose
      H.2.choose_spec.1 s H.2.choose_spec.2 H.1)
    rw [← hdef, hck] at spec
    exact ⟨spec.1, fun _ => spec.2⟩
  · have Hc : ∃ k', β ⋖ k' ∧ infra713sWuOK C C' e ei β s := ⟨k, hβ, hs⟩
    have hck : Hc.choose = k := infra_713s_wu_succ_unique Hc.choose_spec.1 hβ
    have hdef : infra713sWuSop C C' e ei Hs hap hW hsz hone β s =
        Classical.choose (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β Hc.choose
          Hc.choose_spec.1 s Hc.choose_spec.2) := by
      unfold infra713sWuSop
      rw [dite_eq_right (fun H => hT H.1), dite_eq_left Hc]
    have spec := Classical.choose_spec (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β
      Hc.choose Hc.choose_spec.1 s Hc.choose_spec.2)
    rw [← hdef, hck] at spec
    exact ⟨spec, fun h => absurd h hT⟩

open Classical in
/-- Limit operator: keep the state at stable limits, else a small cofinal union. -/
def infra713sWuLop (k : WithTop L.δ) (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ) :
    infra713sWuState W μ hμ × (Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ) :=
  if H : infra713sWuLimHyp C C' e ei k cf mf then
    if HS : ∃ b, infra713sWuStableAt C C' e k cf mf b then
      Classical.choose (infra_713s_wu_stable_R C C' e ei k cf mf H HS.choose HS.choose_spec)
    else if HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d then
      Classical.choose (infra_713s_wu_cof_R C C' e ei hW k cf mf H HC)
    else ((A, id, id), fun _ => id)
  else ((A, id, id), fun _ => id)

theorem infra_713s_wu_base_all (H : ∃ k : WithTop L.δ, IsMin k) :
    ∃ s, ∀ k, IsMin k → infra713sWuOK C C' e ei k s := by
  obtain ⟨k0, hk0⟩ := H
  obtain ⟨s, hs⟩ := infra_713s_wu_base_R C C' e ei k0 hk0
  refine ⟨s, fun k hk => ?_⟩
  obtain rfl : k0 = k := le_antisymm ((le_total k0 k).elim id fun h => hk0 h)
    ((le_total k k0).elim id fun h => hk h)
  exact hs

open Classical in
/-- Base state. -/
def infra713sWuS0 : infra713sWuState W μ hμ :=
  if H : ∃ k : WithTop L.δ, IsMin k then Classical.choose (infra_713s_wu_base_all C C' e ei H)
  else (A, id, id)

variable [WellFoundedLT L.δ]

/-- The recursion's stage. -/
def infra713sWuO (k : WithTop L.δ) : infra713sWuState W μ hμ :=
  infra78EngineObj (infra713sWuS0 C C' e ei) id (fun f g => g ∘ f)
    (infra713sWuSop C C' e ei Hs hap hW hsz hone) (infra713sWuLop C C' e ei hW) k

/-- The recursion's transitions. -/
def infra713sWuMp (i k : WithTop L.δ) : infra713sWuU W μ hμ → infra713sWuU W μ hμ :=
  infra78EngineMap (infra713sWuS0 C C' e ei) id (fun f g => g ∘ f)
    (infra713sWuSop C C' e ei Hs hap hW hsz hone) (infra713sWuLop C C' e ei hW) i k

theorem infra_713s_wuMp_self (k : WithTop L.δ) :
    infra713sWuMp C C' e ei Hs hap hW hsz hone k k = id := by
  unfold infra713sWuMp
  by_cases hs : ∃ β, β ⋖ k
  · obtain ⟨β, hβ⟩ := hs
    rw [(infra_78_engine_succ_eq _ _ _ _ _ hβ).2 k, ite_eq_right (lt_irrefl k)]
  by_cases hk : IsMin k
  · rw [(infra_78_engine_min_eq _ _ _ _ _ hk).2 k]
  · rw [(infra_78_engine_lim_eq _ _ _ _ _ hk hs).2 k, dite_eq_right (lt_irrefl k)]

/-- Validity of the recursion up to stage `k`, with constancy along trivial stretches. -/
def infra713sWuGood (k : WithTop L.δ) : Prop :=
  infra713sWuOK C C' e ei k (infra713sWuO C C' e ei Hs hap hW hsz hone k) ∧
  (∀ i (h : i ≤ k),
    Infra713sWuIsArr (infra713sWuO C C' e ei Hs hap hW hsz hone i).1
      (infra713sWuO C C' e ei Hs hap hW hsz hone k).1
      (infra713sWuMp C C' e ei Hs hap hW hsz hone i k) ∧
    (∀ o, infra713sWuMp C C' e ei Hs hap hW hsz hone i k
        ((infra713sWuO C C' e ei Hs hap hW hsz hone i).2.1 ⟨C.stage i, o⟩) =
      (infra713sWuO C C' e ei Hs hap hW hsz hone k).2.1 ⟨C.stage k, (C.step h).mapOcc o⟩) ∧
    (∀ o, infra713sWuMp C C' e ei Hs hap hW hsz hone i k
        ((infra713sWuO C C' e ei Hs hap hW hsz hone i).2.2 ⟨C'.stage (e.withTopCongr i), o⟩) =
      (infra713sWuO C C' e ei Hs hap hW hsz hone k).2.2
        ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩)) ∧
  (∀ i j, i ≤ j → j ≤ k → ∀ o,
    infra713sWuMp C C' e ei Hs hap hW hsz hone i k
        ⟨(infra713sWuO C C' e ei Hs hap hW hsz hone i).1, o⟩ =
      infra713sWuMp C C' e ei Hs hap hW hsz hone j k
        (infra713sWuMp C C' e ei Hs hap hW hsz hone i j
          ⟨(infra713sWuO C C' e ei Hs hap hW hsz hone i).1, o⟩)) ∧
  (∀ b (hbk : b ≤ k), (∀ β, b ≤ β → β < k → infra713sWuTriv C C' e β) →
    (infra713sWuO C C' e ei Hs hap hW hsz hone k).1 =
        (infra713sWuO C C' e ei Hs hap hW hsz hone b).1 ∧
    (∀ w : infra713sWuU W μ hμ, w.1 = (infra713sWuO C C' e ei Hs hap hW hsz hone b).1 →
      infra713sWuMp C C' e ei Hs hap hW hsz hone b k w = w) ∧
    (∀ v, Function.Surjective ((C.step hbk).onVertex v)) ∧
    (∀ v, Function.Surjective ((C'.step (e.withTopCongr.monotone hbk)).onVertex v)))

/-- **The recursion is valid at every stage.** -/
theorem infra_713s_wu_good (k : WithTop L.δ) :
    infra713sWuGood C C' e ei Hs hap hW hsz hone k := by
  classical
  induction k using WellFoundedLT.induction with
  | _ k IH =>
  unfold infra713sWuGood
  set O := infra713sWuO C C' e ei Hs hap hW hsz hone with hOdef
  set Mp := infra713sWuMp C C' e ei Hs hap hW hsz hone with hMpdef
  have hself : ∀ j, Mp j j = id := infra_713s_wuMp_self C C' e ei Hs hap hW hsz hone
  have hselfo : ∀ j w, Mp j j w = w := fun j w => by rw [hself]; rfl
  -- the identity clauses at `i = k`
  have hdiag : ∀ (h : k ≤ k), Infra713sWuIsArr (O k).1 (O k).1 (Mp k k) ∧
      (∀ o, Mp k k ((O k).2.1 ⟨C.stage k, o⟩) = (O k).2.1 ⟨C.stage k, (C.step h).mapOcc o⟩) ∧
      (∀ o, Mp k k ((O k).2.2 ⟨C'.stage (e.withTopCongr k), o⟩) = (O k).2.2
        ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩) := by
    intro h
    rw [hself]
    refine ⟨Infra713sWuIsArr.id _, fun o => ?_, fun o => ?_⟩
    · rw [infra_713s_wu_step_self]; rfl
    · rw [infra_713s_wu_step_self]; rfl
  have hstabk : ∀ (hbk : k ≤ k), (O k).1 = (O k).1 ∧
      (∀ w : infra713sWuU W μ hμ, w.1 = (O k).1 → Mp k k w = w) ∧
      (∀ v, Function.Surjective ((C.step hbk).onVertex v)) ∧
      (∀ v, Function.Surjective ((C'.step (e.withTopCongr.monotone hbk)).onVertex v)) := by
    intro hbk
    refine ⟨rfl, fun w _ => hselfo k w, fun v x => ⟨x, ?_⟩, fun v x => ⟨x, ?_⟩⟩
    · rw [infra_713s_wu_step_refl C k hbk]; rfl
    · rw [infra_713s_wu_step_refl C' _ (e.withTopCongr.monotone hbk)]; rfl
  by_cases hs : ∃ β, β ⋖ k
  · obtain ⟨β, hβ⟩ := hs
    have IHβ := IH β hβ.lt
    obtain ⟨spec, hTr⟩ := infra_713s_wu_sop_spec C C' e ei Hs hap hW hsz hone hβ (O β) IHβ.1
    set R := infra713sWuSop C C' e ei Hs hap hW hsz hone β (O β) with hRdef
    obtain ⟨okR, harr, hstep⟩ := spec
    have hO : O k = R.1 := (infra_78_engine_succ_eq _ _ _ _ _ hβ).1
    have hM : ∀ i, Mp i k = if i < k then R.2 ∘ Mp i β else id :=
      (infra_78_engine_succ_eq _ _ _ _ _ hβ).2
    have hle : ∀ i, i < k → i ≤ β := fun i hi => hβ.le_of_lt hi
    refine ⟨hO ▸ okR, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
    · rcases hik.lt_or_eq with hik | rfl
      · have hiβ := hle i hik
        obtain ⟨a1, a2, a3⟩ := IHβ.2.1 i hiβ
        rw [hM i, ite_eq_left hik, hO]
        refine ⟨a1.comp harr, fun o => ?_, fun o => ?_⟩
        · exact (congrArg R.2 (a2 o)).trans (((hstep hβ.le).1 _).symm.trans
            (congrArg (fun z => R.1.2.1 ⟨C.stage k, z⟩)
              (infra_713s_wu_step_mapOcc C hiβ hβ.le o)))
        · exact (congrArg R.2 (a3 o)).trans (((hstep hβ.le).2 _).symm.trans
            (congrArg (fun z => R.1.2.2 ⟨C'.stage (e.withTopCongr k), z⟩)
              (infra_713s_wu_step_mapOcc C' (e.withTopCongr.monotone hiβ)
                (e.withTopCongr.monotone hβ.le) o)))
      · exact hdiag hik
    · rcases hjk.lt_or_eq with hjk | rfl
      · have hik := lt_of_le_of_lt hij hjk
        rw [hM i, ite_eq_left hik, hM j, ite_eq_left hjk]
        exact congrArg R.2 (IHβ.2.2.1 i j hij (hle j hjk) o)
      · rw [hselfo]
    · rcases hbk.lt_or_eq with hbk' | rfl
      · have hbβ := hle b hbk'
        have hTβ := hT β hbβ hβ.lt
        obtain ⟨hN, hMb, hs1, hs2⟩ := IHβ.2.2.2 b hbβ fun β' h1 h2 => hT β' h1 (h2.trans hβ.lt)
        obtain ⟨hR1, hR2⟩ := hTr hTβ
        refine ⟨by rw [hO, hR1, hN], fun w hw => ?_, fun v x => ?_, fun v x => ?_⟩
        · rw [hM b, ite_eq_left hbk', hR2]
          exact hMb w hw
        · obtain ⟨y, rfl⟩ := (hTβ.2 k hβ v).1 x
          obtain ⟨z, rfl⟩ := hs1 v y
          exact ⟨z, (DFunLike.congr_fun (C.step_comp hbβ hβ.le v) z).symm⟩
        · obtain ⟨y, rfl⟩ := (hTβ.2 k hβ v).2 x
          obtain ⟨z, rfl⟩ := hs2 v y
          exact ⟨z, (DFunLike.congr_fun (C'.step_comp (e.withTopCongr.monotone hbβ)
            (e.withTopCongr.monotone hβ.le) v) z).symm⟩
      · exact hstabk hbk
  by_cases hk : IsMin k
  · have hk' : ∀ j, k ≤ j := fun j => (le_total k j).elim id (fun h => hk h)
    have H : ∃ k : WithTop L.δ, IsMin k := ⟨k, hk⟩
    have hs0 : infra713sWuS0 C C' e ei =
        Classical.choose (infra_713s_wu_base_all C C' e ei H) := dite_eq_left H
    have spec := Classical.choose_spec (infra_713s_wu_base_all C C' e ei H) k hk
    rw [← hs0] at spec
    have hO : O k = infra713sWuS0 C C' e ei := (infra_78_engine_min_eq _ _ _ _ _ hk).1
    have hieq : ∀ i, i ≤ k → i = k := fun i hi => le_antisymm hi (hk' i)
    refine ⟨hO ▸ spec, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
    · obtain rfl := hieq i hik
      exact hdiag hik
    · obtain rfl := hieq j hjk
      obtain rfl := hieq i (hij.trans hjk)
      rw [hselfo, hselfo]
    · obtain rfl := hieq b hbk
      exact hstabk hbk
  -- limit stage
  have hs' : ∀ i, ¬ i ⋖ k := fun i h => hs ⟨i, h⟩
  have hne : ∃ i, i < k := by
    rw [not_isMin_iff] at hk
    exact hk
  let E := e.withTopCongr
  have hsE : ∀ i, ¬ i ⋖ E k := fun i hi => by
    have h1 : E (E.symm i) ⋖ E k := by rw [E.apply_symm_apply]; exact hi
    exact hs' _ ((apply_covBy_apply_iff E).1 h1)
  let cf : Set.Iio k → infra713sWuState W μ hμ := fun j => O j.val
  let mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ :=
    fun i j => Mp i.val j.val
  have HL : infra713sWuLimHyp C C' e ei k cf mf :=
    ⟨hs', hne, fun i => (IH i.val i.property).1, fun i j h => ((IH j.val j.property).2.1 i.val h).1,
      fun i o => hselfo i.val _,
      fun i j l hij hjl o => (IH l.val l.property).2.2.1 i.val j.val hij hjl o,
      fun i j h o => ((IH j.val j.property).2.1 i.val h).2.1 o,
      fun i j h o => ((IH j.val j.property).2.1 i.val h).2.2 o⟩
  have hO : O k = (infra713sWuLop C C' e ei hW k cf mf).1 :=
    (infra_78_engine_lim_eq _ _ _ _ _ hk hs).1
  have hM : ∀ i (hi : i < k), Mp i k = (infra713sWuLop C C' e ei hW k cf mf).2 ⟨i, hi⟩ :=
    fun i hi => by
      have := (infra_78_engine_lim_eq (infra713sWuS0 C C' e ei) id (fun f g => g ∘ f)
        (infra713sWuSop C C' e ei Hs hap hW hsz hone) (infra713sWuLop C C' e ei hW)
        hk hs).2 i
      rw [dite_eq_left hi] at this
      exact this
  -- a trivial stretch below `k` makes the system stable
  have hstab : ∀ b : Set.Iio k, (∀ β, b.val ≤ β → β < k → infra713sWuTriv C C' e β) →
      infra713sWuStableAt C C' e k cf mf b := by
    intro b hT
    have key := fun (i : Set.Iio k) (hbi : b ≤ i) =>
      (IH i.val i.property).2.2.2 b.val hbi (fun β h1 h2 => hT β h1 (h2.trans i.property))
    exact ⟨fun i hbi => (key i hbi).1, fun i hbi => (key i hbi).2.1,
      fun i hbi => (key i hbi).2.2.1, fun i hbi => (key i hbi).2.2.2⟩
  have HSpec : infra713sWuLimSpec C C' e ei k cf mf (infra713sWuLop C C' e ei hW k cf mf) ∧
      ((∃ b, infra713sWuStableAt C C' e k cf mf b) → ∃ b,
        infra713sWuStableAt C C' e k cf mf b ∧
        (infra713sWuLop C C' e ei hW k cf mf).1.1 = (cf b).1 ∧
        (∀ i, b ≤ i → ∀ w : infra713sWuU W μ hμ, w.1 = (cf i).1 →
          (infra713sWuLop C C' e ei hW k cf mf).2 i w = w) ∧
        (∀ i, i ≤ b → ∀ w, (infra713sWuLop C C' e ei hW k cf mf).2 i w = mf i b w)) := by
    by_cases HS : ∃ b, infra713sWuStableAt C C' e k cf mf b
    · have hdef : infra713sWuLop C C' e ei hW k cf mf =
          Classical.choose (infra_713s_wu_stable_R C C' e ei k cf mf HL HS.choose
            HS.choose_spec) := by
        unfold infra713sWuLop
        rw [dite_eq_left HL, dite_eq_left HS]
      rw [hdef]
      have sp := Classical.choose_spec (infra_713s_wu_stable_R C C' e ei k cf mf HL HS.choose
        HS.choose_spec)
      exact ⟨sp.1, fun _ => ⟨HS.choose, HS.choose_spec, sp.2⟩⟩
    · -- the nontrivial indices below `k` are cofinal, and there are at most `μ` of them
      have HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d := by
        refine ⟨{i | ¬ infra713sWuTriv C C' e i.val}, ?_, fun i => ?_⟩
        · refine (Cardinal.mk_le_of_injective (f := fun d : {i : Set.Iio k |
              ¬ infra713sWuTriv C C' e i.val} => (⟨d.val.val, d.property⟩ :
              {β : WithTop L.δ // ¬ infra713sWuTriv C C' e β})) ?_).trans
            (infra_713s_wu_nontriv_card C C' e hsz)
          intro d1 d2 h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : {β : WithTop L.δ // ¬ infra713sWuTriv C C' e β} => z.val) h
        · by_contra hcon
          apply HS
          refine ⟨i, hstab i fun β hb hβk => ?_⟩
          by_contra hn
          exact hcon ⟨⟨β, hβk⟩, hn, hb⟩
      have hdef : infra713sWuLop C C' e ei hW k cf mf =
          Classical.choose (infra_713s_wu_cof_R C C' e ei hW k cf mf HL HC) := by
        unfold infra713sWuLop
        rw [dite_eq_left HL, dite_eq_right HS, dite_eq_left HC]
      rw [hdef]
      exact ⟨Classical.choose_spec (infra_713s_wu_cof_R C C' e ei hW k cf mf HL HC),
        fun h => absurd h HS⟩
  set R := infra713sWuLop C C' e ei hW k cf mf with hRdef
  obtain ⟨⟨okR, harr, hcoh, hst1, hst2⟩, hstR⟩ := HSpec
  refine ⟨hO ▸ okR, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
  · rcases hik.lt_or_eq with hik | rfl
    · rw [hM i hik, hO]
      exact ⟨harr ⟨i, hik⟩, fun o => (hst1 ⟨i, hik⟩ o).symm, fun o => (hst2 ⟨i, hik⟩ o).symm⟩
    · exact hdiag hik
  · rcases hjk.lt_or_eq with hjk | rfl
    · have hik := lt_of_le_of_lt hij hjk
      rw [hM i hik, hM j hjk]
      exact (hcoh ⟨i, hik⟩ ⟨j, hjk⟩ hij o).symm
    · rw [hselfo]
  · rcases hbk.lt_or_eq with hbk' | rfl
    · have hstb := hstab ⟨b, hbk'⟩ hT
      obtain ⟨b'', hb'', hR1, hRid, hRmf⟩ := hstR ⟨⟨b, hbk'⟩, hstb⟩
      refine ⟨?_, fun w hw => ?_, ?_, ?_⟩
      · rw [hO, hR1]
        rcases le_total b'' ⟨b, hbk'⟩ with h | h
        · exact (hb''.1 ⟨b, hbk'⟩ h).symm
        · exact hstb.1 b'' h
      · rw [hM b hbk']
        rcases le_total b'' ⟨b, hbk'⟩ with h | h
        · exact hRid ⟨b, hbk'⟩ h w hw
        · rw [hRmf ⟨b, hbk'⟩ h w]
          exact hstb.2.1 b'' h w hw
      · exact infra_713s_wu_surj_limit C k hs' b hbk' (fun i h hi v => hstb.2.2.1 ⟨i, hi⟩ h v)
      · exact infra_713s_wu_surj_limit C' (E k) hsE (E b) (E.strictMono hbk')
          (fun i' h hi' v => by
            obtain ⟨i, rfl⟩ := E.surjective i'
            exact hstb.2.2.2 ⟨i, E.lt_iff_lt.1 hi'⟩ (E.le_iff_le.1 h) v)
    · exact hstabk hbk

end

section
universe u
open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object, any length (arbitrary scheme).** The recursion of
`infra_713s_wu_good` at the last stage `⊤`: "The final common ambient identifies every mark"
(aec.tex 3058). -/
theorem infra_713s_wu_recursion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_succ W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz C C' hone
  have Hs : infra713sWuSuccHyp W μ hμ := H1 μ m1 hμ
  have hap := H2 μ m2 hμ
  obtain ⟨⟨hG, hG', hA, hmk⟩, -, -, -⟩ := infra_713s_wu_good C C' e ei Hs hap hW hsz hone ⊤
  refine ⟨_, hG.arr, hG'.arr, hG.arr_perm, hG'.arr_perm, ?_, fun i a => ?_⟩
  · exact infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hA o
      rw [hG.arr_apply, hG'.arr_apply] at this
      exact this)
  · have := hmk i (WithTop.coe_lt_top i) a
    rw [hG.arr_apply, hG'.arr_apply] at this
    exact infra_713s_wu_occ_inj this

end
end AEC

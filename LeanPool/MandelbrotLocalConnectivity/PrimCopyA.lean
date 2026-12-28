/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatWords

/-!
# A copy is primitive exactly when its last letter is

[Jas26a, Lemma 5.1], first paragraph of the proof.

`Prim.Attached T u`: the main component of the copy with word `u` is attached at its root to
another hyperbolic component; the copy is primitive if this fails [Lyu99, §5.1].

* `attached_iff`: `Attached T (w ++ [i]) ↔ T.satellite i`. One fact from the literature is used,
  `CardSat`, about the main cardioid only. The paper cites [Mil00b, Remark 6.4 and Theorem 8.2]
  for the satellites of an arbitrary component;
  the reduction to the main cardioid is proved here (`root_touch`, `sat_of_touch`).
* `SmallP`, `TuningClassP`, `RenormAnyP`: the hypotheses `Prim.SmallJuliaSets`,
  `Primitive.TuningClass`, `Primitive.RenormAny` with the exceptions for primitive copies, as in
  the literature, instead of words with a primitive last letter; the latter follow.
* `quarter`: `1/4` lies in no small copy, from `SmallP` and `CardSat`. It is an explicit argument
  `hq` of the lemmas that use it, so nothing is circular: the order is `SmallP`, `quarter`,
  `not_attached`, `SmallJuliaSets`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.PrimCopy
open MLC.Prim MLC.HC

variable {T : TuningData}

/--
**The components attached to the main cardioid are the main components of the satellite prime
copies**, and all of these are attached. PROVED where used (`Tn.Sys.cardSat`): [Lyu99, §5.1] ("All
maximal copies are primitive except for the ones attached to the main
cardioid"; satellite: "attached at its root to [another] hyperbolic component"), [Mil00b, Remark
6.4]. Only the main cardioid occurs. For a word `s` of length at least two both sides are false:
such a root lies in a maximal copy, off its root.
-/
def CardSat (T : TuningData) : Prop :=
  ∀ s : List T.P,
    s ≠ [] → (T.root s ∈ closure Card ↔ ∃ j, T.satellite j ∧ T.main s = T.main [j])

/-! ## The main cardioid -/

lemma card_eq : Card = Chart.cardioid '' ball 0 1 := by
  have hd : ∀ c z : ℂ, deriv (f c) z = 2 * z := fun c z => (FinOrb.hasDerivAt_f c z).deriv
  ext c
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [hd] at h2
    refine ⟨2 * z, mem_ball_zero_iff.2 h2, ?_⟩
    have h1 : z ^ 2 + c = z := h1
    change 2 * z / 2 - (2 * z) ^ 2 / 4 = c
    linear_combination -h1
  · rintro ⟨μ, hμ, rfl⟩
    rw [mem_ball_zero_iff] at hμ
    refine ⟨μ / 2, by simp only [f, Chart.cardioid]; ring, ?_⟩
    rw [hd, show 2 * (μ / 2) = μ by ring]; exact hμ

lemma card_sub (T : TuningData) : Card ⊆ M := by
  rw [card_eq, ← SatFam.main_nil T]; exact T.main_subset_M []

lemma cardioid_closure {μ : ℂ} (h : μ ∈ closure (ball (0 : ℂ) 1)) :
    Chart.cardioid μ ∈ closure Card :=
  by
  have hc : Continuous Chart.cardioid := by unfold Chart.cardioid; fun_prop
  rw [card_eq]; exact map_mem_closure hc h fun x hx => ⟨x, hx, rfl⟩

lemma quarter_closure : (1 / 4 : ℂ) ∈ closure Card := by
  have := cardioid_closure (μ := 1) (by rw [closure_ball _ one_ne_zero]; simp)
  rwa [show Chart.cardioid 1 = 1 / 4 by simp only [Chart.cardioid]; norm_num] at this

/-! ## Words and their main components -/

lemma continuous_comp (w : List T.P) : Continuous (T.comp w) := by
  induction w with
  | nil => exact continuous_id
  | cons j w ih => exact (T.cont j).comp ih

lemma center_mem (u : List T.P) : T.center u ∈ T.main u :=
  ⟨_, ⟨⟨0, zero_mem_M⟩, zero_mem_Card, rfl⟩, rfl⟩

/-- the main component determines the word -/
theorem main_inj (F : TuningFacts T) {u v : List T.P} (h : T.main u = T.main v) : u = v :=
  by
  have key : ∀ {u s : List T.P}, T.main u = T.main (u ++ s) → s = [] := fun {u s} h =>
    by
    by_contra hs
    have h1 := center_mem (u ++ s)
    rw [← h] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    have e1 := Subtype.val_injective e
    rw [T.comp_append] at e1
    have e2 : x = T.comp s ⟨0, zero_mem_M⟩ := T.comp_injective u e1
    cases s with
    | nil => exact hs rfl
    | cons j s =>
      exact
        F.card_disj j (T.comp s ⟨0, zero_mem_M⟩)
          (by have : (x : ℂ) ∈ Card := hx; rwa [e2] at this)
  have h1 : T.center u ∈ T.main v := h ▸ center_mem u
  obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h1
  rcases
    T.prefix_or_prefix (v := u) (w := v) (c := T.comp v x)
      ⟨_, (Subtype.val_injective e).symm⟩ ⟨x, rfl⟩ with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [key h, List.append_nil]
  · rw [key h.symm, List.append_nil]

/-- `CardSat` for one letter -/
lemma CardSat.letter (hC : CardSat T) (F : TuningFacts T) (i : T.P) :
    T.root [i] ∈ closure Card ↔ T.satellite i :=
  by
  rw [hC [i] (List.cons_ne_nil _ _)]
  refine ⟨fun ⟨j, hj, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  have := main_inj F e
  rw [List.singleton_inj] at this
  exact this ▸ hj

/-! ## Attached components -/

section
variable (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4)
include hq

lemma comp_ne_quarter {s : List T.P} (hs : s ≠ []) (x : M) : ((T.comp s x : M) : ℂ) ≠ 1 / 4 := by
  cases s with
  | nil => exact absurd rfl hs
  | cons j s => exact hq j _

omit hq in
/--
a point of the closure of a main component is the tuned image of a point of the closed main cardioid
-/
lemma closure_main {v : List T.P} {c : ℂ} (h : c ∈ closure (T.main v)) :
    ∃ y : M, (y : ℂ) ∈ closure Card ∧ ((T.comp v y : M) : ℂ) = c :=
  by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : Continuous fun y : M => ((T.comp v y : M) : ℂ) :=
    continuous_subtype_val.comp (continuous_comp v)
  have h1 :
    IsClosed ((fun y : M => ((T.comp v y : M) : ℂ)) '' closure (Subtype.val ⁻¹' Card)) :=
    (isClosed_closure.isCompact.image hc).isClosed
  have h2 :
    T.main v ⊆ (fun y : M => ((T.comp v y : M) : ℂ)) '' closure (Subtype.val ⁻¹' Card) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, subset_closure hy, rfl⟩
  obtain ⟨y, hy, rfl⟩ := closure_minimal h2 h1 h
  exact ⟨y, continuous_subtype_val.closure_preimage_subset _ hy, rfl⟩

/--
**The root of a copy lies on the closure of the main component of another copy only if it lies
below it**, and then the relative word has its root on the closed main cardioid. Here the tuning
map of `v` is removed.
-/
theorem root_touch {u v : List T.P} (hne : T.main v ≠ T.main u)
    (h : T.root u ∈ closure (T.main v)) :
    ∃ s, s ≠ [] ∧ u = v ++ s ∧ T.root s ∈ closure Card :=
  by
  obtain ⟨y, hy, e⟩ := closure_main h
  have e1 : T.comp v y = T.comp u ⟨1 / 4, quarter_mem_M⟩ := Subtype.ext e
  rcases T.prefix_or_prefix (v := v) (w := u) ⟨y, rfl⟩ ⟨_, e1.symm⟩ with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hs : s ≠ [] := by rintro rfl; exact hne (by rw [List.append_nil])
    refine ⟨s, hs, rfl, ?_⟩
    rw [T.comp_append] at e1
    have e2 : y = T.comp s ⟨1 / 4, quarter_mem_M⟩ := T.comp_injective v e1
    unfold TuningData.root; rw [← e2]; exact hy
  · exfalso
    have hs : s ≠ [] := by rintro rfl; exact hne (by rw [List.append_nil])
    rw [T.comp_append] at e1
    exact comp_ne_quarter hq hs y (congrArg Subtype.val (T.comp_injective u e1))

/--
**The satellites of a hyperbolic component are the images of the satellites of the main cardioid
under its tuning map** [Mil00b, Remark 6.4 and Theorem 8.2], as used in the proof of [Jas26a,
Lemma 5.1]; proved from `CardSat`.
-/
theorem sat_of_touch (hC : CardSat T) (F : TuningFacts T) {u v : List T.P}
    (hne : T.main v ≠ T.main u) (h : T.root u ∈ closure (T.main v)) :
    ∃ j, T.satellite j ∧ u = v ++ [j] :=
  by
  obtain ⟨s, hs, rfl, h1⟩ := root_touch hq hne h
  obtain ⟨j, hj, h2⟩ := (hC s hs).1 h1
  exact ⟨j, hj, by rw [main_inj F h2]⟩

/--
**[Jas26a, Lemma 5.1], first paragraph of the proof**: a copy whose last letter is primitive is
primitive.
-/
theorem not_attached (hC : CardSat T) (F : TuningFacts T) (w : List T.P) {i : T.P}
    (hi : ¬T.satellite i) : ¬Attached T (w ++ [i]) := fun ⟨v, h1, h2⟩ =>
  by
  obtain ⟨j, hj, e⟩ := sat_of_touch hq hC F h1 h2
  have := (List.append_inj' e rfl).2
  rw [List.singleton_inj] at this
  exact hi (this ▸ hj)

omit hq in
/--
the tuned root of a copy attached to the main cardioid lies on the closure of the main component
of the parent
-/
lemma touch_of_letter {w : List T.P} {i : T.P} (h : T.root [i] ∈ closure Card) :
    T.root (w ++ [i]) ∈ closure (T.main w) :=
  by
  have hc : Continuous fun y : M => ((T.comp w y : M) : ℂ) :=
    continuous_subtype_val.comp (continuous_comp w)
  have h1 : T.comp [i] ⟨1 / 4, quarter_mem_M⟩ ∈ closure (Subtype.val ⁻¹' Card : Set M) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 (card_sub T)]; exact h
  have h2 := map_mem_closure hc h1 (t := T.main w) fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have e : T.root (w ++ [i]) = (T.comp w (T.comp [i] ⟨1 / 4, quarter_mem_M⟩) : M) := by
    unfold TuningData.root; rw [T.comp_append]; rfl
  rw [e]; exact h2

omit hq in
/-- a copy whose last letter is satellite is attached -/
theorem attached (hC : CardSat T) (F : TuningFacts T) (w : List T.P) {i : T.P}
    (hi : T.satellite i) : Attached T (w ++ [i]) :=
  by_contra fun h =>
    last_primitive (fun _ j hj => touch_of_letter ((hC.letter F j).2 hj)) F h hi

/--
**A copy is attached at its root to another hyperbolic component exactly when its last letter is
satellite** ([Jas26a, proof of Lemma 5.1]).
-/
theorem attached_iff (hC : CardSat T) (F : TuningFacts T) (w : List T.P) (i : T.P) :
    Attached T (w ++ [i]) ↔ T.satellite i :=
  ⟨fun h => by_contra fun hi => not_attached hq hC F w hi h, attached hC F w⟩

end

/-! ## The hypotheses about primitive copies, for primitive copies -/

/--
`Prim.OffRoot` with the exception for primitive COPIES, not for words with a primitive last
letter: `T.comp v y` is not the root of an attached copy `v`; this is `M̂` in [Lyu99, §5.1].
-/
def OffRootP (T : TuningData) (v : List T.P) (y : M) : Prop :=
  v = [] ∨ (y : ℂ) ≠ 1 / 4 ∨ ¬Attached T v

/--
**The small filled Julia sets**: `Prim.SmallJuliaSets` with the exceptions at the roots for the
primitive COPIES, as in [Lyu99, §§5.1-5.2]; for the citations of the fields see there. ALL FIELDS
ARE PROVED where used (`Tn.Sys.small`);
`nested` and `conj` are not sentences of [Lyu99], but short standard deductions from straightening
and [McM94, Theorem 7.1].
-/
structure SmallP (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop where
  compact : ∀ v y, OffRootP T v y → IsCompact (𝒦 v y)
  conn : ∀ v y, OffRootP T v y → IsConnected (𝒦 v y)
  full : ∀ v y, OffRootP T v y → IsPreconnected (𝒦 v y)ᶜ
  zero_mem : ∀ v y, OffRootP T v y → (0 : ℂ) ∈ 𝒦 v y
  cyc : ∀ v y, OffRootP T v y → (f (T.comp v y : M))^[T.wordPeriod v] '' 𝒦 v y = 𝒦 v y
  meet :
    ∀ v y,
      OffRootP T v y →
        ∀ i < T.wordPeriod v,
          ∀ j < T.wordPeriod v,
            i ≠ j →
              ∀ x ∈ (f (T.comp v y : M))^[i] '' 𝒦 v y ∩ (f (T.comp v y : M))^[j] '' 𝒦 v y,
                (f (T.comp v y : M))^[T.wordPeriod v] x = x ∧
                  1 < ‖deriv (f (T.comp v y : M))^[T.wordPeriod v] x‖
  nested : ∀ w i y, OffRootP T (w ++ [i]) y → 𝒦 (w ++ [i]) y ⊆ 𝒦 w (T.τ i y)
  conj :
    ∀ w y,
      OffRootP T w y →
        ∃ h : ℂ → ℂ,
          InjOn h (𝒦 w y) ∧
            (∀ u ∈ 𝒦 w y, h ((f (T.comp w y : M))^[T.wordPeriod w] u) = f y (h u)) ∧
              ∀ i x, y = T.τ i x → OffRootP T [i] x → h '' 𝒦 (w ++ [i]) x = 𝒦 [i] x
  prime :
    ∀ i,
      ¬Attached T [i] →
        ∀ y,
          ∀ s < T.period i,
            ∀ t < T.period i,
              s ≠ t →
                Disjoint ((f (T.τ i y : M))^[s] '' 𝒦 [i] y)
                  ((f (T.τ i y : M))^[t] '' 𝒦 [i] y)

/--
**`1/4` lies in no small copy**, from hypotheses that do not contain it. `hroot` [Mil00b, Lemma
6.3 and Remark 6.4] and `hfs` (Fatou, Douady-Hubbard) are ACCEPTED, as in
`Prim.quarter_notMem_of`. At the root of a primitive prime copy
`SmallP` is not used but `CardSat`: `1/4` is on the closed main cardioid. -/
theorem quarter {𝒦 : List T.P → M → Set ℂ} (S : SmallP T 𝒦) (hC : CardSat T)
    (F : TuningFacts T)
    (hfs :
      ∀ n, 0 < n → ∀ y, (f (1 / 4))^[n] y = y → ‖deriv (f (1 / 4))^[n] y‖ ≤ 1 → y = 1 / 2)
    (hroot :
      ∀ i,
        T.satellite i →
          ∃ n y,
            0 < n ∧
              (f (T.root [i]))^[n] y = y ∧
                ‖deriv (f (T.root [i]))^[n] y‖ ≤ 1 ∧
                  ((n = T.period i ∧
                      ∀ m, 0 < m → m < T.period i → (f (T.root [i]))^[m] y ≠ y) ∨
                    deriv (f (T.root [i]))^[n] y ≠ 1))
    (i : T.P) (x : M) : ((T.τ i x : M) : ℂ) ≠ 1 / 4 :=
  by
  intro h
  have hq : 1 < T.period i := T.two_le_period i
  have hw : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
  have hc : ((T.comp [i] x : M) : ℂ) = 1 / 4 := h
  by_cases hx : (x : ℂ) = 1 / 4
  · have hr : T.root [i] = 1 / 4 := by
      rw [← hc]
      unfold TuningData.root
      congr 2
      exact Subtype.ext hx.symm
    have := hroot i ((hC.letter F i).1 (hr ▸ quarter_closure))
    rw [hr] at this
    exact quarter_not_small hq hfs (Or.inl this)
  · have hoff : OffRootP T [i] x := .inr (.inl hx)
    refine
      quarter_not_small hq hfs
        (Or.inr ⟨𝒦 [i] x, S.compact _ _ hoff, S.zero_mem _ _ hoff, ?_, ?_⟩)
    · have := S.cyc _ _ hoff
      rwa [hc, hw] at this
    · have := S.meet _ _ hoff
      rwa [hc, hw] at this

/--
`Primitive.TuningClass` for the primitive copies: at `c = τ(y)`, `τ` the tuning map of a copy that
is attached to no other component, `f_c^p` has a quadratic-like restriction of class `y`, at the
root too, with the small filled Julia set.
PROVED where used (`Tn.Sys.tuning`; definition of the tuning map) [Lyu99, §§5.1, 5.2], [DH85].
-/
def TuningClassP (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ w i,
    ¬Attached T (w ++ [i]) →
      ∀ y : M,
        ∃ E V,
          HC.QL (f (HC.pt T w i y))^[HC.per T w i] E V ∧
            HC.Cls y (f (HC.pt T w i y))^[HC.per T w i] E ∧
              HC.Kf (f (HC.pt T w i y))^[HC.per T w i] E = 𝒦 (w ++ [i]) y

/--
`Primitive.RenormAny` with the exception at the root for the attached copies, `M̂` in [Lyu99,
§5.1]. PROVED where used (`Lit.renormAnyP`): [Lyu99, §§5.1, 5.2], [DL26, 2.2.4], [McM94, Theorem
7.1].
-/
def RenormAnyP (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ (p : ℕ) (c : ℂ) (E V : Set ℂ) (y : M),
    3 ≤ p →
      HC.Adm p c E V →
        HC.Cls y ((f c)^[p]) E →
          ∃ w i,
            HC.per T w i = p ∧
              c = HC.pt T w i y ∧
                (Attached T (w ++ [i]) →
                  (y : ℂ) ≠ 1 / 4 ∧ HC.Kf ((f c)^[p]) E = 𝒦 (w ++ [i]) y)

end MLC.PrimCopy

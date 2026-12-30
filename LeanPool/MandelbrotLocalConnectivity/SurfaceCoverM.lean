/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverL

/-! ## 23. The lifts of the leaves -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf

section Leaves
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  (R : Frame F x₀ K n) (o : R.Sheet)

section Lifts
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

omit [NeZero p] in
lemma lift_vp {C : Set E'} (hC : Convex ℝ C) (hCo : IsOpen C) {f : E' → ℂ}
    (hf : ContinuousOn f C) (hm : ∀ u ∈ C, F^[n] (f u) ∉ CV F x₀ n) {a : E'} (ha : a ∈ C)
    {x : R.Sg o} (hx : R.vp o x = f a) :
    ∃ s : E' → R.Sg o, ContinuousOn s C ∧ s a = x ∧ ∀ u ∈ C, R.vp o (s u) = f u :=
  by
  obtain ⟨s, h1, h2, h3⟩ :=
    exists_lift (cov_GS R o) hC hCo (f := fun u => F^[n] (f u))
      ((R.dbl.cont.iterate n).comp_continuousOn hf) hm ha (e := x) (congrArg F^[n] hx)
  refine ⟨s, h1, h2, ?_⟩
  exact
    lift_unique (R.dbl.cov_iter n) hC.isPreconnected ((R.cont_vp o).comp_continuousOn h1) hf
      h3 (fun u hu => GS_off R o (s u)) ha (by rw [h2]; exact hx)

omit [NeZero p] in
lemma vp_unique {A : Type*} [TopologicalSpace A] {C : Set A} (hC : IsPreconnected C)
    {s s' : A → R.Sg o} (h : ContinuousOn s C) (h' : ContinuousOn s' C)
    (he : ∀ u ∈ C, R.vp o (s u) = R.vp o (s' u)) {a : A} (ha : a ∈ C) (e : s a = s' a) :
    EqOn s s' C :=
  lift_unique (cov_GS R o) hC h h' (fun u hu => congrArg F^[n] (he u hu))
    (fun _ _ => GS_off R o _) ha e

omit [NeZero p] in
lemma fib_inj {C : Set E'} (hC : Convex ℝ C) (hCo : IsOpen C) {f : E' → ℂ}
    (hf : ContinuousOn f C) (hm : ∀ u ∈ C, F^[n] (f u) ∉ CV F x₀ n) {a b : E'} (ha : a ∈ C)
    (hb : b ∈ C) :
    ∃ j : { x : R.Sg o // R.vp o x = f a } → { x : R.Sg o // R.vp o x = f b },
      Injective j :=
  by
  choose s h1 h2 h3 using fun x : { x : R.Sg o // R.vp o x = f a } =>
    lift_vp R o hC hCo hf hm ha x.property
  exact
    ⟨fun x => ⟨s x b, h3 x b hb⟩, fun x y e =>
      Subtype.ext
        (by
          rw [← h2 x, ← h2 y]
          exact
            vp_unique R o hC.isPreconnected (h1 x) (h1 y)
              (fun u hu => (h3 x u hu).trans (h3 y u hu).symm) hb (congrArg Subtype.val e)
              ha)⟩
end Lifts

omit [NeZero p] in
lemma fib_finite (v : ℂ) : Finite { x : R.Sg o // R.vp o x = v } :=
  by
  have h2 : (Set.pi univ fun _ : R.Sheet => R.G ⁻¹' {R.G v}).Finite :=
    Set.Finite.pi fun _ => R.finite_fiber _
  have := h2.to_subtype
  refine
    Finite.of_injective (β := ↥(Set.pi univ fun _ : R.Sheet => R.G ⁻¹' {R.G v}))
      (fun x => ⟨x.val.val.val, fun y _ => ?_⟩) fun x y e => ?_
  · change R.G (x.val.val.val y) = R.G v
    rw [Pw.gp_eq o x.val.val y]; exact congrArg R.G x.property
  · exact Subtype.ext (Subtype.ext (Pw.val_inj (congrArg Subtype.val e)))

omit [NeZero p] in
/-- **The fibers of `ϖ` have `deg` points.** -/
theorem fib_card {v : ℂ} (hv : F^[n] v ∉ CV F x₀ n) :
    Nat.card { x : R.Sg o // R.vp o x = v } = R.deg o :=
  by
  have gen : ∀ v, R.G v ∈ Om R.P → Nat.card { x : R.Sg o // R.vp o x = v } = R.deg o :=
    by
    intro v hv
    obtain ⟨y, hy⟩ := R.slit.exists_label hv
    set w := R.G v
    obtain ⟨g₀, hg₀, h0⟩ := R.trans o y
    let j : MulAction.stabilizer R.Mon o → { x : R.Sg o // R.vp o x = v } := fun g =>
      ⟨⟨R.fp o (⟨g₀, hg₀⟩ * g) w, R.fp_mem o _ hv⟩,
        by
        change (R.fp o _ w).val o = v
        rw [R.fp_val o _ hv]
        have h1 : ((g : R.Mon) : Equiv.Perm R.Sheet) o = o := g.property
        change R.slit.s (g₀ (((g : R.Mon) : Equiv.Perm R.Sheet) o)) w = v
        rw [h1, h0, hy]⟩
    refine (Nat.card_congr (Equiv.ofBijective j ⟨fun g g' e => ?_, fun x => ?_⟩)).symm
    · have h1 : R.fp o (⟨g₀, hg₀⟩ * g) w = R.fp o (⟨g₀, hg₀⟩ * g') w :=
        congrArg (fun x => x.val.val) e
      have h2 := R.pf_inj o ((R.gslit o).s_inj hv h1)
      exact Subtype.ext (mul_left_cancel (Subtype.ext h2))
    · have e : Pw.gp o x.val.val = w := by have := x.property; change R.G (R.vp o x.val) =
                                             _; rw [this]
      obtain ⟨g, hg⟩ := R.exists_fp o x.val.property (e.symm ▸ hv)
      rw [e] at hg
      have h1 : (g : Equiv.Perm R.Sheet) o = y :=
        by
        refine R.slit.s_inj hv ?_
        rw [← R.fp_val o g hv, hg, hy]; exact x.property
      refine ⟨⟨⟨g₀, hg₀⟩⁻¹ * g, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
      · change g₀⁻¹ ((g : Equiv.Perm R.Sheet) o) = o
        rw [h1, ← h0]; simp
      · change R.fp o (⟨g₀, hg₀⟩ * (⟨g₀, hg₀⟩⁻¹ * g)) w = _
        rw [mul_inv_cancel_left, hg]
          -- a generic point near `v`
  have hO : IsOpen (F^[n] ⁻¹' (CV F x₀ n)ᶜ) :=
    (finite_CV F x₀ n).isClosed.isOpen_compl.preimage (R.dbl.cont.iterate n)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨u, ⟨v', hv', rfl⟩, hu⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty (R.G '' Metric.ball v r)
      (R.isOpenMap_G _ Metric.isOpen_ball) ⟨_, v, Metric.mem_ball_self hr, rfl⟩
  have h1 := fib_finite R o v; have h2 := fib_finite R o v'
  obtain ⟨j, hj⟩ :=
    fib_inj R o (convex_ball v r) Metric.isOpen_ball continuousOn_id (fun u hu => hb hu)
      (Metric.mem_ball_self hr) hv'
  obtain ⟨j', hj'⟩ :=
    fib_inj R o (convex_ball v r) Metric.isOpen_ball continuousOn_id (fun u hu => hb hu) hv'
      (Metric.mem_ball_self hr)
  rw [← gen v' hu]
  exact
    le_antisymm (Nat.card_le_card_of_injective j hj) (Nat.card_le_card_of_injective j' hj')

omit [NeZero p] in
/-- all lifts over a convex open set -/
theorem exists_sheets {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {C : Set E'}
    (hC : Convex ℝ C) (hCo : IsOpen C) {f : E' → ℂ} (hf : ContinuousOn f C)
    (hm : ∀ u ∈ C, F^[n] (f u) ∉ CV F x₀ n) (hne : C.Nonempty) :
    ∃ s : Fin (R.deg o) → E' → R.Sg o,
      (∀ i, ContinuousOn (s i) C ∧ ∀ u ∈ C, R.vp o (s i u) = f u) ∧
        ∀ u ∈ C, ∀ x, R.vp o x = f u → ∃! i, s i u = x :=
  by
  obtain ⟨a, ha⟩ := hne
  have := fib_finite R o (f a)
  let ε := (Finite.equivFinOfCardEq (fib_card R o (hm a ha))).symm
  choose s h1 h2 h3 using fun i => lift_vp R o hC hCo hf hm ha (ε i).property
  refine ⟨s, fun i => ⟨h1 i, h3 i⟩, fun u hu x hx => ?_⟩
  obtain ⟨s', k1, k2, k3⟩ := lift_vp R o hC hCo hf hm hu hx
  have h4 : s (ε.symm ⟨s' a, k3 a ha⟩) a = s' a := by rw [h2]; simp
  have h5 :=
    vp_unique R o hC.isPreconnected (h1 _) k1 (fun u hu => (h3 _ u hu).trans (k3 u hu).symm)
      ha h4 hu
  refine ⟨_, h5.trans k2, fun j hj => ?_⟩
  have h6 :=
    vp_unique R o hC.isPreconnected (h1 j) k1 (fun u hu => (h3 _ u hu).trans (k3 u hu).symm)
      hu (hj.trans k2.symm) ha
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext (by rw [← h2 j]; exact h6)

/-- gluing measurable functions over countably many sets of leaves -/
lemma glue_meas {Λ I X : Type} [MeasurableSpace Λ] [MeasurableSpace I] [MeasurableSpace X]
    [Nonempty X] {κ : Type} [Countable κ] {M : κ → Set Λ} (hM : ∀ i, MeasurableSet (M i))
    (hU : ∀ ℓ, ∃ i, ℓ ∈ M i) {g : κ → I × (Λ × ℝ) → X} (hg : ∀ i, Measurable (g i))
    (Q : Λ → (I → ℝ → X) → Prop) (hQ : ∀ i, ∀ ℓ ∈ M i, Q ℓ fun a y => g i (a, ℓ, y)) :
    ∃ f : I × (Λ × ℝ) → X, Measurable f ∧ ∀ ℓ, Q ℓ fun a y => f (a, ℓ, y) :=
  by
  rcases isEmpty_or_nonempty κ with h | h
  · have : IsEmpty Λ := ⟨fun ℓ => (hU ℓ).elim fun i _ => h.elim i⟩
    exact ⟨fun _ => Classical.arbitrary X, measurable_const, fun ℓ => this.elim ℓ⟩
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  let N : ℕ → Set Λ := disjointed fun n => M (e n)
  have hN : ∀ n, MeasurableSet (N n) := fun n =>
    MeasurableSet.disjointed (fun n => hM (e n)) n
  obtain ⟨f, h1, h2⟩ :=
    exists_measurable_piecewise (fun n => {z : I × (Λ × ℝ) | z.2.1 ∈ N n})
      (fun n => (hN n).preimage (by fun_prop)) (fun n => g (e n)) (fun n => hg _)
      fun i j hij z hz =>
      absurd (show z.2.1 ∈ N j from hz.2)
        (disjoint_left.1 (disjoint_disjointed _ hij) (show z.2.1 ∈ N i from hz.1))
  refine ⟨f, h1, fun ℓ => ?_⟩
  have h3 : ℓ ∈ ⋃ n, N n := by
    rw [iUnion_disjointed]; obtain ⟨i, hi⟩ := hU ℓ; obtain ⟨n, rfl⟩ := he i; exact mem_iUnion.2
        ⟨n, hi⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 h3
  have h4 : (fun a y => f (a, ℓ, y)) = fun a y => g (e n) (a, ℓ, y) := by
    funext a y
    exact h2 n (show ℓ ∈ N n from hn)
  rw [h4]; exact hQ _ ℓ (disjointed_subset (fun n => M (e n)) n hn)

variable {R} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
  (Z : SegData R hn E t₀ η t)

/-- the `e` lifts of a leaf over the heights of the trimmed lift -/
def IsLifts (ℓ : Z.L) (s : Fin (R.deg o) → ℝ → R.Sg o) : Prop :=
  (∀ i,
      ContinuousOn (s i) (Icc (Z.a ℓ) (Z.b ℓ)) ∧
        ∀ y ∈ Icc (Z.a ℓ) (Z.b ℓ), R.vp o (s i y) = lp D.qh (ℓ, y)) ∧
    ∀ y ∈ Icc (Z.a ℓ) (Z.b ℓ), ∀ x, R.vp o x = lp D.qh (ℓ, y) → ∃! i, s i y = x

omit [NeZero p] in
lemma sg_ne : Nonempty (R.Sg o) := ⟨⟨R.fp o 1 R.b, R.fp_mem o 1 R.mem⟩⟩

/-- the set over which the lifts are prescribed -/
def IT : Set (Fin (R.deg o) × (Z.L × ℝ)) := {z | z.2.2 ∈ Icc (Z.a z.2.1) (Z.b z.2.1)}

lemma meas_IT : MeasurableSet (IT o Z) :=
  by
  have ha := Z.meas_a; have hb := Z.meas_b
  exact
    (measurableSet_le (f := fun z : Fin (R.deg o) × (Z.L × ℝ) => Z.a z.2.1) (by fun_prop)
          (by fun_prop)).inter
      (measurableSet_le (g := fun z : Fin (R.deg o) × (Z.L × ℝ) => Z.b z.2.1) (by fun_prop)
        (by fun_prop))

lemma hsub (ℓ : Z.L) : Icc (Z.a ℓ) (Z.b ℓ) ⊆ Ioo 0 1 := fun _ hy =>
  ⟨(Z.trim ℓ ℓ.property).a_pos.trans_le hy.1, hy.2.trans_lt (Z.trim ℓ ℓ.property).b_lt⟩

/-- from continuous functions to measurable functions -/
lemma lifts_key {N : Set Z.L} (hN : MeasurableSet N)
    {G : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o}
    (hG :
      ∀ a, ContinuousOn (fun z => G (a, z)) {z | z.1 ∈ N ∧ z.2 ∈ Icc (Z.a z.1) (Z.b z.1)})
    (hl : ∀ ℓ ∈ N, IsLifts o Z ℓ fun a y => G (a, ℓ, y)) :
    ∃ g : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧ ∀ ℓ ∈ N, IsLifts o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  classical
  have := sg_ne (R := R) o
  let A : Set (Fin (R.deg o) × (Z.L × ℝ)) :=
    {z | z.2.1 ∈ N ∧ z.2.2 ∈ Icc (Z.a z.2.1) (Z.b z.2.1)}
  have hA : MeasurableSet A := (hN.preimage (by fun_prop)).inter (meas_IT o Z)
  have hG' : ContinuousOn G A := by rw [continuousOn_prod_of_discrete_left]; exact hG
  refine
    ⟨A.piecewise G fun _ => Classical.arbitrary _,
      hG'.measurable_piecewise continuousOn_const hA, fun ℓ hℓ => ?_⟩
  have e :
    ∀ a,
      ∀ y ∈ Icc (Z.a ℓ) (Z.b ℓ),
        A.piecewise G (fun _ => Classical.arbitrary _) (a, ℓ, y) = G (a, ℓ, y) :=
    fun a y hy => piecewise_eq_of_mem _ _ _ ⟨hℓ, hy⟩
  obtain ⟨h1, h2⟩ := hl ℓ hℓ
  refine
    ⟨fun a =>
      ⟨(h1 a).1.congr (e a), fun y hy =>
        (congrArg (R.vp o) (e a y hy)).trans ((h1 a).2 y hy)⟩,
      fun y hy x hx => ?_⟩
  obtain ⟨i, h3, h4⟩ := h2 y hy x hx
  exact ⟨i, (e i y hy).trans h3, fun j hj => h4 j ((e j y hy).symm.trans hj)⟩

/-- over a box of leaves without bad points -/
lemma lifts_box (k : Fin D.m) {q r : ℝ} (hqr : q < r)
    (hκ : ∀ u ∈ Ioo q r ×ℂ Ioo (0 : ℝ) 1, u ∈ Bx (D.XH k) ∧ F^[n] (D.qh k u) ∉ CV F x₀ n) :
    ∃ g : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧
        ∀ ℓ ∈ {ℓ : Z.L | ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r},
          IsLifts o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  have hbo : IsOpen (Ioo q r ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbc : Convex ℝ (Ioo q r ×ℂ Ioo (0 : ℝ) 1) :=
    ((convex_Ioo q r).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Ioo (0 : ℝ) 1).is_linear_preimage Complex.imLm.isLinear)
  have hne : (Ioo q r ×ℂ Ioo (0 : ℝ) 1).Nonempty :=
    ⟨((q + r) / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I, by
      constructor <;> constructor <;> simp <;> linarith⟩
  obtain ⟨s, h1, h2⟩ :=
    exists_sheets R o hbc hbo (f := D.qh k)
      ((D.rh.hol k).continuousOn.mono fun u hu => (hκ u hu).1) (fun u hu => (hκ u hu).2) hne
  have hu :
    ∀ ℓ : Z.L,
      (ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r) →
        ∀ y ∈ Icc (Z.a ℓ) (Z.b ℓ),
          ((ℓ.val.2 : ℂ) + y * Complex.I) ∈ Ioo q r ×ℂ Ioo (0 : ℝ) 1 :=
    fun ℓ hℓ y hy => ⟨by simpa using hℓ.2, by simpa using hsub Z ℓ hy⟩
  have hl :
    ∀ ℓ : Z.L, ℓ.val.1 = k → ∀ y, lp D.qh (ℓ, y) = D.qh k ((ℓ.val.2 : ℂ) + y * Complex.I) :=
    fun ℓ hℓ y => by change D.qh ℓ.val.1 _ = _; rw [hℓ]
  have hN : MeasurableSet {ℓ : Z.L | ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r} :=
    (measurableSet_eq_fun (f := fun ℓ : Z.L => ℓ.val.1) (g := fun _ => k) (by fun_prop)
          (by fun_prop)).inter
      (measurableSet_Ioo.preimage (by fun_prop))
  refine
    lifts_key o Z hN (G := fun z => s z.1 ((z.2.1.val.2 : ℂ) + z.2.2 * Complex.I))
      (fun a => ?_) fun ℓ hℓ => ⟨fun a => ⟨?_, fun y hy => ?_⟩, fun y hy x hx => ?_⟩
  · have hc : Continuous fun z : Z.L × ℝ => ((z.1.val.2 : ℂ) + z.2 * Complex.I) := by fun_prop
    exact (h1 a).1.comp hc.continuousOn fun z hz => hu _ hz.1 _ hz.2
  · have hc : Continuous fun y : ℝ => ((ℓ.val.2 : ℂ) + y * Complex.I) := by fun_prop
    exact (h1 a).1.comp hc.continuousOn fun y hy => hu ℓ hℓ y hy
  · rw [hl ℓ hℓ.1]; exact (h1 a).2 _ (hu ℓ hℓ y hy)
  · exact h2 _ (hu ℓ hℓ y hy) x (by rw [← hl ℓ hℓ.1]; exact hx)

/-- a single leaf -/
lemma lifts_one (ℓ₁ : Z.L) :
    ∃ g : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧ ∀ ℓ ∈ {ℓ : Z.L | ℓ.val = ℓ₁.val}, IsLifts o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  have hc : ContinuousOn (fun y : ℝ => lp D.qh (ℓ₁.val, y)) (Ioo 0 1) := fun y hy =>
    (leaf_diff (Z.L_sub ℓ₁.property) hy).continuousAt.continuousWithinAt
  let O : Set ℝ := Ioo 0 1 ∩ (fun y : ℝ => lp D.qh (ℓ₁.val, y)) ⁻¹' (F^[n] ⁻¹' (CV F x₀ n)ᶜ)
  have hO : IsOpen O :=
    hc.isOpen_inter_preimage isOpen_Ioo
      ((finite_CV F x₀ n).isClosed.isOpen_compl.preimage (R.dbl.cont.iterate n))
  have hab := (Z.trim ℓ₁ ℓ₁.property).lt
  have hIO : Icc (Z.a ℓ₁) (Z.b ℓ₁) ⊆ O := fun y hy => ⟨hsub Z ℓ₁ hy, Z.off ℓ₁ ℓ₁.property y hy⟩
  have hma : Z.a ℓ₁ ∈ Icc (Z.a ℓ₁) (Z.b ℓ₁) := ⟨le_rfl, hab.le⟩
  let C := connectedComponentIn O (Z.a ℓ₁)
  have hC : Icc (Z.a ℓ₁) (Z.b ℓ₁) ⊆ C :=
    isPreconnected_Icc.subset_connectedComponentIn hma hIO
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  obtain ⟨s, h1, h2⟩ :=
    exists_sheets R o (E' := ℝ) (C := C)
      (isPreconnected_connectedComponentIn.ordConnected.convex) hO.connectedComponentIn
      (f := fun y : ℝ => lp D.qh (ℓ₁.val, y)) (hc.mono (hCO.trans inter_subset_left))
      (fun u hu => (hCO hu).2) ⟨_, hC hma⟩
  have e : ∀ ℓ : Z.L, ℓ.val = ℓ₁.val → ℓ = ℓ₁ := fun ℓ hℓ => Subtype.ext hℓ
  have hN : MeasurableSet {ℓ : Z.L | ℓ.val = ℓ₁.val} :=
    (measurableSet_singleton ℓ₁.val).preimage measurable_subtypeVal
  refine lifts_key o Z hN (G := fun z => s z.1 z.2.2) (fun a => ?_) fun ℓ hℓ => ?_
  · refine (h1 a).1.comp continuousOn_snd fun z hz => ?_
    have h3 : z.2 ∈ Icc (Z.a z.1) (Z.b z.1) := hz.2
    rw [e z.1 hz.1] at h3; exact hC h3
  · obtain rfl := e ℓ hℓ
    exact
      ⟨fun a => ⟨(h1 a).1.mono hC, fun y hy => (h1 a).2 y (hC hy)⟩, fun y hy x hx =>
        h2 y (hC hy) x hx⟩

/-- **The lifts of all leaves, measurably in the leaf.** -/
theorem exists_lifts :
    ∃ pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o,
      Measurable pos ∧ ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y) :=
  by
  classical
  have := sg_ne (R := R) o
  let Wb : Set ℂ := F^[n] ⁻¹' CV F x₀ n
  have hWb : Wb.Finite := R.dbl.finite_pre (finite_CV F x₀ n) n
  let bad : Set (Fin D.m × ℝ) :=
    {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo (0 : ℝ) 1, lp D.qh (ℓ, y) ∈ Wb}
  have hbad : bad.Finite := finite_leaves hWb
  let bz : Set Z.L := {ℓ | ℓ.val ∈ bad}
  have hbz : bz.Finite := hbad.preimage Subtype.val_injective.injOn
  have := hbz.to_subtype
  let ok : Fin D.m × ℚ × ℚ → Prop := fun κ =>
    (κ.2.1 : ℝ) < κ.2.2 ∧
      ∀ u ∈ Ioo (κ.2.1 : ℝ) κ.2.2 ×ℂ Ioo (0 : ℝ) 1,
        u ∈ Bx (D.XH κ.1) ∧ F^[n] (D.qh κ.1 u) ∉ CV F x₀ n
  let M : { κ // ok κ } ⊕ bz → Set Z.L :=
    Sum.elim (fun κ => {ℓ | ℓ.val.1 = κ.val.1 ∧ ℓ.val.2 ∈ Ioo (κ.val.2.1 : ℝ) κ.val.2.2})
      (fun ℓ₀ => {ℓ | ℓ.val = ℓ₀.val.val})
  have hM : ∀ i, MeasurableSet (M i) :=
    by
    rintro (κ | ℓ₀)
    · exact
        (measurableSet_eq_fun (f := fun ℓ : Z.L => ℓ.val.1) (g := fun _ => κ.val.1)
              (by fun_prop) (by fun_prop)).inter
          (measurableSet_Ioo.preimage (by fun_prop))
    · exact (measurableSet_singleton ℓ₀.val.val).preimage measurable_subtypeVal
  have hcov : ∀ ℓ, ∃ i, ℓ ∈ M i := by
    intro ℓ
    by_cases hℓ : ℓ.val ∈ bad
    · exact ⟨.inr ⟨ℓ, hℓ⟩, rfl⟩
    have hL : ℓ.val.2 ∈ Ioo 0 (D.XH ℓ.val.1) := Z.L_sub ℓ.property
    let B : Set ℝ := Prod.mk ℓ.val.1 ⁻¹' bad
    have hB : B.Finite := hbad.preimage (Prod.mk_right_injective ℓ.val.1).injOn
    have hO : IsOpen (Ioo 0 (D.XH ℓ.val.1) \ B) := isOpen_Ioo.sdiff hB.isClosed
    obtain ⟨r₁, r₂, h1, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds ⟨hL, hℓ⟩)
    obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn h1.1; obtain ⟨q₂, h6, h7⟩ := exists_rat_btwn h1.2
    refine ⟨.inl ⟨(ℓ.val.1, q₁, q₂), h5.trans h6, fun u hu => ?_⟩, rfl, h5, h6⟩
    have h8 := h3 ⟨h4.trans hu.1.1, hu.1.2.trans h7⟩
    refine ⟨⟨h8.1, hu.2⟩, fun h9 => h8.2 ⟨h8.1, u.im, hu.2, ?_⟩⟩
    change F^[n] (D.qh ℓ.val.1 ((u.re : ℂ) + u.im * Complex.I)) ∈ CV F x₀ n
    rwa [Complex.re_add_im]
  have hg :
    ∀ i,
      ∃ g : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o,
        Measurable g ∧ ∀ ℓ ∈ M i, IsLifts o Z ℓ fun a y => g (a, ℓ, y) :=
    by
    rintro (⟨κ, hκ, hκ'⟩ | ℓ₀)
    · exact lifts_box o Z κ.1 hκ hκ'
    · exact lifts_one o Z ℓ₀.val
  choose g hg1 hg2 using hg
  exact glue_meas hM hcov hg1 (IsLifts o Z) hg2

end Leaves
end MLC.SCov

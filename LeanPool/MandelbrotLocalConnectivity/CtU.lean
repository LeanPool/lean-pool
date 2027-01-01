/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsJ
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverM
public import LeanPool.MandelbrotLocalConnectivity.CtR

/-!
# The lifts of the escaping leaves to the Galois closure

The first part is GENERATED from `MLC/SurfaceCoverM.lean` by `notes-review/tests/count/gen_cm.py`,
for `Ct.FrameS` and contractible open sets; the second part is in
`notes-review/tests/count/cm_tail.lean`.
* `fib_card`, `exists_sheets`: over a contractible open set without critical values there are
  `mdeg` lifts.
* **`exists_liftsS`**: the lifts of the curves `Γ.γ` over `[a, s)`, measurable in the leaf
  (`LiftsS`). The leaves are covered by countably many boxes `q < x < r` with `ε < s x`, where the
  domain below `s` is contractible
  (`under_contr`), and finitely many single leaves.
* **`folS`**: the lifted leaves and the surface as an instance of `FolO`, with `O = Γ.O`, `q =
  Γ.q`, `g = F 0 ∘ ⋯ ∘ F (n-1)` holomorphic on `V` and `κ = 1`.
* `Plane.hol_ft`: in the coordinates of the disk `g` is holomorphic.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw MLC.SCov

section Leaves
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
  (R : FrameS F x₀ K n) (o : R.Sheet)

section Lifts
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

omit [NormedSpace ℝ E'] in
lemma pc_of (C : Set E') [ContractibleSpace C] : IsPreconnected C :=
  isPreconnected_iff_preconnectedSpace.2 inferInstance

lemma lift_vp {C : Set E'} [ContractibleSpace C] (hCo : IsOpen C) {f : E' → ℂ}
    (hf : ContinuousOn f C) (hm : ∀ u ∈ C, ft F 0 n (f u) ∉ CVS F x₀ n) {a : E'}
    (ha : a ∈ C) {x : R.Sg o} (hx : R.vp o x = f a) :
    ∃ s : E' → R.Sg o, ContinuousOn s C ∧ s a = x ∧ ∀ u ∈ C, R.vp o (s u) = f u :=
  by
  obtain ⟨s, h1, h2, h3⟩ :=
    exists_lift_c (cov_GS R o) hCo (f := fun u => ft F 0 n (f u))
      ((ft_cont' R.dbl 0 n).comp_continuousOn hf) hm ha (e := x) (congrArg (ft F 0 n) hx)
  refine ⟨s, h1, h2, ?_⟩
  exact
    lift_unique (ft_cov R.dbl n) (pc_of C) ((R.cont_vp o).comp_continuousOn h1) hf h3
      (fun u hu => GS_off R o (s u)) ha (by rw [h2]; exact hx)

lemma vp_unique {A : Type*} [TopologicalSpace A] {C : Set A} (hC : IsPreconnected C)
    {s s' : A → R.Sg o} (h : ContinuousOn s C) (h' : ContinuousOn s' C)
    (he : ∀ u ∈ C, R.vp o (s u) = R.vp o (s' u)) {a : A} (ha : a ∈ C) (e : s a = s' a) :
    EqOn s s' C :=
  lift_unique (cov_GS R o) hC h h' (fun u hu => congrArg (ft F 0 n) (he u hu))
    (fun _ _ => GS_off R o _) ha e

lemma fib_inj {C : Set E'} [ContractibleSpace C] (hCo : IsOpen C) {f : E' → ℂ}
    (hf : ContinuousOn f C) (hm : ∀ u ∈ C, ft F 0 n (f u) ∉ CVS F x₀ n) {a b : E'}
    (ha : a ∈ C) (hb : b ∈ C) :
    ∃ j : { x : R.Sg o // R.vp o x = f a } → { x : R.Sg o // R.vp o x = f b },
      Injective j :=
  by
  choose s h1 h2 h3 using fun x : { x : R.Sg o // R.vp o x = f a } =>
    lift_vp R o hCo hf hm ha x.property
  exact
    ⟨fun x => ⟨s x b, h3 x b hb⟩, fun x y e =>
      Subtype.ext
        (by
          rw [← h2 x, ← h2 y]
          exact
            vp_unique R o (pc_of C) (h1 x) (h1 y)
              (fun u hu => (h3 x u hu).trans (h3 y u hu).symm) hb (congrArg Subtype.val e)
              ha)⟩
end Lifts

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

/-- **The fibers of `ϖ` have `deg` points.** -/
theorem fib_card {v : ℂ} (hv : ft F 0 n v ∉ CVS F x₀ n) :
    Nat.card { x : R.Sg o // R.vp o x = v } = R.mdeg o :=
  by
  have gen : ∀ v, R.G v ∈ Om R.P → Nat.card { x : R.Sg o // R.vp o x = v } = R.mdeg o :=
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
  have hO : IsOpen (ft F 0 n ⁻¹' (CVS F x₀ n)ᶜ) :=
    (finite_CVS F x₀ n).isClosed.isOpen_compl.preimage (ft_cont' R.dbl 0 n)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨u, ⟨v', hv', rfl⟩, hu⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty (R.G '' Metric.ball v r)
      (R.isOpenMap_G _ Metric.isOpen_ball) ⟨_, v, Metric.mem_ball_self hr, rfl⟩
  have h1 := fib_finite R o v; have h2 := fib_finite R o v'
  have := (convex_ball v r).contractibleSpace ⟨v, Metric.mem_ball_self hr⟩
  obtain ⟨j, hj⟩ :=
    fib_inj R o Metric.isOpen_ball continuousOn_id (fun u hu => hb hu)
      (Metric.mem_ball_self hr) hv'
  obtain ⟨j', hj'⟩ :=
    fib_inj R o Metric.isOpen_ball continuousOn_id (fun u hu => hb hu) hv'
      (Metric.mem_ball_self hr)
  rw [← gen v' hu]
  exact
    le_antisymm (Nat.card_le_card_of_injective j hj) (Nat.card_le_card_of_injective j' hj')

/-- all lifts over a contractible open set -/
theorem exists_sheets {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {C : Set E'}
    [ContractibleSpace C] (hCo : IsOpen C) {f : E' → ℂ} (hf : ContinuousOn f C)
    (hm : ∀ u ∈ C, ft F 0 n (f u) ∉ CVS F x₀ n) (hne : C.Nonempty) :
    ∃ s : Fin (R.mdeg o) → E' → R.Sg o,
      (∀ i, ContinuousOn (s i) C ∧ ∀ u ∈ C, R.vp o (s i u) = f u) ∧
        ∀ u ∈ C, ∀ x, R.vp o x = f u → ∃! i, s i u = x :=
  by
  obtain ⟨a, ha⟩ := hne
  have := fib_finite R o (f a)
  let ε := (Finite.equivFinOfCardEq (fib_card R o (hm a ha))).symm
  choose s h1 h2 h3 using fun i => lift_vp R o hCo hf hm ha (ε i).property
  refine ⟨s, fun i => ⟨h1 i, h3 i⟩, fun u hu x hx => ?_⟩
  obtain ⟨s', k1, k2, k3⟩ := lift_vp R o hCo hf hm hu hx
  have h4 : s (ε.symm ⟨s' a, k3 a ha⟩) a = s' a := by rw [h2]; simp
  have h5 :=
    vp_unique R o (pc_of C) (h1 _) k1 (fun u hu => (h3 _ u hu).trans (k3 u hu).symm) ha h4
      hu
  refine ⟨_, h5.trans k2, fun j hj => ?_⟩
  have h6 :=
    vp_unique R o (pc_of C) (h1 j) k1 (fun u hu => (h3 _ u hu).trans (k3 u hu).symm) hu
      (hj.trans k2.symm) ha
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext (by rw [← h2 j]; exact h6)

/-! ## The lifts of the escaping leaves -/

variable [NeZero p] {R} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ}
  {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ} {hn : (n : ZMod p) = 0}
  {Γ : Lifts D φ V (K n)} {t₀ η t : ℝ} (Z : EscData R hn h P Γ t₀ η t)

/-- the `e` lifts of an escaping curve over `[a, s)` -/
def LiftsS (ℓ : Z.L) (s : Fin (R.mdeg o) → ℝ → R.Sg o) : Prop :=
  (∀ i,
      ContinuousOn (s i) (Ico (Z.a ℓ) (Γ.s ℓ)) ∧
        ∀ y ∈ Ico (Z.a ℓ) (Γ.s ℓ), R.vp o (s i y) = Γ.γ (ℓ, y)) ∧
    ∀ y ∈ Ico (Z.a ℓ) (Γ.s ℓ), ∀ x, R.vp o x = Γ.γ (ℓ, y) → ∃! i, s i y = x

omit [NeZero p] in
lemma sg_neS : Nonempty (R.Sg o) := ⟨⟨R.fp o 1 R.b, R.fp_mem o 1 R.mem⟩⟩

lemma EscData.L_Lv {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) : ℓ ∈ Lv D.XH := (Z.L_sub hℓ).1

lemma EscData.pos_of (ℓ : Z.L) {y : ℝ} (hy : y ∈ Ico (Z.a ℓ) (Γ.s ℓ)) : y ∈ Ioo 0 (Γ.s ℓ) :=
  ⟨(Z.a_mem ℓ ℓ.property).1.trans_le hy.1, hy.2⟩

/-- the heights of the lifted leaves -/
lemma EscData.meas_IT {X : Type*} [MeasurableSpace X] {f : X → Z.L} {g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z | g z ∈ Ico (Z.a (f z)) (Γ.s (f z))} :=
  by
  have h1 : MeasurableSet {z | Z.a (f z) ≤ g z} :=
    measurableSet_le (Z.meas_a.comp (measurable_subtypeVal.comp hf)) hg
  have h2 : Measurable fun z => (((f z : Fin D.m × ℝ), g z) : (Fin D.m × ℝ) × ℝ) :=
    (measurable_subtypeVal.comp hf).prodMk hg
  convert h1.inter (h2 Γ.isOpen_Dom.measurableSet) using 1
  ext z; exact ⟨fun h => ⟨h.1, Z.L_Lv (f z).property, Z.pos_of _ h⟩, fun h => ⟨h.1, h.2.2.2⟩⟩

/-- from continuous functions to measurable functions -/
lemma liftsS_key {N : Set Z.L} (hN : MeasurableSet N)
    {G : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
    (hG :
      ∀ a, ContinuousOn (fun z => G (a, z)) {z | z.1 ∈ N ∧ z.2 ∈ Ico (Z.a z.1) (Γ.s z.1)})
    (hl : ∀ ℓ ∈ N, LiftsS o Z ℓ fun a y => G (a, ℓ, y)) :
    ∃ g : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧ ∀ ℓ ∈ N, LiftsS o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  classical
  have := sg_neS (R := R) o
  let A : Set (Fin (R.mdeg o) × (Z.L × ℝ)) :=
    {z | z.2.1 ∈ N ∧ z.2.2 ∈ Ico (Z.a z.2.1) (Γ.s z.2.1)}
  have hA : MeasurableSet A :=
    (hN.preimage (by fun_prop)).inter (Z.meas_IT (by fun_prop) (by fun_prop))
  have hG' : ContinuousOn G A := by rw [continuousOn_prod_of_discrete_left]; exact hG
  refine
    ⟨A.piecewise G fun _ => Classical.arbitrary _,
      hG'.measurable_piecewise continuousOn_const hA, fun ℓ hℓ => ?_⟩
  have e :
    ∀ a,
      ∀ y ∈ Ico (Z.a ℓ) (Γ.s ℓ),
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
lemma liftsS_box (k : Fin D.m) {q r ε : ℝ} (hqr : q < r) (hε : 0 < ε)
    (hκ :
      ∀ x ∈ Ioo q r,
        (k, x) ∈ Lv D.XH ∧
          ε < Γ.s (k, x) ∧
            ∀ y ∈ Ioo 0 (Γ.s (k, x)), ft F 0 n (Γ.γ ((k, x), y)) ∉ CVS F x₀ n) :
    ∃ g : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧
        ∀ ℓ ∈ {ℓ : Z.L | ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r},
          LiftsS o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  let C : Set ℂ := Und q r fun x => Γ.s (k, x)
  have hC : ContractibleSpace C := under_contr hqr hε fun x hx => (hκ x hx).2.1
  have hCO : C = Γ.O k ∩ Complex.re ⁻¹' Ioo q r :=
    by
    ext w; constructor
    · rintro ⟨h1, h2⟩;
      exact ⟨⟨⟨(hκ _ h1).1, h2.1, h2.2.trans_le (Γ.s_mem _ (hκ _ h1).1).2⟩, h2.2⟩, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.1.2.1, h1.2⟩
  have hCo : IsOpen C := hCO ▸ (Γ.dom k).inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hne : C.Nonempty := (inferInstance : Nonempty C).elim fun x => ⟨x, x.property⟩
  have hq : ContinuousOn (Γ.q k) C :=
    (show DifferentiableOn ℂ (Γ.q k) (Γ.O k) from Γ.hol k).continuousOn.mono
      (hCO ▸ inter_subset_left)
  obtain ⟨s, h1, h2⟩ := exists_sheets R o hCo hq (fun u hu => (hκ _ hu.1).2.2 _ hu.2) hne
  have hu :
    ∀ ℓ : Z.L,
      (ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r) →
        ∀ y ∈ Ico (Z.a ℓ) (Γ.s ℓ), ((ℓ.val.2 : ℂ) + y * Complex.I) ∈ C :=
    fun ℓ hℓ y hy => by
    refine ⟨by rw [re_pt]; exact hℓ.2, ?_⟩
    rw [re_pt, im_pt, ← hℓ.1]; exact Z.pos_of ℓ hy
  have hl :
    ∀ ℓ : Z.L, ℓ.val.1 = k → ∀ y : ℝ, Γ.γ (ℓ, y) = Γ.q k ((ℓ.val.2 : ℂ) + y * Complex.I) :=
    fun ℓ hℓ y => by rw [← hℓ, Γ.q_vert]
  have hN : MeasurableSet {ℓ : Z.L | ℓ.val.1 = k ∧ ℓ.val.2 ∈ Ioo q r} :=
    (measurableSet_eq_fun (f := fun ℓ : Z.L => ℓ.val.1) (g := fun _ => k) (by fun_prop)
          (by fun_prop)).inter
      (measurableSet_Ioo.preimage (by fun_prop))
  refine
    liftsS_key o Z hN (G := fun z => s z.1 ((z.2.1.val.2 : ℂ) + z.2.2 * Complex.I))
      (fun a => ?_) fun ℓ hℓ => ⟨fun a => ⟨?_, fun y hy => ?_⟩, fun y hy x hx => ?_⟩
  · have hc : Continuous fun z : Z.L × ℝ => ((z.1.val.2 : ℂ) + z.2 * Complex.I) := by fun_prop
    exact (h1 a).1.comp hc.continuousOn fun z hz => hu _ hz.1 _ hz.2
  · have hc : Continuous fun y : ℝ => ((ℓ.val.2 : ℂ) + y * Complex.I) := by fun_prop
    exact (h1 a).1.comp hc.continuousOn fun y hy => hu ℓ hℓ y hy
  · rw [hl ℓ hℓ.1]; exact (h1 a).2 _ (hu ℓ hℓ y hy)
  · exact h2 _ (hu ℓ hℓ y hy) x (by rw [← hl ℓ hℓ.1]; exact hx)

/-- a single leaf -/
lemma liftsS_one (ℓ₁ : Z.L) :
    ∃ g : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o,
      Measurable g ∧ ∀ ℓ ∈ {ℓ : Z.L | ℓ.val = ℓ₁.val}, LiftsS o Z ℓ fun a y => g (a, ℓ, y) :=
  by
  have hc := Γ.cont_leaf (Z.L_Lv ℓ₁.property)
  let O : Set ℝ :=
    Ioo 0 (Γ.s ℓ₁) ∩ (fun y : ℝ => Γ.γ (ℓ₁.val, y)) ⁻¹' (ft F 0 n ⁻¹' (CVS F x₀ n)ᶜ)
  have hO : IsOpen O :=
    hc.isOpen_inter_preimage isOpen_Ioo
      ((finite_CVS F x₀ n).isClosed.isOpen_compl.preimage (ft_cont' R.dbl 0 n))
  have hIO : Ico (Z.a ℓ₁) (Γ.s ℓ₁) ⊆ O := fun y hy => ⟨Z.pos_of ℓ₁ hy, Z.off ℓ₁ ℓ₁.property y hy⟩
  have hma : Z.a ℓ₁ ∈ Ico (Z.a ℓ₁) (Γ.s ℓ₁) := ⟨le_rfl, (Z.a_mem ℓ₁ ℓ₁.property).2⟩
  let C := connectedComponentIn O (Z.a ℓ₁)
  have hC : Ico (Z.a ℓ₁) (Γ.s ℓ₁) ⊆ C :=
    isPreconnected_Ico.subset_connectedComponentIn hma hIO
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  have hCc : Convex ℝ C := isPreconnected_connectedComponentIn.ordConnected.convex
  have := hCc.contractibleSpace ⟨_, hC hma⟩
  obtain ⟨s, h1, h2⟩ :=
    exists_sheets R o (E' := ℝ) (C := C) hO.connectedComponentIn (f := fun y : ℝ =>
      Γ.γ (ℓ₁.val, y)) (hc.mono (hCO.trans inter_subset_left)) (fun u hu => (hCO hu).2)
      ⟨_, hC hma⟩
  have e : ∀ ℓ : Z.L, ℓ.val = ℓ₁.val → ℓ = ℓ₁ := fun ℓ hℓ => Subtype.ext hℓ
  have hN : MeasurableSet {ℓ : Z.L | ℓ.val = ℓ₁.val} :=
    (measurableSet_singleton ℓ₁.val).preimage measurable_subtypeVal
  refine liftsS_key o Z hN (G := fun z => s z.1 z.2.2) (fun a => ?_) fun ℓ hℓ => ?_
  · refine (h1 a).1.comp continuousOn_snd fun z hz => ?_
    have h3 : z.2 ∈ Ico (Z.a z.1) (Γ.s z.1) := hz.2
    rw [e z.1 hz.1] at h3; exact hC h3
  · obtain rfl := e ℓ hℓ
    exact
      ⟨fun a => ⟨(h1 a).1.mono hC, fun y hy => (h1 a).2 y (hC hy)⟩, fun y hy x hx =>
        h2 y (hC hy) x hx⟩

/-- **The lifts of all escaping leaves, measurably in the leaf.** -/
theorem exists_liftsS :
    ∃ pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o,
      Measurable pos ∧ ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y) :=
  by
  classical
  have := sg_neS (R := R) o
  let bad : Set (Fin D.m × ℝ) :=
    {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo 0 (Γ.s ℓ), Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' CVS F x₀ n}
  have hbad : bad.Finite := Γ.finite_hit (ft_finite_pre R.dbl (finite_CVS F x₀ n) n)
  let bz : Set Z.L := {ℓ | ℓ.val ∈ bad}
  have hbz : bz.Finite := hbad.preimage Subtype.val_injective.injOn
  have := hbz.to_subtype
  let ok : Fin D.m × ℚ × ℚ × ℚ → Prop := fun κ =>
    (κ.2.1 : ℝ) < κ.2.2.1 ∧
      (0 : ℝ) < κ.2.2.2 ∧
        ∀ x ∈ Ioo (κ.2.1 : ℝ) κ.2.2.1,
          (κ.1, x) ∈ Lv D.XH ∧
            (κ.2.2.2 : ℝ) < Γ.s (κ.1, x) ∧
              ∀ y ∈ Ioo 0 (Γ.s (κ.1, x)), ft F 0 n (Γ.γ ((κ.1, x), y)) ∉ CVS F x₀ n
  let M : { κ // ok κ } ⊕ bz → Set Z.L :=
    Sum.elim (fun κ => {ℓ | ℓ.val.1 = κ.val.1 ∧ ℓ.val.2 ∈ Ioo (κ.val.2.1 : ℝ) κ.val.2.2.1})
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
    have hL := Z.L_Lv ℓ.property
    obtain ⟨ε, hε, hεs⟩ := exists_rat_btwn (Γ.s_mem _ hL).1
    let B : Set ℝ := Prod.mk ℓ.val.1 ⁻¹' bad
    have hB : B.Finite := hbad.preimage (Prod.mk_right_injective ℓ.val.1).injOn
    have hO : IsOpen ({x : ℝ | (x + (ε : ℝ) * Complex.I : ℂ) ∈ Γ.O ℓ.val.1} \ B) :=
      ((Γ.dom ℓ.val.1).preimage (by fun_prop)).sdiff hB.isClosed
    obtain ⟨r₁, r₂, h1, h3⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds ⟨Γ.mem_O hL ⟨hε, hεs⟩, hℓ⟩)
    obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn h1.1; obtain ⟨q₂, h6, h7⟩ := exists_rat_btwn h1.2
    refine ⟨.inl ⟨(ℓ.val.1, q₁, q₂, ε), h5.trans h6, hε, fun x hx => ?_⟩, rfl, h5, h6⟩
    obtain ⟨h8, h9⟩ := h3 ⟨h4.trans hx.1, hx.2.trans h7⟩
    have h10 := Γ.leaf_O h8
    simp only [re_pt, im_pt] at h10
    exact ⟨h10.1, h10.2.2, fun y hy h11 => h9 ⟨h10.1, y, hy, h11⟩⟩
  have hg :
    ∀ i,
      ∃ g : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o,
        Measurable g ∧ ∀ ℓ ∈ M i, LiftsS o Z ℓ fun a y => g (a, ℓ, y) :=
    by
    rintro (⟨κ, hκ, hε, hκ'⟩ | ℓ₀)
    · exact liftsS_box o Z κ.1 hκ hε hκ'
    · exact liftsS_one o Z ℓ₀.val
  choose g hg1 hg2 using hg
  exact glue_meas hM hcov hg1 (LiftsS o Z) hg2

/-! ## The lifted leaves on the surface -/

/-- the lifted leaf -/
def gmS (pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o) (ℓ : Z.L × Fin (R.mdeg o)) (y : ℝ) :
    R.Sg o :=
  pos (ℓ.2, ℓ.1, y)

section Gm
variable {o Z} {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y)) (ℓ : Z.L × Fin (R.mdeg o))
include hpos

lemma gmS_cont : ContinuousOn (gmS o Z pos ℓ) (Ico (Z.a ℓ.1) (Γ.s ℓ.1)) := ((hpos ℓ.1).1 ℓ.2).1
lemma gmS_vp {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) :
    R.vp o (gmS o Z pos ℓ y) = Γ.γ (ℓ.1, y) :=
  ((hpos ℓ.1).1 ℓ.2).2 y hy
lemma gmS_G {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) :
    R.GS o (gmS o Z pos ℓ y) = ft F 0 n (Γ.γ (ℓ.1, y)) :=
  congrArg (ft F 0 n) (gmS_vp hpos ℓ hy)

/-- **The lifted leaves are disjoint injective curves.** -/
lemma gmS_inj {ℓ ℓ' : Z.L × Fin (R.mdeg o)} {y y' : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1))
    (hy' : y' ∈ Ico (Z.a ℓ'.1) (Γ.s ℓ'.1)) (e : gmS o Z pos ℓ y = gmS o Z pos ℓ' y') :
    ℓ = ℓ' ∧ y = y' := by
  have h1 := congrArg (R.vp o) e
  rw [gmS_vp hpos ℓ hy, gmS_vp hpos ℓ' hy'] at h1
  have h2 :=
    Γ.inj_γ (show ((ℓ.1 : Fin D.m × ℝ), y) ∈ Γ.Dom from ⟨Z.L_Lv ℓ.1.property, Z.pos_of _ hy⟩)
      (show ((ℓ'.1 : Fin D.m × ℝ), y') ∈ Γ.Dom from ⟨Z.L_Lv ℓ'.1.property, Z.pos_of _ hy'⟩) h1
  obtain ⟨ℓ, i⟩ := ℓ; obtain ⟨ℓ', i'⟩ := ℓ'
  obtain rfl : ℓ = ℓ' := Subtype.ext (congrArg Prod.fst h2)
  obtain rfl : y = y' := congrArg Prod.snd h2
  obtain rfl : i = i' := ((hpos ℓ).2 y hy _ (gmS_vp hpos (ℓ, i) hy)).unique rfl e.symm
  exact ⟨rfl, rfl⟩
end Gm

/-- **The lifted leaves and the surface, for the measure theory.** -/
def folS (hU : IsOpen U) (hV : V = ft F 0 n ⁻¹' U) (hg : DifferentiableOn ℂ (ft F 0 n) V)
    {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o} (hmp : Measurable pos)
    (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y)) :
    FolO D.XH Γ.O Γ.q Z.L (R.mdeg o) (ft F 0 n) 1 U (R.Sg o) (R.AS o (volume.restrict U))
    where
  O_open := Γ.dom
  O_sub := Γ.O_sub
  hol := Γ.hol
  injq := Γ.inj_q
  disj := Γ.disj_q
  V := V
  V_open := hV ▸ hU.preimage (ft_cont' R.dbl 0 n)
  maps := Γ.maps_q
  cont := ft_cont' R.dbl 0 n
  smooth := hg.restrictScalars ℝ
  meas_L := Z.meas_L
  vp := R.vp o
  vp_cont := R.cont_vp o
  loc := loc_GS R o
  det z
    hz := by
    have hVo : IsOpen V := hV ▸ hU.preimage (ft_cont' R.dbl 0 n)
    obtain ⟨h1, h2⟩ := fol_det hVo hg (z := R.vp o z) (hV.symm.subset hz)
    obtain ⟨e, h3, h4⟩ := ft_locHomeo R.dbl n (R.vp o z) (GS_off R o z)
    exact ⟨h2 ⟨e.source, e.open_source.mem_nhds h3, h4 ▸ e.injOn⟩, h1⟩
  AS_eq := R.AS_eq o _
  Dm := {z | z.2 ∈ Ico (Z.a z.1.1) (Γ.s z.1.1)}
  meas_Dm := Z.meas_IT (by fun_prop) (by fun_prop)
  pos z := gmS o Z pos z.1 z.2
  meas_pos := hmp.comp (by fun_prop)
  Dm_sub z hz := Γ.mem_O (Z.L_Lv z.1.1.property) (Z.pos_of _ hz)
  Dm_U z
    hz := by
    show ft F 0 n (R.vp o (gmS o Z pos z.1 z.2)) ∈ U
    rw [gmS_vp hpos z.1 hz]; exact hV.subset (Γ.mem _ (Z.L_Lv z.1.1.property) _ (Z.pos_of _ hz))
  vp_pos z hz := by rw [gmS_vp hpos z.1 hz, Γ.q_vert]
  inj := by
    rintro ⟨ℓ, y⟩ h1 ⟨ℓ', y'⟩ h2 e
    obtain ⟨rfl, rfl⟩ := gmS_inj hpos h1 h2 e; rfl

/-- the segments are in the order of the heights -/
lemma EscData.le_c {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) : ∀ i < Z.N ℓ, Z.a ℓ ≤ Z.c ℓ i :=
  fun i hi => by
  induction i with
  | zero => exact (Z.c_zero ℓ hℓ).ge
  | succ i ih =>
    exact (ih (by omega)).trans ((Z.c_lt_d ℓ hℓ i (by omega)).le.trans (Z.d_le_c ℓ hℓ i hi))

lemma EscData.d_le {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ) : Z.d ℓ i ≤ Γ.s ℓ := by
  by_cases h1 : i + 1 < Z.N ℓ
  · exact ((Z.J_sub ℓ hℓ i hi).2 (Z.J_end ℓ hℓ i h1)).2.le
  · exact (Z.d_last ℓ hℓ i (by omega)).le

/-- the piece of a leaf -/
lemma EscData.piece_sub {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ) :
    Ico (Z.c ℓ i) (Z.d ℓ i) ⊆ Ico (Z.a ℓ) (Γ.s ℓ) :=
  Ico_subset_Ico (Z.le_c hℓ i hi) (Z.d_le hℓ hi)

/-- the speed of the lifted leaves -/
lemma folS_speed (hU : IsOpen U) (hV : V = ft F 0 n ⁻¹' U)
    (hg : DifferentiableOn ℂ (ft F 0 n) V) {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
    (hmp : Measurable pos) (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y))
    {ℓ : Z.L × Fin (R.mdeg o)} {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) :
    ((folS o Z hU hV hg hmp hpos).flow zero_le_one).speed (ℓ, y) =
      ENNReal.ofReal
        ‖fderiv ℝ (ft F 0 n) (Γ.γ (ℓ.1, y))
            (deriv (Γ.q ℓ.1.val.1) (ℓ.1.val.2 + y * Complex.I) * Complex.I)‖ :=
  by
  rw [FolO.flow_speed _ zero_le_one
      (show ((ℓ, y) : (Z.L × Fin (R.mdeg o)) × ℝ) ∈ (folS o Z hU hV hg hmp hpos).Dm from
        hy)]
  change ENNReal.ofReal ‖fderiv ℝ (ft F 0 n) (R.vp o (gmS o Z pos ℓ y)) _‖ = _
  rw [gmS_vp hpos ℓ hy]; rfl

end Leaves

/-- **In the coordinates of the disk the composition is holomorphic.** -/
theorem Plane.hol_ft {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
    {fs is F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {K : ℕ → ZMod p → Set ℂ} {r : ℕ → ℂ → ℂ}
    (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is) (n : ℕ) :
    DifferentiableOn ℂ (ft F 0 n) (Metric.ball 0 1) :=
  by
  have h1 : ∀ k, DifferentiableOn ℂ (F k) (Metric.ball 0 1) := fun k =>
    by
    have c := (H.bij (k + 1)).image_eq
    have h2 : DifferentiableOn ℂ (invFunOn (r (k + 1)) (U (k + 1))) (Metric.ball 0 1) :=
      c ▸ DifferentiableOn.invFunOn (H.hol (k + 1)) (T.opn (k + 1)) (H.bij (k + 1)).injOn
    have h3 :
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        invFunOn (r (k + 1)) (U (k + 1)) w ∈ U (k + 1) ∧
          r (k + 1) (invFunOn (r (k + 1)) (U (k + 1)) w) = w :=
      fun w hw => by rw [← c] at hw; exact ⟨invFunOn_mem hw, invFunOn_eq hw⟩
    refine
      (((H.hol k).comp (T.f_holo k) (T.f_maps k)).comp h2 fun w hw => (h3 w hw).1).congr
        fun w hw => ?_
    have := H.comm k _ (h3 w hw).1
    rw [(h3 w hw).2] at this; exact this
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih =>
    rw [ft_comp]; refine ih.comp (h1 n) fun z hz => ?_
    rwa [← mem_preimage, H.pre n]

end MLC.Ct
